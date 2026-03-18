;; LaserPet - Blockchain Gaming Ecosystem
;; Clarity Version 2 / Epoch 2.1
;; Implements: Pet NFTs, Genetic Breeding, Staking, and Tournaments

;; ============================================================
;; CONSTANTS
;; ============================================================

(define-constant CONTRACT-OWNER tx-sender)
(define-constant ERR-NOT-OWNER (err u100))
(define-constant ERR-NOT-FOUND (err u101))
(define-constant ERR-UNAUTHORIZED (err u102))
(define-constant ERR-COOLDOWN-ACTIVE (err u103))
(define-constant ERR-INSUFFICIENT-STAKE (err u104))
(define-constant ERR-TOURNAMENT-CLOSED (err u105))
(define-constant ERR-ALREADY-REGISTERED (err u106))
(define-constant ERR-INVALID-PARAMS (err u107))
(define-constant ERR-TRANSFER-FAILED (err u108))

;; Breeding cooldown in blocks (~10 min per block on Stacks)
(define-constant BREED-COOLDOWN-BLOCKS u144)

;; Minimum stake required to participate in breeding
(define-constant MIN-BREED-STAKE u1000000) ;; 1 STX in microSTX

;; Minimum stake required to join a tournament
(define-constant MIN-TOURNAMENT-STAKE u500000) ;; 0.5 STX in microSTX

;; Maximum trait value (used for genetic calculations)
(define-constant MAX-TRAIT-VALUE u255)

;; ============================================================
;; DATA VARIABLES
;; ============================================================

;; Total number of pets ever minted
(define-data-var total-pets uint u0)

;; Total number of tournaments ever created
(define-data-var total-tournaments uint u0)

;; Platform treasury (accumulated fees)
(define-data-var treasury-balance uint u0)

;; Global staking pool total
(define-data-var total-staked uint u0)

;; ============================================================
;; DATA MAPS
;; ============================================================

;; Core pet record
(define-map pets
  { pet-id: uint }
  {
    owner: principal,
    name: (string-ascii 32),
    generation: uint,
    ;; Genetic traits encoded as uint (0-255 each, packed into one value)
    dna-hash: (buff 32),
    ;; Individual trait scores
    strength: uint,
    agility: uint,
    intelligence: uint,
    rarity: uint,
    ;; Lineage
    parent-a: (optional uint),
    parent-b: (optional uint),
    ;; Timestamps
    born-at-block: uint,
    last-bred-at-block: uint,
    ;; State
    is-staked: bool,
    wins: uint,
    losses: uint
  }
)

;; Pet ownership index
(define-map pet-owner-index
  { owner: principal, pet-id: uint }
  { exists: bool }
)

;; Staking records per principal
(define-map stakes
  { staker: principal }
  {
    amount: uint,
    staked-at-block: uint,
    last-claimed-block: uint,
    accumulated-rewards: uint
  }
)

;; Tournament records
(define-map tournaments
  { tournament-id: uint }
  {
    creator: principal,
    name: (string-ascii 64),
    prize-pool: uint,
    entry-stake: uint,
    start-block: uint,
    end-block: uint,
    max-participants: uint,
    participant-count: uint,
    status: (string-ascii 16), ;; "open" | "active" | "closed" | "complete"
    winner-pet-id: (optional uint)
  }
)

;; Tournament participant registry
(define-map tournament-participants
  { tournament-id: uint, pet-id: uint }
  {
    owner: principal,
    score: uint,
    registered-at-block: uint
  }
)

;; Breeding combination registry
;; Tracks unique parent combos for patent-like ownership
(define-map breeding-patents
  { parent-a: uint, parent-b: uint }
  {
    discoverer: principal,
    discovered-at-block: uint,
    times-bred: uint
  }
)

;; Governance voting power
(define-map voting-power
  { voter: principal }
  {
    base-votes: uint,
    quadratic-votes: uint,
    last-updated-block: uint
  }
)

;; Active governance proposals
(define-map proposals
  { proposal-id: uint }
  {
    proposer: principal,
    description: (string-ascii 256),
    votes-for: uint,
    votes-against: uint,
    created-at-block: uint,
    end-block: uint,
    executed: bool
  }
)

;; ============================================================
;; PRIVATE HELPERS
;; ============================================================

;; Derive a pseudo-random seed from chain data
;; NOTE: VRF / oracle-based randomness should replace this in production
(define-private (pseudo-random-seed (salt uint))
  (sha256
    (concat
      (unwrap-panic (to-consensus-buff? block-height))
      (unwrap-panic (to-consensus-buff? salt))
    )
  )
)

;; Extract a trait value (0-255) from a seed buffer at a given byte offset
(define-private (extract-trait (seed (buff 32)) (offset uint))
  (let (
    (byte-val (unwrap-panic (element-at? seed offset)))
  )
    (buff-to-uint-be (unwrap-panic (as-max-len? (concat 0x000000000000000000000000000000 byte-val) u16)))
  )
)

;; Blend two trait values for offspring (average with variance)
(define-private (blend-trait (trait-a uint) (trait-b uint) (variance uint))
  (let (
    (avg (/ (+ trait-a trait-b) u2))
    (delta (mod variance u20)) ;; variance up to +/-20
  )
    (if (> avg delta)
      (- avg delta)
      u0
    )
  )
)

;; Calculate quadratic votes from stake amount
(define-private (calc-quadratic-votes (stake-amount uint))
  ;; Approximate integer square root via iteration
  (let (
    (units (/ stake-amount MIN-BREED-STAKE))
  )
    (if (>= units u100) u10
      (if (>= units u81) u9
        (if (>= units u64) u8
          (if (>= units u49) u7
            (if (>= units u36) u6
              (if (>= units u25) u5
                (if (>= units u16) u4
                  (if (>= units u9) u3
                    (if (>= units u4) u2
                      (if (>= units u1) u1 u0)
                    )
                  )
                )
              )
            )
          )
        )
      )
    )
  )
)

;; Check that caller owns the given pet
(define-private (assert-pet-owner (pet-id uint) (caller principal))
  (match (map-get? pets { pet-id: pet-id })
    pet (if (is-eq (get owner pet) caller) (ok true) ERR-UNAUTHORIZED)
    ERR-NOT-FOUND
  )
)

;; ============================================================
;; PET MINTING
;; ============================================================

;; Mint a genesis pet (first generation, no parents)
(define-public (mint-genesis-pet (name (string-ascii 32)))
  (let (
    (new-id (+ (var-get total-pets) u1))
    (seed (pseudo-random-seed new-id))
    (str  (extract-trait seed u0))
    (agi  (extract-trait seed u1))
    (int  (extract-trait seed u2))
    (rar  (extract-trait seed u3))
  )
    ;; Require a small STX fee to fund the treasury
    (try! (stx-transfer? u100000 tx-sender (as-contract tx-sender)))
    (var-set treasury-balance (+ (var-get treasury-balance) u100000))

    (map-set pets { pet-id: new-id }
      {
        owner: tx-sender,
        name: name,
        generation: u1,
        dna-hash: seed,
        strength: str,
        agility: agi,
        intelligence: int,
        rarity: rar,
        parent-a: none,
        parent-b: none,
        born-at-block: block-height,
        last-bred-at-block: u0,
        is-staked: false,
        wins: u0,
        losses: u0
      }
    )
    (map-set pet-owner-index { owner: tx-sender, pet-id: new-id } { exists: true })
    (var-set total-pets new-id)
    (ok new-id)
  )
)

;; ============================================================
;; BREEDING
;; ============================================================

;; Breed two pets to produce an offspring
(define-public (breed-pets (pet-a-id uint) (pet-b-id uint) (offspring-name (string-ascii 32)))
  (let (
    (stake-info (map-get? stakes { staker: tx-sender }))
    (staked-amount (match stake-info s (get amount s) u0))
    (pet-a (unwrap! (map-get? pets { pet-id: pet-a-id }) ERR-NOT-FOUND))
    (pet-b (unwrap! (map-get? pets { pet-id: pet-b-id }) ERR-NOT-FOUND))
    (new-id (+ (var-get total-pets) u1))
    (seed (pseudo-random-seed new-id))
  )
    ;; Caller must own both parents
    (try! (assert-pet-owner pet-a-id tx-sender))
    (try! (assert-pet-owner pet-b-id tx-sender))

    ;; Must meet minimum stake
    (asserts! (>= staked-amount MIN-BREED-STAKE) ERR-INSUFFICIENT-STAKE)

    ;; Check cooldowns
    (asserts!
      (>= block-height (+ (get last-bred-at-block pet-a) BREED-COOLDOWN-BLOCKS))
      ERR-COOLDOWN-ACTIVE
    )
    (asserts!
      (>= block-height (+ (get last-bred-at-block pet-b) BREED-COOLDOWN-BLOCKS))
      ERR-COOLDOWN-ACTIVE
    )

    ;; Blend traits
    (let (
      (off-str (blend-trait (get strength pet-a) (get strength pet-b) (extract-trait seed u4)))
      (off-agi (blend-trait (get agility pet-a) (get agility pet-b) (extract-trait seed u5)))
      (off-int (blend-trait (get intelligence pet-a) (get intelligence pet-b) (extract-trait seed u6)))
      (off-rar (blend-trait (get rarity pet-a) (get rarity pet-b) (extract-trait seed u7)))
      (new-gen (+ (if (> (get generation pet-a) (get generation pet-b)) (get generation pet-a) (get generation pet-b)) u1))
    )
      ;; Register breeding patent if first time this combo is used
      (match (map-get? breeding-patents { parent-a: pet-a-id, parent-b: pet-b-id })
        existing-patent
          (map-set breeding-patents { parent-a: pet-a-id, parent-b: pet-b-id }
            (merge existing-patent { times-bred: (+ (get times-bred existing-patent) u1) })
          )
        ;; First discovery
        (map-set breeding-patents { parent-a: pet-a-id, parent-b: pet-b-id }
          {
            discoverer: tx-sender,
            discovered-at-block: block-height,
            times-bred: u1
          }
        )
      )

      ;; Update parent cooldowns
      (map-set pets { pet-id: pet-a-id }
        (merge pet-a { last-bred-at-block: block-height })
      )
      (map-set pets { pet-id: pet-b-id }
        (merge pet-b { last-bred-at-block: block-height })
      )

      ;; Create offspring
      (map-set pets { pet-id: new-id }
        {
          owner: tx-sender,
          name: offspring-name,
          generation: new-gen,
          dna-hash: seed,
          strength: off-str,
          agility: off-agi,
          intelligence: off-int,
          rarity: off-rar,
          parent-a: (some pet-a-id),
          parent-b: (some pet-b-id),
          born-at-block: block-height,
          last-bred-at-block: u0,
          is-staked: false,
          wins: u0,
          losses: u0
        }
      )
      (map-set pet-owner-index { owner: tx-sender, pet-id: new-id } { exists: true })
      (var-set total-pets new-id)
      (ok new-id)
    )
  )
)

;; ============================================================
;; STAKING
;; ============================================================

;; Stake STX to unlock breeding and earn governance power
(define-public (stake (amount uint))
  (begin
    (asserts! (> amount u0) ERR-INVALID-PARAMS)
    (try! (stx-transfer? amount tx-sender (as-contract tx-sender)))

    (match (map-get? stakes { staker: tx-sender })
      existing
        (map-set stakes { staker: tx-sender }
          (merge existing {
            amount: (+ (get amount existing) amount),
            last-claimed-block: block-height
          })
        )
      (map-set stakes { staker: tx-sender }
        {
          amount: amount,
          staked-at-block: block-height,
          last-claimed-block: block-height,
          accumulated-rewards: u0
        }
      )
    )

    ;; Update governance voting power
    (let (
      (total-stake (+ (match (map-get? stakes { staker: tx-sender }) s (get amount s) u0) amount))
    )
      (map-set voting-power { voter: tx-sender }
        {
          base-votes: (/ total-stake MIN-BREED-STAKE),
          quadratic-votes: (calc-quadratic-votes total-stake),
          last-updated-block: block-height
        }
      )
    )
    (var-set total-staked (+ (var-get total-staked) amount))
    (ok true)
  )
)

;; Unstake STX (no lockup for simplicity; add lock period for production)
(define-public (unstake (amount uint))
  (let (
    (stake-info (unwrap! (map-get? stakes { staker: tx-sender }) ERR-NOT-FOUND))
  )
    (asserts! (>= (get amount stake-info) amount) ERR-INSUFFICIENT-STAKE)
    (try! (as-contract (stx-transfer? amount tx-sender tx-sender)))

    (map-set stakes { staker: tx-sender }
      (merge stake-info { amount: (- (get amount stake-info) amount) })
    )
    (var-set total-staked (- (var-get total-staked) amount))
    (ok true)
  )
)

;; ============================================================
;; TOURNAMENTS
;; ============================================================

;; Create a tournament (anyone can create by depositing a prize pool)
(define-public (create-tournament
    (name (string-ascii 64))
    (prize-pool uint)
    (entry-stake uint)
    (duration-blocks uint)
    (max-participants uint))
  (let (
    (new-id (+ (var-get total-tournaments) u1))
  )
    (asserts! (> prize-pool u0) ERR-INVALID-PARAMS)
    (asserts! (>= entry-stake MIN-TOURNAMENT-STAKE) ERR-INVALID-PARAMS)
    (asserts! (> max-participants u1) ERR-INVALID-PARAMS)

    (try! (stx-transfer? prize-pool tx-sender (as-contract tx-sender)))

    (map-set tournaments { tournament-id: new-id }
      {
        creator: tx-sender,
        name: name,
        prize-pool: prize-pool,
        entry-stake: entry-stake,
        start-block: block-height,
        end-block: (+ block-height duration-blocks),
        max-participants: max-participants,
        participant-count: u0,
        status: "open",
        winner-pet-id: none
      }
    )
    (var-set total-tournaments new-id)
    (ok new-id)
  )
)

;; Register a pet for a tournament
(define-public (register-for-tournament (tournament-id uint) (pet-id uint))
  (let (
    (tournament (unwrap! (map-get? tournaments { tournament-id: tournament-id }) ERR-NOT-FOUND))
    (pet (unwrap! (map-get? pets { pet-id: pet-id }) ERR-NOT-FOUND))
    (stake-info (map-get? stakes { staker: tx-sender }))
    (staked-amount (match stake-info s (get amount s) u0))
  )
    (try! (assert-pet-owner pet-id tx-sender))
    (asserts! (is-eq (get status tournament) "open") ERR-TOURNAMENT-CLOSED)
    (asserts! (< block-height (get end-block tournament)) ERR-TOURNAMENT-CLOSED)
    (asserts! (< (get participant-count tournament) (get max-participants tournament)) ERR-TOURNAMENT-CLOSED)
    (asserts! (>= staked-amount (get entry-stake tournament)) ERR-INSUFFICIENT-STAKE)
    (asserts!
      (is-none (map-get? tournament-participants { tournament-id: tournament-id, pet-id: pet-id }))
      ERR-ALREADY-REGISTERED
    )

    ;; Compute a combat score from pet traits + randomness
    (let (
      (seed (pseudo-random-seed (+ tournament-id pet-id)))
      (variance (extract-trait seed u0))
      (base-score (+ (get strength pet) (get agility pet) (get intelligence pet)))
      (final-score (+ base-score (mod variance u50)))
    )
      (map-set tournament-participants
        { tournament-id: tournament-id, pet-id: pet-id }
        {
          owner: tx-sender,
          score: final-score,
          registered-at-block: block-height
        }
      )
      (map-set tournaments { tournament-id: tournament-id }
        (merge tournament {
          participant-count: (+ (get participant-count tournament) u1)
        })
      )
      (ok final-score)
    )
  )
)

;; ============================================================
;; PET TRANSFER
;; ============================================================

;; Transfer a pet to another principal
(define-public (transfer-pet (pet-id uint) (recipient principal))
  (let (
    (pet (unwrap! (map-get? pets { pet-id: pet-id }) ERR-NOT-FOUND))
  )
    (try! (assert-pet-owner pet-id tx-sender))
    (asserts! (not (get is-staked pet)) ERR-UNAUTHORIZED)

    (map-set pets { pet-id: pet-id }
      (merge pet { owner: recipient })
    )
    (map-delete pet-owner-index { owner: tx-sender, pet-id: pet-id })
    (map-set pet-owner-index { owner: recipient, pet-id: pet-id } { exists: true })
    (ok true)
  )
)

;; ============================================================
;; READ-ONLY VIEWS
;; ============================================================

(define-read-only (get-pet (pet-id uint))
  (map-get? pets { pet-id: pet-id })
)

(define-read-only (get-stake (staker principal))
  (map-get? stakes { staker: staker })
)

(define-read-only (get-tournament (tournament-id uint))
  (map-get? tournaments { tournament-id: tournament-id })
)

(define-read-only (get-tournament-entry (tournament-id uint) (pet-id uint))
  (map-get? tournament-participants { tournament-id: tournament-id, pet-id: pet-id })
)

(define-read-only (get-breeding-patent (parent-a uint) (parent-b uint))
  (map-get? breeding-patents { parent-a: parent-a, parent-b: parent-b })
)

(define-read-only (get-voting-power (voter principal))
  (map-get? voting-power { voter: voter })
)

(define-read-only (get-total-pets)
  (var-get total-pets)
)

(define-read-only (get-total-staked)
  (var-get total-staked)
)

(define-read-only (get-treasury-balance)
  (var-get treasury-balance)
)

;; ============================================================
;; ADMIN
;; ============================================================

;; Owner can withdraw treasury fees
(define-public (withdraw-treasury (amount uint) (recipient principal))
  (begin
    (asserts! (is-eq tx-sender CONTRACT-OWNER) ERR-NOT-OWNER)
    (asserts! (<= amount (var-get treasury-balance)) ERR-INSUFFICIENT-STAKE)
    (try! (as-contract (stx-transfer? amount tx-sender recipient)))
    (var-set treasury-balance (- (var-get treasury-balance) amount))
    (ok true)
  )
)
