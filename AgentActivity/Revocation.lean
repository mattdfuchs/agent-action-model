import AgentActivity.Ontology

set_option linter.unusedSimpArgs false

/-!
# Revocation: liveness of the chain (AMEP 0.3.5 §5.12, I6)

Just enough of an AMEP packet to decide whether the authority an invocation
relies on was live when it was used: the chain's nodes, signed revocations and
revocation statuses, the times of the invocation and of each of its effects, and
the key set (roles, operators, clock skews). The verdict follows AMEP 0.3.5:

- §5.12 rule 1: a verified revocation of any chain element, or a verified status
  with `revoked_at`, at or before the invocation or any effect → `violated` (I6).
  Any element counts, so revoking the mandate revokes everything below it.
- rule 2: an unverified revocation targeting the chain → `unresolved` (I7).
- rule 3: an element with `revocation.status_ref` needs a verified status with
  `as_of` at or after the invocation and every effect → otherwise `unresolved`
  (I7), unless the evidence already shows the invocation `violated` (v0.3.9).
- §5.12.1: a declared `revocation.window` (at most 3600 s) keeps an action at
  `r ≤ t < r + window` `preserved`, with `within_window` naming the first such
  revocation; a larger window is malformed (I7).
- §5.12.2: where the revocation's and the action's keys are not one party and
  `|t − b| ≤ skew` (b = r + window, skew = the two keys' declared `clock_skew`,
  an undeclared one counting 5 s where both keys name different operators), the
  result is `unresolved` (I6), gap `ordering`. A skew over 3600 s is malformed.
- §5.12.3: the same clocks applied to each node's `nbf`/`exp` against each
  effect (`violated` I2 when clearly outside, `unresolved` I2 `ordering` when too
  close). Included because it decides the vectors in which a missing status
  meets an expired grant.

Times are milliseconds (`Ms`), because a declared skew can be fractional
(`observer-operator-b-tight` declares 0.1 s). Signatures are a boolean, as
elsewhere in the model.

**Precedence.** §10.2 takes the first outcome in step order; v0.3.9 and §10.5
let a violation outrank an unresolved result; a malformed object makes the
result `unresolved` (I7) whatever else it shows (the vector with a 3601 s window
expects I7 where the window's absence would give I6). So: malformed, then
violated (I6 before I2, steps 6 before 14), then an unverified revocation, then
a missing status, then I6 ordering, then I2 ordering, then `preserved`. The order
among the unresolved cases is not fixed by any vector.

**Left out:** everything in §10.2 that is not liveness or validity (chain
signatures, I1, I3, I4, I9, I10, receipts, approvals, limits), key revocation
and key validity windows (`issuer-revoked`, `observer-windowed`), an intent's
validity, and the invocation's own time against `nbf`/`exp` (§5.12.3 speaks of
effects). The chain is assumed to resolve to a mandate.

**Extensions** (named, off in `amep`, on in `ext`):
- `standing`: a status counts for a node only if its signer is the status
  service the node names (`statusRef`). AMEP accepts any key with role `issuer`.
- `statusReasons`: AMEP gives one gap for a stale status, a status nobody
  fetched, and a fetch that failed. The extension tells them apart, using the
  PEP's record of failed fetches (`fetchFailed`), which AMEP has no object for.
-/

namespace AgentActivity.Revocation

/-- Milliseconds. -/
abbrev Ms := Int

def sec (s : Int) : Ms := s * 1000

/-- A key in the key set. `service` is EXT: the status service whose statuses
    this key signs. -/
structure Key where
  kid      : String
  roles    : List String
  operator : Option String := none
  skew     : Option Ms := none          -- `clock_skew`
  service  : Option String := none      -- EXT (standing)
deriving Repr, DecidableEq

/-- A mandate or delegation, as far as liveness needs it. -/
structure Node where
  id        : String
  parent    : Option String := none
  signer    : String                    -- the kid that signed it
  nbf       : Option Ms := none
  exp       : Option Ms := none
  window    : Option Ms := none         -- `revocation.window`
  statusRef : Option String := none     -- `revocation.status_ref`
deriving Repr, DecidableEq

structure Revocation where
  target : String
  t      : Ms
  kid    : Option String
  sigOk  : Bool
deriving Repr, DecidableEq

structure Status where
  target    : String
  asOf      : Ms
  revokedAt : Option Ms := none
  kid       : String
  sigOk     : Bool := true
deriving Repr, DecidableEq

/-- The invocation or one of its effects: when, and signed by which key. -/
structure Action where
  t   : Ms
  kid : String
deriving Repr, DecidableEq

structure Packet where
  keys        : List Key
  nodes       : List Node
  authority   : String                  -- the invocation's `authority_ref`
  revocations : List Revocation := []
  statuses    : List Status := []
  invocation  : Action
  effects     : List Action := []
  fetchFailed : List String := []       -- EXT: nodes whose status fetch failed
deriving Repr

structure Ext where
  standing      : Bool := false
  statusReasons : Bool := false
deriving Repr

def amep : Ext := {}
def ext : Ext := { standing := true, statusReasons := true }

inductive Inv | I2 | I6 | I7
deriving Repr, DecidableEq

inductive Gap
  | malformed | unsignedRevocation | ordering
  | statusMissing                        -- AMEP's one gap for the three below
  | statusStale | statusNone | statusFetchFailed   -- EXT (statusReasons)
deriving Repr, DecidableEq

structure WithinWindow where
  ref       : String
  revokedAt : Ms
  window    : Ms
deriving Repr, DecidableEq

inductive Verdict
  | preserved (within : Option WithinWindow)
  | violated (inv : Inv)
  | unresolved (inv : Inv) (gap : Gap)
deriving Repr, DecidableEq

/-! ## The chain, keys and verification -/

def chainFrom (nodes : List Node) : Nat → String → List String → List Node
  | 0, _, _ => []
  | fuel + 1, id, seen =>
    if id ∈ seen then [] else
    match nodes.find? (·.id == id) with
    | none => []
    | some n => n :: match n.parent with
      | none => []
      | some p => chainFrom nodes fuel p (id :: seen)

def Packet.chain (p : Packet) : List Node := chainFrom p.nodes (p.nodes.length + 1) p.authority []

def Packet.onChain (p : Packet) (id : String) : Bool := p.chain.any (·.id == id)

def Packet.key (p : Packet) (kid : String) : Key :=
  (p.keys.find? (·.kid == kid)).getD { kid, roles := [] }

def Packet.issuerSigned (p : Packet) (kid : String) (sigOk : Bool) : Bool :=
  sigOk && (p.key kid).roles.contains "issuer" && p.keys.any (·.kid == kid)

def Packet.revVerified (p : Packet) (r : Revocation) : Bool :=
  match r.kid with
  | none => false
  | some k => p.issuerSigned k r.sigOk

/-- EXT: the status's signer speaks for the node's status service. -/
def Packet.standing (p : Packet) (n : Node) (s : Status) : Bool :=
  n.statusRef.isSome && (p.key s.kid).service == n.statusRef

/-- A status that counts for node `n`: verified, about `n`, and (under the
    extension) signed by the service `n` names. -/
def Packet.counts (p : Packet) (e : Ext) (n : Node) (s : Status) : Bool :=
  p.issuerSigned s.kid s.sigOk && s.target == n.id && (!e.standing || p.standing n s)

def Packet.actions (p : Packet) : List Action := p.invocation :: p.effects

/-! ## Clocks (§5.12.2) -/

def onePartyKeys (k₁ k₂ : Key) : Bool :=
  k₁.kid == k₂.kid || (k₁.operator.isSome && k₁.operator == k₂.operator)

/-- The bound within which two keys' times can't be ordered: 0 for one party;
    otherwise the sum of the declared skews, an undeclared one counting 5 s
    where both keys name different operators (v0.3.7). -/
def pairSkew (k₁ k₂ : Key) : Ms :=
  if onePartyKeys k₁ k₂ then 0 else
  let dflt : Ms := if k₁.operator.isSome && k₂.operator.isSome then sec 5 else 0
  k₁.skew.getD dflt + k₂.skew.getD dflt

def skewOk (k : Key) : Bool := match k.skew with
  | none => true
  | some s => 0 ≤ s && s ≤ sec 3600

def windowOk (n : Node) : Bool := match n.window with
  | none => true
  | some w => 0 ≤ w && w ≤ sec 3600

/-! ## Revocation events and where each action falls -/

/-- A revocation of a chain node, from a verified revocation or a counted status
    with `revoked_at`, with the key whose clock gave its time. -/
structure Event where
  node : Node
  r    : Ms
  kid  : String
deriving Repr, DecidableEq

def Packet.events (p : Packet) (e : Ext) : List Event :=
  p.chain.flatMap fun n =>
    (p.revocations.filter fun r => r.target == n.id && p.revVerified r).map
      (fun r => ⟨n, r.t, r.kid.getD ""⟩) ++
    p.statuses.filterMap fun s =>
      if p.counts e n s then s.revokedAt.map fun r => ⟨n, r, s.kid⟩ else none

inductive Pos | before | within | after | unordered
deriving Repr, DecidableEq

def Packet.pos (p : Packet) (ev : Event) (a : Action) : Pos :=
  let w := ev.node.window.getD 0
  let b := ev.r + w
  let skew := pairSkew (p.key ev.kid) (p.key a.kid)
  if 0 < skew && b - skew ≤ a.t && a.t ≤ b + skew then .unordered
  else if a.t < ev.r then .before
  else if a.t < b then .within
  else .after

def Packet.anyPos (p : Packet) (e : Ext) (q : Pos) : Bool :=
  (p.events e).any fun ev => p.actions.any fun a => p.pos ev a == q

def Packet.firstWithin (p : Packet) (e : Ext) : Option WithinWindow :=
  ((p.events e).find? fun ev => p.actions.any fun a => p.pos ev a == .within).map
    fun ev => ⟨ev.node.id, ev.r, ev.node.window.getD 0⟩

/-! ## Validity on the same clocks (§5.12.3), for effects -/

def Packet.clearlyOutside (p : Packet) : Bool :=
  p.chain.any fun n => p.effects.any fun a =>
    let s := pairSkew (p.key n.signer) (p.key a.kid)
    (match n.nbf with | some v => a.t + s < v | none => false) ||
    (match n.exp with | some v => a.t - s > v | none => false)

def Packet.tooClose (p : Packet) : Bool :=
  p.chain.any fun n => p.effects.any fun a =>
    let s := pairSkew (p.key n.signer) (p.key a.kid)
    0 < s &&
    ((match n.nbf with | some v => a.t - s < v | none => false) ||
     (match n.exp with | some v => a.t + s > v | none => false))

/-! ## Status (rule 3) -/

def Packet.fresh (p : Packet) (e : Ext) (n : Node) : Bool :=
  p.statuses.any fun s => p.counts e n s && p.actions.all (·.t ≤ s.asOf)

def Packet.statusGap (p : Packet) (e : Ext) (n : Node) : Option Gap :=
  if n.statusRef.isNone || p.fresh e n then none
  else if !e.statusReasons then some .statusMissing
  else if p.statuses.any (p.counts e n) then some .statusStale
  else if p.fetchFailed.contains n.id then some .statusFetchFailed
  else some .statusNone

def Packet.firstStatusGap (p : Packet) (e : Ext) : Option Gap :=
  p.chain.findSome? (p.statusGap e)

/-! ## The verdict -/

def Packet.malformed (p : Packet) : Bool :=
  !(p.chain.all windowOk) ||
  !((p.events {}).all (fun ev => skewOk (p.key ev.kid)) &&
    p.revocations.all (fun r => skewOk (p.key (r.kid.getD ""))) &&
    p.statuses.all (fun s => skewOk (p.key s.kid)) &&
    p.actions.all (fun a => skewOk (p.key a.kid)) &&
    p.chain.all (fun n => skewOk (p.key n.signer)))

def Packet.unsignedRevocation (p : Packet) : Bool :=
  p.revocations.any fun r => p.onChain r.target && !p.revVerified r

def Packet.verdictWith (p : Packet) (e : Ext) : Verdict :=
  if p.malformed then .unresolved .I7 .malformed
  else if p.anyPos e .after then .violated .I6
  else if p.clearlyOutside then .violated .I2
  else if p.unsignedRevocation then .unresolved .I7 .unsignedRevocation
  else match p.firstStatusGap e with
  | some g => .unresolved .I7 g
  | none =>
    if p.anyPos e .unordered then .unresolved .I6 .ordering
    else if p.tooClose then .unresolved .I2 .ordering
    else .preserved (p.firstWithin e)

/-- AMEP 0.3.5's verdict. -/
def Packet.verdict (p : Packet) : Verdict := p.verdictWith amep

/-- With the two extensions. -/
def Packet.verdictExt (p : Packet) : Verdict := p.verdictWith ext

/-- The outcome and invariant, as the vectors state them. -/
def Inv.name : Inv → String
  | .I2 => "I2" | .I6 => "I6" | .I7 => "I7"

def Verdict.summary : Verdict → String × String
  | .preserved _ => ("preserved", "-")
  | .violated i => ("violated", i.name)
  | .unresolved i _ => ("unresolved", i.name)

/-! ## Prevention: the PEP's check at use

The PEP in front of the delegate fetches, for each chain node with a status
service, a status from that service, and lets the action through only if the
status is not revoked. For the packet to carry what rule 3 asks, a status must be
as of each action's time, including each effect's: a status fetched at the
invocation alone is stale for an effect that follows it (see the scenario's
guards). -/

/-- The PEP's statuses: for every chain node with a status service, a counted
    (verified, standing) status, not revoked, as of every action. -/
def Packet.PepChecked (p : Packet) : Prop :=
  ∀ n ∈ p.chain, n.statusRef.isSome →
    ∃ s ∈ p.statuses, p.counts ext n s = true ∧ s.revokedAt = none ∧ ∀ a ∈ p.actions, a.t ≤ s.asOf

instance (p : Packet) : Decidable p.PepChecked := by
  unfold Packet.PepChecked; exact inferInstance

/-- With only the PEP's statuses as revocation evidence, the status rule is met:
    no status gap, under AMEP or under the extensions. -/
theorem pepChecked_no_status_gap (p : Packet) (h : p.PepChecked) (e : Ext) :
    p.firstStatusGap e = none := by
  unfold Packet.firstStatusGap
  rw [List.findSome?_eq_none_iff]
  intro n hn
  unfold Packet.statusGap
  by_cases hr : n.statusRef.isSome
  · obtain ⟨s, hs, hc, _, ht⟩ := h n hn hr
    have hf : p.fresh e n = true := by
      unfold Packet.fresh
      rw [List.any_eq_true]
      refine ⟨s, hs, ?_⟩
      have hc' : p.counts e n s = true := by
        unfold Packet.counts at hc ⊢
        simp only [ext, Bool.and_eq_true, Bool.not_true, Bool.false_or] at hc
        simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true']
        exact ⟨⟨hc.1.1, hc.1.2⟩, by cases e.standing <;> simp [hc.2]⟩
      simp only [hc', Bool.true_and, List.all_eq_true, decide_eq_true_eq]
      exact ht
    simp [hf]
  · simp [Option.isSome_iff_ne_none] at hr
    simp [hr]

/-- No revocation in the packet, and every status not revoked: there are no
    revocation events. -/
theorem no_events (p : Packet) (e : Ext) (hr : p.revocations = [])
    (hs : ∀ s ∈ p.statuses, s.revokedAt = none) : p.events e = [] := by
  unfold Packet.events
  simp only [hr, List.filter_nil, List.map_nil, List.nil_append, List.flatMap_eq_nil_iff]
  intro n _
  rw [List.filterMap_eq_nil_iff]
  intro s hsm
  simp [hs s hsm]

/-- **Prevention.** If the packet's only revocation evidence is the PEP's
    statuses (none revoked, each as of every action) and nothing is malformed,
    the verdict is neither `violated` (I6) nor `unresolved` (I7). It can still be
    an I2 result from `nbf`/`exp`, which the PEP's status check does not touch. -/
theorem pep_prevents (p : Packet) (e : Ext) (hm : p.malformed = false)
    (hr : p.revocations = []) (hs : ∀ s ∈ p.statuses, s.revokedAt = none)
    (h : p.PepChecked) :
    p.verdictWith e ≠ .violated .I6 ∧ ∀ g, p.verdictWith e ≠ .unresolved .I7 g := by
  have hev := no_events p e hr hs
  have hg := pepChecked_no_status_gap p h e
  have hpos : ∀ q, p.anyPos e q = false := by
    intro q; unfold Packet.anyPos; simp [hev]
  have hu : p.unsignedRevocation = false := by
    unfold Packet.unsignedRevocation; simp [hr]
  unfold Packet.verdictWith
  simp only [hm, hpos, hu, hg, Bool.false_eq_true, if_false]
  constructor
  · split <;> (try split) <;> simp
  · intro g; split <;> (try split) <;> simp

end AgentActivity.Revocation
