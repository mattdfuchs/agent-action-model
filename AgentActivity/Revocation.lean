import AgentActivity.Ontology

set_option linter.unusedSimpArgs false

/-!
# Revocation: liveness of the chain (AMEP 0.3.9 §5.12, I6)

**In brief.** Liveness of the chain, after AMEP 0.3.9 §5.12 (I6, I7): signed
revocations and statuses, effect times as well as the call's, the propagation
window, the clocks of different operators (an order resting on the default bound
is held open within what the keys could still declare), status dating against
the skews, the root grantor's standing (§5.12.4), and, new in 0.3.9, standing to
revoke (§5.12.5: a revocation or status counts only from a key the target or the
key set names, or one controlled by a grantor on the chain or by the root
principal), standing required by the key set, a body's record signed by a group
against its threshold (§12.5.2), and lookup records that never satisfy rule 3
(§5.12.6). Must-staple and revocation logs are not modelled. The chain itself is
checked (`chainVerified`, §10.2 steps 1–2: it leads to a root, and each node is
signed by a known key with a role that may sign it), unresolved (I7) otherwise.
The verdict follows the verifier's step order, with deferred findings
(`findings`, `settle`). Two extensions, off in AMEP's verdict: a status counts
only if signed by the service the node names (`statusService`), and a stale, an
unfetched and a failed-fetch status are told apart (`statusReasons`).
`pep_prevents`: if the PEP verified the chain, and the packet's only revocation
evidence is the PEP's statuses, none revoked, each from a signer with standing
and fresh for every action, the verdict is neither violated (I6) nor unresolved
(I7). `honest_no_I6`: if every reported time is within its key's declared skew,
each action is at most `L` after a revocation in true time, and the node's
window exceeds `L + 2(ε_revoker + ε_actor)`, the verdict is neither violated nor
unresolved on I6.

Just enough of an AMEP packet to decide whether the authority an invocation
relies on was live when it was used: the chain's nodes, signed revocations and
statuses, the times of the invocation and of each of its effects, and the key
set (roles, operators, clock skews, controllers, groups). The verdict follows AMEP
0.3.9 (tag v0.3.9, 17d9a6a). A version in parentheses below names the AMEP
revision that introduced a rule; every rule listed is in force at 0.3.9. AMEP's
specification also labels sections with conformance-suite revisions (v0.3.10 to
v0.3.24, all inside release 0.3.9), so a label such as `v0.3.13` is not later
than the pinned release.

This is the revocation fragment only, for one invocation and its effects. Whole
packets (several invocations, attenuation, scope, observer independence,
decisions and call statements) are judged by `Evidence.lean`, which reuses this
verdict for its liveness step.

- §5.12 rule 1: a verified revocation of any chain element, or a verified status
  with `revoked_at`, at or before the invocation or any effect → `violated` (I6).
  Any element counts, so revoking the mandate revokes everything below it.
- rule 2: an unverified revocation targeting the chain → `unresolved` (I7).
- rule 3: an element with `revocation.status_ref` needs, for the invocation and
  for every effect, a verified status fresh for that action (below) → otherwise
  `unresolved` (I7), unless a later step shows a violation (v0.3.9).
- §5.12.1: a declared `revocation.window` (at most 3600 s) keeps an action at
  `r ≤ t < r + window` `preserved`, with `within_window` naming the first such
  revocation; a larger window is malformed (I7).
- §5.12.2, the clocks. Two keys are one party if they are the same key or name
  the same operator; their times are then compared as given. Otherwise their
  bound is the sum of their declared `clock_skew`s, an undeclared one counting
  5 s where both keys name different operators (the *default*). Where `|t − b|`
  is within the bound (b = r + window) the result is `unresolved` (I6),
  `ordering`. New in 0.3.8: where the bound rests on the default (different
  named operators, not both declaring) and `|t − b|` is within the *reach* (each
  key's declared skew, or 3600 s for one that declares none), the order decides
  nothing either way: `unresolved` (I6), deferred like a missing status (`held`).
  A skew over 3600 s is malformed.
- status dating (0.3.8): a status is fresh for an action if, for one party, it
  is as of the action or later; otherwise if it is dated after the action by more
  than the bound (by more than the reach where the bound is the default).
- §5.12.3: the same clocks applied to each node's `nbf`/`exp` against each
  effect: `violated` I2 when outside by more than the band (the bound, or the
  reach on the default), `unresolved` I2 `ordering` when within it (deferred
  when only the default's reach leaves it open).
- §5.12.4 (0.3.8): a root mandate naming a source for its grantor's standing
  (`standing.status_ref`) needs a fresh status of that standing; an ended
  standing counts as a revocation of the mandate at `ended_at`; a standing
  status that is neither `in_force` nor `ended` with `ended_at` is malformed (I7).
  A standing status is not a revocation status, nor the reverse. AMEP 0.3
  packets only (`amep_version`); in an unversioned one the member is ignored.
- §5.12.5 (0.3.9), standing to revoke or to vouch: in an AMEP 0.3 packet a
  verified revocation or status counts only if its signer has standing over its
  target: a key or group the target names (`revocation.by`, `standing.by`) or
  the key set names for the target's signing key (`lifecycle.by`), or one whose
  `controller` is the controller of a key that signed the target or an ancestor,
  or the root mandate's `principal`. The rule decides only where standing is
  stated (a controller, or a `by`). AMEP lists the others as `ignored`; the
  model drops them (`revCounts`, `counts`, `standingCounts`).
- §5.12.4 (0.3.9), standing required by the key set: where the root's key
  requires standing (`standing.required`), the mandate must name a source
  (otherwise `unresolved` I7, deferred), and a standing status counts only from
  `by`, as of `since`.
- §12.5.2 (0.3.9), a body's record: a revocation or status signed by a group,
  with one proof per member. Fewer distinct members than the threshold is set
  aside, not unverifiable; a non-member's proof, or a member's second, does not
  count.
- §5.12.6 (0.3.9), lookup records: a status with `lookup` `unavailable` or
  `not_attempted` (signed by an `issuer` or `host` key) never satisfies rule 3;
  another `lookup` value is malformed (I7). The gap's `cause` and
  `resolvable_after` are not modelled. Must-staple is not modelled.

Times are milliseconds (`Ms`), because a declared skew can be fractional
(`observer-operator-b-tight` declares 0.1 s). Signatures are a boolean, as
elsewhere in the model.

**Precedence.** The verifier (§10.2) checks in order and stops at the first
finding; a missing or stale status and an order resting only on the default are
deferred: the first of them is the result unless a later step shows a violation.
The model computes the same: `findings` lists them in step order (liveness at
the invocation, an unverified revocation, statuses at the invocation; then for
each effect, liveness, statuses, validity) and `settle` applies the rule. A
malformed object makes the result `unresolved` (I7) whatever else it shows.
Before the findings, `chainVerified` applies §10.2 steps 1 and 2 to the chain:
the authority must lead to a root with no parent, and every node on it be signed
by a key of the key set with a role that may sign it (mandate `issuer`,
delegation `issuer` or `host`); otherwise `unresolved` (I7), `chain`.

**Left out:** everything in §10.2 that is not the chain, liveness or validity
(the invocation's and interpretation's signatures, I1, I3, I4, I9, I10, I11, receipts, approvals, limits, decisions),
signing-key revocation and validity (§12.4, §12.4.1: issuance against the key's
interval, retirement manifests, citations), an intent's validity, the
invocation's own time against `nbf`/`exp` (§5.12.3 speaks of effects), the
admission of an actor's own record, must-staple (§5.12.6: the staple is named by
a digest in the gate's decision), and revocation logs (§5.12.7: order by log
index, inclusion proofs, witnessed checkpoints). Signatures are not verified: a
proof with a signature counts. A root with no parent is taken to be a
mandate (a delegation must name its parent).

**Extensions** (named, off in `amep`, on in `ext`):
- `statusService`: a revocation status counts for a node only if its signer is
  the status service the node names (`statusRef`). AMEP accepts any key with
  role `issuer`. (Not to be confused with §5.12.4's standing of the root
  grantor.)
- `statusReasons`: AMEP gives one gap for a stale status, a status nobody
  fetched, and a fetch that failed. The extension tells them apart, using the
  PEP's record of failed fetches (`fetchFailed`), which AMEP has no object for.
-/

namespace AgentActivity.Revocation

/-- Milliseconds. -/
abbrev Ms := Int

def sec (s : Int) : Ms := s * 1000

/-- A key in the key set. `service` is EXT: the status service whose statuses
    this key signs (`statusService`). -/
structure Key where
  kid      : String
  roles    : List String
  operator : Option String := none
  skew     : Option Ms := none          -- `clock_skew`
  service  : Option String := none      -- EXT (statusService)
  controller : Option String := none    -- the party that holds the key (§12.5, v0.3.13)
  group    : Option (List String × Nat) := none   -- a group: members, threshold (§12.5.2, v0.3.23)
  lifecycleBy : List String := []       -- `lifecycle.by`: who the relying party lets revoke (§5.12.5)
  standingReq : Option (List String × Option Ms) := none
    -- `standing` with `required: true`: `by` and `since` (§5.12.4, v0.3.23)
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
  standingRef : Option String := none   -- a mandate's `standing.status_ref` (§5.12.4)
  principal : Option String := none     -- a mandate's `principal`
  revBy     : List String := []         -- `revocation.by` (§5.12.5)
  standingBy : List String := []        -- `standing.by` (§5.12.5)
  sigOk     : Bool := true              -- the node carries a signature (`proof.sig`)
deriving Repr, DecidableEq

/-- A revocation. `kid` is the key, or, for a body's record (§12.5.2), the group
    in `signer`, with its members' proofs in `proofs`. -/
structure Revocation where
  target : String
  t      : Ms
  kid    : Option String
  sigOk  : Bool
  proofs : Option (List String) := none
deriving Repr, DecidableEq

/-- A status of the root grantor's standing (§5.12.4): in force, ended at a
    time, or not well formed (`standing` neither value, or `ended_at` present
    exactly when it is not `ended`). -/
inductive Standing | inForce | ended (endedAt : Ms) | malformed
deriving Repr, DecidableEq

/-- A status's `lookup` (§5.12.6, v0.3.24): an answer (the default), a signed
    account of a lookup that gave no answer or was never made, or another value. -/
inductive Lookup | answered | unavailable | notAttempted | malformed
deriving Repr, DecidableEq

def Standing.endedAt : Standing → Option Ms
  | .ended t => some t
  | _ => none

/-- A signed status. With `standing` it is a status of the root grantor's
    standing, and is not a revocation status. -/
structure Status where
  target    : String
  asOf      : Ms
  revokedAt : Option Ms := none
  kid       : String
  sigOk     : Bool := true
  standing  : Option Standing := none
  lookup    : Lookup := .answered
  proofs    : Option (List String) := none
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
  v03         : Bool := false           -- `"amep_version": "0.3"`
deriving Repr

structure Ext where
  statusService : Bool := false
  statusReasons : Bool := false
deriving Repr

def amep : Ext := {}
def ext : Ext := { statusService := true, statusReasons := true }

inductive Inv | I2 | I6 | I7
deriving Repr, DecidableEq

inductive Gap
  | malformed | unsignedRevocation | ordering
  | issuerStanding                       -- the root's key requires standing, and no source is named (v0.3.23)
  | chain                                -- no root mandate, or a node on the chain unverified (§10.2 steps 1–2)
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

/-- A key of the key set that can sign alone (not a group). -/
def Packet.known (p : Packet) (kid : String) : Bool :=
  p.keys.any fun k => k.kid == kid && k.group.isNone

/-- A body's record (§12.5.2, v0.3.23): `bad` if the group is unknown or lacks a
    role the record needs, or a proof is not a known key's verified signature;
    `short` with fewer distinct members than the threshold (a non-member's proof,
    or a member's second, does not count); `ok` otherwise. -/
inductive ProofSet | ok | short | bad
deriving Repr, DecidableEq

def Packet.proofSet (p : Packet) (signer : String) (proofs : List String) (sigOk : Bool)
    (roles : List String) : ProofSet :=
  match (p.keys.find? (·.kid == signer)).bind (·.group) with
  | none => .bad
  | some (members, threshold) =>
    if threshold < 1 || !(p.key signer).roles.any roles.contains then .bad
    else if proofs.isEmpty || !sigOk || !proofs.all p.known then .bad
    else if threshold ≤ (proofs.eraseDups.filter members.contains).length then .ok
    else .short

/-- Verified, by a key (or, for a proof set, a group) holding one of `roles`. -/
def Packet.verified (p : Packet) (kid : Option String) (sigOk : Bool)
    (proofs : Option (List String)) (roles : List String) : Bool :=
  match kid, proofs with
  | none, _ => false
  | some k, none => sigOk && p.known k && (p.key k).roles.any roles.contains
  | some k, some ps => p.proofSet k ps sigOk roles == .ok

/-- A body's record that verifies but falls short of its threshold: set aside
    (`ignored`, `below_threshold`), not unverifiable. -/
def Packet.short (p : Packet) (kid : Option String) (sigOk : Bool)
    (proofs : Option (List String)) (roles : List String) : Bool :=
  match kid, proofs with
  | some k, some ps => p.proofSet k ps sigOk roles == .short
  | _, _ => false

def Packet.revVerified (p : Packet) (r : Revocation) : Bool :=
  p.verified r.kid r.sigOk r.proofs ["issuer"]

/-- A status verifies for its kind: role `issuer`, or `host` for a lookup record
    (§5.12.6, v0.3.24). -/
def Packet.statusVerified (p : Packet) (s : Status) : Bool :=
  p.verified (some s.kid) s.sigOk s.proofs ["issuer", "host"]

/-- A status that answers: verified, signed by an `issuer` key or group, and not
    a lookup record. -/
def Packet.answers (p : Packet) (s : Status) : Bool :=
  p.statusVerified s && (p.key s.kid).roles.contains "issuer" && s.lookup == .answered

/-! ## Standing to revoke or to vouch (§5.12.5, §5.12.4, v0.3.23) -/

inductive Member | revocation | standing
deriving Repr, DecidableEq

/-- The root of the chain (a mandate, where `chainVerified` holds). -/
def Packet.root? (p : Packet) : Option Node := p.chain.getLast?

/-- The key that signed root mandate `n` requires a status of its standing: `by`
    and `since` (§5.12.4, v0.3.23). AMEP 0.3 packets only. -/
def Packet.requiredStanding (p : Packet) (n : Node) : Option (List String × Option Ms) :=
  if p.v03 && n.parent.isNone then (p.key n.signer).standingReq else none

/-- The signer `kid` of a revocation or status (`asOf` for a status) has standing
    over `target`. Where the target's key requires standing, a standing status
    counts only from `by`, as of `since` or later. Otherwise the rule decides only
    where standing is stated (the signer's controller, or a `by` on the target or
    in the key set of the target's signer), and then the signer must be named in
    one of those, or its controller must be the controller of a key that signed
    the target or an ancestor, or the root mandate's principal. AMEP 0.3 packets
    only. -/
def Packet.standingOver (p : Packet) (kid : String) (asOf : Option Ms) (target : Node)
    (m : Member) : Bool :=
  if !p.v03 then true else
  match m, p.requiredStanding target with
  | .standing, some (byKeys, since) =>
    byKeys.contains kid && match since, asOf with
      | some s, some a => decide (s ≤ a)
      | some _, none => false
      | none, _ => true
  | _, _ =>
    let own := match m with | .revocation => target.revBy | .standing => target.standingBy
    let rp := (p.key target.signer).lifecycleBy
    match (p.key kid).controller with
    | none => own.isEmpty && rp.isEmpty || own.contains kid || rp.contains kid
    | some c =>
      own.contains kid || rp.contains kid ||
      (p.chain.dropWhile (·.id != target.id)).any (fun n => (p.key n.signer).controller == some c) ||
      (p.root?.bind (·.principal)) == some c

/-- A revocation that counts: verified, and from a signer with standing. -/
def Packet.revCounts (p : Packet) (n : Node) (r : Revocation) : Bool :=
  r.target == n.id && p.revVerified r && p.standingOver (r.kid.getD "") none n .revocation

/-- EXT: the status's signer speaks for the node's status service. -/
def Packet.fromService (p : Packet) (n : Node) (s : Status) : Bool :=
  n.statusRef.isSome && (p.key s.kid).service == n.statusRef

/-- A revocation status that counts for node `n`: it answers, is about `n`, is
    not a status of standing (in an AMEP 0.3 packet; in an unversioned one the
    member is ignored), its signer has standing over `n`, and (under the
    extension) it is signed by the service `n` names. -/
def Packet.counts (p : Packet) (e : Ext) (n : Node) (s : Status) : Bool :=
  p.answers s && s.target == n.id && (s.standing.isNone || !p.v03) &&
    p.standingOver s.kid (some s.asOf) n .revocation &&
    (!e.statusService || p.fromService n s)

/-- A status of the root grantor's standing that counts for node `n` (AMEP 0.3
    packets only). -/
def Packet.standingCounts (p : Packet) (n : Node) (s : Status) : Bool :=
  p.v03 && p.answers s && s.target == n.id && s.standing.isSome &&
    p.standingOver s.kid (some s.asOf) n .standing

def Packet.actions (p : Packet) : List Action := p.invocation :: p.effects

/-! ## Clocks (§5.12.2) -/

def onePartyKeys (k₁ k₂ : Key) : Bool :=
  k₁.kid == k₂.kid || (k₁.operator.isSome && k₁.operator == k₂.operator)

/-- The default a key that declares no skew counts for: 5 s where both keys
    name operators and they differ (v0.3.7), else 0. -/
def fallback (k₁ k₂ : Key) : Ms :=
  if k₁.operator.isSome && k₂.operator.isSome && k₁.operator != k₂.operator then sec 5 else 0

/-- The bound within which two keys' times can't be ordered: 0 for one party;
    otherwise the sum of the declared skews, an undeclared one counting the
    default. -/
def pairSkew (k₁ k₂ : Key) : Ms :=
  if onePartyKeys k₁ k₂ then 0 else
  k₁.skew.getD (fallback k₁ k₂) + k₂.skew.getD (fallback k₁ k₂)

/-- The bound rests on the default: different named operators, and not both
    keys declare a skew (v0.3.8). -/
def defaultBasis (k₁ k₂ : Key) : Bool :=
  0 < fallback k₁ k₂ && !(k₁.skew.isSome && k₂.skew.isSome)

/-- How far an order resting on the default could still be reversed: each
    key's declared skew, or the most it could declare, 3600 s (v0.3.8). -/
def reach (k₁ k₂ : Key) : Ms := k₁.skew.getD (sec 3600) + k₂.skew.getD (sec 3600)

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
    (p.revocations.filter (p.revCounts n)).map
      (fun r => ⟨n, r.t, r.kid.getD ""⟩) ++
    (p.statuses.filterMap fun s =>
      if p.counts e n s then s.revokedAt.map fun r => ⟨n, r, s.kid⟩ else none) ++
    p.statuses.filterMap fun s =>
      if p.standingCounts n s then (s.standing.bind Standing.endedAt).map fun r => ⟨n, r, s.kid⟩
      else none

/-- Where an action falls against a revocation's boundary `b = r + window`.
    `unordered`: within the pair's bound of `b`. `held` (v0.3.8): outside the
    bound, but the bound is the default and the action is within the reach of
    `b`, so the order decides nothing either way. -/
inductive Pos | before | within | after | unordered | held
deriving Repr, DecidableEq

def Packet.pos (p : Packet) (ev : Event) (a : Action) : Pos :=
  let w := ev.node.window.getD 0
  let b := ev.r + w
  let ke := p.key ev.kid
  let ka := p.key a.kid
  let skew := pairSkew ke ka
  let rch := reach ke ka
  if 0 < skew && b - skew ≤ a.t && a.t ≤ b + skew then .unordered
  else if 0 < skew && defaultBasis ke ka && b - rch ≤ a.t && a.t ≤ b + rch then .held
  else if a.t < ev.r then .before
  else if a.t < b then .within
  else .after

/-- The revocation events in the verifier's order: by time, then target; for one
    time and target, revocations before statuses before ended standings. -/
def Packet.sortedEvents (p : Packet) (e : Ext) : List Event :=
  (p.events e).mergeSort fun x y => x.r < y.r || (x.r == y.r && decide (x.node.id ≤ y.node.id))

/-! ## Findings, in the verifier's step order

§10.2 checks in order and stops at the first finding. Two kinds of finding are
deferred instead: a missing or stale status (rule 3, v0.3.9) and an order that
rests only on the default clock bound (§5.12.2–5.12.3, v0.3.8). The first deferred
finding is the result unless a later step shows a violation; a later unresolved
finding does not displace it. -/

inductive Finding | stop (v : Verdict) | defer (v : Verdict)
deriving Repr, DecidableEq

def Finding.verdict : Finding → Verdict
  | .stop v => v
  | .defer v => v

def settleFrom (pending : Option Verdict) (ok : Verdict) : List Finding → Verdict
  | [] => pending.getD ok
  | .defer v :: rest => settleFrom (some (pending.getD v)) ok rest
  | .stop v :: _ => match v with
    | .violated _ => v
    | _ => pending.getD v

def settle (ok : Verdict) (fs : List Finding) : Verdict := settleFrom none ok fs

/-- The result is `ok`, the finding already deferred, or one of the findings. -/
theorem settleFrom_mem (pending : Option Verdict) (ok : Verdict) (fs : List Finding) :
    settleFrom pending ok fs = ok ∨ (∃ v, pending = some v ∧ settleFrom pending ok fs = v) ∨
      ∃ f ∈ fs, f.verdict = settleFrom pending ok fs := by
  induction fs generalizing pending with
  | nil => cases pending <;> simp [settleFrom]
  | cons f rest ih =>
    cases f with
    | defer v =>
      have hs : settleFrom pending ok (.defer v :: rest) =
          settleFrom (some (pending.getD v)) ok rest := rfl
      rw [hs]
      rcases ih (some (pending.getD v)) with h | ⟨w, hw, h⟩ | ⟨g, hg, h⟩
      · exact .inl h
      · cases pending with
        | none =>
          simp only [Option.getD_none, Option.some.injEq] at hw
          subst hw
          exact .inr (.inr ⟨.defer v, by simp, by simp only [Option.getD_none] at h; simp [Finding.verdict, h]⟩)
        | some u =>
          simp only [Option.getD_some, Option.some.injEq] at hw
          subst hw
          exact .inr (.inl ⟨u, rfl, h⟩)
      · exact .inr (.inr ⟨g, List.mem_cons_of_mem _ hg, h⟩)
    | stop v =>
      cases v <;> cases pending <;> simp [settleFrom, Finding.verdict]

/-- Liveness at one action (§5.12, §5.12.1, §5.12.2). -/
def Packet.liveness (p : Packet) (e : Ext) (a : Action) : List Finding :=
  (p.sortedEvents e).filterMap fun ev => match p.pos ev a with
    | .unordered => some (.stop (.unresolved .I6 .ordering))
    | .held => some (.defer (.unresolved .I6 .ordering))
    | .after => some (.stop (.violated .I6))
    | _ => none

/-- The first `within_window` note, in step order. -/
def Packet.firstWithin (p : Packet) (e : Ext) : Option WithinWindow :=
  (p.actions.findSome? fun a => (p.sortedEvents e).find? fun ev => p.pos ev a == .within).map
    fun ev => ⟨ev.node.id, ev.r, ev.node.window.getD 0⟩

/-! ## Status (rule 3, §5.12.4) -/

/-- A status dates the state at an action (v0.3.8): at or after it for one
    party; otherwise after it by more than the pair's bound, or by more than the
    reach where the bound is the default. -/
def Packet.freshFor (p : Packet) (s : Status) (a : Action) : Bool :=
  let ks := p.key s.kid
  let ka := p.key a.kid
  if onePartyKeys ks ka then a.t ≤ s.asOf else
  let need := if defaultBasis ks ka then reach ks ka else pairSkew ks ka
  if 0 < need then a.t + need < s.asOf else a.t ≤ s.asOf

/-- The gap, if node `n` names a source (`ref`) and no counted status is fresh
    for action `a`. -/
def Packet.gapAt (p : Packet) (e : Ext) (n : Node) (ref : Option String)
    (cnt : Status → Bool) (a : Action) : Option Gap :=
  if ref.isNone || p.statuses.any (fun s => cnt s && p.freshFor s a) then none
  else if !e.statusReasons then some .statusMissing
  else if p.statuses.any cnt then some .statusStale
  else if p.fetchFailed.contains n.id then some .statusFetchFailed
  else some .statusNone

/-- Revocation statuses, root first, then the root grantor's standing (§5.12.4),
    each a deferred finding. -/
def Packet.statusFindings (p : Packet) (e : Ext) (a : Action) : List Finding :=
  ((p.chain.filterMap fun n =>
      if (p.requiredStanding n).isSome && n.standingRef.isNone then some Gap.issuerStanding else none) ++
   (p.chain.reverse.filterMap fun n => p.gapAt e n n.statusRef (p.counts e n) a) ++
   (p.chain.reverse.filterMap fun n =>
      p.gapAt e n (if n.parent.isNone && p.v03 then n.standingRef else none) (p.standingCounts n) a)).map
    fun g => .defer (.unresolved .I7 g)

/-! ## Validity on the same clocks (§5.12.3), for effects -/

/-- The band around a node's `nbf`/`exp` for an effect: the pair's bound, or
    the reach where the bound is the default (v0.3.8). -/
def Packet.band (p : Packet) (n : Node) (a : Action) : Ms :=
  let kn := p.key n.signer
  let ka := p.key a.kid
  let s := pairSkew kn ka
  if 0 < s && defaultBasis kn ka then reach kn ka else s

def Packet.outside (p : Packet) (n : Node) (a : Action) : Bool :=
  let r := p.band n a
  (match n.nbf with | some v => a.t + r < v | none => false) ||
  (match n.exp with | some v => a.t - r > v | none => false)

/-- Within the band of an edge: `some held`, where `held` says the effect is
    beyond the pair's bound (so only the default's reach leaves it open). -/
def Packet.edge (p : Packet) (n : Node) (a : Action) : Option Bool :=
  let r := p.band n a
  let s := pairSkew (p.key n.signer) (p.key a.kid)
  if r ≤ 0 then none else
  let b := (match n.nbf with | some v => if a.t - r < v then some v else none | none => none) <|>
           (match n.exp with | some v => if a.t + r > v then some v else none | none => none)
  b.map fun v => s < a.t - v || s < v - a.t

def Packet.validity (p : Packet) (a : Action) : List Finding :=
  if p.chain.reverse.any (p.outside · a) then [.stop (.violated .I2)]
  else match p.chain.reverse.findSome? (p.edge · a) with
    | some false => [.stop (.unresolved .I2 .ordering)]
    | some true => [.defer (.unresolved .I2 .ordering)]
    | none => []

/-! ## The verdict -/

def Packet.malformed (p : Packet) : Bool :=
  !(p.chain.all windowOk) ||
  (p.chain.any fun n => p.statuses.any fun s => p.standingCounts n s && s.standing == some .malformed) ||
  (p.statuses.any fun s => p.onChain s.target && p.statusVerified s &&
    (s.lookup == .malformed || (s.lookup != .answered && !p.v03))) ||
  !((p.events {}).all (fun ev => skewOk (p.key ev.kid)) &&
    p.revocations.all (fun r => skewOk (p.key (r.kid.getD ""))) &&
    p.statuses.all (fun s => skewOk (p.key s.kid)) &&
    p.actions.all (fun a => skewOk (p.key a.kid)) &&
    p.chain.all (fun n => skewOk (p.key n.signer)))

/-- An unverifiable revocation on the chain. A body's record that verifies but
    falls short of its threshold is set aside instead (§12.5.2). -/
def Packet.unsignedRevocation (p : Packet) : Bool :=
  p.revocations.any fun r => p.onChain r.target && !p.revVerified r &&
    !p.short r.kid r.sigOk r.proofs ["issuer"]

/-- The findings in step order: liveness at the invocation, an unverified
    revocation, statuses at the invocation; then for each effect, liveness,
    statuses and validity. -/
def Packet.findings (p : Packet) (e : Ext) : List Finding :=
  p.liveness e p.invocation ++
  (if p.unsignedRevocation then [.stop (.unresolved .I7 .unsignedRevocation)] else []) ++
  p.statusFindings e p.invocation ++
  p.effects.flatMap fun a => p.liveness e a ++ p.statusFindings e a ++ p.validity a

/-- **The chain** (AMEP §10.2 steps 1 and 2, for the chain only): the invocation's
    authority leads to a root (a node with no parent, a mandate in a schema-valid
    packet), and every node on the chain is signed by a key of the key set with a
    role that may sign it: `issuer` for the mandate, `issuer` or `host` for a
    delegation (§12.5). The invocation's and interpretation's own signatures are
    not checked here. -/
def Packet.chainVerified (p : Packet) : Bool :=
  match p.chain.getLast? with
  | none => false
  | some root =>
    root.parent.isNone &&
    p.chain.all fun n =>
      p.verified (some n.signer) n.sigOk none (if n.parent.isNone then ["issuer"] else ["issuer", "host"])

def Packet.verdictWith (p : Packet) (e : Ext) : Verdict :=
  if p.malformed then .unresolved .I7 .malformed
  else if !p.chainVerified then .unresolved .I7 .chain
  else settle (.preserved (p.firstWithin e)) (p.findings e)

/-- AMEP 0.3.9's verdict. -/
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
status is not revoked; for a mandate that names a source for its grantor's
standing, it fetches a status of that standing too. For the packet to carry what
rule 3 asks, a status must be fresh for each action (`freshFor`), including each
effect: a status fetched at the invocation alone is stale for an effect that
follows it (see the scenario's guards). Since v0.3.8 "fresh" across operators
means dated after the action by more than the pair's bound. -/

/-- The PEP's statuses: for every chain node with a status service and every
    action, a counted (verified, from the service, from a signer with standing
    over the node) status, not revoked, fresh for that action; for a mandate
    naming a standing source, in an AMEP 0.3 packet, a status of that standing,
    fresh for every action; and where the root's key requires standing (0.3.9),
    the root names a source for it. -/
def Packet.PepChecked (p : Packet) : Prop :=
  ∀ n ∈ p.chain,
    (n.statusRef.isSome → ∀ a ∈ p.actions,
      ∃ s ∈ p.statuses, p.counts ext n s = true ∧ s.revokedAt = none ∧ p.freshFor s a = true) ∧
    (n.parent = none → n.standingRef.isSome → p.v03 = true → ∀ a ∈ p.actions,
      ∃ s ∈ p.statuses, p.standingCounts n s = true ∧ p.freshFor s a = true) ∧
    ((p.requiredStanding n).isSome → n.standingRef.isSome)

instance (p : Packet) : Decidable p.PepChecked := by
  unfold Packet.PepChecked; exact inferInstance

theorem counts_ext (p : Packet) (e : Ext) (n : Node) (s : Status)
    (h : p.counts ext n s = true) : p.counts e n s = true := by
  unfold Packet.counts at h ⊢
  have h2 : p.fromService n s = true := by simpa [ext] using (Bool.and_eq_true _ _).mp h |>.2
  have h1 := ((Bool.and_eq_true _ _).mp h).1
  rw [Bool.and_eq_true]
  exact ⟨h1, by cases e.statusService <;> simp [h2]⟩

/-- With the PEP's statuses, no action has a status finding, under AMEP or
    under the extensions. -/
theorem pepChecked_no_status_findings (p : Packet) (h : p.PepChecked) (e : Ext)
    (a : Action) (ha : a ∈ p.actions) : p.statusFindings e a = [] := by
  unfold Packet.statusFindings
  simp only [List.map_eq_nil_iff, List.append_eq_nil_iff, List.filterMap_eq_nil_iff,
    List.mem_reverse]
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro n hn
    have h3 := (h n hn).2.2
    by_cases hq : (p.requiredStanding n).isSome
    · have := h3 hq
      simp [hq, Option.isSome_iff_ne_none.mp this]
    · simp [hq]
  · intro n hn
    unfold Packet.gapAt
    by_cases hr : n.statusRef.isSome
    · obtain ⟨s, hs, hc, _, ht⟩ := (h n hn).1 hr a ha
      have hf : p.statuses.any (fun s => p.counts e n s && p.freshFor s a) = true :=
        List.any_eq_true.mpr ⟨s, hs, by simp [counts_ext p e n s hc, ht]⟩
      simp [hf]
    · simp [Option.isSome_iff_ne_none] at hr
      simp [hr]
  · intro n hn
    unfold Packet.gapAt
    by_cases hp : n.parent = none
    · by_cases hv : p.v03 = true
      · by_cases hr : n.standingRef.isSome
        · obtain ⟨s, hs, hc, ht⟩ := (h n hn).2.1 hp hr hv a ha
          have hf : p.statuses.any (fun s => p.standingCounts n s && p.freshFor s a) = true :=
            List.any_eq_true.mpr ⟨s, hs, by simp [hc, ht]⟩
          simp [hf]
        · simp [Option.isSome_iff_ne_none] at hr
          simp [hp, hr]
      · simp [hp, hv]
    · simp [hp]

theorem validity_I2 (p : Packet) (a : Action) :
    ∀ f ∈ p.validity a, f.verdict = .violated .I2 ∨ f.verdict = .unresolved .I2 .ordering := by
  unfold Packet.validity
  split
  · simp [Finding.verdict]
  · split <;> simp [Finding.verdict]

/-- No revocation in the packet, no status revoked, and no standing ended:
    there are no revocation events. -/
theorem no_events (p : Packet) (e : Ext) (hr : p.revocations = [])
    (hs : ∀ s ∈ p.statuses, s.revokedAt = none ∧ s.standing.bind Standing.endedAt = none) :
    p.events e = [] := by
  unfold Packet.events
  simp only [hr, List.filter_nil, List.map_nil, List.nil_append, List.flatMap_eq_nil_iff,
    List.append_eq_nil_iff]
  intro n _
  constructor
  · rw [List.filterMap_eq_nil_iff]
    intro s hsm
    simp [(hs s hsm).1]
  · rw [List.filterMap_eq_nil_iff]
    intro s hsm
    simp [(hs s hsm).2]

/-- **Prevention.** If the packet's only revocation evidence is the PEP's
    statuses (none revoked, no standing ended, each fresh for every action) and
    nothing is malformed, the verdict is neither `violated` (I6) nor
    `unresolved` (I7). It can still be an I2 result from `nbf`/`exp`, which the
    PEP's status check does not touch. The PEP also verified the chain it
    checked (`hc`). -/
theorem pep_prevents (p : Packet) (e : Ext) (hm : p.malformed = false)
    (hc : p.chainVerified = true)
    (hr : p.revocations = [])
    (hs : ∀ s ∈ p.statuses, s.revokedAt = none ∧ s.standing.bind Standing.endedAt = none)
    (h : p.PepChecked) :
    p.verdictWith e ≠ .violated .I6 ∧ ∀ g, p.verdictWith e ≠ .unresolved .I7 g := by
  have hev := no_events p e hr hs
  have hse : p.sortedEvents e = [] := by simp [Packet.sortedEvents, hev]
  have hl : ∀ a, p.liveness e a = [] := by intro a; simp [Packet.liveness, hse]
  have hu : p.unsignedRevocation = false := by
    unfold Packet.unsignedRevocation; simp [hr]
  have hinv : p.statusFindings e p.invocation = [] :=
    pepChecked_no_status_findings p h e _ (by simp [Packet.actions])
  have heff : ∀ a ∈ p.effects, p.statusFindings e a = [] := fun a ha =>
    pepChecked_no_status_findings p h e a (by simp [Packet.actions, ha])
  have hI2 : ∀ f ∈ p.findings e,
      f.verdict = .violated .I2 ∨ f.verdict = .unresolved .I2 .ordering := by
    intro f hf
    simp only [Packet.findings, hl, hu, hinv, List.nil_append, Bool.false_eq_true, if_false,
      List.mem_flatMap] at hf
    obtain ⟨a, ha, hf⟩ := hf
    simp only [heff a ha, List.nil_append] at hf
    exact validity_I2 p a f hf
  have hmem := settleFrom_mem none (.preserved (p.firstWithin e)) (p.findings e)
  unfold Packet.verdictWith settle
  simp only [hm, hc, Bool.not_true, Bool.false_eq_true, if_false]
  constructor
  · intro heq
    rw [heq] at hmem
    rcases hmem with h0 | ⟨_, h0, _⟩ | ⟨f, hf, hv⟩
    · cases h0
    · cases h0
    · rcases hI2 f hf with h1 | h1 <;> rw [h1] at hv <;> cases hv
  · intro g heq
    rw [heq] at hmem
    rcases hmem with h0 | ⟨_, h0, _⟩ | ⟨f, hf, hv⟩
    · cases h0
    · cases h0
    · rcases hI2 f hf with h1 | h1 <;> rw [h1] at hv <;> cases hv

/-! ## Honest clocks and a propagation window (A: liveness without the PEP's statuses)

A revocation issued at true time `rT` and an action at true time `aT`, each
reported on its signer's clock with an error within the skew that key declares.
If the action is at most `L` after the revocation in true time (the PEP checks at
the call, so the call is no later than the revocation, and the performer executes
within `L` of the call) and the node declares a window `w > L + 2(εR + εA)`, the
verifier places the action before the revocation or inside its window, never
after it and never unordered.

Why twice the skews: the reported times can each be off by their skew, and the
verifier then asks for a margin of the summed skews on top (§5.12.2). A window of
only `L + εR + εA` absorbs the clock error but leaves the action within the
verifier's ordering band: `unresolved`. Both keys must *declare* a skew: where
the bound rests on the default, an order within the reach (an hour or more) is
held open (v0.3.8), and no window (at most an hour, §5.12.1) can clear it. -/

/-- The pair's times are honest readings, at most `L` apart in true time, under a
    window wider than `L + 2(εR + εA)`. -/
def Packet.HonestPair (p : Packet) (ev : Event) (a : Action) (L : Ms) : Prop :=
  ∃ rT aT δR δA εR εA : Int,
    (p.key ev.kid).skew = some εR ∧ (p.key a.kid).skew = some εA ∧
    ev.r = rT + δR ∧ a.t = aT + δA ∧
    -εR ≤ δR ∧ δR ≤ εR ∧ -εA ≤ δA ∧ δA ≤ εA ∧
    aT ≤ rT + L ∧ L + 2 * (εR + εA) < ev.node.window.getD 0

theorem pos_honest (p : Packet) (ev : Event) (a : Action) (L : Ms)
    (h : p.HonestPair ev a L) : p.pos ev a = .before ∨ p.pos ev a = .within := by
  obtain ⟨rT, aT, δR, δA, εR, εA, hR, hA, hr, ha, h1, h2, h3, h4, ht, hw⟩ := h
  have hb : defaultBasis (p.key ev.kid) (p.key a.kid) = false := by
    simp [defaultBasis, hR, hA]
  have hsk : pairSkew (p.key ev.kid) (p.key a.kid) = 0 ∨
      pairSkew (p.key ev.kid) (p.key a.kid) = εR + εA := by
    unfold pairSkew; split
    · exact .inl rfl
    · exact .inr (by simp [hR, hA])
  have hε : 0 ≤ εR ∧ 0 ≤ εA := ⟨by omega, by omega⟩
  unfold Packet.pos
  simp only [hb, Bool.false_and, Bool.and_false, Bool.false_eq_true, if_false]
  generalize pairSkew (p.key ev.kid) (p.key a.kid) = sk at hsk ⊢
  generalize ev.node.window.getD 0 = w at hw ⊢
  split
  · rename_i hc
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
    simp only [Ms] at *
    omega
  · split
    · exact .inl rfl
    · split
      · exact .inr rfl
      · rename_i _ _ hc
        simp only [Ms, Bool.and_eq_true, decide_eq_true_eq, Int.not_lt] at *
        exfalso; omega

/-- Only liveness gives an I6 finding. -/
theorem statusFindings_I7 (p : Packet) (e : Ext) (a : Action) :
    ∀ f ∈ p.statusFindings e a, ∃ g, f.verdict = .unresolved .I7 g := by
  intro f hf
  unfold Packet.statusFindings at hf
  simp only [List.mem_map] at hf
  obtain ⟨g, _, rfl⟩ := hf
  exact ⟨g, rfl⟩

theorem liveness_nil_of_honest (p : Packet) (e : Ext) (a : Action) (L : Ms)
    (h : ∀ ev ∈ p.events e, p.HonestPair ev a L) : p.liveness e a = [] := by
  unfold Packet.liveness
  rw [List.filterMap_eq_nil_iff]
  intro ev hev
  have hev' : ev ∈ p.events e := (List.mem_mergeSort.mp hev)
  rcases pos_honest p ev a L (h ev hev') with h1 | h1 <;> simp [h1]

/-- **Honest clocks and a wide enough window give no I6 result.** If every
    revocation event and every action of the packet are honest readings at most
    `L` apart in true time, under a window wider than `L + 2(εR + εA)`, the verdict
    is neither `violated` nor `unresolved` on I6. -/
theorem honest_no_I6 (p : Packet) (e : Ext) (L : Ms)
    (h : ∀ ev ∈ p.events e, ∀ a ∈ p.actions, p.HonestPair ev a L) :
    p.verdictWith e ≠ .violated .I6 ∧ ∀ g, p.verdictWith e ≠ .unresolved .I6 g := by
  have hl : ∀ a ∈ p.actions, p.liveness e a = [] := fun a ha =>
    liveness_nil_of_honest p e a L (fun ev hev => h ev hev a ha)
  have hli : p.liveness e p.invocation = [] := hl _ (by simp [Packet.actions])
  have hnot : ∀ f ∈ p.findings e, ∀ g, f.verdict ≠ .violated .I6 ∧ f.verdict ≠ .unresolved .I6 g := by
    intro f hf g
    simp only [Packet.findings, hli, List.nil_append, List.mem_append, List.mem_flatMap] at hf
    have hS : ∀ a, f ∈ p.statusFindings e a → f.verdict ≠ .violated .I6 ∧ f.verdict ≠ .unresolved .I6 g := by
      intro a ha
      obtain ⟨g', hg'⟩ := statusFindings_I7 p e a f ha
      rw [hg']; simp
    rcases hf with (hu | hs) | ⟨a, ha, hf⟩
    · split at hu
      · simp at hu; subst hu; simp [Finding.verdict]
      · simp at hu
    · exact hS _ hs
    · rw [hl a (by simp [Packet.actions, ha])] at hf
      simp only [List.not_mem_nil, false_or] at hf
      rcases hf with hs | hv
      · exact hS _ hs
      · rcases validity_I2 p a f hv with h1 | h1 <;> rw [h1] <;> simp
  unfold Packet.verdictWith
  split
  · simp
  · split
    · simp
    · have hmem := settleFrom_mem none (.preserved (p.firstWithin e)) (p.findings e)
      unfold settle
      constructor
      · intro heq
        rw [heq] at hmem
        rcases hmem with h0 | ⟨_, h0, _⟩ | ⟨f, hf, hv⟩
        · cases h0
        · cases h0
        · exact (hnot f hf .malformed).1 hv
      · intro g heq
        rw [heq] at hmem
        rcases hmem with h0 | ⟨_, h0, _⟩ | ⟨f, hf, hv⟩
        · cases h0
        · cases h0
        · exact (hnot f hf g).2 hv

end AgentActivity.Revocation
