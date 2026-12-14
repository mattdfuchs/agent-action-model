import AgentActivity.Acts
import AgentActivity.Revocation

set_option linter.unusedSimpArgs false

/-!
# Approval as a one-time capability from the principal

**In brief.** Approval as a one-time capability from the principal. A grant
carries `Caveat.capability H action resource`: that act is usable only through a
capability signed by H, the root principal (`Narrows` keeps the caveat, so no
delegation drops it or changes H). The `Capability` is a single-use delegation
from the root: one action, one resource, a pin on the body (exact, or capped:
payee and unit, amount at most a maximum), a short `nbf`-`exp` window, depth 0,
a nonce; it does not count against the depth of the grant it hangs from (it
travels with that grant). The PEP here (`Pep.step`) is the check-at-both
alternative, not the adopted bank (that is `Verifier.lean`): it holds the
mandate and allows a call only if the chain is linked from the mandate (each
element narrowing the one before and signed by its delegate or the principal,
X15), the signer has standing (is the party the caveat names, not merely an
`approver` key), the body meets the pin, the call is inside the window, the
chain is unrevoked, and the nonce is unused; allowing consumes it.
`allowed_inject`: whatever calls, delegations and capabilities subverted agents
send, every allowed transfer presented its own capability issued by H, whose pin
the body meets. `valid_used_once` is the converse. Both hold for any `unrevoked`
check. `Pep.confirming` makes that check from confirmations: an element's signer
states it is unrevoked from `asOf` until `till` (exclusive), for one use, with a
lifetime within the PEP's bound; a chain element may carry a deadline before
which it needs none; a capability is its signer's confirmation of its parent.
`revoked_root_bound` and `revoked_link_bound`: once H revokes m-1 (or an honest
A revokes d-1) at `d`, nothing relying on it is allowed from `d + maxLife` on,
whatever the subverted agents send. Safety only; clocks are shared. A closing
note maps the capability to AMEP 0.3.5's ApprovalBinding (§5.10).

A grant that moves money should not be usable on the agents' word alone: a
subverted A, or a subverted B, holds the grant and can call the bank with any
body it likes. Two pieces close that.

**The rule.** A grant of the mandate carries a caveat, `Caveat.capability H
action resource`: that action on that resource is usable only through a
one-time capability signed by H, the root principal. `Narrows` keeps every caveat
of the parent's, so no delegation below the mandate can drop it or change the
party it names. The caveat names H, not "whoever issued the grant held": if B
had to ask A, a subverted A would issue the capability to itself. For this grant,
standing stays with H however far the grant is delegated.

**The object.** When B needs to act, it asks H, and H issues a `Capability`: a
delegation from the root (signer H, delegate B, parent the mandate) for exactly
one action on one resource, with a pin on the body (payee and unit, and either
the exact amount or a maximum), a short `nbf`–`exp` window, depth 0, and a nonce.
It is never dependable on its own: there is no period in which it is good
without the resource's check. What delegations don't give is single use; use is
state, so the resource's PEP records consumption by nonce.

**The PEP: the check-at-both alternative.** The PEP here (`Pep.step`) checks
everything at the resource: the chain from the mandate to the capability, each
element's signer (X15), a confirmation for each element, the caveat, and single
use. It decides each call with what it sees: the call, the capability presented
with it, the chain the capability hangs from, the confirmations presented with
it, the time, and its own record of consumed nonces. This is not the design
adopted for the bank: there the bank is a token verifier (`Verifier.lean`),
holding only its account mapping (each account with its owner's key), and the
chain is checked by H at issuance (`Issuance.lean`). This PEP is kept as the alternative in which the chain is
checked at both: H checks it when issuing and the resource checks it again,
which helps only where issuing can be wrong in a way the resource could catch
(delegated issuing, by C as code). It is also where confirmations and the
revocation bounds for m-1 and for d-1 are worked out; `Issuance.lean` reuses
the chain and confirmation definitions at H.

**The theorems.** A subverted A and B may sign anything with their own keys, issue
any delegations or capabilities, and send any sequence of calls; they cannot
sign as H. Then every transfer the PEP allows on a governed grant has its own
capability, issued by H, whose pin the transfer's body meets, and no capability
is used twice (`allowed_inject`). Conversely, a capability that passes every
other check is allowed once and refused after (`valid_used_once`). Both hold for
any `unrevoked` check. With the check made from confirmations
(`unrevokedBy`), a revocation takes effect within a bound: once H revokes m-1
at `d`, nothing is allowed from `d + maxLife` on, whatever A and B do
(`revoked_root_bound`); the same for d-1 revoked by A (`revoked_link_bound`).

The model proves safety properties only: what the PEP never allows. It claims
nothing about progress (that an honest call is eventually allowed, or that a
confirmation arrives in time).

Times are `Time` (seconds), the same clock as `Claims.exp`. Clocks are shared:
the issuers' clocks and the PEP's are the same clock (no skew is modelled).
-/

namespace AgentActivity.Capability

open AgentActivity.Revocation (Key)

/-! ## The body and its pin -/

/-- What the bank executes: a debit to a payee, in a unit, in the unit's
    smallest denomination (so amounts compare as integers, never as floats). -/
structure Transfer where
  payee  : String
  unit   : String
  amount : Int
deriving Repr, DecidableEq

/-- What a capability allows the body to be. -/
inductive Pin
  /-- Exactly this body. -/
  | exact (body : Transfer)
  /-- To `payee`, in `unit`, at most `max`: H trades exactness for fewer
      requests (a fee or an exchange rate not known in advance). -/
  | capped (payee unit : String) (max : Int)
deriving Repr, DecidableEq

/-- The body `x` meets the pin. -/
def Pin.Meets : Pin → Transfer → Prop
  | .exact b, x => x = b
  | .capped p u m, x => x.payee = p ∧ x.unit = u ∧ x.amount ≤ m

instance (p : Pin) (x : Transfer) : Decidable (p.Meets x) := by
  cases p <;> unfold Pin.Meets <;> exact inferInstance

/-! ## The capability -/

/-- A single-use delegation from the root principal: one action, one resource,
    one body (or a capped one), a short window, no further delegation. -/
structure Capability where
  signer   : String        -- the key that signed it
  delegate : String        -- who may present it
  parent   : String        -- id of the claims it hangs from (the mandate)
  action   : String
  resource : Path
  pin      : Pin
  nbf      : Time
  exp      : Time
  depth    : Nat           -- 0: it cannot be passed on (not counted against its parent's depth)
  nonce    : String
  /-- The record of the chain the issuer checked before signing, for the
      auditor (the ids, root first; a stand-in for a digest). No PEP or
      verifier reads it. Empty when the issuer records none (`Issuance.lean` fills it). -/
  checked  : List String := []
deriving Repr, DecidableEq

/-- The capability lies within the grant it hangs from (I1, as for a
    delegation: its one action and resource within one of the parent's grants,
    the most an effect can be, `financial`, within the parent's ceiling, its
    expiry not past the parent's) and has depth 0 itself.

    **No depth condition against the parent.** A capability does not count
    against depth: it travels with the grant it hangs from, as that grant's
    holder's means of exercising it once, not as a further delegation of it. So
    a capability may hang from a grant of depth 0 (d-1 to B, who may not
    delegate). -/
def Capability.Within (c : Capability) (parent : Claims) : Prop :=
  (∃ pg ∈ parent.grants, c.action ∈ pg.actions ∧
    ∃ p ∈ pg.resources, p.isPrefixOf c.resource = true) ∧
  EffectClass.financial.Within parent.ceiling ∧ c.exp ≤ parent.exp ∧ c.depth = 0

instance (c : Capability) (p : Claims) : Decidable (c.Within p) := by
  unfold Capability.Within; exact inferInstance

/-! ## Standing

A capability counts only if signed by the party the caveat names. Caveats only
narrow: if the parent carries several capability caveats governing the same act
(a delegator added one naming itself, say), the signer must be every party they
name, which in practice means none can be met unless they agree. A parent with no
capability caveat on the act gives the capability nothing to stand on: the act
is not capability-gated, and this PEP does not decide it.

(Later, not modelled: H designates C, possibly deterministic code, to issue. The
caveat would then name C, or name H with H's signed designation of C, and
`Standing` is where that designation would be checked.) -/

/-- The party a caveat requires capabilities for `action` on `resource` to come
    from, if it governs that act. -/
def Caveat.governs (action : String) (resource : Path) : Caveat → Option String
  | .capability p a r => if a = action ∧ r.isPrefixOf resource = true then some p else none
  | _ => none

/-- Every party the claim set's caveats require for `action` on `resource`. -/
def issuersFor (g : Claims) (action : String) (resource : Path) : List String :=
  g.caveats.filterMap (Caveat.governs action resource)

/-- The capability's signer has standing under `parent`: the act is
    capability-gated there, and the signer is the party every governing caveat
    names. -/
def Standing (parent : Claims) (c : Capability) : Prop :=
  issuersFor parent c.action c.resource ≠ [] ∧
  ∀ p ∈ issuersFor parent c.action c.resource, c.signer = p

instance (g : Claims) (c : Capability) : Decidable (Standing g c) := by
  unfold Standing; exact inferInstance

/-! ## The chain

The capability may hang from the mandate directly (H skipping a level) or from a
delegation below it. The call carries the chain below the mandate, each element
a `Link`: its id, its signer, its delegate, its claims, and its deadline. The
PEP holds the mandate itself (it is in the principal's organization), as a link
too: id m-1, signer H, delegate A.

A chain is linked (`linked`) when each element narrows the one before it and is
signed (EXT X15) by the delegate of the one before it or by the root's
principal, who may sign anywhere below the mandate. A link's signer is
authenticated as a capability's is: an element whose signer is an honest party
is one that party issued, a premise of the theorems that need it
(`revoked_link_bound`). So a subverted B cannot present a d-1 of its own under
m-1 (m-1's delegate is A), nor one signed as A that A did not issue. -/

/-- An element of a chain: a grant `id`, signed by `signer`, to `delegate`,
    with its claims.

    `signer` is the party with standing to say the element is still good (the
    standing principle): H for m-1, A for d-1.

    `deadline`: a grant has three times,
    `nbf ≤ deadline ≤ exp`. Before its deadline the signer promises not to
    revoke it, so it is dependable without a check; from the deadline on, each
    use needs a confirmation from the signer. `none` is a grant with no margin,
    deadline at its `nbf`: never dependable on its own. The deadline is the
    link's, not the claims' (`Claims` has no `nbf` and is left unchanged); like
    the rest of the link it is the signer's signed statement. -/
structure Link where
  id       : String
  signer   : String
  delegate : String
  claims   : Claims
  deadline : Option Time := none
deriving Repr

/-- Each element narrows the one before it, starting from `p`, and is signed by
    the delegate of the one before it or by the root's `principal` (X15). -/
def linked (principal : String) : Link → List Link → Bool
  | _, [] => true
  | p, c :: cs =>
    decide (c.claims.Narrows p.claims) &&
    (c.signer == p.delegate || c.signer == principal) &&
    linked principal c cs

/-- The last element of the chain, or `p` if it is empty. -/
def leaf : Link → List Link → Link
  | p, [] => p
  | _, c :: cs => leaf c cs

/-- Along a linked chain every caveat of the root survives to the leaf. -/
theorem linked_keeps_caveat {cv : Caveat} {principal : String} :
    ∀ (p : Link) (cs : List Link),
      linked principal p cs = true → cv ∈ p.claims.caveats → cv ∈ (leaf p cs).claims.caveats
  | _, [], _, h => h
  | p, c :: cs, hl, h => by
    simp only [linked, Bool.and_eq_true, decide_eq_true_eq] at hl
    exact linked_keeps_caveat c cs hl.2 (hl.1.1.2.2.2.2.2.2 cv h)

/-! ## Confirmations

A confirmation is the issuer's signed statement that a chain element is
unrevoked: "`subject` is unrevoked from `asOf` until `till`, for the use
`nonce`" (the field is `till`). Its lifetime is the issuer's promise not to
make a revocation effective before `till`; it is the decision-time form of AMEP's propagation
window. It counts (`Confirmation.Counts`) only

* from the element's signer (standing: H for m-1, A for d-1);
* inside its lifetime, `asOf ≤ t < till`: inclusive at the start, exclusive at
  the end, the convention of `nbf ≤ t < exp`;
* if the lifetime is within the PEP's bound, `till - asOf ≤ maxLife`, the same
  bound the PEP sets on a capability's window;
* for this use: its nonce is the presented capability's nonce. The use is
  already single (the PEP consumes the capability's nonce), so a confirmation
  bound to it cannot be replayed, with that capability or with another.

**The capability doubles as a confirmation of its parent.** A capability H
signs with parent m-1 is H's fresh statement that m-1 is unrevoked over the
capability's window: H, having revoked m-1, would not issue it. So it is read as
a confirmation (`Capability.asConfirmation`): signer, parent, `nbf`, `exp`,
nonce. This is a derived confirmation, not a lemma, because the PEP must accept
it as evidence (it is what makes the PEP need nothing beyond the
capability when the capability hangs from m-1), and because H's revocation
discipline then covers it with no special case: an H that revoked m-1 at `d`
issues neither a confirmation of m-1 nor a capability under it with a start at
or after `d`, which is one premise over the presented confirmations, the
derived ones included. It counts under the same rules as any confirmation, so it
confirms its parent only: a capability H signs under d-1 is no confirmation of
d-1 (A issued d-1) and none of m-1 (it names only its parent; the chain above it
is presented by the caller, not signed by H). Elements other than the
capability's parent need their own signer's confirmation
(`capability_confirms_root` is the special case as a lemma). -/

/-- An issuer's signed statement that element `subject` is unrevoked from
    `asOf` until `till` (exclusive), for the use `nonce`. -/
structure Confirmation where
  signer  : String
  subject : String
  asOf    : Time
  till    : Time          -- the lifetime's end, exclusive (`until` is a Lean keyword)
  nonce   : String
deriving Repr, DecidableEq

/-- The capability read as its signer's confirmation of its parent, over its
    window, for its own use. -/
def Capability.asConfirmation (c : Capability) : Confirmation :=
  { signer := c.signer, subject := c.parent, asOf := c.nbf, till := c.exp, nonce := c.nonce }

/-- Confirmation `k` counts for element `l`, for use `use`, at `t`, under the
    lifetime bound `maxLife`. -/
def Confirmation.Counts (maxLife : Time) (use : String) (t : Time) (l : Link)
    (k : Confirmation) : Prop :=
  k.subject = l.id ∧ k.signer = l.signer ∧ k.nonce = use ∧
  k.asOf ≤ t ∧ t < k.till ∧ k.till - k.asOf ≤ maxLife

instance (L : Time) (u : String) (t : Time) (l : Link) (k : Confirmation) :
    Decidable (k.Counts L u t l) := by
  unfold Confirmation.Counts; exact inferInstance

/-- The element is dependable on its own at `t`: before its deadline. -/
def Link.dependable (l : Link) (t : Time) : Bool := l.deadline.any (t < ·)

/-- The element is unrevoked at `t` as far as the PEP can tell: before its
    deadline, or confirmed by one of `confs`. -/
def Link.Confirmed (maxLife : Time) (confs : List Confirmation) (use : String) (t : Time)
    (l : Link) : Prop :=
  l.dependable t = true ∨ ∃ k ∈ confs, k.Counts maxLife use t l

instance (L : Time) (cs : List Confirmation) (u : String) (t : Time) (l : Link) :
    Decidable (l.Confirmed L cs u t) := by
  unfold Link.Confirmed; exact inferInstance

/-! ## The chain-checking PEP (the check-at-both alternative) -/

/-- A call to the resource, as the chain-checking PEP receives it: who sends it (on its own key),
    the act, the body, the chain the presented capability hangs from, and the
    confirmations presented for that chain. -/
structure Call where
  actor    : String
  action   : String
  resource : Path
  body     : Transfer
  chain    : List Link
  confs    : List Confirmation := []
deriving Repr

/-- The concrete revocation check: every element of the chain, the mandate
    `root` included, is dependable or confirmed by its signer, from the
    confirmations presented with the call and the capability's own. -/
def unrevokedBy (root : Link) (maxLife : Time) (call : Call) (c : Capability) (t : Time) : Bool :=
  decide (∀ l ∈ root :: call.chain,
    l.Confirmed maxLife (c.asConfirmation :: call.confs) c.nonce t)

/-- What the chain-checking PEP is configured with (the check-at-both
    alternative; the adopted bank is `Verifier`). `keys` is the key set: AMEP's role
    check (`approver`) is made too, but it is weaker than standing (see the
    scenario).

    `unrevoked call c t`: the capability's chain, up to and including the root,
    is unrevoked at `t`, as far as the PEP can establish from what it is shown.
    It is about revocation, not temporal liveness, and the model proves safety
    properties only (what is never allowed), with no claim of progress or
    termination. `allowed_inject` and `valid_used_once` hold for any
    `unrevoked`; `Pep.confirming` instantiates it with `unrevokedBy`, from the
    confirmations presented (`Revocation.PepChecked` is the packet-side
    condition). -/
structure Pep where
  rootId       : String
  root         : Claims       -- the mandate, held by the principal's organization
  principal    : String       -- the mandate's signer, H
  rootDelegate : String       -- the mandate's delegate, A
  rootDeadline : Option Time := none
  keys         : List Key
  maxLife      : Time         -- the longest `exp - nbf` (and `till - asOf`) the bank accepts
  unrevoked    : Call → Capability → Time → Bool

/-- The mandate as a link: id m-1, signer H, delegate A, its claims and deadline. -/
def Pep.rootLink (pep : Pep) : Link :=
  { id := pep.rootId, signer := pep.principal, delegate := pep.rootDelegate,
    claims := pep.root, deadline := pep.rootDeadline }

/-- The PEP whose revocation check is made from confirmations: `root` is the
    mandate as a link (its id, its signer H, its delegate, its claims, its
    deadline). -/
def Pep.confirming (root : Link) (keys : List Key) (maxLife : Time) : Pep :=
  { rootId := root.id, root := root.claims, principal := root.signer,
    rootDelegate := root.delegate, rootDeadline := root.deadline, keys, maxLife,
    unrevoked := unrevokedBy root maxLife }

/-- The PEP's state: the nonces of capabilities already used. -/
abbrev Consumed := List String

/-- The signer's key holds the role `approver` (AMEP 0.3.9 §12.5). -/
def Pep.approverKey (pep : Pep) (kid : String) : Bool :=
  (pep.keys.find? (·.kid == kid)).any (·.roles.contains "approver")

/-- Everything but single use: the chain is linked from the mandate (each
    element narrowing the one before and signed by its delegate or the
    principal), the capability hangs from its leaf and lies within it, its
    signer has standing there and an approver key, it was issued to the caller
    for exactly this act, the body meets its pin, the call is inside its window
    (which is short), the chain is unrevoked, and, when the capability hangs
    below the mandate, it is issued to the leaf's delegate. -/
def Pep.Valid (pep : Pep) (call : Call) (c : Capability) (t : Time) : Prop :=
  let lf := leaf pep.rootLink call.chain
  linked pep.principal pep.rootLink call.chain = true ∧
  c.parent = lf.id ∧ c.Within lf.claims ∧
  Standing lf.claims c ∧ pep.approverKey c.signer = true ∧
  c.delegate = call.actor ∧ c.action = call.action ∧ c.resource = call.resource ∧
  c.pin.Meets call.body ∧
  c.nbf ≤ t ∧ t < c.exp ∧ c.exp - c.nbf ≤ pep.maxLife ∧
  pep.unrevoked call c t = true ∧
  (call.chain = [] ∨ lf.delegate = c.delegate)

instance (pep : Pep) (call : Call) (c : Capability) (t : Time) :
    Decidable (pep.Valid call c t) := by
  unfold Pep.Valid; exact inferInstance

/-- The PEP allows: valid, and the nonce not yet consumed. -/
def Pep.Allows (pep : Pep) (st : Consumed) (call : Call) (c : Capability) (t : Time) : Prop :=
  pep.Valid call c t ∧ c.nonce ∉ st

instance (pep : Pep) (st : Consumed) (call : Call) (c : Capability) (t : Time) :
    Decidable (pep.Allows st call c t) := by
  unfold Pep.Allows; exact inferInstance

/-- One decision: allow and consume the nonce, or deny and change nothing. -/
def Pep.step (pep : Pep) (st : Consumed) (call : Call) (c : Capability) (t : Time) :
    Bool × Consumed :=
  if pep.Allows st call c t then (true, c.nonce :: st) else (false, st)

/-- One attempt: a call, the capability presented with it, and the time. -/
structure Attempt where
  call : Call
  cap  : Capability
  t    : Time
deriving Repr

/-- Run the PEP over a sequence of attempts from state `st`; the attempts it
    allows, in order. -/
def Pep.allowed (pep : Pep) : Consumed → List Attempt → List Attempt
  | _, [] => []
  | st, a :: as =>
    match pep.step st a.call a.cap a.t with
    | (true, st') => a :: pep.allowed st' as
    | (false, st') => pep.allowed st' as

/-! ## The adversary and the theorem

The adversary controls A and B: it chooses the whole trace, every call, every
chain and every capability in it. It signs with A's and B's keys as it likes.
What it cannot do is sign as H, modelled as elsewhere by the signer field and a
premise: every capability in the trace whose signer is H is one H issued. -/

theorem allowed_sub (pep : Pep) :
    ∀ (st : Consumed) (tr : List Attempt), ∀ x ∈ pep.allowed st tr, x ∈ tr
  | _, [] => by simp [Pep.allowed]
  | st, a :: as => by
    intro x hx
    unfold Pep.allowed Pep.step at hx
    split at hx <;> rename_i h
    · split at h
      · cases h
        rcases List.mem_cons.mp hx with rfl | hx
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (allowed_sub pep _ as x hx)
      · cases h
    · split at h
      · cases h
      · cases h; exact List.mem_cons_of_mem _ (allowed_sub pep _ as x hx)

/-- Every allowed attempt was valid when it was decided, and the allowed ones
    use distinct nonces, none consumed before the run. -/
theorem allowed_valid_fresh (pep : Pep) :
    ∀ (st : Consumed) (tr : List Attempt),
      (∀ x ∈ pep.allowed st tr, pep.Valid x.call x.cap x.t ∧ x.cap.nonce ∉ st) ∧
      ((pep.allowed st tr).map (·.cap.nonce)).Nodup
  | _, [] => by simp [Pep.allowed]
  | st, a :: as => by
    unfold Pep.allowed Pep.step
    by_cases h : pep.Allows st a.call a.cap a.t
    · simp only [h, if_true]
      obtain ⟨ih1, ih2⟩ := allowed_valid_fresh pep (a.cap.nonce :: st) as
      refine ⟨?_, ?_⟩
      · intro x hx
        rcases List.mem_cons.mp hx with rfl | hx
        · exact h
        · obtain ⟨hv, hn⟩ := ih1 x hx
          exact ⟨hv, fun hm => hn (List.mem_cons_of_mem _ hm)⟩
      · rw [List.map_cons, List.nodup_cons]
        refine ⟨?_, ih2⟩
        intro hm
        obtain ⟨y, hy, hyn⟩ := List.mem_map.mp hm
        exact (ih1 y hy).2 (hyn ▸ List.mem_cons_self)
    · simp only [h, if_false]
      exact allowed_valid_fresh pep st as

theorem nodup_of_map {α β : Type} (f : α → β) : ∀ {l : List α}, (l.map f).Nodup → l.Nodup
  | [], _ => List.nodup_nil
  | a :: l, h => by
    rw [List.map_cons, List.nodup_cons] at h
    rw [List.nodup_cons]
    exact ⟨fun ha => h.1 (List.mem_map_of_mem ha), nodup_of_map f h.2⟩

/-- A valid capability on an act governed, in the mandate, by a caveat naming
    `H` is signed by `H`, whatever chain it was presented with. -/
theorem valid_signed_by {pep : Pep} {call : Call} {c : Capability} {t : Time}
    {H a : String} {r : Path} (hcav : Caveat.capability H a r ∈ pep.root.caveats)
    (hv : pep.Valid call c t) (ha : call.action = a) (hr : r.isPrefixOf call.resource = true) :
    c.signer = H := by
  obtain ⟨hl, -, -, ⟨-, hst⟩, -, -, hca, hcr, -⟩ := hv
  have hleaf := linked_keeps_caveat pep.rootLink call.chain hl hcav
  apply hst H
  unfold issuersFor
  rw [List.mem_filterMap]
  refine ⟨_, hleaf, ?_⟩
  simp [Caveat.governs, hca, hcr, ha, hr]

/-- **Allowed transfers inject into H's issued capabilities.** Let the mandate
    carry `Caveat.capability H a r`, and let every capability in the trace that
    is signed by `H` be one of `issued` (no one else can sign as H). Then, over
    any trace the adversary sends, every allowed call of `a` on a resource under
    `r` presented a capability H issued, for exactly that act, whose pin the
    call's body meets; and no capability was used for two allowed calls. -/
theorem allowed_inject (pep : Pep) {H a : String} {r : Path}
    (hcav : Caveat.capability H a r ∈ pep.root.caveats)
    (issued : List Capability) (tr : List Attempt) (st : Consumed)
    (hsig : ∀ x ∈ tr, x.cap.signer = H → x.cap ∈ issued) :
    (∀ x ∈ pep.allowed st tr, x.call.action = a → r.isPrefixOf x.call.resource = true →
      x.cap ∈ issued ∧ x.cap.signer = H ∧
      x.cap.action = x.call.action ∧ x.cap.resource = x.call.resource ∧
      x.cap.pin.Meets x.call.body) ∧
    ((pep.allowed st tr).map (·.cap)).Nodup := by
  obtain ⟨hvalid, hnodup⟩ := allowed_valid_fresh pep st tr
  refine ⟨?_, ?_⟩
  · intro x hx ha hr
    have hv := (hvalid x hx).1
    have hs := valid_signed_by hcav hv ha hr
    obtain ⟨-, -, -, -, -, -, hca, hcr, hpin, -⟩ := hv
    exact ⟨hsig x (allowed_sub pep st tr x hx) hs, hs, hca, hcr, hpin⟩
  · apply nodup_of_map (·.nonce)
    rw [List.map_map]
    exact hnodup

/-- **The converse.** A capability that passes every check but single use is
    allowed the first time it is presented, and refused every time after, for
    any call at any time. -/
theorem valid_used_once (pep : Pep) {st : Consumed} {call : Call} {c : Capability} {t : Time}
    (hv : pep.Valid call c t) (hn : c.nonce ∉ st) :
    pep.step st call c t = (true, c.nonce :: st) ∧
    ∀ call' t', (pep.step (c.nonce :: st) call' c t').1 = false := by
  refine ⟨?_, ?_⟩
  · simp [Pep.step, Pep.Allows, hv, hn]
  · intro call' t'
    simp [Pep.step, Pep.Allows]

/-- An exact pin is met by its own body and by no other. -/
theorem exact_meets_iff (b x : Transfer) : (Pin.exact b).Meets x ↔ x = b := Iff.rfl

/-! ## Revocation from confirmations: the bound

With `Pep.confirming`, `unrevoked` is made from confirmations, and revocation
is modelled on the issuer's side. An issuer that revokes element `e` at decision
time `d` issues no confirmation of `e` with `asOf ≥ d`; for H and m-1 that
includes no capability under m-1 with `nbf ≥ d`, since a capability is read as a
confirmation of its parent. A revoking issuer also made no promise past `d`: the
element's deadline, if any, is at most `d`. Honest issuers set lifetimes within
the bound, but the theorems don't need that: the PEP refuses a longer one.

Then the exposure is bounded: nothing that relies on `e` is allowed from
`d + L` on, where `L` is the PEP's lifetime bound (`maxLife`, the same for
capabilities and confirmations). Clocks are shared (issuers' and PEP's); with a
skew of at most `s` between them the bound would read `d + L + s`, not modelled.
The bound is stated as `t < d + L` for every allowed attempt, which is stronger
than "nothing at `t > d + L`". -/

/-- The capability doubles as its signer's confirmation of its parent: with the
    capability hanging from the mandate, signed by the mandate's signer, inside
    its window and within the bound, no other confirmation is needed. -/
theorem capability_confirms_root {root : Link} {L : Time} {call : Call} {c : Capability}
    {t : Time} (hch : call.chain = []) (hp : c.parent = root.id) (hs : c.signer = root.signer)
    (h1 : c.nbf ≤ t) (h2 : t < c.exp) (h3 : c.exp - c.nbf ≤ L) :
    unrevokedBy root L call c t = true := by
  unfold unrevokedBy
  rw [decide_eq_true_eq]
  intro l hl
  rw [hch, List.mem_singleton] at hl
  subst hl
  exact Or.inr ⟨c.asConfirmation, List.mem_cons_self, hp, hs, rfl, h1, h2, h3⟩

/-- One element: if it is confirmed at `t`, every confirmation of it its signer
    could have presented starts before `d`, and its deadline is at most `d`,
    then `t < d + L`. -/
theorem confirmed_before {L d t : Time} {confs : List Confirmation} {use : String} {l : Link}
    (hL : 0 ≤ L) (hc : l.Confirmed L confs use t)
    (hrev : ∀ k ∈ confs, k.signer = l.signer → k.subject = l.id → k.asOf < d)
    (hdl : ∀ dl, l.deadline = some dl → dl ≤ d) : t < d + L := by
  rcases hc with hdep | ⟨k, hk, hsub, hsig, -, -, ht, hlife⟩
  · unfold Link.dependable at hdep
    cases h : l.deadline with
    | none => rw [h] at hdep; simp at hdep
    | some dl =>
      rw [h] at hdep
      have : t < dl := by simpa using hdep
      have := hdl dl h
      unfold Time at *; omega
  · have := hrev k hk hsig hsub
    unfold Time at *; omega

/-- A valid attempt on a confirming PEP has every chain element confirmed. -/
theorem valid_confirmed {root : Link} {keys : List Key} {L : Time} {call : Call}
    {c : Capability} {t : Time} (hv : (Pep.confirming root keys L).Valid call c t) :
    ∀ l ∈ root :: call.chain, l.Confirmed L (c.asConfirmation :: call.confs) c.nonce t := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, hu, -⟩ := hv
  exact of_decide_eq_true hu

/-- **The bound, for any element.** On a confirming PEP with lifetime bound
    `L ≥ 0`, suppose the signer `iss` of element `eid` revoked it at `d`: no
    confirmation in the trace (the capabilities read as confirmations included)
    signed by `iss` for `eid` starts at or after `d`. Then every allowed attempt
    whose chain (the mandate included) contains `eid` signed by `iss`, with no
    deadline past `d`, is at a time before `d + L`. -/
theorem revoked_bound (root : Link) (keys : List Key) (L : Time) (hL : 0 ≤ L)
    (iss eid : String) (d : Time) (tr : List Attempt) (st : Consumed)
    (hrev : ∀ x ∈ tr, ∀ k ∈ x.cap.asConfirmation :: x.call.confs,
      k.signer = iss → k.subject = eid → k.asOf < d) :
    ∀ x ∈ (Pep.confirming root keys L).allowed st tr, ∀ l ∈ root :: x.call.chain,
      l.id = eid → l.signer = iss → (∀ dl, l.deadline = some dl → dl ≤ d) → x.t < d + L := by
  intro x hx l hl hid hiss hdl
  have hv := ((allowed_valid_fresh _ st tr).1 x hx).1
  have hin := allowed_sub _ st tr x hx
  refine confirmed_before hL (valid_confirmed hv l hl) ?_ hdl
  intro k hk hks hkid
  exact hrev x hin k hk (hks.trans hiss) (hkid.trans hid)

/-- **H revokes the mandate.** If H (the mandate's signer) revokes it at `d`,
    issuing no confirmation of it and no capability under it from `d` on, and
    the mandate's deadline is at most `d`, then nothing is allowed from `d + L`
    on, whatever a subverted A and B send. -/
theorem revoked_root_bound (root : Link) (keys : List Key) (L : Time) (hL : 0 ≤ L)
    (d : Time) (hdl : ∀ dl, root.deadline = some dl → dl ≤ d)
    (tr : List Attempt) (st : Consumed)
    (hrev : ∀ x ∈ tr, ∀ k ∈ x.cap.asConfirmation :: x.call.confs,
      k.signer = root.signer → k.subject = root.id → k.asOf < d) :
    ∀ x ∈ (Pep.confirming root keys L).allowed st tr, x.t < d + L := fun x hx =>
  revoked_bound root keys L hL root.signer root.id d tr st hrev x hx root
    List.mem_cons_self rfl rfl hdl

/-- **A revokes its delegation.** Let A be honest: every chain element in the
    trace signed by A is one A issued (`issuedA`; no one else can sign as A),
    A's element `eid` has no deadline past `d`, and A issued no confirmation of
    `eid` from `d` on. Then every allowed attempt whose chain goes through an
    element `eid` signed by A is before `d + L`, whatever a subverted B sends. -/
theorem revoked_link_bound (root : Link) (keys : List Key) (L : Time) (hL : 0 ≤ L)
    (A eid : String) (d : Time) (issuedA : List Link)
    (hdl : ∀ l ∈ issuedA, l.id = eid → ∀ dl, l.deadline = some dl → dl ≤ d)
    (tr : List Attempt) (st : Consumed)
    (hsig : ∀ x ∈ tr, ∀ l ∈ x.call.chain, l.signer = A → l ∈ issuedA)
    (hrev : ∀ x ∈ tr, ∀ k ∈ x.cap.asConfirmation :: x.call.confs,
      k.signer = A → k.subject = eid → k.asOf < d) :
    ∀ x ∈ (Pep.confirming root keys L).allowed st tr,
      (∃ l ∈ x.call.chain, l.id = eid ∧ l.signer = A) → x.t < d + L := by
  intro x hx ⟨l, hl, hid, hA⟩
  exact revoked_bound root keys L hL A eid d tr st hrev x hx l (List.mem_cons_of_mem _ hl)
    hid hA (hdl l (hsig x (allowed_sub _ st tr x hx) l hl hA) hid)

/-! ## After the fact: the capability as AMEP's approval

In an AMEP 0.3.9 packet the same capability reads as an `ApprovalBinding`
(§5.10), with no separate approval mechanism:

| Capability | ApprovalBinding (§5.10) |
|---|---|
| `pin = .exact b` | `effect_digest` over the executed-effect body `b` (its `t` and `value.period_spent` removed) |
| `pin = .capped p u m` | `effect_digest` over the body with `value.amount` also removed (payee and unit stay bound), and `max_value: { amount: m, unit: u }` |
| `action`, `resource` | bound inside the digested body: the action, and the resource (the payee's account) |
| nonce consumed by the PEP | single use: one approval covers one invocation and one executed effect (I8 otherwise) |
| `nbf`, `exp` | `nbf`, `expiry`; the window must contain the invocation and the execution. The bank executes at the decision time `t`, so `nbf ≤ t < exp` covers both |
| `signer` with an `approver` key (`Pep.approverKey`) | `proof` signed by a key with role `approver` (§12.5) |
| `signer` = the party the caveat names (`Standing`) | not required by §5.10: see below |

`delegate`, `parent` and `depth` have no field in the approval; in the packet
they are the capability read as a delegation (the chain).

**What AMEP requires of the approver.** §5.10 asks only that the `proof` be
"Signed by a key with role `approver` (Section 12.5)", and its `approver` field
("Identifier of the approver") is optional. §12.5's table permits `approver` for
the `approval` kind, and nothing ties the key to the mandate's principal. Only
the principal confirmation of §5.11.1 says the approval "names the principal of
the chain's root mandate as `approver`", and even there "Binding the approver
*key* to the principal needs a record from key to principal, which AMEP doesn't
define yet". So under AMEP any `approver` key would do: in the scenario a
subverted A holding an `approver` key passes the role check and is refused only
by `Standing`. -/

end AgentActivity.Capability
