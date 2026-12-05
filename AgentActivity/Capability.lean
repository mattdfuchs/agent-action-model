import AgentActivity.Acts
import AgentActivity.Revocation

set_option linter.unusedSimpArgs false

/-!
# Approval as a one-time capability from the principal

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

**The PEP.** The bank's PEP (`Pep.step`) decides each call with what it sees:
the call, the capability presented with it, the chain the capability hangs
from, the time, and its own record of consumed nonces.

**The theorem.** A subverted A and B may sign anything with their own keys, issue
any delegations or capabilities, and send any sequence of calls; they cannot
sign as H. Then every transfer the PEP allows on a governed grant has its own
capability, issued by H, whose pin the transfer's body meets, and no capability
is used twice (`allowed_inject`). Conversely, a capability that passes every
other check is allowed once and refused after (`valid_used_once`).

Times are `Time` (seconds), the same clock as `Claims.exp`.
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
  depth    : Nat           -- 0: it cannot be passed on
  nonce    : String
deriving Repr, DecidableEq

/-- The capability as a claim set under `parent`: one grant, the most an
    effect can be (`financial`), its own expiry and depth, and the parent's
    caveats (which a delegation must keep). It moves no data and types no
    reference. -/
def Capability.claims (c : Capability) (parent : Claims) : Claims where
  grants  := [⟨[c.action], [c.resource]⟩]
  data    := []
  ceiling := .financial
  exp     := c.exp
  depth   := c.depth
  views   := []
  typing  := []
  caveats := parent.caveats

/-- The capability lies within its parent (I1, as for any delegation: its grant
    within one of the parent's, the ceiling, the expiry and the depth not
    growing) and has depth 0. -/
def Capability.Within (c : Capability) (parent : Claims) : Prop :=
  (c.claims parent).Narrows parent ∧ c.depth = 0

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
  | .slot _ _ => none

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
an id and its claims; each must narrow the one before. The PEP holds the mandate
itself: it is in the principal's organization. -/

/-- Each element narrows the one before it, starting from `p`. -/
def linked : Claims → List (String × Claims) → Bool
  | _, [] => true
  | p, c :: cs => decide (c.2.Narrows p) && linked c.2 cs

/-- The last element of the chain, or `p` if it is empty. -/
def leaf : String × Claims → List (String × Claims) → String × Claims
  | p, [] => p
  | _, c :: cs => leaf c cs

/-- Along a linked chain every caveat of the root survives to the leaf. -/
theorem linked_keeps_caveat {cv : Caveat} :
    ∀ (p : String × Claims) (cs : List (String × Claims)),
      linked p.2 cs = true → cv ∈ p.2.caveats → cv ∈ (leaf p cs).2.caveats
  | _, [], _, h => h
  | p, c :: cs, hl, h => by
    simp only [linked, Bool.and_eq_true, decide_eq_true_eq] at hl
    exact linked_keeps_caveat c cs hl.2 (hl.1.2.2.2.2.2.2 cv h)

/-! ## The bank's PEP -/

/-- A call to the bank, as the PEP receives it: who sends it (on its own key),
    the act, the body, and the chain the presented capability hangs from. -/
structure Call where
  actor    : String
  action   : String
  resource : Path
  body     : Transfer
  chain    : List (String × Claims)
deriving Repr

/-- What the bank's PEP is configured with. `live` is the chain's liveness at a
    time, as the PEP's status checks establish it (`Revocation.PepChecked` is
    the packet-side condition); it is a premise here, and the theorems hold for
    any `live`. `keys` is the key set: AMEP's role check (`approver`) is made
    too, but it is weaker than standing (see the scenario). -/
structure Pep where
  rootId  : String
  root    : Claims          -- the mandate, held by the principal's organization
  keys    : List Key
  maxLife : Time            -- the longest `exp - nbf` the bank accepts
  live    : Capability → Time → Bool

/-- The PEP's state: the nonces of capabilities already used. -/
abbrev Consumed := List String

/-- The signer's key holds the role `approver` (AMEP 0.3.5 §12.5). -/
def Pep.approverKey (pep : Pep) (kid : String) : Bool :=
  (pep.keys.find? (·.kid == kid)).any (·.roles.contains "approver")

/-- Everything but single use: the chain narrows from the mandate, the
    capability hangs from its leaf and lies within it, its signer has standing
    there and an approver key, it was issued to the caller for exactly this act,
    the body meets its pin, the call is inside its window (which is short), and
    the chain is live. -/
def Pep.Valid (pep : Pep) (call : Call) (c : Capability) (t : Time) : Prop :=
  let lf := leaf (pep.rootId, pep.root) call.chain
  linked pep.root call.chain = true ∧
  c.parent = lf.1 ∧ c.Within lf.2 ∧
  Standing lf.2 c ∧ pep.approverKey c.signer = true ∧
  c.delegate = call.actor ∧ c.action = call.action ∧ c.resource = call.resource ∧
  c.pin.Meets call.body ∧
  c.nbf ≤ t ∧ t < c.exp ∧ c.exp - c.nbf ≤ pep.maxLife ∧
  pep.live c t = true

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
  have hleaf := linked_keeps_caveat (pep.rootId, pep.root) call.chain hl hcav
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

/-! ## After the fact: the capability as AMEP's approval

In an AMEP 0.3.5 packet the same capability reads as an `ApprovalBinding`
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
