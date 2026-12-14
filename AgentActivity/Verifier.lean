import AgentActivity.Capability

set_option linter.unusedSimpArgs false

/-!
# The protocol: the capability and the bank's check

**In brief.** The protocol. The bank is a token verifier, not a policy point: a
`Verifier` holds only its account mapping (each account with its owner's key: H
for H's account), `maxLife`, and the used nonces with their capability's `exp`.
It checks the capability is signed by the owner of the account it is used on
(`owner_signed`), the body meets the pin, `nbf ≤ t < exp` and `exp − nbf ≤
maxLife`, the caller is the capability's delegate (holder binding: without it
the capability is a bearer token a relay could spend), the act is the
capability's, and the nonce is unused. No mandate, caveat, chain, depth or
revocation at the bank. Each step prunes entries whose `exp ≤ t`. The theorems
hold for any issuing policy (premise: capabilities signed by H are ones H
issued, an arbitrary `issued`): `only_issued` (nothing allowed without H's
capability for that act and body), `allowed_once` (no capability allowed twice
over a trace whose times don't go backwards, with pruning; `used_once` the
converse at a step), `holder_bound` and `relay_refused` (only the delegate can
exercise it), `revoked_bound` (if H issues nothing dated from `d` on, every
allowed call is before `d + maxLife`), `step_live` and `used_bounded` (the state
holds only live entries, of capabilities allowed in the last `maxLife`).

The bank is not a policy point. H, the principal, decides whether to issue a
capability (`Issuance.lean` gives one such policy); the bank checks a token, as
a resource server checks an access token. This file is the protocol: what the
capability carries and what the bank checks. Its theorems hold for any issuing
policy.

**What the bank holds.** A `Verifier`: its account mapping, for each account
(a resource path) the key id of its owner, its customer (`accounts`, looked up
by `Verifier.owner`: the bank knows H as the holder of `bank:acct-h`, not as
the signer of a mandate), the longest window it accepts (`maxLife`), and its
state, the nonces already used (`Used`). It holds no mandate, no caveat, no
chain, no depth, and no knowledge of revocation: H stops issuing, and the
window bounds the rest. It never learns H's strategy or A's delegation.

**What the bank checks** (`Verifier.Valid`), on a call from an authenticated
caller (`BankCall.actor`: the caller's key, as in ARIA's signed requests):
* the capability is signed by the key of the owner of the account the call is
  on;
* the call's body meets the capability's pin;
* the call is inside the window, `nbf ≤ t < exp`, and the window is short,
  `exp − nbf ≤ maxLife`;
* the caller is the capability's delegate (**holder binding**);
* the call's action and resource are the capability's;
and (`Verifier.Allows`) the nonce is unused.

**Holder binding** is what stops A in the middle, relaying B's request and H's
answer, from spending the capability it relays. Without it the capability is a
bearer token: whoever holds a copy can spend it, and a relay that copies it on
the way back can race B to the bank. With it, a relay that calls with its own
identity is refused (`relay_refused`), and only the delegate can exercise a
capability (`holder_bound`).

**Single use with pruning.** The state is a list of used nonces, each with its
capability's `exp`. Each step first drops the entries whose `exp ≤ t` (an
expired capability is refused by the window anyway), then checks the nonce
against what is left, and on allowing records the nonce with its `exp`. So the
state is bounded: after a step at `t`, every entry has `exp > t`
(`step_live`), and each was in the initial state or was recorded for a
capability, signed by the owner of the account it was used on, whose
`nbf > t − maxLife` (`used_bounded`): at most the initial live entries and the
capabilities allowed in the last `maxLife`. A counter per principal would be smaller, but
breaks on out-of-order use (#5 before #4 burns #4) without a sliding window as
in IPsec anti-replay.

Pruning relies on time not going backwards: an entry dropped at `t₁ ≥ exp` must
not be needed at a later `t₂ < exp`. The bank's decisions are at its own clock,
which is non-decreasing along a trace (`Chronological`); the single-use theorem
over traces takes that as a premise. (The step-level `used_once` needs none: a
capability just used is refused at any time, later or earlier.) Nonces need be
fresh only within `maxLife`: a nonce used by a capability that has expired may
be used again, by a different capability.

**The theorems** (the protocol). The adversary controls A and B (and any
other customer of the bank) and chooses the whole trace of calls; it cannot
sign as H, modelled as elsewhere by a premise per principal: every capability
in the trace signed by H and used on an account H owns is one H issued, for an
arbitrary `issued : Capability → Prop`. The theorems then speak of the calls
on H's accounts; other customers' keys and accounts are unconstrained.
* `owner_signed`: every allowed call presented a capability signed by the
  owner of the account it is on.
* `only_issued`: nothing is allowed on H's account without H's capability for
  that exact act and body, presented by its delegate.
* `allowed_once`: over any chronological trace, no capability is allowed
  twice, with pruning; `used_once` is the converse at one step.
* `holder_bound`, `relay_refused`: only the delegate can exercise it.
* `revoked_bound`: if H issues nothing dated at or after `d`, every allowed
  transfer on an account H owns has `t < d + maxLife`.
* `step_live`, `used_bounded`: the state stays bounded.

Safety only; clocks are shared.
-/

namespace AgentActivity.Protocol

open AgentActivity.Capability

/-! ## The bank's check -/

/-- A call to the bank: the caller, authenticated by its own key, the act, and
    the body. No chain and no confirmations: the bank never sees A's
    delegation. -/
structure BankCall where
  actor    : String
  action   : String
  resource : Path
  body     : Transfer
deriving Repr, DecidableEq

/-- The bank: its account mapping, each account (a resource path) with the key
    id of its owner, and the longest capability window it accepts. Its state,
    the used nonces, is `Used`. -/
structure Verifier where
  accounts : List (Path × String)
  maxLife  : Time
deriving Repr, DecidableEq

/-- The key id of the owner of account `p`, if the bank holds the account. -/
def Verifier.owner (v : Verifier) (p : Path) : Option String := v.accounts.lookup p

/-- The verifier's state: the nonces of capabilities used, each with its
    capability's `exp`. -/
abbrev Used := List (String × Time)

/-- Drop the entries of capabilities expired at `t`. -/
def prune (t : Time) (st : Used) : Used := st.filter (fun e => decide (t < e.2))

/-- Everything but single use: signed by the key of the owner of the account
    the call is on, the body meets the pin, inside a window of at most
    `maxLife`, presented by its delegate, for exactly this act. -/
def Verifier.Valid (v : Verifier) (call : BankCall) (c : Capability) (t : Time) : Prop :=
  v.owner call.resource = some c.signer ∧
  c.pin.Meets call.body ∧
  c.nbf ≤ t ∧ t < c.exp ∧ c.exp - c.nbf ≤ v.maxLife ∧
  c.delegate = call.actor ∧
  c.action = call.action ∧ c.resource = call.resource

instance (v : Verifier) (call : BankCall) (c : Capability) (t : Time) :
    Decidable (v.Valid call c t) := by
  unfold Verifier.Valid; exact inferInstance

/-- Valid, and the nonce not in (the pruned) state. -/
def Verifier.Allows (v : Verifier) (st : Used) (call : BankCall) (c : Capability) (t : Time) :
    Prop :=
  v.Valid call c t ∧ c.nonce ∉ st.map (·.1)

instance (v : Verifier) (st : Used) (call : BankCall) (c : Capability) (t : Time) :
    Decidable (v.Allows st call c t) := by
  unfold Verifier.Allows; exact inferInstance

/-- One decision at `t`: prune the expired entries, then allow and record the
    nonce with its `exp`, or deny. -/
def Verifier.step (v : Verifier) (st : Used) (call : BankCall) (c : Capability) (t : Time) :
    Bool × Used :=
  if v.Allows (prune t st) call c t then (true, (c.nonce, c.exp) :: prune t st)
  else (false, prune t st)

/-- One attempt: a call, the capability presented with it, and the time. -/
structure BankAttempt where
  call : BankCall
  cap  : Capability
  t    : Time
deriving Repr

/-- The attempts the verifier allows, in order, from state `st`. -/
def Verifier.allowed (v : Verifier) : Used → List BankAttempt → List BankAttempt
  | _, [] => []
  | st, a :: as =>
    if (v.step st a.call a.cap a.t).1 then a :: v.allowed (v.step st a.call a.cap a.t).2 as
    else v.allowed (v.step st a.call a.cap a.t).2 as

/-- The verifier's state after the attempts, from state `st`. -/
def Verifier.run (v : Verifier) : Used → List BankAttempt → Used
  | st, [] => st
  | st, a :: as => v.run (v.step st a.call a.cap a.t).2 as

/-- The bank's clock does not go backwards along the trace. -/
def Chronological (tr : List BankAttempt) : Prop := tr.Pairwise (fun a b => a.t ≤ b.t)

instance (tr : List BankAttempt) : Decidable (Chronological tr) := by
  unfold Chronological; exact inferInstance

/-! ## Lemmas -/

theorem mem_prune {t : Time} {st : Used} {e : String × Time} :
    e ∈ prune t st ↔ e ∈ st ∧ t < e.2 := by
  simp [prune, List.mem_filter]

theorem Verifier.step_of_allows {v : Verifier} {st : Used} {call : BankCall} {c : Capability}
    {t : Time} (h : v.Allows (prune t st) call c t) :
    v.step st call c t = (true, (c.nonce, c.exp) :: prune t st) := by
  simp [Verifier.step, h]

theorem Verifier.step_of_not_allows {v : Verifier} {st : Used} {call : BankCall}
    {c : Capability} {t : Time} (h : ¬ v.Allows (prune t st) call c t) :
    v.step st call c t = (false, prune t st) := by
  simp [Verifier.step, h]

theorem Verifier.allowed_cons (v : Verifier) (st : Used) (a : BankAttempt) (as : List BankAttempt) :
    v.allowed st (a :: as) =
      if v.Allows (prune a.t st) a.call a.cap a.t then
        a :: v.allowed ((a.cap.nonce, a.cap.exp) :: prune a.t st) as
      else v.allowed (prune a.t st) as := by
  by_cases h : v.Allows (prune a.t st) a.call a.cap a.t
  · simp [Verifier.allowed, Verifier.step_of_allows h, h]
  · simp [Verifier.allowed, Verifier.step_of_not_allows h, h]

theorem Verifier.allowed_sub (v : Verifier) :
    ∀ (st : Used) (tr : List BankAttempt), ∀ x ∈ v.allowed st tr, x ∈ tr
  | _, [] => by simp [Verifier.allowed]
  | st, a :: as => by
    intro x hx
    rw [Verifier.allowed_cons] at hx
    split at hx
    · rcases List.mem_cons.mp hx with rfl | hx
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (v.allowed_sub _ as x hx)
    · exact List.mem_cons_of_mem _ (v.allowed_sub _ as x hx)

/-- Every allowed attempt was valid when it was decided. -/
theorem Verifier.allowed_valid (v : Verifier) :
    ∀ (st : Used) (tr : List BankAttempt), ∀ x ∈ v.allowed st tr, v.Valid x.call x.cap x.t
  | _, [] => by simp [Verifier.allowed]
  | st, a :: as => by
    intro x hx
    rw [Verifier.allowed_cons] at hx
    split at hx
    · rename_i h
      rcases List.mem_cons.mp hx with rfl | hx
      · exact h.1
      · exact v.allowed_valid _ as x hx
    · exact v.allowed_valid _ as x hx

/-- An entry of the state survives pruning at `t` or has expired by `t`. -/
theorem pruned_or_expired {t : Time} {st : Used} {e : String × Time} (he : e ∈ st) :
    e ∈ prune t st ∨ e.2 ≤ t := by
  by_cases h : t < e.2
  · exact Or.inl (mem_prune.mpr ⟨he, h⟩)
  · right; unfold Time at *; omega

/-- Over a chronological trace, every allowed attempt was valid, and its nonce
    was not live in the initial state when it was decided; and the allowed
    capabilities are distinct. -/
theorem Verifier.allowed_fresh (v : Verifier) :
    ∀ (st : Used) (tr : List BankAttempt), Chronological tr →
      (∀ x ∈ v.allowed st tr, v.Valid x.call x.cap x.t ∧
        ∀ e ∈ st, e.1 = x.cap.nonce → e.2 ≤ x.t) ∧
      ((v.allowed st tr).map (·.cap)).Nodup
  | _, [], _ => by simp [Verifier.allowed]
  | st, a :: as, hc => by
    obtain ⟨hle, has⟩ := List.pairwise_cons.mp hc
    rw [Verifier.allowed_cons]
    by_cases hA : v.Allows (prune a.t st) a.call a.cap a.t
    · rw [if_pos hA]
      obtain ⟨ih1, ih2⟩ := v.allowed_fresh _ as has
      refine ⟨?_, ?_⟩
      · intro x hx
        rcases List.mem_cons.mp hx with rfl | hx
        · refine ⟨hA.1, fun e he hn => ?_⟩
          rcases pruned_or_expired (t := x.t) he with hp | hp
          · exact absurd (List.mem_map.mpr ⟨e, hp, hn⟩) hA.2
          · exact hp
        · obtain ⟨hv, hfr⟩ := ih1 x hx
          refine ⟨hv, fun e he hn => ?_⟩
          rcases pruned_or_expired (t := a.t) he with hp | hp
          · exact hfr e (List.mem_cons_of_mem _ hp) hn
          · have := hle x (v.allowed_sub _ as x hx)
            unfold Time at *; omega
      · rw [List.map_cons, List.nodup_cons]
        refine ⟨fun hm => ?_, ih2⟩
        obtain ⟨y, hy, hyc⟩ := List.mem_map.mp hm
        obtain ⟨⟨-, -, -, hlt, -⟩, hfr⟩ := ih1 y hy
        have h1 := hfr (a.cap.nonce, a.cap.exp) List.mem_cons_self (by rw [hyc])
        rw [hyc] at hlt
        unfold Time at *; simp only at h1; omega
    · rw [if_neg hA]
      obtain ⟨ih1, ih2⟩ := v.allowed_fresh _ as has
      refine ⟨fun x hx => ?_, ih2⟩
      obtain ⟨hv, hfr⟩ := ih1 x hx
      refine ⟨hv, fun e he hn => ?_⟩
      rcases pruned_or_expired (t := a.t) he with hp | hp
      · exact hfr e hp hn
      · have := hle x (v.allowed_sub _ as x hx)
        unfold Time at *; omega

theorem Verifier.run_append (v : Verifier) :
    ∀ (st : Used) (l₁ l₂ : List BankAttempt), v.run st (l₁ ++ l₂) = v.run (v.run st l₁) l₂
  | _, [], _ => rfl
  | _, _ :: as, l₂ => v.run_append _ as l₂

/-! ## The protocol's theorems -/

/-- **Signed by the account's owner.** Every allowed call presented a
    capability signed by the key the bank maps the call's account to; a call
    on an account the bank does not hold is never allowed. -/
theorem Verifier.owner_signed (v : Verifier) (st : Used) (tr : List BankAttempt) :
    ∀ x ∈ v.allowed st tr, v.owner x.call.resource = some x.cap.signer := fun x hx =>
  (v.allowed_valid st tr x hx).1

/-- **Nothing without H's capability.** Let H be a principal, and let every
    capability in the trace signed by H and used on an account H owns be one
    H issued (`issued`, any issuing policy). Then every allowed call on an
    account H owns presented a capability H issued, for exactly that act,
    whose pin the body meets, presented by its delegate. -/
theorem Verifier.only_issued (v : Verifier) (H : String) (issued : Capability → Prop)
    (tr : List BankAttempt) (st : Used)
    (hsig : ∀ x ∈ tr, x.cap.signer = H → v.owner x.call.resource = some H → issued x.cap) :
    ∀ x ∈ v.allowed st tr, v.owner x.call.resource = some H →
      issued x.cap ∧ x.cap.signer = H ∧
      x.cap.action = x.call.action ∧ x.cap.resource = x.call.resource ∧
      x.cap.pin.Meets x.call.body ∧ x.cap.delegate = x.call.actor := by
  intro x hx hown
  obtain ⟨hs, hpin, -, -, -, hd, ha, hr⟩ := v.allowed_valid st tr x hx
  have hH : x.cap.signer = H := Option.some.inj (hs.symm.trans hown)
  exact ⟨hsig x (v.allowed_sub st tr x hx) hH hown, hH, ha, hr, hpin, hd⟩

/-- **Single use, with pruning.** Over any trace in which the bank's clock does
    not go backwards, from any state, no capability is allowed twice. (An entry
    pruned at `t` has `exp ≤ t`; a later presentation of its capability is at
    a time `≥ t`, so outside its window.) -/
theorem Verifier.allowed_once (v : Verifier) (st : Used) (tr : List BankAttempt)
    (hc : Chronological tr) : ((v.allowed st tr).map (·.cap)).Nodup :=
  (v.allowed_fresh st tr hc).2

/-- **The converse, at one step.** A capability that passes every check, with
    its nonce not live, is allowed and recorded; after that it is refused, for
    any call at any time: before its `exp` its entry survives pruning, from its
    `exp` on the window refuses it. -/
theorem Verifier.used_once (v : Verifier) {st : Used} {call : BankCall} {c : Capability}
    {t : Time} (hv : v.Valid call c t) (hn : c.nonce ∉ (prune t st).map (·.1)) :
    v.step st call c t = (true, (c.nonce, c.exp) :: prune t st) ∧
    ∀ call' t', (v.step ((c.nonce, c.exp) :: prune t st) call' c t').1 = false := by
  refine ⟨Verifier.step_of_allows ⟨hv, hn⟩, fun call' t' => ?_⟩
  have : ¬ v.Allows (prune t' ((c.nonce, c.exp) :: prune t st)) call' c t' := by
    intro ⟨hv', hn'⟩
    obtain ⟨-, -, -, hlt, -⟩ := hv'
    exact hn' (List.mem_map.mpr ⟨(c.nonce, c.exp), mem_prune.mpr ⟨List.mem_cons_self, hlt⟩, rfl⟩)
  rw [Verifier.step_of_not_allows this]

/-- **Holder binding.** Every allowed call is made by the capability's
    delegate. -/
theorem Verifier.holder_bound (v : Verifier) (st : Used) (tr : List BankAttempt) :
    ∀ x ∈ v.allowed st tr, x.call.actor = x.cap.delegate := fun x hx =>
  (v.allowed_valid st tr x hx).2.2.2.2.2.1.symm

/-- **A relay cannot spend what it relays.** A party holding a copy of a
    capability and calling with its own identity, not the delegate's, is
    refused, whatever the state, body and time. -/
theorem Verifier.relay_refused (v : Verifier) (st : Used) {call : BankCall} {c : Capability}
    {t : Time} (h : call.actor ≠ c.delegate) : (v.step st call c t).1 = false := by
  have : ¬ v.Allows (prune t st) call c t := fun ⟨hv, _⟩ => h hv.2.2.2.2.2.1.symm
  rw [Verifier.step_of_not_allows this]

/-- **The revocation bound.** If H issues nothing dated at or after `d` (every
    capability it issued has `nbf < d`), then every allowed call on an account
    H owns is before `d + maxLife`, whatever the subverted agents send. The
    bank knows nothing of revocation: H stops issuing, and the window bounds
    the rest. Other customers' accounts are not H's to bound. -/
theorem Verifier.revoked_bound (v : Verifier) (H : String) (issued : Capability → Prop)
    {d : Time} (hrev : ∀ c, issued c → c.nbf < d)
    (tr : List BankAttempt) (st : Used)
    (hsig : ∀ x ∈ tr, x.cap.signer = H → v.owner x.call.resource = some H → issued x.cap) :
    ∀ x ∈ v.allowed st tr, v.owner x.call.resource = some H → x.t < d + v.maxLife := by
  intro x hx hown
  have hi := (v.only_issued H issued tr st hsig x hx hown).1
  have hn := hrev x.cap hi
  obtain ⟨-, -, -, hlt, hlife, -⟩ := v.allowed_valid st tr x hx
  unfold Time at *; omega

/-- **The state is live.** After a step at `t`, every entry kept is of a
    capability that has not expired at `t`. -/
theorem Verifier.step_live (v : Verifier) (st : Used) (call : BankCall) (c : Capability)
    (t : Time) : ∀ e ∈ (v.step st call c t).2, t < e.2 := by
  intro e he
  unfold Verifier.step at he
  split at he
  · rename_i h
    rcases List.mem_cons.mp he with rfl | he
    · exact h.1.2.2.2.1
    · exact (mem_prune.mp he).2
  · exact (mem_prune.mp he).2

/-- Every entry of the state after a run was in the initial state, or was
    recorded for an allowed attempt's capability. -/
theorem Verifier.run_from (v : Verifier) :
    ∀ (st : Used) (tr : List BankAttempt), ∀ e ∈ v.run st tr,
      e ∈ st ∨ ∃ x ∈ v.allowed st tr, e = (x.cap.nonce, x.cap.exp)
  | _, [] => fun _ he => Or.inl he
  | st, a :: as => by
    intro e he
    rcases v.run_from _ as e he with he' | ⟨x, hx, rfl⟩
    · unfold Verifier.step at he'
      split at he'
      · rename_i h
        rcases List.mem_cons.mp he' with rfl | he'
        · exact Or.inr ⟨a, by rw [Verifier.allowed_cons, if_pos h]; exact List.mem_cons_self, rfl⟩
        · exact Or.inl (mem_prune.mp he').1
      · exact Or.inl (mem_prune.mp he').1
    · right
      refine ⟨x, ?_, rfl⟩
      rw [Verifier.allowed_cons]
      unfold Verifier.step at hx
      split at hx <;> rename_i h
      · rw [if_pos h]; exact List.mem_cons_of_mem _ hx
      · rw [if_neg h]; exact hx

/-- **The state stays bounded.** After a run ending with an attempt at `t`,
    every entry has `exp > t`, and was in the initial state or was recorded for
    an allowed capability, signed by the owner of the account it was used on,
    whose window started after `t − maxLife`. So the state holds at most the initial live entries and the
    capabilities allowed in the last `maxLife`. -/
theorem Verifier.used_bounded (v : Verifier) (st : Used) (pre : List BankAttempt)
    (a : BankAttempt) :
    ∀ e ∈ v.run st (pre ++ [a]), a.t < e.2 ∧
      (e ∈ st ∨ ∃ x ∈ v.allowed st (pre ++ [a]), e = (x.cap.nonce, x.cap.exp) ∧
        v.owner x.call.resource = some x.cap.signer ∧ a.t - v.maxLife < x.cap.nbf) := by
  intro e he
  have hlive : a.t < e.2 := by
    rw [v.run_append] at he
    exact v.step_live _ a.call a.cap a.t e he
  refine ⟨hlive, ?_⟩
  rcases v.run_from st _ e he with h | ⟨x, hx, rfl⟩
  · exact Or.inl h
  · obtain ⟨hs, -, -, -, hlife, -⟩ := v.allowed_valid st _ x hx
    refine Or.inr ⟨x, hx, rfl, hs, ?_⟩
    simp only at hlive
    unfold Time at *; omega

end AgentActivity.Protocol
