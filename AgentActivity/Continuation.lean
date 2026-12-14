import AgentActivity.Facts
import AgentActivity.Ontology

/-!
# Attempts and continuations

**In brief.** Attempts and continuations. The target's attempt contract
(`AttemptContract`), for any target: a take-up only in the capability's window
and with no live earlier take-up of the nonce; a retry in the window answered
with a replay, not refused; a replay a true statement about the earlier take-up;
a take-up reports its effect truthfully, or `unknown` (consume and execute not
atomic). The fencing close (`TEv.close`): with a record, it replays it; with
none, the target keeps a tombstone and answers `notExecuted`, and the nonce is
never taken up afterwards (records and tombstones kept while a call under the
nonce could still be taken up). `target` meets it (`target_meets`).
`take_up_once` (the effect executes at most once per capability),
`retry_same_attempt` (a retry is a replay of the original outcome, or refused),
`fence_holds` (a fenced nonce is never taken up) and `notExecuted_no_effect` (a
`notExecuted` about a nonce means no take-up of it with the effect, before or
after). The world (`world`): target, fact store and gate. The target's answer
becomes the performer's outcome fact (X17; standing: the performer only), linear
when `completed`. A new attempt for a task is allowed only once every earlier
one is closed by the performer's `notExecuted` (a hold); a continuation needs
the performer's `completed` for an attempt of its task, and consumes it if it is
a consuming one. Theorems over arbitrary traces: `cont_after_success` and (with
the target meeting its contract and no post signed as the performer)
`cont_after_execution`; `held_blocks`, `fresh_attempt_held`,
`release_by_performer`; `consume_once_world`; `world_target_trace` and
`world_take_up_once`; `world_conservation`.

A **continuation** is a downstream action conditioned on an upstream outcome:
send the interviewer the résumé once T has booked the interview; release the
goods once the bank has made the transfer. Two things can go wrong that single
use does not see: the upstream's response is lost, so whether its effect
happened is unknown; and a retry, or a fresh attempt under a new capability,
duplicates the effect. Both are about state across steps, so this file is
stated with `Runtime.Machine`, and its guarantees are conditional on what the
runtime elements meet.

**The target's attempt contract** (`AttemptContract`), a contract on the
target as a machine, any implementation:
1. *attempts keyed by nonce for the capability's lifetime*: the target takes
   up a call (consumes and executes, answering `fresh`) only inside the
   capability's window, only if no earlier take-up of the same nonce is
   still live (its `exp` after the call's time), and only if the nonce has
   not been fenced (below);
2. *a retry is answered with the original outcome*: an answer `replay st` is
   a statement the target warrants about an earlier take-up of that nonce, true
   of its effect; or it is `notExecuted` for a fenced nonce;
3. *not just refused*: a call of a nonce taken up and still live, inside its
   window, is answered with a replay;
4. *consume and execute atomic, or unknown admitted*: a take-up reports the
   effect truthfully (`Truthful`): `completed` only if the effect happened,
   `notExecuted` only if it did not; a target that cannot tell (it crashed
   between consuming and executing) says `unknown`.
Whether the effect happens, whether the target knows, and whether its answer
reaches anyone are the environment's choices, carried by the events
(`TEv.call … effect known`, `Ev.attempt … delivered`). `target` is one
implementation (it keeps its records beyond the lifetime, which the contract
allows); `target_meets` shows it meets the contract. Pruning at `exp`, as the
bank does, would need the bank's premise that the clock does not run
backwards.

**The fencing close.** A capability that is never used leaves nothing to read
back: the target has no record of its nonce, and a read-back is refused. So
the party holding the task open asks the target to *close* the nonce
(`TEv.close n`): if the target has a record for `n`, it replays the record's
statement (a close after a take-up returns the real outcome); if not, it
records a tombstone and answers `notExecuted`, and from then on the nonce is
*fenced*: no call under it is ever taken up (a later call is answered with
the tombstone's `notExecuted`). In the contract (`Fenced`): a close of `n`
answered `notExecuted` at which there had been no take-up of `n`. What the
contract gives for any target: `fence_holds` (a fenced nonce is never taken
up later) and `notExecuted_no_effect` (a `notExecuted` the target states
about `n`, by any route, means no take-up of `n` with the effect, before or
after, provided all calls under `n` carry one window).

*The target's retention obligation*: its records and tombstones are kept at
least as long as a call under the nonce could still be taken up (until the
capability's `exp`, on a clock that does not run backwards); the model keeps
them forever. A target that dropped a tombstone early could take up the
fenced nonce, and its `notExecuted` would be false.

The close is a target event; this file's `world`, whose gate is abstract,
does not issue it. The world with H as the gate (`TaskIssuance.lean`) does.

**The outcome as a fact (X17).** The target's answer becomes a fact in the
store (`answerFact`): a statement `⟨nonce, outcome⟩` issued by the performer,
and only the performer has standing for it (`std`; we keep standing to the
performer itself, not to a fact whose origin is the performer warranted by a
non-actor, which X17 also allows). A completed statement is **linear**: it is
the success a consuming continuation builds on. Its id is the statement, so a
replayed `completed` is the same token, not a second one.

**The system** (`world`) is one machine: the target, the fact store, and the
gate (the decision point for the upstream attempts and the continuations, a
verifier reading the store). The gate's rules:
* an attempt for task `u` under nonce `n`: a nonce belongs to one task; a
  retry of an attempt already made (same nonce) is passed to the target; a new
  attempt (a new capability) is allowed only if every earlier attempt of `u` is
  closed by the performer's `notExecuted`. An attempt whose outcome is not
  established **holds** the task;
* a continuation `k` on task `u` needs the performer's `completed` for some
  attempt of `u`; if `k` consumes, it consumes that linear fact, in the same
  step (test-and-consume).
A hold is released only by a fact from the performer: its answer to a retry,
to a read-back through the handle (the nonce; `readBack`, a closing fact), or
its reconciliation of an unknown (`reconcile`). The store refuses an outcome
statement from anyone else (standing), and the signature premise (no post
signed as the performer) makes the performer's facts exactly the target's
answers.

**Theorems**, over arbitrary traces:
* (a) `cont_after_success`: a continuation fires only on an established
  success, a `completed` from the performer for an attempt of its task;
  `cont_after_execution`: with the target meeting its contract and no forged
  posts, the target took up that attempt and the effect happened;
* (b) `held_blocks`: with no such fact, the continuation is refused;
  `fresh_attempt_held`: a new attempt is refused while an earlier one is not
  closed `notExecuted`; `release_by_performer`: an outcome becomes established
  only by an event that is the target's answer or a post signed by the
  performer;
* (c) `consume_once_world`: no two continuations consume one linear success;
* (d) `take_up_once`, `retry_same_attempt` (any target meeting the contract),
  `world_target_trace` (the world's target is a run of the target): the effect
  executes at most once per capability, and a retry is the same attempt
  answered with its original outcome, or refused;
* (e) `world_conservation`: the store's conservation along every run.

**Premises**, stated where used: the store is linearizable (`Facts.lean`); the
target meets `AttemptContract`; nobody signs as the performer. Safety only:
nothing says a hold is ever released.
-/

namespace AgentActivity.Continuation

open AgentActivity.Runtime
open AgentActivity.Facts

abbrev Nonce := String
abbrev TaskId := String

inductive Outcome | completed | notExecuted | unknown
deriving Repr, DecidableEq

/-- An outcome statement: the attempt (its capability's nonce) and its outcome. -/
structure Stmt where
  nonce   : Nonce
  outcome : Outcome
deriving Repr, DecidableEq

/-- An outcome fact: its id is (issuer, statement). -/
abbrev OFact := Fact (String × Stmt) Stmt

/-! ## The target and its attempt contract -/

/-- The target's events. `call`: an attempt under the capability with nonce `n`
    and window end `exp`, at `t`; `effect` (whether executing it has the effect)
    and `known` (whether the target learns that) are the environment's.
    `readBack`: a query through the handle. `reconcile`: the target learns the
    fate of an execution it reported unknown. `close`: the fencing close of
    the nonce. -/
inductive TEv
  | call (n : Nonce) (exp t : Time) (effect known : Bool)
  | readBack (n : Nonce)
  | reconcile (n : Nonce)
  | close (n : Nonce)
deriving Repr, DecidableEq

def TEv.nonce : TEv → Nonce
  | .call n .. => n
  | .readBack n => n
  | .reconcile n => n
  | .close n => n

/-- The target's answers. `fresh effect st`: the call was taken up (consumed
    and executed); `effect` is whether the effect happened, `st` what the target
    states. `replay st`: a statement about an earlier take-up, no execution. -/
inductive TOut
  | fresh (effect : Bool) (stated : Outcome)
  | replay (stated : Outcome)
  | refused
deriving Repr, DecidableEq

def TOut.stated? : TOut → Option Outcome
  | .fresh _ st => some st
  | .replay st => some st
  | .refused => none

/-- A statement is true of an effect: `completed` only if it happened,
    `notExecuted` only if it did not; `unknown` claims nothing. -/
def Truthful (effect : Bool) : Outcome → Prop
  | .completed => effect = true
  | .notExecuted => effect = false
  | .unknown => True

/-- `x` is a take-up of the capability `(n, exp)`, with effect `eff`. -/
def IsTakeUp (x : TEv × TOut) (n : Nonce) (exp : Time) (eff : Bool) : Prop :=
  ∃ t e k st, x = (.call n exp t e k, .fresh eff st)

/-- No take-up of `n` in `h`. -/
def NoTakeUp (h : List (TEv × TOut)) (n : Nonce) : Prop :=
  ∀ x ∈ h, ∀ exp eff, ¬ IsTakeUp x n exp eff

/-- `n` is fenced in `h`: a close of `n` answered `notExecuted` at which there
    had been no take-up of `n`. -/
def Fenced (h : List (TEv × TOut)) (n : Nonce) : Prop :=
  ∃ h₁ h₂, h = h₁ ++ (.close n, .replay .notExecuted) :: h₂ ∧ NoTakeUp h₁ n

/-- **The target's attempt contract.** -/
def AttemptContract : Contract TEv TOut where
  ok h e o :=
    -- 1, 4: a take-up only in the window, with no live earlier take-up of the
    -- nonce, the nonce not fenced, and reporting the effect truthfully
    (∀ eff st, o = .fresh eff st →
      ∃ n exp t k, e = .call n exp t eff k ∧ t < exp ∧ Truthful eff st ∧
        (∀ x ∈ h, ∀ exp' eff', IsTakeUp x n exp' eff' → exp' ≤ t) ∧ ¬ Fenced h n) ∧
    -- 2: a replay is the warranted, true statement about an earlier take-up;
    -- or `notExecuted` for a fenced nonce, or the close that fences it
    (∀ st, o = .replay st →
      (∃ x ∈ h, ∃ exp eff, IsTakeUp x e.nonce exp eff ∧ Truthful eff st) ∨
      (st = .notExecuted ∧ (Fenced h e.nonce ∨ ∃ n, e = .close n ∧ NoTakeUp h n))) ∧
    -- 3: a retry inside the window of a live take-up is answered, not refused
    (∀ n exp t eff k, e = .call n exp t eff k → t < exp →
      (∃ x ∈ h, ∃ exp' eff', IsTakeUp x n exp' eff' ∧ t < exp') → ∃ st, o = .replay st)

/-! ### One implementation -/

/-- The target's record of an attempt. -/
structure Rec where
  nonce  : Nonce
  exp    : Time
  effect : Bool
  stated : Outcome
deriving Repr, DecidableEq

/-- What the target states about an effect: the effect if it knows, else
    `unknown`. -/
def ofEffect (known effect : Bool) : Outcome :=
  if known then (if effect then .completed else .notExecuted) else .unknown

theorem truthful_ofEffect (k e : Bool) : Truthful e (ofEffect k e) := by
  cases k <;> cases e <;> simp [ofEffect, Truthful]

def lookup (r : List Rec) (n : Nonce) : Option Rec := r.find? (fun x => decide (x.nonce = n))

/-- A target keeping one record per nonce: take up a call in its window if the
    nonce has no record, else replay the record; read-back replays; reconcile
    restates from the effect; close replays the record, or, with none, records
    a tombstone (no effect, stated `notExecuted`; its `exp` is unused) and
    answers `notExecuted`. Consuming the nonce and executing are one step. -/
def target : Machine (List Rec) TEv TOut where
  init := []
  decide := fun r e => match e with
    | .call n exp t eff k =>
      if t < exp then
        match lookup r n with
        | some x => .replay x.stated
        | none => .fresh eff (ofEffect k eff)
      else .refused
    | .readBack n => match lookup r n with
      | some x => .replay x.stated
      | none => .refused
    | .reconcile n => match lookup r n with
      | some x => .replay (ofEffect true x.effect)
      | none => .refused
    | .close n => match lookup r n with
      | some x => .replay x.stated
      | none => .replay .notExecuted
  update := fun r e => match e with
    | .call n exp t eff k =>
      if t < exp then
        match lookup r n with
        | some _ => r
        | none => r ++ [⟨n, exp, eff, ofEffect k eff⟩]
      else r
    | .readBack _ => r
    | .reconcile n => r.map (fun x => if x.nonce = n then { x with stated := ofEffect true x.effect } else x)
    | .close n => match lookup r n with
      | some _ => r
      | none => r ++ [⟨n, 0, false, .notExecuted⟩]

theorem lookup_some {r : List Rec} {n : Nonce} {x : Rec} (h : lookup r n = some x) :
    x ∈ r ∧ x.nonce = n :=
  ⟨List.mem_of_find?_eq_some h, by simpa using List.find?_some h⟩

theorem lookup_none {r : List Rec} {n : Nonce} (h : lookup r n = none) : ∀ x ∈ r, x.nonce ≠ n := by
  intro x hx hn
  have := List.find?_eq_none.mp h x hx
  simp [hn] at this

/-- The implementation's invariant before fencing: every record is true and
    comes from a take-up; every take-up has a record. (With tombstones,
    `target_meets` uses `TargetInvF`.) -/
def TargetInv (r : List Rec) (h : List (TEv × TOut)) : Prop :=
  (∀ x ∈ r, Truthful x.effect x.stated ∧ ∃ y ∈ h, IsTakeUp y x.nonce x.exp x.effect) ∧
  (∀ y ∈ h, ∀ n exp eff, IsTakeUp y n exp eff → ∃ x ∈ r, x.nonce = n)

theorem not_takeUp_of_not_fresh {e : TEv} {o : TOut} (ho : ∀ eff st, o ≠ .fresh eff st) :
    ∀ n exp eff, ¬ IsTakeUp (e, o) n exp eff := by
  rintro n exp eff ⟨t, e', k, st, h⟩
  exact ho eff st (Prod.mk.inj h).2

theorem targetInv_snoc_other {r : List Rec} {h : List (TEv × TOut)} {e : TEv} {o : TOut}
    (hI : TargetInv r h) (ho : ∀ eff st, o ≠ .fresh eff st) : TargetInv r (h ++ [(e, o)]) := by
  refine ⟨fun x hx => ?_, fun y hy n exp eff ht => ?_⟩
  · obtain ⟨htr, y, hy, ht⟩ := hI.1 x hx
    exact ⟨htr, y, List.mem_append_left _ hy, ht⟩
  · rcases List.mem_append.mp hy with hy | hy
    · exact hI.2 y hy n exp eff ht
    · rw [List.mem_singleton.mp hy] at ht
      exact absurd ht (not_takeUp_of_not_fresh ho n exp eff)

/-- The implementation's invariant: every record is true, and comes from a
    take-up or is a tombstone (no effect, `notExecuted`) for a fenced nonce;
    every take-up has a record; every close has a record. -/
def TargetInvF (r : List Rec) (h : List (TEv × TOut)) : Prop :=
  (∀ x ∈ r, Truthful x.effect x.stated ∧
    ((∃ y ∈ h, IsTakeUp y x.nonce x.exp x.effect) ∨
      (x.stated = .notExecuted ∧ x.effect = false ∧ Fenced h x.nonce))) ∧
  (∀ y ∈ h, ∀ n exp eff, IsTakeUp y n exp eff → ∃ x ∈ r, x.nonce = n) ∧
  (∀ n o, (TEv.close n, o) ∈ h → ∃ x ∈ r, x.nonce = n)

theorem fenced_snoc {h : List (TEv × TOut)} {n : Nonce} (y : TEv × TOut) (hf : Fenced h n) :
    Fenced (h ++ [y]) n := by
  obtain ⟨h₁, h₂, rfl, hno⟩ := hf
  exact ⟨h₁, h₂ ++ [y], by simp, hno⟩

theorem targetInvF_snoc_other {r : List Rec} {h : List (TEv × TOut)} {e : TEv} {o : TOut}
    (hI : TargetInvF r h) (ho : ∀ eff st, o ≠ .fresh eff st)
    (hc : ∀ n, e = .close n → ∃ x ∈ r, x.nonce = n) : TargetInvF r (h ++ [(e, o)]) := by
  refine ⟨fun x hx => ?_, fun y hy n exp eff ht => ?_, fun n o' hm => ?_⟩
  · obtain ⟨htr, hj⟩ := hI.1 x hx
    refine ⟨htr, ?_⟩
    rcases hj with ⟨y, hy, ht⟩ | ⟨h1, h2, hf⟩
    · exact Or.inl ⟨y, List.mem_append_left _ hy, ht⟩
    · exact Or.inr ⟨h1, h2, fenced_snoc _ hf⟩
  · rcases List.mem_append.mp hy with hy | hy
    · exact hI.2.1 y hy n exp eff ht
    · rw [List.mem_singleton.mp hy] at ht
      exact absurd ht (not_takeUp_of_not_fresh ho n exp eff)
  · rcases List.mem_append.mp hm with hm | hm
    · exact hI.2.2 n o' hm
    · exact hc n (Prod.mk.inj (List.mem_singleton.mp hm)).1.symm

/-- A record's replay is acceptable: a true statement about an earlier
    take-up, or `notExecuted` for a fenced nonce. -/
theorem replay_ok_of_rec {r : List Rec} {h : List (TEv × TOut)} {x : Rec} {n : Nonce}
    (hI : TargetInvF r h) (hx : x ∈ r) (hn : x.nonce = n) :
    (∃ y ∈ h, ∃ exp eff, IsTakeUp y n exp eff ∧ Truthful eff x.stated) ∨
      (x.stated = .notExecuted ∧ Fenced h n) := by
  obtain ⟨htr, hj⟩ := hI.1 x hx
  rcases hj with ⟨y, hy, ht⟩ | ⟨hs, -, hf⟩
  · exact Or.inl ⟨y, hy, x.exp, x.effect, hn ▸ ht, htr⟩
  · exact Or.inr ⟨hs, hn ▸ hf⟩

theorem noTakeUp_of_lookup_none {r : List Rec} {h : List (TEv × TOut)} {n : Nonce}
    (hI : TargetInvF r h) (hl : lookup r n = none) : NoTakeUp h n := by
  intro y hy exp eff ht
  obtain ⟨x, hx, hn⟩ := hI.2.1 y hy n exp eff ht
  exact lookup_none hl x hx hn

theorem not_fenced_of_lookup_none {r : List Rec} {h : List (TEv × TOut)} {n : Nonce}
    (hI : TargetInvF r h) (hl : lookup r n = none) : ¬ Fenced h n := by
  rintro ⟨h₁, h₂, rfl, -⟩
  obtain ⟨x, hx, hn⟩ := hI.2.2 n (.replay .notExecuted) (by simp)
  exact lookup_none hl x hx hn

/-- **The implementation meets the attempt contract.** -/
theorem target_meets : target.Meets AttemptContract := by
  apply target.meets_of_inv AttemptContract TargetInvF
  · exact ⟨by simp [target], by simp, by simp⟩
  · intro r h e hI
    cases e with
    | call n exp t eff k =>
      simp only [target]
      split
      · split
        · exact targetInvF_snoc_other hI (by simp) (by simp)
        · rename_i hl
          refine ⟨fun x hx => ?_, fun y hy n' exp' eff' ht => ?_, fun n' o' hm => ?_⟩
          · rcases List.mem_append.mp hx with hx | hx
            · obtain ⟨htr, hj⟩ := hI.1 x hx
              refine ⟨htr, ?_⟩
              rcases hj with ⟨y, hy, ht⟩ | ⟨h1, h2, hf⟩
              · exact Or.inl ⟨y, List.mem_append_left _ hy, ht⟩
              · exact Or.inr ⟨h1, h2, fenced_snoc _ hf⟩
            · rw [List.mem_singleton.mp hx]
              exact ⟨truthful_ofEffect k eff, Or.inl ⟨_, List.mem_append_right _ (List.mem_singleton_self _),
                t, eff, k, _, rfl⟩⟩
          · rcases List.mem_append.mp hy with hy | hy
            · obtain ⟨x, hx, hn⟩ := hI.2.1 y hy n' exp' eff' ht
              exact ⟨x, List.mem_append_left _ hx, hn⟩
            · rw [List.mem_singleton.mp hy] at ht
              obtain ⟨_, _, _, _, hh⟩ := ht
              obtain ⟨hn, -⟩ := TEv.call.inj (Prod.mk.inj hh).1
              exact ⟨_, List.mem_append_right _ (List.mem_singleton_self _), hn⟩
          · rcases List.mem_append.mp hm with hm | hm
            · obtain ⟨x, hx, hn⟩ := hI.2.2 n' o' hm
              exact ⟨x, List.mem_append_left _ hx, hn⟩
            · cases (Prod.mk.inj (List.mem_singleton.mp hm)).1
      · exact targetInvF_snoc_other hI (by simp) (by simp)
    | readBack n =>
      simp only [target]
      split <;> exact targetInvF_snoc_other hI (by simp) (by simp)
    | reconcile n =>
      simp only [target]
      have hI' : TargetInvF r (h ++ [(.reconcile n, target.decide r (.reconcile n))]) :=
        targetInvF_snoc_other hI (by simp only [target]; split <;> simp) (by simp)
      refine ⟨fun x hx => ?_, fun y hy n' exp' eff' ht => ?_, fun n' o' hm => ?_⟩
      · obtain ⟨x0, hx0, rfl⟩ := List.mem_map.mp hx
        obtain ⟨htr, hj⟩ := hI'.1 x0 hx0
        split
        · refine ⟨truthful_ofEffect true x0.effect, ?_⟩
          rcases hj with hj | ⟨-, he, hf⟩
          · exact Or.inl hj
          · exact Or.inr ⟨by simp [he, ofEffect], he, hf⟩
        · exact ⟨htr, hj⟩
      · obtain ⟨x0, hx0, hn⟩ := hI'.2.1 y hy n' exp' eff' ht
        refine ⟨_, List.mem_map_of_mem hx0, ?_⟩
        split <;> exact hn
      · obtain ⟨x0, hx0, hn⟩ := hI'.2.2 n' o' hm
        refine ⟨_, List.mem_map_of_mem hx0, ?_⟩
        split <;> exact hn
    | close n =>
      simp only [target]
      split
      · rename_i x hl
        exact targetInvF_snoc_other hI (by simp)
          (fun n' he => by cases he; exact ⟨x, (lookup_some hl).1, (lookup_some hl).2⟩)
      · rename_i hl
        have hno := noTakeUp_of_lookup_none hI hl
        refine ⟨fun x hx => ?_, fun y hy n' exp' eff' ht => ?_, fun n' o' hm => ?_⟩
        · rcases List.mem_append.mp hx with hx | hx
          · obtain ⟨htr, hj⟩ := hI.1 x hx
            refine ⟨htr, ?_⟩
            rcases hj with ⟨y, hy, ht⟩ | ⟨h1, h2, hf⟩
            · exact Or.inl ⟨y, List.mem_append_left _ hy, ht⟩
            · exact Or.inr ⟨h1, h2, fenced_snoc _ hf⟩
          · rw [List.mem_singleton.mp hx]
            exact ⟨by simp [Truthful], Or.inr ⟨rfl, rfl, h, [], rfl, hno⟩⟩
        · rcases List.mem_append.mp hy with hy | hy
          · obtain ⟨x, hx, hn⟩ := hI.2.1 y hy n' exp' eff' ht
            exact ⟨x, List.mem_append_left _ hx, hn⟩
          · rw [List.mem_singleton.mp hy] at ht
            obtain ⟨_, _, _, _, hh⟩ := ht
            cases (Prod.mk.inj hh).1
        · rcases List.mem_append.mp hm with hm | hm
          · obtain ⟨x, hx, hn⟩ := hI.2.2 n' o' hm
            exact ⟨x, List.mem_append_left _ hx, hn⟩
          · cases (Prod.mk.inj (List.mem_singleton.mp hm)).1
            exact ⟨_, List.mem_append_right _ (List.mem_singleton_self _), rfl⟩
  · intro r h e hI
    cases e with
    | call n exp t eff k =>
      simp only [target]
      split
      · rename_i hlt
        split
        · rename_i x hl
          obtain ⟨hx, hn⟩ := lookup_some hl
          refine ⟨(fun _ _ h => by cases h), fun st hst => ?_, fun _ _ _ _ _ _ _ _ => ⟨_, rfl⟩⟩
          cases hst
          rcases replay_ok_of_rec hI hx hn with h1 | ⟨hs, hf⟩
          · exact Or.inl h1
          · exact Or.inr ⟨hs, Or.inl hf⟩
        · rename_i hl
          have hnone := lookup_none hl
          refine ⟨fun eff' st h => ?_, (fun _ h => by cases h), ?_⟩
          · cases h
            refine ⟨n, exp, t, k, rfl, hlt, truthful_ofEffect k eff, fun y hy exp' eff' ht => ?_,
              not_fenced_of_lookup_none hI hl⟩
            obtain ⟨x, hx, hn⟩ := hI.2.1 y hy n exp' eff' ht
            exact absurd hn (hnone x hx)
          · rintro n' exp' t' eff' k' he _ ⟨y, hy, exp'', eff'', ht, _⟩
            cases he
            obtain ⟨x, hx, hn⟩ := hI.2.1 y hy n exp'' eff'' ht
            exact absurd hn (hnone x hx)
      · rename_i hlt
        refine ⟨(fun _ _ h => by cases h), (fun _ h => by cases h), ?_⟩
        rintro n' exp' t' eff' k' he hlt' _
        cases he
        exact absurd hlt' hlt
    | readBack n =>
      simp only [target]
      split
      · rename_i x hl
        obtain ⟨hx, hn⟩ := lookup_some hl
        refine ⟨(fun _ _ h => by cases h), fun st hst => ?_, (fun _ _ _ _ _ h => by cases h)⟩
        cases hst
        rcases replay_ok_of_rec hI hx hn with h1 | ⟨hs, hf⟩
        · exact Or.inl h1
        · exact Or.inr ⟨hs, Or.inl hf⟩
      · exact ⟨(fun _ _ h => by cases h), (fun _ h => by cases h), (fun _ _ _ _ _ h => by cases h)⟩
    | reconcile n =>
      simp only [target]
      split
      · rename_i x hl
        obtain ⟨hx, hn⟩ := lookup_some hl
        obtain ⟨-, hj⟩ := hI.1 x hx
        refine ⟨(fun _ _ h => by cases h), fun st hst => ?_, (fun _ _ _ _ _ h => by cases h)⟩
        cases hst
        rcases hj with ⟨y, hy, ht⟩ | ⟨-, he, hf⟩
        · exact Or.inl ⟨y, hy, x.exp, x.effect, by rw [← hn]; exact ht, truthful_ofEffect true x.effect⟩
        · exact Or.inr ⟨by simp [he, ofEffect], Or.inl (hn ▸ hf)⟩
      · exact ⟨(fun _ _ h => by cases h), (fun _ h => by cases h), (fun _ _ _ _ _ h => by cases h)⟩
    | close n =>
      simp only [target]
      split
      · rename_i x hl
        obtain ⟨hx, hn⟩ := lookup_some hl
        refine ⟨(fun _ _ h => by cases h), fun st hst => ?_, (fun _ _ _ _ _ h => by cases h)⟩
        cases hst
        rcases replay_ok_of_rec hI hx hn with h1 | ⟨hs, hf⟩
        · exact Or.inl h1
        · exact Or.inr ⟨hs, Or.inl hf⟩
      · rename_i hl
        refine ⟨(fun _ _ h => by cases h), fun st hst => ?_, (fun _ _ _ _ _ h => by cases h)⟩
        cases hst
        exact Or.inr ⟨rfl, Or.inr ⟨n, rfl, noTakeUp_of_lookup_none hI hl⟩⟩

/-! ### (d) What the contract gives, for any target -/

/-- **The effect executes at most once per capability.** For any target meeting
    the attempt contract, no two take-ups in its behaviour are of the same
    capability (nonce and `exp`): the second would be inside the window of the
    first, which is still live. -/
theorem take_up_once {ST : Type} (T : Machine ST TEv TOut) (hT : T.Meets AttemptContract)
    (tr : List TEv) {pre mid post : List (TEv × TOut)} {x y : TEv × TOut} {n : Nonce} {exp : Time}
    {eff eff' : Bool} (htr : T.trace T.init tr = pre ++ x :: (mid ++ y :: post))
    (hx : IsTakeUp x n exp eff) (hy : IsTakeUp y n exp eff') : False := by
  have hok := AttemptContract.holds_at (hT tr) (pre := pre ++ x :: mid) (x := y) (post := post)
    (by rw [htr]; simp)
  obtain ⟨t, e, k, st, rfl⟩ := hy
  obtain ⟨n', exp', t', k', he, hlt, -, hlive, -⟩ := hok.1 eff' st rfl
  cases he
  have := hlive x (by simp) exp eff hx
  unfold Time at *; omega

/-- In a behaviour of a target meeting the contract, once a prefix has fenced
    `n`, no take-up of `n` occurs anywhere in it: none before the close (that is
    what fenced means), none after (clause 1). -/
theorem fenced_no_takeUp {ST : Type} (T : Machine ST TEv TOut) (hT : T.Meets AttemptContract)
    (tr : List TEv) {A B : List (TEv × TOut)} {n : Nonce}
    (htr : T.trace T.init tr = A ++ B) (hF : Fenced A n) :
    ∀ y ∈ T.trace T.init tr, ∀ exp eff, ¬ IsTakeUp y n exp eff := by
  obtain ⟨h₁, h₂, rfl, hno⟩ := hF
  intro y hy exp eff ht
  have hy' : y ∈ h₁ ++ (TEv.close n, TOut.replay .notExecuted) :: (h₂ ++ B) := by
    rw [htr] at hy; simpa using hy
  rcases List.mem_append.mp hy' with hy | hy
  · exact hno y hy exp eff ht
  · rcases List.mem_cons.mp hy with rfl | hy
    · obtain ⟨_, _, _, _, hh⟩ := ht
      cases (Prod.mk.inj hh).1
    · obtain ⟨m, post, hsplit⟩ := List.append_of_mem hy
      have htr' : T.trace T.init tr =
          (h₁ ++ (TEv.close n, TOut.replay .notExecuted) :: m) ++ y :: post := by
        rw [htr]; simp [hsplit]
      have hok := AttemptContract.holds_at (hT tr) htr'
      obtain ⟨t, e, k, st, rfl⟩ := ht
      obtain ⟨n', exp', t', k', he, -, -, -, hnf⟩ := hok.1 eff st rfl
      cases he
      exact hnf ⟨h₁, m, rfl, hno⟩

/-- **A fenced nonce is never taken up.** For any target meeting the attempt
    contract: once a close of `n` is answered `notExecuted` at a point with no
    earlier take-up of `n`, no later call under `n` is taken up. -/
theorem fence_holds {ST : Type} (T : Machine ST TEv TOut) (hT : T.Meets AttemptContract)
    (tr : List TEv) {pre post : List (TEv × TOut)} {n : Nonce}
    (htr : T.trace T.init tr = pre ++ (.close n, .replay .notExecuted) :: post)
    (hno : NoTakeUp pre n) : ∀ y ∈ post, ∀ exp eff, ¬ IsTakeUp y n exp eff := by
  intro y hy
  exact fenced_no_takeUp T hT tr (A := pre ++ [(.close n, .replay .notExecuted)]) (B := post)
    (by rw [htr]; simp) ⟨pre, [], rfl, hno⟩ y (by rw [htr]; simp [hy])

/-- Two distinct members of a list occur in one order or the other. -/
theorem mem_mem_split {α : Type} : ∀ {l : List α} {x y : α}, x ∈ l → y ∈ l → x ≠ y →
    (∃ a b c, l = a ++ x :: (b ++ y :: c)) ∨ (∃ a b c, l = a ++ y :: (b ++ x :: c))
  | [], _, _, hx, _, _ => absurd hx List.not_mem_nil
  | z :: l, x, y, hx, hy, hne => by
    rcases List.mem_cons.mp hx with hxz | hxl <;> rcases List.mem_cons.mp hy with hyz | hyl
    · exact absurd (hxz.trans hyz.symm) hne
    · obtain ⟨b, c, h⟩ := List.append_of_mem hyl
      exact Or.inl ⟨[], b, c, by rw [hxz, h]; rfl⟩
    · obtain ⟨b, c, h⟩ := List.append_of_mem hxl
      exact Or.inr ⟨[], b, c, by rw [hyz, h]; rfl⟩
    · rcases mem_mem_split hxl hyl hne with ⟨a, b, c, h⟩ | ⟨a, b, c, h⟩
      · exact Or.inl ⟨z :: a, b, c, by rw [h]; rfl⟩
      · exact Or.inr ⟨z :: a, b, c, by rw [h]; rfl⟩

/-- **A `notExecuted` is true of the nonce.** For any target meeting the
    attempt contract, with every call under `n` carrying one window `exp` (one
    capability per nonce): if the target states `notExecuted` about `n`, by any
    route (a take-up's answer, a replay, a read-back, a reconciliation, a close),
    then no take-up of `n` anywhere in its behaviour, before or after, has the
    effect. This is what the party holding a task relies on to release it. -/
theorem notExecuted_no_effect {ST : Type} (T : Machine ST TEv TOut) (hT : T.Meets AttemptContract)
    (tr : List TEv) {n : Nonce} {exp : Time}
    (hwin : ∀ exp' t eff k, TEv.call n exp' t eff k ∈ tr → exp' = exp)
    {x y : TEv × TOut} (hx : x ∈ T.trace T.init tr) (hxn : x.1.nonce = n)
    (hxs : x.2.stated? = some .notExecuted) (hy : y ∈ T.trace T.init tr) (exp' : Time) :
    ¬ IsTakeUp y n exp' true := by
  intro hty
  have hwinT : ∀ z ∈ T.trace T.init tr, ∀ expz eff, IsTakeUp z n expz eff → expz = exp := by
    intro z hz expz eff ⟨t, e, k, st, hz'⟩
    apply hwin expz t e k
    rw [← T.trace_fst T.init tr]
    exact List.mem_map.mpr ⟨z, hz, by rw [hz']⟩
  -- a take-up of `n` without the effect contradicts `y`
  have two : ∀ z ∈ T.trace T.init tr, ∀ expz, IsTakeUp z n expz false → False := by
    intro z hz expz htz
    have hne : z ≠ y := by
      rintro rfl
      obtain ⟨_, _, _, _, h1⟩ := htz
      obtain ⟨_, _, _, _, h2⟩ := hty
      rw [h1] at h2
      cases (Prod.mk.inj h2).2
    have hz' := hwinT z hz expz false htz
    have hy' := hwinT y hy exp' true hty
    subst hz' hy'
    rcases mem_mem_split hz hy hne with ⟨a, b, c, h⟩ | ⟨a, b, c, h⟩
    · exact take_up_once T hT tr h htz hty
    · exact take_up_once T hT tr h hty htz
  obtain ⟨pre, post, hsplit⟩ := List.append_of_mem hx
  have hok := AttemptContract.holds_at (hT tr) hsplit
  obtain ⟨h1, h2, -⟩ := hok
  obtain ⟨xe, xo⟩ := x
  cases xo with
  | fresh eff st =>
    simp only [TOut.stated?, Option.some.injEq] at hxs; subst hxs
    obtain ⟨n0, exp0, t, k, he, -, htru, -⟩ := h1 eff .notExecuted rfl
    simp only [Truthful] at htru; subst htru; subst he
    simp only [TEv.nonce] at hxn; subst hxn
    exact two _ hx exp0 ⟨t, false, k, .notExecuted, rfl⟩
  | replay st =>
    simp only [TOut.stated?, Option.some.injEq] at hxs; subst hxs
    rcases h2 .notExecuted rfl with ⟨z, hz, expz, eff, htz, htru⟩ | ⟨-, hf | ⟨n0, he, hno⟩⟩
    · simp only [Truthful] at htru; subst htru
      simp only at hxn; rw [hxn] at htz
      exact two z (by rw [hsplit]; exact List.mem_append_left _ hz) expz htz
    · simp only at hxn; rw [hxn] at hf
      exact fenced_no_takeUp T hT tr hsplit hf y hy exp' true hty
    · subst he
      simp only [TEv.nonce] at hxn; subst hxn
      exact fenced_no_takeUp T hT tr (A := pre ++ [(.close n0, .replay .notExecuted)]) (B := post)
        (by rw [hsplit]; simp) ⟨pre, [], rfl, hno⟩ y hy exp' true hty
  | refused => simp [TOut.stated?] at hxs

/-- **A retry is the same attempt, or refused.** For any target meeting the
    contract: a later call under a capability already taken up is not taken up
    again; it is answered with a replay, a true statement about an earlier
    take-up of the nonce, or refused, and inside the window it is a replay. -/
theorem retry_same_attempt {ST : Type} (T : Machine ST TEv TOut) (hT : T.Meets AttemptContract)
    (tr : List TEv) {pre post : List (TEv × TOut)} {x : TEv × TOut} {n : Nonce}
    {exp t : Time} {eff e' : Bool} {k : Bool} {o : TOut}
    (htr : T.trace T.init tr = pre ++ (.call n exp t e' k, o) :: post)
    (hx : x ∈ pre) (htu : IsTakeUp x n exp eff) :
    ((∃ st, o = .replay st ∧ ∃ y ∈ pre, ∃ exp' eff', IsTakeUp y n exp' eff' ∧ Truthful eff' st) ∨
      o = .refused) ∧
    (t < exp → ∃ st, o = .replay st) := by
  have hok := AttemptContract.holds_at (hT tr) htr
  obtain ⟨h1, h2, h3⟩ := hok
  refine ⟨?_, fun hlt => h3 n exp t e' k rfl hlt ⟨x, hx, exp, eff, htu, hlt⟩⟩
  cases o with
  | fresh f st =>
    obtain ⟨n', exp', t', k', he, hlt, -, hlive, -⟩ := h1 f st rfl
    cases he
    have := hlive x hx exp eff htu
    exact absurd (Int.lt_of_lt_of_le hlt this) (Int.lt_irrefl _)
  | replay st =>
    rcases h2 st rfl with h | ⟨-, hf | ⟨n', he, -⟩⟩
    · exact Or.inl ⟨st, rfl, h⟩
    · exact absurd htu (fenced_no_takeUp T hT tr htr hf x (by rw [htr]; exact List.mem_append_left _ hx)
        exp eff)
    · cases he
  | refused => exact Or.inr rfl

/-! ## The world: target, store and gate -/

/-- A continuation: a downstream action, which may consume the success it
    builds on. -/
structure Cont where
  name     : String
  consumes : Bool
deriving Repr, DecidableEq

/-- The world's events, chosen by the environment. `attempt`: the agent calls
    the target for task `u` under the capability with nonce `n`; whether the
    effect happens, whether the target knows, and whether its answer is
    `delivered` to the store are the environment's. `readBack`, `reconcile`:
    as for the target, with delivery. `post`: a party posts a fact, signed as
    its issuer. `cont`: continuation `k` on task `u`. -/
inductive Ev
  | attempt (u : TaskId) (n : Nonce) (exp t : Time) (effect known delivered : Bool)
  | readBack (n : Nonce) (delivered : Bool)
  | reconcile (n : Nonce) (delivered : Bool)
  | post (f : OFact)
  | cont (k : Cont) (u : TaskId)
deriving Repr

structure WState (ST : Type) where
  tgt      : ST
  store    : Store (String × Stmt) Stmt
  attempts : List (TaskId × Nonce)

/-- The world's decision: the gate's (or the store's) verdict, the target's
    answer if the event reached it, and the fact consumed if any. -/
structure WOut where
  ok       : Bool
  answer   : Option TOut := none
  consumed : Option (String × Stmt) := none
deriving Repr, DecidableEq

section World

variable {ST : Type} (P : String) (T : Machine ST TEv TOut)

/-- Standing: only the performer states outcomes. -/
def std : Standing Stmt := fun iss _ => decide (iss = P)

/-- A completed statement is linear (a continuation may consume it); the rest
    are persistent. -/
def kindOf : Outcome → Kind
  | .completed => .linear
  | _ => .persistent

/-- The fact the target's answer becomes. -/
def answerFact (n : Nonce) : TOut → Option OFact
  | .fresh _ st => some ⟨(P, ⟨n, st⟩), P, kindOf st, ⟨n, st⟩⟩
  | .replay st => some ⟨(P, ⟨n, st⟩), P, kindOf st, ⟨n, st⟩⟩
  | .refused => none

/-- The performer's statement that attempt `n` had outcome `o` is in the store. -/
def Established (s : WState ST) (n : Nonce) (o : Outcome) : Prop :=
  ∃ f ∈ s.store.facts, f.issuer = P ∧ f.payload = ⟨n, o⟩

instance (s : WState ST) (n : Nonce) (o : Outcome) : Decidable (Established P s n o) := by
  unfold Established; exact inferInstance

/-- The gate's rule for an attempt: the nonce is not another task's; and it is
    a retry of an attempt already made, or every earlier attempt of the task is
    closed by the performer's `notExecuted`. -/
def AttemptOk (s : WState ST) (u : TaskId) (n : Nonce) : Prop :=
  (∀ p ∈ s.attempts, p.2 = n → p.1 = u) ∧
  ((u, n) ∈ s.attempts ∨ ∀ p ∈ s.attempts, p.1 = u → Established P s p.2 .notExecuted)

instance (s : WState ST) (u : TaskId) (n : Nonce) : Decidable (AttemptOk P s u n) := by
  unfold AttemptOk; exact inferInstance

/-- A success continuation `k` on task `u` may build on: the performer's
    `completed` for an attempt of `u`, and, if `k` consumes, not yet consumed. -/
def SuccessFor (s : WState ST) (k : Cont) (u : TaskId) (f : OFact) : Prop :=
  f.issuer = P ∧ f.payload.outcome = .completed ∧ (u, f.payload.nonce) ∈ s.attempts ∧
  (k.consumes = true → s.store.Consumable f.id)

instance (s : WState ST) (k : Cont) (u : TaskId) (f : OFact) :
    Decidable (SuccessFor P s k u f) := by
  unfold SuccessFor; exact inferInstance

def pick (s : WState ST) (k : Cont) (u : TaskId) : Option OFact :=
  s.store.facts.find? (fun f => decide (SuccessFor P s k u f))

/-- Deliver the target's answer to the store, if the environment delivers it. -/
def deliver (s : WState ST) (n : Nonce) (o : TOut) (d : Bool) : Store (String × Stmt) Stmt :=
  match d, answerFact P n o with
  | true, some f => (store (std P)).update s.store (.issue f)
  | _, _ => s.store

/-- **The world as one machine.** The decision is pure; the update applies the
    target's step, the delivery, the gate's record and the consumption in one
    step. -/
def world : Machine (WState ST) Ev WOut where
  init := ⟨T.init, (store (std P)).init, []⟩
  decide := fun s e => match e with
    | .attempt u n exp t eff k _ =>
      if AttemptOk P s u n then ⟨true, some (T.decide s.tgt (.call n exp t eff k)), none⟩
      else ⟨false, none, none⟩
    | .readBack n _ => ⟨true, some (T.decide s.tgt (.readBack n)), none⟩
    | .reconcile n _ => ⟨true, some (T.decide s.tgt (.reconcile n)), none⟩
    | .post f => ⟨(store (std P)).decide s.store (.issue f), none, none⟩
    | .cont k u => match pick P s k u with
      | some f => ⟨true, none, if k.consumes then some f.id else none⟩
      | none => ⟨false, none, none⟩
  update := fun s e => match e with
    | .attempt u n exp t eff k d =>
      if AttemptOk P s u n then
        ⟨T.update s.tgt (.call n exp t eff k),
         deliver P s n (T.decide s.tgt (.call n exp t eff k)) d,
         s.attempts ++ [(u, n)]⟩
      else s
    | .readBack n d => ⟨T.update s.tgt (.readBack n), deliver P s n (T.decide s.tgt (.readBack n)) d,
        s.attempts⟩
    | .reconcile n d => ⟨T.update s.tgt (.reconcile n),
        deliver P s n (T.decide s.tgt (.reconcile n)) d, s.attempts⟩
    | .post f => { s with store := (store (std P)).update s.store (.issue f) }
    | .cont k u => match pick P s k u with
      | some f => if k.consumes then { s with store := (store (std P)).update s.store (.consume f.id) }
                  else s
      | none => s

/-! ### Lemmas -/

theorem answerFact_some {n : Nonce} {o : TOut} {f : OFact} (h : answerFact P n o = some f) :
    f.issuer = P ∧ f.payload.nonce = n ∧ o.stated? = some f.payload.outcome := by
  cases o <;> simp [answerFact] at h <;> (subst h; simp [TOut.stated?])

theorem pick_some {s : WState ST} {k : Cont} {u : TaskId} {f : OFact} (h : pick P s k u = some f) :
    f ∈ s.store.facts ∧ SuccessFor P s k u f :=
  ⟨List.mem_of_find?_eq_some h, by simpa using List.find?_some h⟩

theorem pick_none {s : WState ST} {k : Cont} {u : TaskId} (h : pick P s k u = none) :
    ∀ f ∈ s.store.facts, ¬ SuccessFor P s k u f := by
  intro f hf hs
  have := List.find?_eq_none.mp h f hf
  simp [hs] at this

/-- Every change the world makes to the store is a step of the store. -/
theorem store_step (s : WState ST) (e : Ev) :
    ((world P T).update s e).store = s.store ∨
    (∃ f, ((world P T).update s e).store = (store (std P)).update s.store (.issue f)) ∨
    (∃ i, ((world P T).update s e).store = (store (std P)).update s.store (.consume i)) := by
  have hdel : ∀ n o d, deliver P s n o d = s.store ∨
      ∃ f, deliver P s n o d = (store (std P)).update s.store (.issue f) := by
    intro n o d
    unfold deliver; split
    · exact Or.inr ⟨_, rfl⟩
    · exact Or.inl rfl
  cases e with
  | attempt u n exp t eff k d =>
    simp only [world]
    split
    · rcases hdel n (T.decide s.tgt (.call n exp t eff k)) d with h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
    · exact Or.inl rfl
  | readBack n d =>
    rcases hdel n (T.decide s.tgt (.readBack n)) d with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
  | reconcile n d =>
    rcases hdel n (T.decide s.tgt (.reconcile n)) d with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
  | post f => exact Or.inr (Or.inl ⟨f, rfl⟩)
  | cont k u =>
    simp only [world]
    split
    · split
      · exact Or.inr (Or.inr ⟨_, rfl⟩)
      · exact Or.inl rfl
    · exact Or.inl rfl

/-! ### (e) Conservation along every run -/

theorem world_store_inv : (world P T).Invariant (fun s => s.store.WF (std P)) := by
  intro s e hw
  rcases store_step P T s e with h | ⟨f, h⟩ | ⟨i, h⟩ <;> rw [h]
  · exact hw
  · exact store_inv (std P) _ _ hw
  · exact store_inv (std P) _ _ hw

/-- **(e) Conservation.** Along every run of the world, the linear facts issued
    are those available plus those consumed. -/
theorem world_conservation (tr : List Ev) :
    let s := ((world P T).run (world P T).init tr).store
    s.linear.length = s.available.length + s.spent.length :=
  conservation ((world P T).run_inv (world_store_inv P T) (wf_init (std P)) tr)

/-! ### (a), (b) Continuations and holds -/

/-- The continuation's verdict, at one step: it fires only on a success. -/
theorem cont_ok {s : WState ST} {k : Cont} {u : TaskId}
    (h : ((world P T).decide s (.cont k u)).ok = true) :
    ∃ f ∈ s.store.facts, SuccessFor P s k u f := by
  simp only [world] at h
  split at h
  · rename_i f hp; exact ⟨f, pick_some P hp⟩
  · cases h

/-- **(a) A continuation only after an established success.** At any point of
    any trace where continuation `k` on task `u` is accepted, the store already
    held the performer's `completed` for an attempt of `u`. -/
theorem cont_after_success (tr : List Ev) {pre post : List (Ev × WOut)} {k : Cont} {u : TaskId}
    {o : WOut} (htr : (world P T).trace (world P T).init tr = pre ++ (.cont k u, o) :: post)
    (hok : o.ok = true) :
    let s := (world P T).run (world P T).init (pre.map (·.1))
    ∃ n, (u, n) ∈ s.attempts ∧ Established P s n .completed := by
  have ho := (world P T).trace_at _ tr pre _ post htr
  simp only at ho
  rw [ho] at hok
  obtain ⟨f, hf, hiss, hout, hatt, -⟩ := cont_ok P T hok
  exact ⟨f.payload.nonce, hatt, f, hf, hiss, by rw [← hout]⟩

/-- **(b) Held while unknown.** With no `completed` from the performer for any
    attempt of `u`, every continuation on `u` is refused. -/
theorem held_blocks {s : WState ST} {u : TaskId}
    (hno : ¬ ∃ n, (u, n) ∈ s.attempts ∧ Established P s n .completed) (k : Cont) :
    ((world P T).decide s (.cont k u)).ok = false := by
  cases h : ((world P T).decide s (.cont k u)).ok
  · rfl
  · obtain ⟨f, hf, hiss, hout, hatt, -⟩ := cont_ok P T h
    exact absurd ⟨f.payload.nonce, hatt, f, hf, hiss, by rw [← hout]⟩ hno

/-- **(b) A new attempt is held.** While an earlier attempt of task `u` is not
    closed by the performer's `notExecuted`, an attempt under a new nonce is
    refused and does not reach the target. -/
theorem fresh_attempt_held {s : WState ST} {u : TaskId} {n n' : Nonce}
    (hprev : (u, n') ∈ s.attempts) (hopen : ¬ Established P s n' .notExecuted)
    (hnew : (u, n) ∉ s.attempts) (exp t : Time) (eff k d : Bool) :
    (world P T).decide s (.attempt u n exp t eff k d) = ⟨false, none, none⟩ ∧
    (world P T).update s (.attempt u n exp t eff k d) = s := by
  have : ¬ AttemptOk P s u n := by
    rintro ⟨-, h | h⟩
    · exact hnew h
    · exact hopen (h _ hprev rfl)
  simp [world, this]

/-- **(b) A hold is released only by the performer.** If the performer's
    statement of an outcome for `n` becomes established in a step, the step was
    the target's answer (an attempt, a read-back, a reconciliation) or a post
    signed by the performer. -/
theorem release_by_performer {s : WState ST} {e : Ev} {n : Nonce} {o : Outcome}
    (hbefore : ¬ Established P s n o) (hafter : Established P ((world P T).update s e) n o) :
    (∃ u exp t eff k d, e = .attempt u n exp t eff k d) ∨ (∃ d, e = .readBack n d) ∨
      (∃ d, e = .reconcile n d) ∨ (∃ f, e = .post f ∧ f.issuer = P) := by
  obtain ⟨f, hf, hiss, hpay⟩ := hafter
  have hnew : f ∉ s.store.facts := fun h => hbefore ⟨f, h, hiss, hpay⟩
  have hdel : ∀ n' o' d, f ∈ (deliver P s n' o' d).facts → f ∈ s.store.facts ∨ n' = n := by
    intro n' o' d hm
    unfold deliver at hm
    split at hm
    · rename_i f' hfa
      rcases mem_issue hm with hm | hm
      · exact Or.inl hm
      · right
        have := (answerFact_some P hfa).2.1
        rw [← hm, hpay] at this; exact this.symm
    · exact Or.inl hm
  cases e with
  | attempt u n' exp t eff k d =>
    simp only [world] at hf
    split at hf
    · rcases hdel _ _ _ hf with h | rfl
      · exact absurd h hnew
      · exact Or.inl ⟨u, exp, t, eff, k, d, rfl⟩
    · exact absurd hf hnew
  | readBack n' d =>
    rcases hdel _ _ _ hf with h | rfl
    · exact absurd h hnew
    · exact Or.inr (Or.inl ⟨d, rfl⟩)
  | reconcile n' d =>
    rcases hdel _ _ _ hf with h | rfl
    · exact absurd h hnew
    · exact Or.inr (Or.inr (Or.inl ⟨d, rfl⟩))
  | post g =>
    simp only [world] at hf
    rcases mem_issue hf with h | h
    · exact absurd h hnew
    · exact Or.inr (Or.inr (Or.inr ⟨g, rfl, h ▸ hiss⟩))
  | cont k u =>
    simp only [world] at hf
    split at hf
    · split at hf
      · rw [facts_consume] at hf
        exact absurd hf hnew
      · exact absurd hf hnew
    · exact absurd hf hnew

/-! ### (c) One consumer per linear success -/

/-- The fact ids consumed along a behaviour of the world. -/
def consumedW (h : List (Ev × WOut)) : List (String × Stmt) := h.filterMap (·.2.consumed)

/-- **(c) No two continuations consume one linear success.** Over any trace,
    the facts consumed by continuations are distinct. -/
theorem consume_once_world (tr : List Ev) :
    (consumedW ((world P T).trace (world P T).init tr)).Nodup := by
  have := (world P T).induction₀ (fun _ _ => True)
    (fun s h => s.store.WF (std P) ∧ s.store.spent = consumedW h)
    (fun s h e _ ⟨hw, hsp⟩ => by
      refine ⟨world_store_inv P T s e hw, ?_⟩
      simp only [consumedW, List.filterMap_append, List.filterMap_cons, List.filterMap_nil]
      rw [← consumedW, ← hsp]
      have hdel : ∀ n o d, (deliver P s n o d).spent = s.store.spent := by
        intro n o d; unfold deliver; split
        · rw [update_spent]; simp
        · rfl
      cases e with
      | attempt u n exp t eff k d =>
        simp only [world]; split
        · simp [hdel]
        · simp
      | readBack n d => simp [world, hdel]
      | reconcile n d => simp [world, hdel]
      | post f => simp [world, update_spent]
      | cont k u =>
        simp only [world]
        split
        · rename_i f hp
          obtain ⟨-, -, -, -, hc⟩ := pick_some P hp
          split
          · rename_i hk
            rw [update_spent]
            have : (store (std P)).decide s.store (.consume f.id) = true := decide_eq_true (hc hk)
            simp [this]
          · simp
        · simp)
    (s := (world P T).init) ⟨wf_init (std P), rfl⟩ (Machine.admitted_true [] tr)
  rw [← this.2]; exact this.1.2.1

/-! ### (a), (d) The target inside the world -/

/-- The target's events and answers within a world behaviour. -/
def toT : Ev × WOut → Option (TEv × TOut)
  | (.attempt _ n exp t eff k _, ⟨_, some o, _⟩) => some (.call n exp t eff k, o)
  | (.readBack n _, ⟨_, some o, _⟩) => some (.readBack n, o)
  | (.reconcile n _, ⟨_, some o, _⟩) => some (.reconcile n, o)
  | _ => none

/-- The world's invariant for the target: its state is a run of the target on
    the events forwarded so far, whose trace is the forwarded events with their
    answers; and, with no forged posts, every fact from the performer in the
    store states what one of those answers stated. -/
def TgtInv (s : WState ST) (h : List (Ev × WOut)) : Prop :=
  s.tgt = T.run T.init ((h.filterMap toT).map (·.1)) ∧
  h.filterMap toT = T.trace T.init ((h.filterMap toT).map (·.1)) ∧
  ∀ f ∈ s.store.facts, f.issuer = P →
    ∃ x ∈ h.filterMap toT, x.1.nonce = f.payload.nonce ∧ x.2.stated? = some f.payload.outcome

/-- No post is signed as the performer. -/
def NoForgery (e : Ev) : Prop := ∀ f, e = .post f → f.issuer ≠ P

theorem tgtInv_step (s : WState ST) (h : List (Ev × WOut)) (e : Ev)
    (hA : NoForgery P e) (hI : TgtInv P T s h) :
    TgtInv P T ((world P T).update s e) (h ++ [(e, (world P T).decide s e)]) := by
  obtain ⟨hrun, htr, hprov⟩ := hI
  -- a step forwarding `te` to the target, with answer delivered or not
  have fwd : ∀ (te : TEv) (d : Bool) (atts : List (TaskId × Nonce)),
      (h ++ [(e, (world P T).decide s e)]).filterMap toT = h.filterMap toT ++ [(te, T.decide s.tgt te)] →
      ((world P T).update s e) = ⟨T.update s.tgt te, deliver P s te.nonce (T.decide s.tgt te) d, atts⟩ →
      TgtInv P T ((world P T).update s e) (h ++ [(e, (world P T).decide s e)]) := by
    intro te d atts hfm hup
    rw [hup]; unfold TgtInv; rw [hfm]
    have hmap : ((h.filterMap toT ++ [(te, T.decide s.tgt te)]).map (·.1)) =
        (h.filterMap toT).map (·.1) ++ [te] := by simp
    refine ⟨?_, ?_, ?_⟩
    · rw [hmap, Machine.run_append, ← hrun]; rfl
    · rw [hmap, Machine.trace_snoc, ← htr, ← hrun]
    · intro f hf hiss
      unfold deliver at hf
      split at hf
      · rename_i f' hfa
        rcases mem_issue hf with hf | hf
        · obtain ⟨x, hx, h1, h2⟩ := hprov f hf hiss
          exact ⟨x, List.mem_append_left _ hx, h1, h2⟩
        · subst hf
          obtain ⟨-, h1, h2⟩ := answerFact_some P hfa
          exact ⟨(te, T.decide s.tgt te), List.mem_append_right _ (List.mem_singleton_self _), h1.symm, h2⟩
      · obtain ⟨x, hx, h1, h2⟩ := hprov f hf hiss
        exact ⟨x, List.mem_append_left _ hx, h1, h2⟩
  -- a step not reaching the target, with the store's facts from the performer unchanged
  have stay : ((h ++ [(e, (world P T).decide s e)]).filterMap toT = h.filterMap toT) →
      ((world P T).update s e).tgt = s.tgt →
      (∀ f ∈ ((world P T).update s e).store.facts, f.issuer = P → f ∈ s.store.facts) →
      TgtInv P T ((world P T).update s e) (h ++ [(e, (world P T).decide s e)]) := by
    intro hfm ht hf
    unfold TgtInv; rw [hfm, ht]
    exact ⟨hrun, htr, fun f hf' hiss => hprov f (hf f hf' hiss) hiss⟩
  cases e with
  | attempt u n exp t eff k d =>
    by_cases hok : AttemptOk P s u n
    · exact fwd (.call n exp t eff k) d _ (by simp [world, hok, toT])
        (by simp only [world, if_pos hok]; rfl)
    · exact stay (by simp [world, hok, toT]) (by simp [world, hok])
        (fun f hf _ => by simpa [world, hok] using hf)
  | readBack n d => exact fwd (.readBack n) d s.attempts (by simp [world, toT]) rfl
  | reconcile n d => exact fwd (.reconcile n) d s.attempts (by simp [world, toT]) rfl
  | post g =>
    refine stay (by simp [world, toT]) rfl (fun f hf hiss => ?_)
    simp only [world] at hf
    rcases mem_issue hf with hf | hf
    · exact hf
    · exact absurd (hf ▸ hiss) (hA g rfl)
  | cont k u =>
    refine stay ?_ ?_ ?_
    · simp only [world]; split <;> simp [toT]
    · simp only [world]; split
      · split <;> rfl
      · rfl
    · intro f hf _
      simp only [world] at hf
      split at hf
      · split at hf
        · rw [facts_consume] at hf; exact hf
        · exact hf
      · exact hf

theorem tgtInv_run (tr : List Ev) (hA : ∀ e ∈ tr, NoForgery P e) :
    TgtInv P T ((world P T).run (world P T).init tr) ((world P T).trace (world P T).init tr) :=
  (world P T).induction₀ (fun _ e => NoForgery P e) (TgtInv P T)
    (fun s h e hA hI => tgtInv_step P T s h e hA hI)
    (s := (world P T).init) ⟨rfl, rfl, fun f hf => by simp [world, store] at hf⟩
    (Machine.admitted_of_forall [] tr hA)

/-- **(d) In the world, the target is a run of the target.** Whatever the
    environment does, the target's events and answers within a world trace are
    a trace of the target from its initial state; so `take_up_once` and
    `retry_same_attempt` apply to every world. -/
theorem world_target_trace (tr : List Ev) :
    let h := (world P T).trace (world P T).init tr
    h.filterMap toT = T.trace T.init ((h.filterMap toT).map (·.1)) := by
  have := (world P T).induction₀ (fun _ _ => True)
    (fun s h => s.tgt = T.run T.init ((h.filterMap toT).map (·.1)) ∧
      h.filterMap toT = T.trace T.init ((h.filterMap toT).map (·.1)))
    (fun s h e _ ⟨hrun, htr⟩ => by
      have key : ∀ (te : TEv),
          (h ++ [(e, (world P T).decide s e)]).filterMap toT = h.filterMap toT ++ [(te, T.decide s.tgt te)] →
          ((world P T).update s e).tgt = T.update s.tgt te →
          ((world P T).update s e).tgt = T.run T.init (((h ++ [(e, (world P T).decide s e)]).filterMap toT).map (·.1)) ∧
          (h ++ [(e, (world P T).decide s e)]).filterMap toT =
            T.trace T.init (((h ++ [(e, (world P T).decide s e)]).filterMap toT).map (·.1)) := by
        intro te hfm ht
        rw [hfm, ht]
        have hmap : ((h.filterMap toT ++ [(te, T.decide s.tgt te)]).map (·.1)) =
            (h.filterMap toT).map (·.1) ++ [te] := by simp
        refine ⟨?_, ?_⟩
        · rw [hmap, Machine.run_append, ← hrun]; rfl
        · rw [hmap, Machine.trace_snoc, ← htr, ← hrun]
      have stay : (h ++ [(e, (world P T).decide s e)]).filterMap toT = h.filterMap toT →
          ((world P T).update s e).tgt = s.tgt →
          ((world P T).update s e).tgt = T.run T.init (((h ++ [(e, (world P T).decide s e)]).filterMap toT).map (·.1)) ∧
          (h ++ [(e, (world P T).decide s e)]).filterMap toT =
            T.trace T.init (((h ++ [(e, (world P T).decide s e)]).filterMap toT).map (·.1)) := by
        intro hfm ht; rw [hfm, ht]; exact ⟨hrun, htr⟩
      cases e with
      | attempt u n exp t eff k d =>
        by_cases hok : AttemptOk P s u n
        · exact key (.call n exp t eff k) (by simp [world, hok, toT]) (by simp [world, hok])
        · exact stay (by simp [world, hok, toT]) (by simp [world, hok])
      | readBack n d => exact key (.readBack n) (by simp [world, toT]) rfl
      | reconcile n d => exact key (.reconcile n) (by simp [world, toT]) rfl
      | post g => exact stay (by simp [world, toT]) rfl
      | cont k u =>
        refine stay ?_ ?_
        · simp only [world]; split <;> simp [toT]
        · simp only [world]; split
          · split <;> rfl
          · rfl)
    (s := (world P T).init) ⟨rfl, rfl⟩ (Machine.admitted_true [] tr)
  exact this.2

/-- **(d) In any world, the effect executes at most once per capability**, for
    a target meeting its attempt contract: among the target's events and
    answers in a world trace, no two take-ups of one capability. -/
theorem world_take_up_once (hT : T.Meets AttemptContract) (tr : List Ev)
    {pre mid post : List (TEv × TOut)} {x y : TEv × TOut} {n : Nonce} {exp : Time} {eff eff' : Bool}
    (hL : ((world P T).trace (world P T).init tr).filterMap toT = pre ++ x :: (mid ++ y :: post))
    (hx : IsTakeUp x n exp eff) (hy : IsTakeUp y n exp eff') : False := by
  have h := world_target_trace P T tr
  simp only at h
  rw [hL] at h
  exact take_up_once T hT _ h.symm hx hy

/-- **(a) A continuation only after the effect.** With a target meeting its
    attempt contract and nobody signing as the performer: at any point of any
    trace where continuation `k` on task `u` is accepted, the target had
    already taken up an attempt of `u` and its effect had happened. -/
theorem cont_after_execution (hT : T.Meets AttemptContract) (tr : List Ev)
    (hA : ∀ e ∈ tr, NoForgery P e) {pre post : List (Ev × WOut)} {k : Cont} {u : TaskId}
    {o : WOut} (htr : (world P T).trace (world P T).init tr = pre ++ (.cont k u, o) :: post)
    (hok : o.ok = true) :
    ∃ n, (u, n) ∈ ((world P T).run (world P T).init (pre.map (·.1))).attempts ∧
      ∃ y ∈ T.trace T.init ((pre.filterMap toT).map (·.1)), ∃ exp, IsTakeUp y n exp true := by
  obtain ⟨n, hatt, f, hf, hiss, hpay⟩ := cont_after_success P T tr htr hok
  refine ⟨n, hatt, ?_⟩
  -- the prefix of the trace is the trace of the prefix of the events
  have hpre : (world P T).trace (world P T).init (pre.map (·.1)) = pre := by
    have h1 := (world P T).trace_fst (world P T).init tr
    rw [htr] at h1
    have h2 : tr = pre.map (·.1) ++ ((Ev.cont k u, o) :: post).map (·.1) := by
      rw [← h1]; simp
    have h3 := (world P T).trace_append (world P T).init (pre.map (·.1)) (((Ev.cont k u, o) :: post).map (·.1))
    rw [← h2, htr] at h3
    have hlen : ((world P T).trace (world P T).init (pre.map (·.1))).length = pre.length := by
      have := congrArg List.length ((world P T).trace_fst (world P T).init (pre.map (·.1)))
      simpa using this
    exact (List.append_inj h3.symm hlen).1
  have hA' : ∀ e ∈ pre.map (·.1), NoForgery P e := by
    intro e he; apply hA; rw [← (world P T).trace_fst (world P T).init tr, htr]; simp_all
  obtain ⟨-, htrT, hprov⟩ := tgtInv_run P T (pre.map (·.1)) hA'
  rw [hpre] at htrT hprov
  obtain ⟨x, hx, hn, hst⟩ := hprov f hf hiss
  rw [hpay] at hn hst
  simp only at hn hst
  generalize hL : pre.filterMap toT = L at htrT hx
  obtain ⟨l₁, l₂, hsplit⟩ := List.append_of_mem hx
  have hc := AttemptContract.holds_at (hT _) (htrT.symm.trans hsplit)
  obtain ⟨h1, h2, -⟩ := hc
  obtain ⟨te, xo⟩ := x
  cases xo with
  | fresh eff st =>
    simp only [TOut.stated?, Option.some.injEq] at hst; subst hst
    obtain ⟨n', exp, t, k', he, -, htru, -⟩ := h1 eff .completed rfl
    simp only [Truthful] at htru; subst htru
    subst he
    simp only [TEv.nonce] at hn; subst hn
    exact ⟨_, htrT ▸ hx, exp, t, true, k', .completed, rfl⟩
  | replay st =>
    simp only [TOut.stated?, Option.some.injEq] at hst; subst hst
    obtain ⟨y, hy, exp, eff, hty, htru⟩ := (h2 .completed rfl).resolve_right (fun h => by cases h.1)
    simp only [Truthful] at htru; subst htru
    simp only at hn
    rw [hn] at hty
    refine ⟨y, ?_, exp, hty⟩
    rw [← htrT, hsplit]; exact List.mem_append_left _ hy
  | refused => simp [TOut.stated?] at hst

end World

end AgentActivity.Continuation
