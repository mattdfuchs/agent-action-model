import AgentActivity.Machine
import AgentActivity.Verifier

/-!
# The bank's verifier as a machine

**In brief.** The bank's verifier as a machine (`Verifier.machine`); its runs
and accepted attempts are `Verifier.run` and `Verifier.allowed` (`machine_run`,
`machine_accepted`), so every theorem of `Verifier.lean` holds of the machine,
statements unchanged. `allowed_once_by_induction` re-derives `allowed_once`,
same statement, through the induction lemma, with `Chronological` as an
admission.

`Verifier.lean` defines the bank's check with its own `step`, `allowed` and
`run`. Here the same verifier is a `Runtime.Machine`: the state is the pruned
list of used nonces, the event is an attempt (call, capability, time), the
decision is `Allows` on the pruned state, and the update prunes and, on
allowing, records the nonce with its `exp`. The decision reads the state and
writes nothing; recording the nonce in the same step is the bank's atomicity,
its part of the runtime contract.

* `machine_decide`, `machine_update`: the machine's decision and update are the
  two halves of `Verifier.step`.
* `machine_run`, `machine_accepted`: its runs and accepted events are
  `Verifier.run` and `Verifier.allowed`, so every theorem of `Verifier.lean`
  is a theorem about the machine, statements unchanged.
* `allowed_once_by_induction`: `Verifier.allowed_once`, with exactly its
  statement, re-derived through the generic induction lemma
  (`Machine.induction₀`): the environment assumption (the bank's clock does not
  run backwards, `Chronological`) becomes an admission predicate, and the
  invariant is over the state and the history of decisions.
-/

namespace AgentActivity.Protocol

open AgentActivity.Capability
open AgentActivity.Runtime

/-- The bank's verifier as a machine, from the state `st`. -/
def Verifier.machine (v : Verifier) (st : Used := []) : Machine Used BankAttempt Bool where
  init := st
  decide := fun s a => decide (v.Allows (prune a.t s) a.call a.cap a.t)
  update s a := (v.step s a.call a.cap a.t).2

theorem Verifier.machine_decide (v : Verifier) (st s : Used) (a : BankAttempt) :
    (v.machine st).decide s a = (v.step s a.call a.cap a.t).1 := by
  simp only [Verifier.machine, Verifier.step]; split <;> simp_all

theorem Verifier.machine_update (v : Verifier) (st s : Used) (a : BankAttempt) :
    (v.machine st).update s a = (v.step s a.call a.cap a.t).2 := rfl

/-- The machine's runs are the verifier's. -/
theorem Verifier.machine_run (v : Verifier) (st : Used) :
    ∀ (s : Used) (tr : List BankAttempt), (v.machine st).run s tr = v.run s tr
  | _, [] => rfl
  | _, _ :: as => v.machine_run st _ as

/-- The attempts the machine accepts are those the verifier allows. -/
theorem Verifier.machine_accepted (v : Verifier) (st : Used) :
    ∀ (s : Used) (tr : List BankAttempt), (v.machine st).accepted s tr = v.allowed s tr
  | _, [] => rfl
  | s, a :: as => by
    have ih := v.machine_accepted st ((v.step s a.call a.cap a.t).2) as
    simp only [Machine.accepted, Machine.trace] at ih ⊢
    rw [Verifier.machine_decide, Verifier.machine_update]
    simp only [Verifier.allowed]
    split <;> simp_all

/-- The bank's clock as an admission: each attempt is no earlier than any
    before it. -/
def ClockAdmits (pre : List BankAttempt) (a : BankAttempt) : Prop := ∀ y ∈ pre, y.t ≤ a.t

theorem chronological_admitted :
    ∀ (h tr : List BankAttempt), Chronological tr → (∀ x ∈ h, ∀ y ∈ tr, x.t ≤ y.t) →
      Machine.AdmittedFrom ClockAdmits h tr
  | _, [], _, _ => trivial
  | h, a :: as, hc, hh => by
    obtain ⟨hle, has⟩ := List.pairwise_cons.mp hc
    refine ⟨fun y hy => hh y hy a List.mem_cons_self, chronological_admitted _ as has ?_⟩
    intro x hx y hy
    rcases List.mem_append.mp hx with hx | hx
    · exact hh x hx y (List.mem_cons_of_mem _ hy)
    · rw [List.mem_singleton.mp hx]; exact hle y hy

/-- The invariant behind single use: the allowed capabilities so far are
    distinct, and each one's entry is still in the state, or the clock has
    passed its `exp`. -/
def OnceInv (s : Used) (h : List (BankAttempt × Bool)) : Prop :=
  (((h.filter (·.2)).map (·.1)).map (·.cap)).Nodup ∧
  ∀ x ∈ (h.filter (·.2)).map (·.1),
    (x.cap.nonce, x.cap.exp) ∈ s ∨ ∃ y ∈ h.map (·.1), x.cap.exp ≤ y.t

theorem Verifier.onceInv_step (v : Verifier) (st : Used) :
    ∀ s h a, ClockAdmits (h.map (·.1)) a → OnceInv s h →
      OnceInv ((v.machine st).update s a) (h ++ [(a, (v.machine st).decide s a)]) := by
  intro s h a hA ⟨hnd, hlive⟩
  -- an old allowed capability keeps its entry or is expired at `a.t`
  have keep : ∀ (b : Bool), ∀ x ∈ (h.filter (·.2)).map (·.1),
      (x.cap.nonce, x.cap.exp) ∈ prune a.t s ∨ ∃ y ∈ (h ++ [(a, b)]).map (·.1),
        x.cap.exp ≤ y.t := by
    intro b x hx
    rcases hlive x hx with he | ⟨y, hy, hle⟩
    · rcases pruned_or_expired (t := a.t) he with hp | hp
      · exact Or.inl hp
      · exact Or.inr ⟨a, by simp, hp⟩
    · exact Or.inr ⟨y, by simp [hy], hle⟩
  by_cases hal : v.Allows (prune a.t s) a.call a.cap a.t
  · have hd : (v.machine st).decide s a = true := by simp [Verifier.machine, hal]
    have hu : (v.machine st).update s a = (a.cap.nonce, a.cap.exp) :: prune a.t s := by
      simp [Verifier.machine, Verifier.step_of_allows hal]
    rw [hd, hu]
    refine ⟨?_, ?_⟩
    · simp only [List.filter_append, List.filter_cons, List.filter_nil, ite_true, List.map_append,
        List.map_cons, List.map_nil]
      rw [List.nodup_append]
      refine ⟨hnd, by simp, ?_⟩
      intro c hc c' hc'
      rw [List.mem_singleton] at hc'
      subst hc'
      intro heq
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hc
      obtain ⟨⟨-, -, -, hlt, -⟩, hfresh⟩ := hal
      rcases hlive x hx with he | ⟨y, hy, hle⟩
      · rcases pruned_or_expired (t := a.t) he with hp | hp
        · exact hfresh (List.mem_map.mpr ⟨_, hp, by rw [heq]⟩)
        · rw [heq] at hp; unfold Time at *; omega
      · have := hA y hy; rw [heq] at hle; unfold Time at *; omega
    · intro x hx
      simp only [List.filter_append, List.filter_cons, List.filter_nil, ite_true, List.map_append,
        List.map_cons, List.map_nil, List.mem_append, List.mem_singleton] at hx
      rcases hx with hx | rfl
      · rcases keep _ x hx with hp | hp
        · exact Or.inl (List.mem_cons_of_mem _ hp)
        · exact Or.inr hp
      · exact Or.inl List.mem_cons_self
  · have hd : (v.machine st).decide s a = false := by simp [Verifier.machine, hal]
    have hu : (v.machine st).update s a = prune a.t s := by
      simp [Verifier.machine, Verifier.step_of_not_allows hal]
    rw [hd, hu]
    refine ⟨by simpa using hnd, ?_⟩
    intro x hx
    simp only [List.filter_append, List.filter_cons, List.filter_nil, Bool.false_eq_true,
      ite_false, List.append_nil] at hx
    rcases keep _ x hx with hp | hp
    · exact Or.inl hp
    · exact Or.inr hp

/-- **Single use, by the induction lemma.** The statement of
    `Verifier.allowed_once`, proved through `Machine.induction₀`: the invariant
    `OnceInv` is preserved by every step the clock admits, and the machine's
    accepted attempts are the verifier's allowed ones. -/
theorem Verifier.allowed_once_by_induction (v : Verifier) (st : Used) (tr : List BankAttempt)
    (hc : Chronological tr) : ((v.allowed st tr).map (·.cap)).Nodup := by
  have hI := (v.machine st).induction₀ ClockAdmits OnceInv (v.onceInv_step st)
    (s := st) (tr := tr) ⟨by simp, by simp⟩ (chronological_admitted [] tr hc (by simp))
  rw [← v.machine_accepted st st tr]
  exact hI.1

/-- **The state stays live, as a state invariant.** After any nonempty run the
    entries are live at the last attempt's time: `Verifier.step_live`, lifted to
    runs by `run_append`. -/
theorem Verifier.machine_live (v : Verifier) (st s : Used) (pre : List BankAttempt)
    (a : BankAttempt) : ∀ e ∈ (v.machine st).run s (pre ++ [a]), a.t < e.2 := by
  intro e he
  rw [Machine.run_append] at he
  exact v.step_live _ a.call a.cap a.t e he

end AgentActivity.Protocol
