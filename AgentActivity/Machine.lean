/-!
# The runtime contract: machines, runs, invariants, contracts

**In brief.** The runtime contract. A `Machine` has an initial state, a pure
`decide : S → E → O` and an `update : S → E → S`, kept apart: the decision over
a snapshot is what a policy can express; the update, and its happening in the
same step as the decision (atomicity), is the runtime's contract. `run` and
`trace` over a list of events: environment nondeterminism (a lost response, an
unknown outcome, an adversary) is the trace, and an environment assumption is an
admission predicate (`AdmittedFrom`). One induction lemma (`induction`,
`induction₀`): an invariant over the state and the history of decisions,
preserved by every admitted step, holds after every admitted run (`run_inv`,
`reachable_inv` for state invariants). A runtime element's guarantee is a
`Contract` (for each event and the history before it, the acceptable outputs);
`Meets` says a machine meets it on every trace, `meets_of_inv` proves it by an
invariant, and theorems are stated for any machine meeting the contract. `prod`:
two machines on shared events, with run, trace, invariants and contracts carried
through the projections.

A policy decides; a runtime keeps state. A policy language expresses a pure
decision over a snapshot passed in; it cannot provide the snapshot, apply the
update, or make the read and the write one step. Once decisions depend on what
earlier steps did (single use, an attempt record, a consumed fact, a hold), the
claims are about a **machine**, and they hold only if the runtime element
implementing it meets a stated guarantee.

**A machine** (`Machine S E O`) has a state type `S`, an initial state, a pure
decision `decide : S → E → O` and an update `update : S → E → S`. They are kept
apart on purpose. `decide` reads a snapshot of the state and an event and
returns a verdict: that is the part a policy language can express, and all a
policy can be faithful to. `update` is what the runtime does to its state
after the decision, and the guarantee that the decision and the update happen
as one step, with no other event in between (atomicity, linearizability), is
the runtime's contract, not the policy's. A step reads, decides and updates
the same snapshot; nothing in a machine says how a real component achieves
that.

**Environment nondeterminism is the trace.** A run applies the machine to a
list of events (`run`, and `trace`, which pairs each event with the decision it
got). Which events happen, in which order, and with which nondeterministic
choices (a response lost, an execution whose outcome is unknown, a party
lying) is the environment's: every theorem is over arbitrary traces, so the
adversary chooses them. Where a theorem needs the environment to behave (the
bank's clock not running backwards), it says so with an **admission**
predicate on the events so far (`AdmittedFrom`).

**One induction lemma** (`Machine.induction`): an invariant over the state and
the history of decisions, preserved by every admitted step, holds after every
admitted run. With the history ignored it is the usual state invariant
(`run_inv`, `reachable_inv`); with it, properties of the trace (no capability
allowed twice, no fact consumed twice) are invariants too.

**Contracts.** A runtime element is stated by the guarantee it must meet, not
by its code. A `Contract E O` says, for each event and the history before it,
which outputs are acceptable: a prefix-closed safety property of the observable
behaviour, independent of the element's state type. `Machine.Meets` says a
machine meets it on every trace from its initial state. Theorems about a
system with such an element are then stated for **any** machine meeting the
contract (`∀ T, T.Meets C → …`), so they are conditional on the runtime, and
a concrete implementation is shown to meet the contract once
(`meets_of_inv`, by an invariant).

**Products.** Two machines stepping on the same events (`Machine.prod`) run
independently; each component's run and trace are the projections of the
product's (`prod_run`, `prod_trace_fst`, `prod_trace_snd`), so invariants and
contracts of the components carry over (`prod_inv`, `prod_meets_fst`,
`prod_meets_snd`). A composition in which one element's update depends on
another's decision (a gate that consumes from a store only when it allows) is
not a product; `Continuation.lean` builds one as a machine of its own and
carries the store's invariant over by hand.

Safety only: nothing here says that a step happens.
-/

namespace AgentActivity.Runtime

/-- A machine: initial state, a pure decision and an update. -/
structure Machine (S E O : Type) where
  init   : S
  decide : S → E → O
  update : S → E → S

namespace Machine

variable {S E O : Type}

/-- The state after the events, from `s`. -/
def run (m : Machine S E O) : S → List E → S
  | s, [] => s
  | s, e :: es => m.run (m.update s e) es

/-- Each event paired with the decision it got, from `s`. -/
def trace (m : Machine S E O) : S → List E → List (E × O)
  | _, [] => []
  | s, e :: es => (e, m.decide s e) :: m.trace (m.update s e) es

/-- A state some trace reaches from the initial state. -/
def Reachable (m : Machine S E O) (s : S) : Prop := ∃ tr, m.run m.init tr = s

/-- The events of a trace that a Boolean machine accepted, in order. -/
def accepted (m : Machine S E Bool) (s : S) (tr : List E) : List E :=
  ((m.trace s tr).filter (·.2)).map (·.1)

theorem run_nil (m : Machine S E O) (s : S) : m.run s [] = s := rfl

theorem run_cons (m : Machine S E O) (s : S) (e : E) (es : List E) :
    m.run s (e :: es) = m.run (m.update s e) es := rfl

theorem run_append (m : Machine S E O) :
    ∀ (s : S) (l₁ l₂ : List E), m.run s (l₁ ++ l₂) = m.run (m.run s l₁) l₂
  | _, [], _ => rfl
  | s, e :: es, l₂ => m.run_append (m.update s e) es l₂

theorem trace_append (m : Machine S E O) :
    ∀ (s : S) (l₁ l₂ : List E), m.trace s (l₁ ++ l₂) = m.trace s l₁ ++ m.trace (m.run s l₁) l₂
  | _, [], _ => rfl
  | s, e :: es, l₂ => by
    simp only [List.cons_append, trace, run]
    rw [m.trace_append (m.update s e) es l₂]

theorem trace_snoc (m : Machine S E O) (s : S) (l : List E) (e : E) :
    m.trace s (l ++ [e]) = m.trace s l ++ [(e, m.decide (m.run s l) e)] := by
  rw [m.trace_append]; rfl

theorem trace_fst (m : Machine S E O) :
    ∀ (s : S) (tr : List E), (m.trace s tr).map (·.1) = tr
  | _, [] => rfl
  | s, e :: es => by simp [trace, m.trace_fst (m.update s e) es]

/-- The decision at any point of a trace is the machine's decision in the
    state the events before it reached. -/
theorem trace_at (m : Machine S E O) :
    ∀ (s : S) (tr : List E) (pre : List (E × O)) (x : E × O) (post : List (E × O)),
      m.trace s tr = pre ++ x :: post → x.2 = m.decide (m.run s (pre.map (·.1))) x.1
  | _, [], pre, _, _, h => by cases pre <;> simp [trace] at h
  | s, e :: es, [], x, post, h => by
    simp only [trace, List.nil_append, List.cons.injEq] at h
    rw [← h.1]; rfl
  | s, e :: es, p :: ps, x, post, h => by
    simp only [trace, List.cons_append, List.cons.injEq] at h
    obtain ⟨rfl, h⟩ := h
    exact m.trace_at (m.update s e) es ps x post h

/-! ## The environment's admission -/

/-- Each event of `tr` is admitted given the events before it (starting from
    the history `h`): an assumption on the environment. -/
def AdmittedFrom (A : List E → E → Prop) : List E → List E → Prop
  | _, [] => True
  | h, e :: es => A h e ∧ AdmittedFrom A (h ++ [e]) es

/-- No assumption: every trace is admitted. -/
theorem admitted_true : ∀ (h tr : List E), AdmittedFrom (fun _ _ => True) h tr
  | _, [] => trivial
  | h, _ :: es => ⟨trivial, admitted_true (h ++ _) es⟩

/-- A per-event assumption that holds of every event of the trace admits it. -/
theorem admitted_of_forall {B : E → Prop} :
    ∀ (h tr : List E), (∀ e ∈ tr, B e) → AdmittedFrom (fun _ e => B e) h tr
  | _, [], _ => trivial
  | h, e :: es, hb =>
    ⟨hb e List.mem_cons_self, admitted_of_forall (h ++ [e]) es (fun x hx => hb x (List.mem_cons_of_mem _ hx))⟩

/-! ## The induction lemma -/

/-- **Invariant induction.** If `I`, over the state and the history of
    decisions, is preserved by every step the environment admits, it holds after
    every admitted run, with the run's trace appended to the history. -/
theorem induction (m : Machine S E O) (A : List E → E → Prop) (I : S → List (E × O) → Prop)
    (hstep : ∀ s h e, A (h.map (·.1)) e → I s h → I (m.update s e) (h ++ [(e, m.decide s e)])) :
    ∀ (tr : List E) (s : S) (h : List (E × O)), I s h → AdmittedFrom A (h.map (·.1)) tr →
      I (m.run s tr) (h ++ m.trace s tr)
  | [], s, h, hI, _ => by simpa [run, trace] using hI
  | e :: es, s, h, hI, ⟨hA, hrest⟩ => by
    have h1 := hstep s h e hA hI
    have := induction m A I hstep es (m.update s e) (h ++ [(e, m.decide s e)]) h1
      (by simpa using hrest)
    simpa [run, trace] using this

/-- The induction lemma from the empty history. -/
theorem induction₀ (m : Machine S E O) (A : List E → E → Prop) (I : S → List (E × O) → Prop)
    (hstep : ∀ s h e, A (h.map (·.1)) e → I s h → I (m.update s e) (h ++ [(e, m.decide s e)]))
    {s : S} (h0 : I s []) {tr : List E} (hA : AdmittedFrom A [] tr) :
    I (m.run s tr) (m.trace s tr) := by
  simpa using m.induction A I hstep tr s [] h0 (by simpa using hA)

/-- A state invariant: preserved by every step. -/
def Invariant (m : Machine S E O) (I : S → Prop) : Prop := ∀ s e, I s → I (m.update s e)

/-- A state invariant holds after every run. -/
theorem run_inv (m : Machine S E O) {I : S → Prop} (hI : m.Invariant I) {s : S} (h0 : I s) :
    ∀ tr, I (m.run s tr) := fun tr =>
  m.induction₀ (fun _ _ => True) (fun s _ => I s) (fun s _ e _ h => hI s e h) h0
    (admitted_true [] tr)

/-- A state invariant holding initially holds in every reachable state. -/
theorem reachable_inv (m : Machine S E O) {I : S → Prop} (hI : m.Invariant I) (h0 : I m.init)
    {s : S} (hs : m.Reachable s) : I s := by
  obtain ⟨tr, rfl⟩ := hs; exact m.run_inv hI h0 tr

/-- Along every run: the invariant holds after every prefix of the trace. -/
theorem run_inv_along (m : Machine S E O) {I : S → Prop} (hI : m.Invariant I) {s : S}
    (h0 : I s) (tr : List E) : ∀ pre post, tr = pre ++ post → I (m.run s pre) :=
  fun pre _ _ => m.run_inv hI h0 pre

end Machine

/-! ## Contracts -/

variable {S E O : Type}

/-- A safety contract on observable behaviour: for each event and the history
    of events and outputs before it, which outputs are acceptable. -/
structure Contract (E O : Type) where
  ok : List (E × O) → E → O → Prop

/-- Every output of `l` is acceptable given `h` and the part of `l` before it. -/
def Contract.HoldsFrom (C : Contract E O) : List (E × O) → List (E × O) → Prop
  | _, [] => True
  | h, x :: xs => C.ok h x.1 x.2 ∧ C.HoldsFrom (h ++ [x]) xs

/-- The contract holds on a whole behaviour. -/
def Contract.Holds (C : Contract E O) (l : List (E × O)) : Prop := C.HoldsFrom [] l

/-- Read a contract at any point of a behaviour: the output there was
    acceptable given everything before it. -/
theorem Contract.holdsFrom_at (C : Contract E O) :
    ∀ (h pre : List (E × O)) (x : E × O) (post : List (E × O)),
      C.HoldsFrom h (pre ++ x :: post) → C.ok (h ++ pre) x.1 x.2
  | h, [], x, _, hc => by simpa using hc.1
  | h, y :: ys, x, post, hc => by
    have := C.holdsFrom_at (h ++ [y]) ys x post hc.2
    simpa using this

theorem Contract.holds_at (C : Contract E O) {l pre post : List (E × O)} {x : E × O}
    (hc : C.Holds l) (hl : l = pre ++ x :: post) : C.ok pre x.1 x.2 := by
  subst hl; simpa using C.holdsFrom_at [] pre x post hc

namespace Machine

/-- The machine meets the contract on every trace from its initial state. -/
def Meets (m : Machine S E O) (C : Contract E O) : Prop :=
  ∀ tr, C.Holds (m.trace m.init tr)

/-- **Meeting a contract by an invariant.** If an invariant over the state and
    the history holds initially, is preserved, and makes every decision
    acceptable, the machine meets the contract. -/
theorem meets_of_inv (m : Machine S E O) (C : Contract E O) (I : S → List (E × O) → Prop)
    (h0 : I m.init [])
    (hstep : ∀ s h e, I s h → I (m.update s e) (h ++ [(e, m.decide s e)]))
    (hok : ∀ s h e, I s h → C.ok h e (m.decide s e)) : m.Meets C := by
  intro tr
  have key : ∀ (tr : List E) (s : S) (h : List (E × O)), I s h → C.HoldsFrom h (m.trace s tr) := by
    intro tr
    induction tr with
    | nil => intro _ _ _; trivial
    | cons e es ih =>
      intro s h hI
      exact ⟨hok s h e hI, ih _ _ (hstep s h e hI)⟩
  exact key tr m.init [] h0

/-! ## Products: two machines on shared events -/

/-- Two machines stepping on the same events, independently; the decision is
    the pair of decisions. -/
def prod {S₁ S₂ O₁ O₂ : Type} (m₁ : Machine S₁ E O₁) (m₂ : Machine S₂ E O₂) :
    Machine (S₁ × S₂) E (O₁ × O₂) where
  init := (m₁.init, m₂.init)
  decide s e := (m₁.decide s.1 e, m₂.decide s.2 e)
  update s e := (m₁.update s.1 e, m₂.update s.2 e)

section prod
variable {S₁ S₂ O₁ O₂ : Type} (m₁ : Machine S₁ E O₁) (m₂ : Machine S₂ E O₂)

theorem prod_run : ∀ (s : S₁ × S₂) (tr : List E),
    (m₁.prod m₂).run s tr = (m₁.run s.1 tr, m₂.run s.2 tr)
  | _, [] => rfl
  | s, e :: es => prod_run (m₁.update s.1 e, m₂.update s.2 e) es

theorem prod_trace_fst : ∀ (s : S₁ × S₂) (tr : List E),
    ((m₁.prod m₂).trace s tr).map (fun x => (x.1, x.2.1)) = m₁.trace s.1 tr
  | _, [] => rfl
  | s, e :: es => by
    simp only [trace, List.map_cons]
    exact congrArg _ (prod_trace_fst (m₁.update s.1 e, m₂.update s.2 e) es)

theorem prod_trace_snd : ∀ (s : S₁ × S₂) (tr : List E),
    ((m₁.prod m₂).trace s tr).map (fun x => (x.1, x.2.2)) = m₂.trace s.2 tr
  | _, [] => rfl
  | s, e :: es => by
    simp only [trace, List.map_cons]
    exact congrArg _ (prod_trace_snd (m₁.update s.1 e, m₂.update s.2 e) es)

/-- The components' invariants hold together in the product. -/
theorem prod_inv {I₁ : S₁ → Prop} {I₂ : S₂ → Prop} (h₁ : m₁.Invariant I₁)
    (h₂ : m₂.Invariant I₂) : (m₁.prod m₂).Invariant (fun s => I₁ s.1 ∧ I₂ s.2) :=
  fun s e ⟨a, b⟩ => ⟨h₁ s.1 e a, h₂ s.2 e b⟩

/-- A contract met by the first component is met by the product, read through
    the first projection. -/
theorem prod_meets_fst {C : Contract E O₁} (h : m₁.Meets C) :
    ∀ tr, C.Holds (((m₁.prod m₂).trace (m₁.prod m₂).init tr).map (fun x => (x.1, x.2.1))) := by
  intro tr; rw [prod_trace_fst]; exact h tr

theorem prod_meets_snd {C : Contract E O₂} (h : m₂.Meets C) :
    ∀ tr, C.Holds (((m₁.prod m₂).trace (m₁.prod m₂).init tr).map (fun x => (x.1, x.2.2))) := by
  intro tr; rw [prod_trace_snd]; exact h tr

end prod

end Machine

end AgentActivity.Runtime
