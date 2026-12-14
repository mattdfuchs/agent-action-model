import AgentActivity.Machine

/-!
# Facts as tokens, and the linear store

**In brief.** Facts as tokens: id, issuer, kind (persistent or linear), payload;
`Standing` says who may issue what. The linear store (`store`) is a machine:
issue with standing and a fresh id, read, atomic test-and-consume.
`conservation` (and `conservation_run`): issued linear = available + consumed.
`read_any_times`, `consume_refused_after`, `consume_once` (no id consumed twice
over any trace), `persistent_not_consumable`, `issued_with_standing`. The
premise: the store is one machine whose steps are atomic; a real store shared by
verifiers must be linearizable with respect to it. Stated observably as
`StoreContract`: `store_meets`, and `consume_once_of_meets` for any store
meeting it.

A dependency between decisions (a continuation that needs an upstream outcome,
an obligation and its discharge, a budget share) is a fact. Here a fact is a
token: an id, its issuer, its kind and its payload.

* **Standing.** Who may issue a fact with a given payload is a rule
  (`Standing`): an outcome statement only from the performer (X17), a status
  only from the service the node names. The store refuses a fact whose issuer
  has no standing for it, so a fact in the store is one a party with standing
  issued (`issued_with_standing`). Signatures are not modelled: that the
  issuer field is the signer's is the usual premise.
* **Kinds.** A *persistent* fact is read any number of times (a statement of
  what happened). A *linear* fact is consumed at most once (a success one
  continuation may build on; a share of a budget). Reading never changes the
  store (`read_any_times`); a linear fact, once consumed, is refused to every
  later consumer (`consume_refused_after`), and over any trace no id is
  consumed twice (`consume_once`). A persistent fact is never consumable
  (`persistent_not_consumable`).
* **Conservation** (`conservation`, along every run `conservation_run`): the
  linear facts issued are exactly those available plus those consumed,
  `issued = available + consumed`.

**The store is one machine, and that is the premise.** `store` decides and
updates in one step: test-and-consume is atomic, and every event sees every
earlier one. A real store shared by several verifiers must be
**linearizable**: every concurrent history of it must be equivalent to a
sequential run of this machine, in an order consistent with real time. That is
the assumption a deployment must meet (a single database row with a
compare-and-set, a consensus log), and every theorem that uses the store is
conditional on it. It is stated observably as `StoreContract`: a consume is
accepted only for an issued linear fact not consumed before, an issue only
with standing. `store` meets it (`store_meets`), and any machine meeting it
consumes each id at most once (`consume_once_of_meets`). Theorems that need
only the contract hold for any implementation that meets it.
-/

namespace AgentActivity.Facts

open AgentActivity.Runtime

/-- Persistent (read any number of times) or linear (consumed once). -/
inductive Kind | persistent | linear
deriving Repr, DecidableEq

/-- A fact token: id, issuer, kind, payload. -/
structure Fact (I P : Type) where
  id      : I
  issuer  : String
  kind    : Kind
  payload : P
deriving Repr, DecidableEq

/-- Who may issue a fact with this payload. -/
abbrev Standing (P : Type) := String → P → Bool

/-- The store: the facts issued, in order, and the ids of linear facts consumed. -/
structure Store (I P : Type) where
  facts : List (Fact I P)
  spent : List I
deriving Repr

inductive StoreEv (I P : Type)
  | issue (f : Fact I P)
  | read (id : I)
  | consume (id : I)
deriving Repr

variable {I P : Type} [DecidableEq I]

/-- A fact with this id has been issued. -/
def Store.Issued (s : Store I P) (id : I) : Prop := ∃ f ∈ s.facts, f.id = id

instance (s : Store I P) (id : I) : Decidable (s.Issued id) := by
  unfold Store.Issued; exact inferInstance

/-- A linear fact with this id has been issued and not consumed. -/
def Store.Consumable (s : Store I P) (id : I) : Prop :=
  (∃ f ∈ s.facts, f.id = id ∧ f.kind = .linear) ∧ id ∉ s.spent

instance (s : Store I P) (id : I) : Decidable (s.Consumable id) := by
  unfold Store.Consumable; exact inferInstance

/-- The store's decision: an issue with standing and a fresh id; a read of an
    issued fact; a consume of an issued, unconsumed linear fact. -/
def Store.verdict (std : Standing P) (s : Store I P) : StoreEv I P → Bool
  | .issue f   => decide (std f.issuer f.payload = true ∧ ¬ s.Issued f.id)
  | .read id   => decide (s.Issued id)
  | .consume id => decide (s.Consumable id)

/-- The write, applied only when the store decides to. -/
def Store.apply (s : Store I P) : StoreEv I P → Store I P
  | .issue f   => { s with facts := s.facts ++ [f] }
  | .read _    => s
  | .consume id => { s with spent := s.spent ++ [id] }

/-- The linear store as a machine: test and write in one step. -/
def store (std : Standing P) : Machine (Store I P) (StoreEv I P) Bool where
  init := ⟨[], []⟩
  decide := Store.verdict std
  update := fun s e => if Store.verdict std s e then s.apply e else s

/-- The linear facts issued. -/
def Store.linear (s : Store I P) : List (Fact I P) := s.facts.filter (fun f => f.kind = .linear)

/-- The linear facts available: issued and not consumed. -/
def Store.available (s : Store I P) : List (Fact I P) :=
  s.facts.filter (fun f => f.kind = .linear ∧ f.id ∉ s.spent)

/-- The store's invariant: ids unique, each consumed id consumed once and that
    of an issued linear fact, every fact issued with standing. -/
def Store.WF (std : Standing P) (s : Store I P) : Prop :=
  (s.facts.map (·.id)).Nodup ∧ s.spent.Nodup ∧
  (∀ i ∈ s.spent, ∃ f ∈ s.facts, f.id = i ∧ f.kind = .linear) ∧
  (∀ f ∈ s.facts, std f.issuer f.payload = true)

theorem wf_init (std : Standing P) : (store (I := I) std).init.WF std := by
  simp [Store.WF, store]

theorem update_eq (std : Standing P) (s : Store I P) (e : StoreEv I P) :
    (store std).update s e = if Store.verdict std s e then s.apply e else s := rfl

/-- **The invariant is preserved by every step.** -/
theorem store_inv (std : Standing P) : (store (I := I) std).Invariant (Store.WF std) := by
  intro s e ⟨hnd, hsp, hsub, hstd⟩
  rw [update_eq]
  split
  · rename_i hd
    cases e with
    | issue f =>
      simp only [Store.verdict, decide_eq_true_eq] at hd
      obtain ⟨hs, hfresh⟩ := hd
      refine ⟨?_, hsp, ?_, ?_⟩
      · simp only [Store.apply, List.map_append, List.map_cons, List.map_nil]
        rw [List.nodup_append]
        refine ⟨hnd, by simp, ?_⟩
        intro a ha b hb
        rw [List.mem_singleton] at hb; subst hb
        intro heq; subst heq
        obtain ⟨g, hg, hge⟩ := List.mem_map.mp ha
        exact hfresh ⟨g, hg, hge⟩
      · intro i hi
        obtain ⟨g, hg, h1, h2⟩ := hsub i hi
        exact ⟨g, List.mem_append_left _ hg, h1, h2⟩
      · intro g hg
        rcases List.mem_append.mp hg with hg | hg
        · exact hstd g hg
        · rw [List.mem_singleton.mp hg]; exact hs
    | read id => exact ⟨hnd, hsp, hsub, hstd⟩
    | consume id =>
      simp only [Store.verdict, decide_eq_true_eq] at hd
      obtain ⟨⟨g, hg, h1, h2⟩, hnot⟩ := hd
      refine ⟨hnd, ?_, ?_, hstd⟩
      · simp only [Store.apply]
        rw [List.nodup_append]
        refine ⟨hsp, by simp, ?_⟩
        intro a ha b hb heq
        rw [List.mem_singleton] at hb; subst hb; subst heq
        exact hnot ha
      · intro i hi
        rcases List.mem_append.mp hi with hi | hi
        · exact hsub i hi
        · rw [List.mem_singleton.mp hi]; exact ⟨g, hg, h1, h2⟩
  · exact ⟨hnd, hsp, hsub, hstd⟩

theorem wf_run (std : Standing P) (tr : List (StoreEv I P)) :
    ((store std).run (store std).init tr).WF std :=
  (store std).run_inv (store_inv std) (wf_init std) tr

/-! ## Conservation -/

/-- `l` without the first occurrence of `x` (as `List.erase`, with lemmas that
    need no choice). -/
def without (x : I) : List I → List I
  | [] => []
  | a :: l => if a = x then l else a :: without x l

theorem without_length {x : I} : ∀ {l : List I}, x ∈ l → (without x l).length + 1 = l.length
  | [], h => by simp at h
  | a :: l, h => by
    unfold without
    by_cases hax : a = x
    · simp [hax]
    · have hx : x ∈ l := by
        rcases List.mem_cons.mp h with h | h
        · exact absurd h.symm hax
        · exact h
      simp only [hax, if_false, List.length_cons]
      have := without_length hx
      omega

theorem mem_without {x y : I} : ∀ {l : List I}, l.Nodup → (y ∈ without x l ↔ y ≠ x ∧ y ∈ l)
  | [], _ => by simp [without]
  | a :: l, hnd => by
    rw [List.nodup_cons] at hnd
    unfold without
    by_cases hax : a = x
    · simp only [hax, if_true, List.mem_cons]
      constructor
      · intro hy
        refine ⟨fun hyx => ?_, Or.inr hy⟩
        subst hyx; subst hax; exact hnd.1 hy
      · rintro ⟨hyx, hy | hy⟩
        · exact absurd hy hyx
        · exact hy
    · simp only [hax, if_false, List.mem_cons]
      rw [mem_without hnd.2]
      constructor
      · rintro (hy | ⟨hyx, hy⟩)
        · subst hy; exact ⟨hax, Or.inl rfl⟩
        · exact ⟨hyx, Or.inr hy⟩
      · rintro ⟨hyx, hy | hy⟩
        · exact Or.inl hy
        · exact Or.inr ⟨hyx, hy⟩

theorem nodup_without {x : I} : ∀ {l : List I}, l.Nodup → (without x l).Nodup
  | [], _ => List.nodup_nil
  | a :: l, hnd => by
    have hnd' := hnd
    rw [List.nodup_cons] at hnd'
    unfold without
    by_cases hax : a = x
    · simp only [hax, if_true]; exact hnd'.2
    · simp only [hax, if_false]
      rw [List.nodup_cons]
      exact ⟨fun h => hnd'.1 ((mem_without hnd'.2).mp h).2, nodup_without hnd'.2⟩

theorem count_split :
    ∀ (l : List (Fact I P)) (sp : List I), (l.map (·.id)).Nodup → sp.Nodup →
      (∀ i ∈ sp, ∃ f ∈ l, f.id = i ∧ f.kind = .linear) →
      (l.filter (fun f => f.kind = .linear)).length =
        (l.filter (fun f => f.kind = .linear ∧ f.id ∉ sp)).length + sp.length
  | [], sp, _, _, hsub => by
    cases sp with
    | nil => rfl
    | cons i _ => obtain ⟨f, hf, -⟩ := hsub i List.mem_cons_self; simp at hf
  | f :: l, sp, hnd, hsp, hsub => by
    rw [List.map_cons, List.nodup_cons] at hnd
    obtain ⟨hf, hnd⟩ := hnd
    have hne : ∀ g ∈ l, g.id ≠ f.id := fun g hg he => hf (List.mem_map.mpr ⟨g, hg, he⟩)
    by_cases hin : f.id ∈ sp
    · -- f is linear: its id is consumed, and only f has that id
      have hlin : f.kind = .linear := by
        obtain ⟨g, hg, h1, h2⟩ := hsub f.id hin
        rcases List.mem_cons.mp hg with rfl | hg
        · exact h2
        · exact absurd h1 (hne g hg)
      have ih := count_split l (without f.id sp) hnd (nodup_without hsp) (by
        intro i hi
        rw [mem_without hsp] at hi
        obtain ⟨g, hg, h1, h2⟩ := hsub i hi.2
        rcases List.mem_cons.mp hg with rfl | hg
        · exact absurd h1.symm hi.1
        · exact ⟨g, hg, h1, h2⟩)
      have hcongr : l.filter (fun g => g.kind = .linear ∧ g.id ∉ without f.id sp) =
          l.filter (fun g => g.kind = .linear ∧ g.id ∉ sp) := by
        apply List.filter_congr
        intro g hg
        have := hne g hg
        simp [mem_without hsp, this]
      rw [hcongr] at ih
      have hlen := without_length hin
      simp only [List.filter_cons, hlin, hin, decide_true, ite_true, not_true, and_false,
        decide_false, Bool.false_eq_true, ite_false, List.length_cons]
      omega
    · have ih := count_split l sp hnd hsp (by
        intro i hi
        obtain ⟨g, hg, h1, h2⟩ := hsub i hi
        rcases List.mem_cons.mp hg with rfl | hg
        · exact absurd (h1 ▸ hi) hin
        · exact ⟨g, hg, h1, h2⟩)
      by_cases hlin : f.kind = .linear
      · simp only [List.filter_cons, hlin, hin, decide_true, ite_true, not_false_eq_true,
          and_self, List.length_cons]
        omega
      · simp only [List.filter_cons, hlin, decide_false, Bool.false_eq_true, ite_false,
          false_and]
        exact ih

/-- **Conservation.** In a well-formed store, the linear facts issued are those
    available plus those consumed. -/
theorem conservation {std : Standing P} {s : Store I P} (h : s.WF std) :
    s.linear.length = s.available.length + s.spent.length :=
  count_split s.facts s.spent h.1 h.2.1 h.2.2.1

/-- **Conservation along every run** of the store. -/
theorem conservation_run (std : Standing P) (tr : List (StoreEv I P)) :
    let s := (store std).run (store std).init tr
    s.linear.length = s.available.length + s.spent.length :=
  conservation (wf_run std tr)

/-- Every fact in the store was issued by a party with standing. -/
theorem issued_with_standing (std : Standing P) (tr : List (StoreEv I P)) :
    ∀ f ∈ ((store std).run (store std).init tr).facts, std f.issuer f.payload = true :=
  (wf_run std tr).2.2.2

/-! ## Reading and consuming -/

/-- The store only grows: facts are appended, consumed ids are appended. -/
theorem grows (std : Standing P) :
    ∀ (s : Store I P) (tr : List (StoreEv I P)),
      (∃ more, ((store std).run s tr).facts = s.facts ++ more) ∧
      (∃ more, ((store std).run s tr).spent = s.spent ++ more)
  | s, [] => ⟨⟨[], by simp [Machine.run]⟩, ⟨[], by simp [Machine.run]⟩⟩
  | s, e :: es => by
    obtain ⟨⟨m1, h1⟩, ⟨m2, h2⟩⟩ := grows std ((store std).update s e) es
    rw [Machine.run_cons]
    rw [update_eq] at h1 h2 ⊢
    split at h1 <;> split at h2 <;> (try simp_all) <;> cases e <;>
      simp_all [Store.apply] <;> first | exact ⟨_, rfl⟩ | skip

/-- A read never changes the store. -/
theorem read_pure (std : Standing P) (s : Store I P) (id : I) :
    (store std).update s (.read id) = s := by
  rw [update_eq]; split <;> rfl

/-- **Persistent reading.** Once a fact is in the store, it is read
    successfully after any further events, any number of times. -/
theorem read_any_times (std : Standing P) {s : Store I P} {f : Fact I P} (hf : f ∈ s.facts)
    (tr : List (StoreEv I P)) : (store std).decide ((store std).run s tr) (.read f.id) = true := by
  obtain ⟨⟨more, h⟩, -⟩ := grows std s tr
  have hm : f ∈ ((store std).run s tr).facts := by rw [h]; exact List.mem_append_left _ hf
  exact decide_eq_true ⟨f, hm, rfl⟩

/-- **A consumed linear fact is refused to every later consumer.** -/
theorem consume_refused_after (std : Standing P) {s : Store I P} {id : I} (hid : id ∈ s.spent)
    (tr : List (StoreEv I P)) : (store std).decide ((store std).run s tr) (.consume id) = false := by
  obtain ⟨-, ⟨more, h⟩⟩ := grows std s tr
  have hm : id ∈ ((store std).run s tr).spent := by rw [h]; exact List.mem_append_left _ hid
  exact decide_eq_false (fun ⟨_, hn⟩ => hn hm)

omit [DecidableEq I] in
/-- Ids are unique: two facts of the store with one id are the same fact. -/
theorem eq_of_id_eq :
    ∀ {l : List (Fact I P)}, (l.map (·.id)).Nodup → ∀ {g f : Fact I P}, g ∈ l → f ∈ l →
      g.id = f.id → g = f
  | [], _, _, _, hg, _, _ => by simp at hg
  | x :: l, hnd, g, f, hg, hf, he => by
    rw [List.map_cons, List.nodup_cons] at hnd
    rcases List.mem_cons.mp hg with hg' | hg' <;> rcases List.mem_cons.mp hf with hf' | hf'
    · rw [hg', hf']
    · subst hg'; exact absurd (List.mem_map.mpr ⟨f, hf', he.symm⟩ : _ ∈ l.map (·.id)) hnd.1
    · subst hf'; exact absurd (List.mem_map.mpr ⟨g, hg', he⟩ : _ ∈ l.map (·.id)) hnd.1
    · exact eq_of_id_eq hnd.2 hg' hf' he

/-- **A persistent fact is never consumable** (in a store with unique ids). -/
theorem persistent_not_consumable {std : Standing P} {s : Store I P} (hw : s.WF std)
    {f : Fact I P} (hf : f ∈ s.facts) (hk : f.kind = .persistent) :
    (store std).decide s (.consume f.id) = false := by
  refine decide_eq_false (fun ⟨⟨g, hg, hid, hlin⟩, _⟩ => ?_)
  have : g = f := eq_of_id_eq hw.1 hg hf hid
  subst this; rw [hk] at hlin; cases hlin

/-- The ids a behaviour consumed: the accepted consumes, in order. -/
def consumedIds (h : List (StoreEv I P × Bool)) : List I :=
  h.filterMap (fun x => match x with
    | (.consume id, true) => some id
    | _ => none)

omit [DecidableEq I] in
theorem consumedIds_snoc (h : List (StoreEv I P × Bool)) (e : StoreEv I P) (b : Bool) :
    consumedIds (h ++ [(e, b)]) =
      consumedIds h ++ (match e, b with | .consume id, true => [id] | _, _ => []) := by
  simp only [consumedIds, List.filterMap_append, List.filterMap_cons, List.filterMap_nil]
  cases e <;> cases b <;> rfl

theorem update_spent (std : Standing P) (s : Store I P) (e : StoreEv I P) :
    ((store std).update s e).spent =
      s.spent ++ (match e, (store std).decide s e with | .consume id, true => [id] | _, _ => []) := by
  rw [update_eq]
  show _ = s.spent ++ (match e, Store.verdict std s e with | .consume id, true => [id] | _, _ => [])
  cases e <;> cases hv : Store.verdict std s _ <;> simp [Store.apply]

theorem update_facts (std : Standing P) (s : Store I P) (e : StoreEv I P) :
    ((store std).update s e).facts =
      s.facts ++ (match e, (store std).decide s e with | .issue f, true => [f] | _, _ => []) := by
  rw [update_eq]
  show _ = s.facts ++ (match e, Store.verdict std s e with | .issue f, true => [f] | _, _ => [])
  cases e <;> cases hv : Store.verdict std s _ <;> simp [Store.apply]

theorem mem_issue {std : Standing P} {s : Store I P} {g f : Fact I P}
    (h : f ∈ ((store std).update s (.issue g)).facts) : f ∈ s.facts ∨ f = g := by
  rw [update_eq] at h
  split at h
  · simp only [Store.apply, List.mem_append, List.mem_singleton] at h; exact h
  · exact Or.inl h

theorem facts_consume (std : Standing P) (s : Store I P) (i : I) :
    ((store std).update s (.consume i)).facts = s.facts := by
  rw [update_eq]; split <;> rfl

theorem spent_issue (std : Standing P) (s : Store I P) (g : Fact I P) :
    ((store std).update s (.issue g)).spent = s.spent := by
  rw [update_eq]; split <;> rfl

/-- **Each linear fact consumed at most once**, over any trace of the store. -/
theorem consume_once (std : Standing P) (tr : List (StoreEv I P)) :
    (consumedIds ((store std).trace (store std).init tr)).Nodup := by
  have := (store std).induction₀ (fun _ _ => True)
    (fun s h => s.WF std ∧ s.spent = consumedIds h)
    (fun s h e _ ⟨hw, hsp⟩ => by
      refine ⟨store_inv std s e hw, ?_⟩
      rw [consumedIds_snoc, ← hsp, update_spent])
    (s := (store std).init) ⟨wf_init std, rfl⟩ (Machine.admitted_true [] tr)
  rw [← this.2]; exact this.1.2.1

/-! ## The store's contract -/

/-- The facts a behaviour issued: the accepted issues, in order. -/
def issuedFacts (h : List (StoreEv I P × Bool)) : List (Fact I P) :=
  h.filterMap (fun x => match x with
    | (.issue f, true) => some f
    | _ => none)

/-- **The store's contract**, observable: a consume is accepted only for a
    linear fact the store accepted earlier and nobody consumed since; an issue
    only with standing and a fresh id. A real store meets it if it is
    linearizable with respect to `store`. -/
def StoreContract (std : Standing P) : Contract (StoreEv I P) Bool where
  ok h e o := match e with
    | .consume id => o = true →
        (∃ f ∈ issuedFacts h, f.id = id ∧ f.kind = .linear) ∧ id ∉ consumedIds h
    | .issue f => o = true → std f.issuer f.payload = true ∧ ∀ g ∈ issuedFacts h, g.id ≠ f.id
    | .read _ => True

omit [DecidableEq I] in
theorem issuedFacts_snoc (h : List (StoreEv I P × Bool)) (e : StoreEv I P) (b : Bool) :
    issuedFacts (h ++ [(e, b)]) =
      issuedFacts h ++ (match e, b with | .issue f, true => [f] | _, _ => []) := by
  simp only [issuedFacts, List.filterMap_append, List.filterMap_cons, List.filterMap_nil]
  cases e <;> cases b <;> rfl

/-- The store machine meets its contract. -/
theorem store_meets (std : Standing P) : (store (I := I) std).Meets (StoreContract std) := by
  apply (store std).meets_of_inv (StoreContract std)
    (fun s h => s.WF std ∧ s.spent = consumedIds h ∧ s.facts = issuedFacts h)
  · exact ⟨wf_init std, rfl, rfl⟩
  · intro s h e ⟨hw, hsp, hf⟩
    refine ⟨store_inv std s e hw, ?_, ?_⟩
    · rw [consumedIds_snoc, ← hsp, update_spent]
    · rw [issuedFacts_snoc, ← hf, update_facts]
  · intro s h e ⟨_, hsp, hf⟩
    cases e with
    | consume id =>
      intro hd
      have hd : s.Consumable id := of_decide_eq_true hd
      rw [← hf, ← hsp]; exact hd
    | issue f =>
      intro hd
      have hd : std f.issuer f.payload = true ∧ ¬ s.Issued f.id := of_decide_eq_true hd
      exact ⟨hd.1, fun g hg he => hd.2 ⟨g, hf ▸ hg, he⟩⟩
    | read _ => trivial

omit [DecidableEq I] in
/-- **Any store meeting the contract consumes each id at most once.** The
    theorem for any implementation, conditional on its meeting `StoreContract`
    (for a replicated store: on its being linearizable). -/
theorem consume_once_of_meets {S : Type} (m : Machine S (StoreEv I P) Bool)
    (std : Standing P) (hm : m.Meets (StoreContract std)) (tr : List (StoreEv I P)) :
    (consumedIds (m.trace m.init tr)).Nodup := by
  have key : ∀ (l h : List (StoreEv I P × Bool)), (StoreContract std).HoldsFrom h l →
      (consumedIds h).Nodup → (consumedIds (h ++ l)).Nodup := by
    intro l
    induction l with
    | nil => intro h _ hn; simpa using hn
    | cons x xs ih =>
      intro h hc hn
      have hstep : (consumedIds (h ++ [x])).Nodup := by
        obtain ⟨e, b⟩ := x
        rw [consumedIds_snoc]
        have hok := hc.1
        cases e with
        | consume id =>
          cases b with
          | true =>
            have := (hok rfl).2
            rw [List.nodup_append]
            refine ⟨hn, by simp, ?_⟩
            intro a ha c hc' he
            rw [List.mem_singleton] at hc'; subst hc'; subst he
            exact this ha
          | false => simpa using hn
        | issue _ => simpa using hn
        | read _ => simpa using hn
      have := ih (h ++ [x]) hc.2 hstep
      simpa using this
  simpa using key _ [] (hm tr) (by simp [consumedIds])

end AgentActivity.Facts
