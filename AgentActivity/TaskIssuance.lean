import AgentActivity.Continuation
import AgentActivity.Issuance

set_option linter.unusedSimpArgs false

/-!
# The gate is H: holds per task, at issuance

**In brief.** The gate is H, at issuance. A task is the pinned content (mandate,
action, resource, pin) and an occurrence index below `maxRepeat`, assigned by H.
H issues (`issueT`: `issue`'s decision and the task rule) only if every
capability it issued for the task is closed by the performer's `notExecuted` in
its view (standing: the performer only). H closes an unused capability with a
close it signs; the target is reached only by the issuer's close. The world
(`hworld`): H and the target. Theorems over arbitrary traces (target meeting its
contract, nobody signing as the performer): `h_gate_held`, `index_refused`,
`task_effect_once` (one effect per task across all its capabilities),
`content_effects_bounded` (at most `maxRepeat` per content),
`closed_by_performer`, `relay_cannot_open`, `close_only_by_issuer`,
`relay_cannot_fence`, `close_refused`; `issueT_issue` and `world_issued`
(`issueT` only narrows `issue`, so `Issuance`'s theorems carry over).

Single use is per capability. If B's call under capability `c1` (nonce `n1`)
loses its response and B gets a fresh capability `c2` (nonce `n2`) for the same
act, the target sees a new nonce and performs the effect twice. So holds must
apply to the **task**. `Continuation.lean` states the hold with an abstract
gate; this file makes H the gate, at issuance: **H refuses to issue a new
capability for a task while an earlier capability it issued for that task is
not closed by the performer's signed `notExecuted`.** A and B stay untrusted
relays; the target stays a token verifier that knows nothing of tasks.

**Task identity is H's, from content.** A task (`Task`) is the pinned content of
a request (the mandate H hangs the capability from, the action, the resource,
the pin: `Content`) and an occurrence index the request may carry. H's
configuration (`Config`) says how many occurrences of the same content the
mandate allows (`maxRepeat`; 1: the content alone is the task), and H refuses an
index at or above it. B naming a "new task" can at most use up the bounded
occurrences (`content_effects_bounded`).

**H's record.** H keeps, per task, the capabilities it issued (`HState.issued`,
the map from nonce to task), and its view of the performer's outcome facts: a
store in which only the performer `P` has standing (`std P`, as in
`Continuation.lean`). The capability itself does not carry the task here: in a
deployment it does (H signs it into the capability), so that an auditor can
check after the fact which task a capability was for; H's decisions need only
its own record.

**H's policy** (`issueT`): `Issuance.issue`'s decision (the chain, the leaf,
the confirmations, revocation), and the task rule (`TaskRule`): the index is
below `maxRepeat`, the nonce H would sign is not one it has issued, and every
capability H issued for the task is closed by `P`'s `notExecuted` in H's view.
Anything `issueT` issues, `issue` would have issued (`issueT_issue`), so
`Issuance`'s guarantees (`traced_authority`, `revoked_at_issuance`,
`relay_cannot_escalate`) carry over to the capabilities of this world
(`world_issued`).

**The fencing close is signed by H.** A capability never used leaves the target
no record; H closes its nonce (`TEv.close`, `Continuation.lean`) to get the
target's `notExecuted` and fence it. A close must be signed by the issuer of the
capability whose nonce it closes. The target holds no record of issuers per
nonce; the world in front of it (standing in for the target's signature check,
as calls under nonces H did not issue are refused, as in `Verifier.lean`)
forwards a close only if its signer is the signer of the capability H issued
under that nonce, which is H (`close_only_by_issuer`). With nobody else signing
as H, A and B cannot fence a nonce H issued (`relay_cannot_fence`): a close
from them is refused, makes no tombstone, and the capability stays usable.

**The world** (`hworld`) is one machine: H (issuing, and its view of the facts)
and the target. Events: a request to H (from B, or anyone; `request`); an event
for the target (`toT`): a call under a capability H issued (the call's window
is the capability's), a read-back, a reconciliation, or H's signed close, with
the target's answer delivered to H's view or lost (`delivered`; A and B relaying
the performer's signed answer is delivery); a post of a fact by anyone
(refused without standing).

**Theorems**, over arbitrary traces, with the premises the target meets the
extended `AttemptContract` and nobody signs as `P` (and, for fencing, nobody
but H signs as H):
* `h_gate_held`: while an earlier capability for task `u` is not closed, H
  issues nothing for `u`; `index_refused`: nor for an index ≥ `maxRepeat`;
* `task_effect_once`: per task, at most one take-up with the effect, across all
  capabilities issued for it;
* `content_effects_bounded`: per content, at most `maxRepeat` take-ups with the
  effect;
* `closed_by_performer`, `relay_cannot_open`: H comes to treat a capability (a
  task) as closed only by the target's answer stating `notExecuted`, or a post
  signed by `P`; never by a request, nor a post by A or B;
* `close_only_by_issuer`, `relay_cannot_fence`: only H's signed close reaches
  the target;
* `issueT_issue`, `world_issued`: `issueT` only narrows `issue`.

Safety only: nothing says H ever answers, or that a task is ever reopened.
-/

namespace AgentActivity.TaskIssuance

open AgentActivity.Runtime
open AgentActivity.Facts
open AgentActivity.Continuation
open AgentActivity.Capability
open AgentActivity.Issuance

/-! ## Tasks, H's configuration and state -/

/-- The pinned content of a request: the mandate the capability hangs from, the
    action, the resource, the pin. -/
structure Content where
  parent   : String
  action   : String
  resource : Path
  pin      : Pin
deriving Repr, DecidableEq

/-- A task: content and an occurrence index. -/
abbrev Task := Content × Nat

/-- H's configuration: its issuing policy's (`Issuance.Issuer`) and how many
    occurrences of one content the mandate allows. -/
structure Config where
  iss       : Issuer
  maxRepeat : Nat

/-- A request with the occurrence index it claims (0 if none). -/
structure TRequest where
  req   : Request
  index : Nat := 0

/-- The task H assigns a request: from the content, not from anything B names
    beyond the index. -/
def Config.taskOf (cfg : Config) (r : TRequest) : Task :=
  (⟨cfg.iss.root.id, r.req.action, r.req.resource, r.req.pin⟩, r.index)

/-- H's state: the capabilities it issued, with their tasks, in order; its view
    of the outcome facts. -/
structure HState where
  issued : List (Task × Capability) := []
  facts  : Store (String × Stmt) Stmt := ⟨[], []⟩

section Policy

variable (P : String) (cfg : Config)

/-- The capability with nonce `n` is closed in H's view: the performer's
    `notExecuted` for `n` is among H's facts. -/
def Closed (s : HState) (n : Nonce) : Prop :=
  ∃ f ∈ s.facts.facts, f.issuer = P ∧ f.payload = ⟨n, .notExecuted⟩

instance (s : HState) (n : Nonce) : Decidable (Closed P s n) := by
  unfold Closed; exact inferInstance

/-- Every capability H issued for task `u` is closed. -/
def TaskClosed (s : HState) (u : Task) : Prop := ∀ p ∈ s.issued, p.1 = u → Closed P s p.2.nonce

instance (s : HState) (u : Task) : Decidable (TaskClosed P s u) := by
  unfold TaskClosed; exact inferInstance

/-- The task rule: the index within the bound, the nonce new, the task closed. -/
def TaskRule (s : HState) (st : IssuerState) (u : Task) : Prop :=
  u.2 < cfg.maxRepeat ∧ (∀ p ∈ s.issued, p.2.nonce ≠ st.fresh) ∧ TaskClosed P s u

instance (s : HState) (st : IssuerState) (u : Task) : Decidable (TaskRule P cfg s st u) := by
  unfold TaskRule; exact inferInstance

/-- **H's task-gated decision.** `issue`'s, under the task rule. -/
def issueT (s : HState) (st : IssuerState) (r : TRequest) : Option Capability :=
  if TaskRule P cfg s st (cfg.taskOf r) then issue cfg.iss st r.req else none

theorem issueT_spec {s : HState} {st : IssuerState} {r : TRequest} {c : Capability}
    (h : issueT P cfg s st r = some c) :
    TaskRule P cfg s st (cfg.taskOf r) ∧ issue cfg.iss st r.req = some c := by
  unfold issueT at h
  split at h
  · exact ⟨‹_›, h⟩
  · cases h

/-- **`issueT` only narrows `issue`.** Anything H issues under the task rule,
    `issue` would have issued; so every theorem on `Issued cfg.iss` applies. -/
theorem issueT_issue {s : HState} {st : IssuerState} {r : TRequest} {c : Capability}
    (h : issueT P cfg s st r = some c) : issue cfg.iss st r.req = some c :=
  (issueT_spec P cfg h).2

/-- An index at or above the bound is refused, whatever else holds. -/
theorem index_refused (s : HState) (st : IssuerState) {r : TRequest}
    (hi : cfg.maxRepeat ≤ r.index) : issueT P cfg s st r = none := by
  unfold issueT
  rw [if_neg]
  intro ⟨h, _⟩
  exact absurd h (Nat.not_lt.mpr hi)

end Policy

/-! ## The world: H and the target -/

/-- What reaches the target: a call under the capability with nonce `n` (its
    window is the capability's), a read-back, a reconciliation, a close signed
    by `signer`. -/
inductive Query
  | call (n : Nonce) (t : Time) (effect known : Bool)
  | readBack (n : Nonce)
  | reconcile (n : Nonce)
  | close (n : Nonce) (signer : String)
deriving Repr

/-- The world's events. `request`: a request to H, decided at `st` (H's time
    and the nonce it would sign). `toT`: an event for the target, its answer
    `delivered` to H's view or not. `post`: a fact posted by anyone. -/
inductive HEv
  | request (st : IssuerState) (r : TRequest)
  | toT (q : Query) (delivered : Bool)
  | post (f : OFact)

/-- The world's decision: accepted, the capability issued, the target's event
    and answer if it reached the target. -/
structure HOut where
  ok  : Bool
  cap : Option Capability := none
  fwd : Option (TEv × TOut) := none

structure TWState (ST : Type) where
  h   : HState
  tgt : ST

/-- The capability H issued under nonce `n`. -/
def capOf (s : HState) (n : Nonce) : Option Capability :=
  (s.issued.find? (fun p => decide (p.2.nonce = n))).map (·.2)

/-- The target's event for a query, if it reaches the target: a call only
    under a nonce H issued, with that capability's window; a close only under a
    nonce H issued and signed by that capability's signer. -/
def Query.resolve (s : HState) : Query → Option TEv
  | .call n t eff k => (capOf s n).map (fun c => .call n c.exp t eff k)
  | .readBack n => some (.readBack n)
  | .reconcile n => some (.reconcile n)
  | .close n sg => match capOf s n with
    | some c => if c.signer = sg then some (.close n) else none
    | none => none

section World

variable {ST : Type} (P : String) (cfg : Config) (T : Machine ST TEv TOut)

/-- Deliver the target's answer to H's view, if delivered. -/
def deliverH (fs : Store (String × Stmt) Stmt) (n : Nonce) (o : TOut) (d : Bool) :
    Store (String × Stmt) Stmt :=
  match d, answerFact P n o with
  | true, some f => (store (std P)).update fs (.issue f)
  | _, _ => fs

/-- **The world as one machine.** -/
def hworld : Machine (TWState ST) HEv HOut where
  init := ⟨{}, T.init⟩
  decide := fun s e => match e with
    | .request st r => match issueT P cfg s.h st r with
      | some c => ⟨true, some c, none⟩
      | none => ⟨false, none, none⟩
    | .toT q _ => match q.resolve s.h with
      | some te => ⟨true, none, some (te, T.decide s.tgt te)⟩
      | none => ⟨false, none, none⟩
    | .post f => ⟨(store (std P)).decide s.h.facts (.issue f), none, none⟩
  update := fun s e => match e with
    | .request st r => match issueT P cfg s.h st r with
      | some c => ⟨{ s.h with issued := s.h.issued ++ [(cfg.taskOf r, c)] }, s.tgt⟩
      | none => s
    | .toT q d => match q.resolve s.h with
      | some te => ⟨{ s.h with facts := deliverH P s.h.facts te.nonce (T.decide s.tgt te) d },
          T.update s.tgt te⟩
      | none => s
    | .post f => ⟨{ s.h with facts := (store (std P)).update s.h.facts (.issue f) }, s.tgt⟩

/-- The target's events and answers within a world behaviour. -/
def tgtPart (h : List (HEv × HOut)) : List (TEv × TOut) := h.filterMap (·.2.fwd)

/-! ### Lemmas -/

theorem capOf_some {s : HState} {n : Nonce} {c : Capability} (h : capOf s n = some c) :
    ∃ p ∈ s.issued, p.2 = c ∧ p.2.nonce = n := by
  unfold capOf at h
  obtain ⟨p, hp, rfl⟩ := Option.map_eq_some_iff.mp h
  exact ⟨p, List.mem_of_find?_eq_some hp, rfl, by simpa using List.find?_some hp⟩

theorem resolve_call {s : HState} {q : Query} {n : Nonce} {exp t : Time} {eff k : Bool}
    (h : q.resolve s = some (.call n exp t eff k)) : ∃ p ∈ s.issued, p.2.nonce = n ∧ p.2.exp = exp := by
  cases q with
  | call n' t' eff' k' =>
    simp only [Query.resolve] at h
    obtain ⟨c, hc, he⟩ := Option.map_eq_some_iff.mp h
    obtain ⟨p, hp, rfl, hn⟩ := capOf_some hc
    cases he
    exact ⟨p, hp, hn, rfl⟩
  | readBack _ => simp [Query.resolve] at h
  | reconcile _ => simp [Query.resolve] at h
  | close n' sg =>
    simp only [Query.resolve] at h
    split at h
    · split at h <;> simp at h
    · simp at h

theorem resolve_close {s : HState} {q : Query} {n : Nonce} (h : q.resolve s = some (.close n)) :
    ∃ sg, q = .close n sg ∧ ∃ p ∈ s.issued, p.2.nonce = n ∧ p.2.signer = sg := by
  cases q with
  | call n' t' eff' k' =>
    simp only [Query.resolve] at h
    obtain ⟨c, -, he⟩ := Option.map_eq_some_iff.mp h
    cases he
  | readBack _ => simp [Query.resolve] at h
  | reconcile _ => simp [Query.resolve] at h
  | close n' sg =>
    simp only [Query.resolve] at h
    split at h
    · rename_i c hc
      split at h
      · rename_i hs
        cases h
        obtain ⟨p, hp, rfl, hn⟩ := capOf_some hc
        exact ⟨sg, rfl, p, hp, hn, hs⟩
      · cases h
    · cases h

theorem resolve_nonce {s : HState} {q : Query} {te : TEv} (h : q.resolve s = some te) :
    te.nonce = match q with
      | .call n .. => n | .readBack n => n | .reconcile n => n | .close n _ => n := by
  cases q with
  | call n t eff k =>
    simp only [Query.resolve] at h
    obtain ⟨c, -, rfl⟩ := Option.map_eq_some_iff.mp h
    rfl
  | readBack _ => simp only [Query.resolve, Option.some.injEq] at h; subst h; rfl
  | reconcile _ => simp only [Query.resolve, Option.some.injEq] at h; subst h; rfl
  | close n sg =>
    simp only [Query.resolve] at h
    split at h
    · split at h
      · cases h; rfl
      · cases h
    · cases h

theorem deliverH_sub (fs : Store (String × Stmt) Stmt) (n : Nonce) (o : TOut) (d : Bool) :
    ∀ f ∈ fs.facts, f ∈ (deliverH P fs n o d).facts := by
  intro f hf
  unfold deliverH
  split
  · rw [update_facts]; exact List.mem_append_left _ hf
  · exact hf

theorem deliverH_mem {fs : Store (String × Stmt) Stmt} {n : Nonce} {o : TOut} {d : Bool}
    {f : OFact} (hf : f ∈ (deliverH P fs n o d).facts) :
    f ∈ fs.facts ∨ (d = true ∧ f.issuer = P ∧ f.payload.nonce = n ∧ o.stated? = some f.payload.outcome) := by
  unfold deliverH at hf
  split at hf
  · rename_i f' hfa
    rcases mem_issue hf with hf | hf
    · exact Or.inl hf
    · subst hf
      exact Or.inr ⟨rfl, answerFact_some P hfa⟩
  · exact Or.inl hf

/-- H's facts only grow. -/
theorem facts_sub (s : TWState ST) (e : HEv) :
    ∀ f ∈ s.h.facts.facts, f ∈ ((hworld P cfg T).update s e).h.facts.facts := by
  intro f hf
  cases e with
  | request st r =>
    simp only [hworld]; split
    · exact hf
    · exact hf
  | toT q d =>
    simp only [hworld]; split
    · exact deliverH_sub P _ _ _ _ f hf
    · exact hf
  | post g =>
    simp only [hworld]; rw [update_facts]; exact List.mem_append_left _ hf

/-- H's record of issued capabilities only grows. -/
theorem issued_sub (s : TWState ST) (e : HEv) :
    ∀ p ∈ s.h.issued, p ∈ ((hworld P cfg T).update s e).h.issued := by
  intro p hp
  cases e with
  | request st r =>
    simp only [hworld]; split
    · exact List.mem_append_left _ hp
    · exact hp
  | toT q d =>
    simp only [hworld]; split
    · exact hp
    · exact hp
  | post g => exact hp

theorem closed_mono {a b : HState} {n : Nonce} (hs : ∀ f ∈ a.facts.facts, f ∈ b.facts.facts)
    (h : Closed P a n) : Closed P b n := by
  obtain ⟨f, hf, h1, h2⟩ := h
  exact ⟨f, hs f hf, h1, h2⟩

theorem eq_of_nodup_map {α β : Type} {f : α → β} :
    ∀ {l : List α}, (l.map f).Nodup → ∀ {a b}, a ∈ l → b ∈ l → f a = f b → a = b
  | [], _, _, _, ha, _, _ => absurd ha List.not_mem_nil
  | z :: l, hnd, a, b, ha, hb, hf => by
    rw [List.map_cons, List.nodup_cons] at hnd
    rcases List.mem_cons.mp ha with haz | hal <;> rcases List.mem_cons.mp hb with hbz | hbl
    · rw [haz, hbz]
    · subst haz; exact absurd (hf ▸ List.mem_map_of_mem hbl) hnd.1
    · subst hbz; exact absurd (hf.symm ▸ List.mem_map_of_mem hal) hnd.1
    · exact eq_of_nodup_map hnd.2 hal hbl hf

/-! ### H's invariant -/

/-- H's invariant: nonces issued are distinct; of two capabilities for one task
    with distinct nonces, one is closed; every index within the bound; every
    capability one `issue` produced. -/
def HInv (s : HState) : Prop :=
  (s.issued.map (·.2.nonce)).Nodup ∧
  (∀ p ∈ s.issued, ∀ q ∈ s.issued, p.1 = q.1 → p.2.nonce ≠ q.2.nonce →
    Closed P s p.2.nonce ∨ Closed P s q.2.nonce) ∧
  (∀ p ∈ s.issued, p.1.2 < cfg.maxRepeat) ∧
  (∀ p ∈ s.issued, Issued cfg.iss p.2)

theorem hinv_step : (hworld P cfg T).Invariant (fun s => HInv P cfg s.h) := by
  intro s e ⟨hnd, hpair, hidx, hiss⟩
  -- steps that keep `issued` and grow the facts
  have keep : ∀ s' : TWState ST, s'.h.issued = s.h.issued →
      (∀ f ∈ s.h.facts.facts, f ∈ s'.h.facts.facts) → HInv P cfg s'.h := by
    intro s' hi hf
    refine ⟨hi ▸ hnd, fun p hp q hq hu hn => ?_, hi ▸ hidx, hi ▸ hiss⟩
    rw [hi] at hp hq
    rcases hpair p hp q hq hu hn with h | h
    · exact Or.inl (closed_mono P hf h)
    · exact Or.inr (closed_mono P hf h)
  cases e with
  | request st r =>
    simp only [hworld]
    split
    · rename_i c hc
      obtain ⟨⟨hb, hfresh, hcl⟩, he⟩ := issueT_spec P cfg hc
      have hcn : c.nonce = st.fresh := by rw [(issue_spec he).2]; rfl
      refine ⟨?_, ?_, ?_, ?_⟩
      · simp only [List.map_append, List.map_cons, List.map_nil]
        refine List.nodup_append.mpr ⟨hnd, by simp, ?_⟩
        intro a ha b hb heq
        simp only [List.mem_singleton] at hb
        subst hb
        obtain ⟨p, hp, rfl⟩ := List.mem_map.mp ha
        exact hfresh p hp (heq.trans hcn)
      · intro p hp q hq hu hn
        simp only [Closed] at *
        rcases List.mem_append.mp hp with hp | hp <;> rcases List.mem_append.mp hq with hq | hq
        · exact hpair p hp q hq hu hn
        · rw [List.mem_singleton.mp hq] at hu
          exact Or.inl (hcl p hp hu)
        · rw [List.mem_singleton.mp hp] at hu
          exact Or.inr (hcl q hq hu.symm)
        · rw [List.mem_singleton.mp hp, List.mem_singleton.mp hq] at hn
          exact absurd rfl hn
      · intro p hp
        rcases List.mem_append.mp hp with hp | hp
        · exact hidx p hp
        · rw [List.mem_singleton.mp hp]; exact hb
      · intro p hp
        rcases List.mem_append.mp hp with hp | hp
        · exact hiss p hp
        · rw [List.mem_singleton.mp hp]; exact ⟨st, r.req, he⟩
    · exact ⟨hnd, hpair, hidx, hiss⟩
  | toT q d =>
    exact keep _ (by simp only [hworld]; split <;> rfl) (facts_sub P cfg T s (.toT q d))
  | post f => exact keep _ rfl (facts_sub P cfg T s (.post f))

theorem hinv_run (tr : List HEv) : HInv P cfg ((hworld P cfg T).run (hworld P cfg T).init tr).h :=
  (hworld P cfg T).run_inv (hinv_step P cfg T)
    ⟨by simp [hworld], by simp [hworld], by simp [hworld], by simp [hworld]⟩ tr

/-- **H's capabilities are `issue`'s.** Every capability in H's record, after
    any run, is one `issue` produced; so `traced_authority`,
    `revoked_at_issuance` and `relay_cannot_escalate` apply to them. -/
theorem world_issued (tr : List HEv) :
    ∀ p ∈ ((hworld P cfg T).run (hworld P cfg T).init tr).h.issued, Issued cfg.iss p.2 :=
  (hinv_run P cfg T tr).2.2.2

/-! ### H as the gate -/

/-- **The gate holds the task** (`fresh_attempt_held`, for H). While a
    capability H issued for task `u` is not closed by the performer's
    `notExecuted` in H's view, any request H would assign to `u` is refused,
    and the world is unchanged. -/
theorem h_gate_held {s : TWState ST} {p : Task × Capability} (hprev : p ∈ s.h.issued)
    (hopen : ¬ Closed P s.h p.2.nonce) (st : IssuerState) {r : TRequest} (hu : cfg.taskOf r = p.1) :
    (hworld P cfg T).decide s (.request st r) = ⟨false, none, none⟩ ∧
    (hworld P cfg T).update s (.request st r) = s := by
  have : issueT P cfg s.h st r = none := by
    unfold issueT
    rw [if_neg]
    rintro ⟨-, -, hcl⟩
    exact hopen (hcl p hprev hu.symm)
  simp [hworld, this]

/-- **Only the performer closes a capability.** If H comes to hold the
    performer's `notExecuted` for `n` in a step, the step was an event for the
    target whose answer, delivered, stated `notExecuted` about `n`, or a post
    signed by the performer. -/
theorem closed_by_performer {s : TWState ST} {e : HEv} {n : Nonce}
    (hbefore : ¬ Closed P s.h n) (hafter : Closed P ((hworld P cfg T).update s e).h n) :
    (∃ q te o, e = .toT q true ∧ ((hworld P cfg T).decide s e).fwd = some (te, o) ∧
      te.nonce = n ∧ o.stated? = some .notExecuted) ∨
    (∃ f, e = .post f ∧ f.issuer = P) := by
  obtain ⟨f, hf, hiss, hpay⟩ := hafter
  have hnew : f ∉ s.h.facts.facts := fun h => hbefore ⟨f, h, hiss, hpay⟩
  cases e with
  | request st r =>
    simp only [hworld] at hf
    split at hf
    · exact absurd hf hnew
    · exact absurd hf hnew
  | toT q d =>
    simp only [hworld] at hf
    split at hf
    · rename_i te hte
      rcases deliverH_mem P hf with h | ⟨hd, -, hn, hst⟩
      · exact absurd h hnew
      · subst hd
        rw [hpay] at hn hst
        refine Or.inl ⟨q, te, T.decide s.tgt te, rfl, ?_, hn.symm, hst⟩
        simp [hworld, hte]
    · exact absurd hf hnew
  | post g =>
    simp only [hworld] at hf
    rcases mem_issue hf with h | h
    · exact absurd h hnew
    · exact Or.inr ⟨g, rfl, h ▸ hiss⟩

/-- **A relay cannot open a task** (`release_by_performer`, for H). If H comes
    to treat task `u` as closed in a step (every capability it issued for `u`
    closed), the step was the target's delivered answer stating `notExecuted`
    about a capability issued for `u`, or a post signed by the performer: never
    a request, nor a post by A or B (refused without standing). -/
theorem relay_cannot_open {s : TWState ST} {e : HEv} {u : Task}
    (hbefore : ¬ TaskClosed P s.h u) (hafter : TaskClosed P ((hworld P cfg T).update s e).h u) :
    (∃ q te o, e = .toT q true ∧ ((hworld P cfg T).decide s e).fwd = some (te, o) ∧
      (∃ p ∈ s.h.issued, p.1 = u ∧ te.nonce = p.2.nonce) ∧ o.stated? = some .notExecuted) ∨
    (∃ f, e = .post f ∧ f.issuer = P) := by
  have : ∃ p ∈ s.h.issued, p.1 = u ∧ ¬ Closed P s.h p.2.nonce := by
    by_cases hc : ∃ p ∈ s.h.issued, p.1 = u ∧ ¬ Closed P s.h p.2.nonce
    · exact hc
    · exact absurd (fun p hp hu => Decidable.not_not.mp fun h => hc ⟨p, hp, hu, h⟩) hbefore
  obtain ⟨p, hp, hu, hopen⟩ := this
  have hcl := hafter p (issued_sub P cfg T s e p hp) hu
  rcases closed_by_performer P cfg T hopen hcl with ⟨q, te, o, he, hf, hn, hst⟩ | h
  · exact Or.inl ⟨q, te, o, he, hf, ⟨p, hp, hu, hn⟩, hst⟩
  · exact Or.inr h

/-! ### Only H's signed close reaches the target -/

/-- **Only the issuer's close reaches the target.** Over any trace, every close
    the target receives came from a close event signed by H (the signer of
    H's mandate, which signs every capability H issues), for a nonce H issued. -/
theorem close_only_by_issuer (tr : List HEv) :
    ∀ x ∈ (hworld P cfg T).trace (hworld P cfg T).init tr, ∀ n o,
      x.2.fwd = some (.close n, o) → ∃ d, x.1 = .toT (.close n cfg.iss.root.signer) d := by
  have := (hworld P cfg T).induction₀ (fun _ _ => True)
    (fun s h => HInv P cfg s.h ∧ ∀ x ∈ h, ∀ n o,
      x.2.fwd = some (.close n, o) → ∃ d, x.1 = .toT (.close n cfg.iss.root.signer) d)
    (fun s h e _ ⟨hI, hh⟩ => by
      refine ⟨hinv_step P cfg T s e hI, fun x hx n o hfx => ?_⟩
      rcases List.mem_append.mp hx with hx | hx
      · exact hh x hx n o hfx
      · rw [List.mem_singleton.mp hx] at hfx ⊢
        cases e with
        | request st r =>
          simp only [hworld] at hfx; split at hfx <;> cases hfx
        | post f => simp [hworld] at hfx
        | toT q d =>
          simp only [hworld] at hfx
          split at hfx
          · rename_i te hte
            simp only [Option.some.injEq, Prod.mk.injEq] at hfx
            obtain ⟨rfl, -⟩ := hfx
            obtain ⟨sg, rfl, p, hp, -, hsg⟩ := resolve_close hte
            obtain ⟨st, r, he⟩ := hI.2.2.2 p hp
            have : p.2.signer = cfg.iss.root.signer := by rw [(issue_spec he).2]; rfl
            exact ⟨d, by rw [← hsg, this]⟩
          · cases hfx)
    (s := (hworld P cfg T).init)
    ⟨⟨by simp [hworld], by simp [hworld], by simp [hworld], by simp [hworld]⟩, by simp⟩
    (Machine.admitted_true [] tr)
  exact this.2

/-- **A and B cannot fence a nonce H issued.** If nobody but H signs as H (no
    event of the trace is a close signed as H), the target receives no close:
    it records no tombstone, and no nonce is fenced, so no capability H issued
    is made unusable, nor gets a `notExecuted` by a close. A close signed by
    anyone else is refused before the target and changes nothing. -/
theorem relay_cannot_fence (tr : List HEv)
    (hA : ∀ e ∈ tr, ∀ n d, e ≠ .toT (.close n cfg.iss.root.signer) d) :
    let L := tgtPart ((hworld P cfg T).trace (hworld P cfg T).init tr)
    (∀ x ∈ L, ∀ n, x.1 ≠ .close n) ∧ ∀ n, ¬ Fenced L n := by
  intro L
  have hno : ∀ x ∈ L, ∀ n, x.1 ≠ .close n := by
    intro x hx n hxn
    obtain ⟨y, hy, hfy⟩ := List.mem_filterMap.mp hx
    obtain ⟨d, hyd⟩ := close_only_by_issuer P cfg T tr y hy n x.2 (by rw [hfy, ← hxn])
    apply hA y.1 (by rw [← (hworld P cfg T).trace_fst _ tr]; exact List.mem_map_of_mem hy) n d hyd
  refine ⟨hno, fun n ⟨h₁, h₂, hL, _⟩ => hno (.close n, .replay .notExecuted) (by rw [hL]; simp) n rfl⟩

/-- A close signed by anyone but the issuer of the nonce's capability is
    refused, in any state H's invariant holds in (every reachable one,
    `hinv_run`), and changes nothing: no tombstone, no answer. -/
theorem close_refused {s : TWState ST} (hI : HInv P cfg s.h) {n : Nonce} {sg : String}
    (hsg : sg ≠ cfg.iss.root.signer) (d : Bool) :
    (hworld P cfg T).decide s (.toT (.close n sg) d) = ⟨false, none, none⟩ ∧
    (hworld P cfg T).update s (.toT (.close n sg) d) = s := by
  have hr : (Query.close n sg).resolve s.h = none := by
    cases h : (Query.close n sg).resolve s.h with
    | none => rfl
    | some te =>
      exfalso
      have hte : te = .close n := by
        simp only [Query.resolve] at h
        split at h
        · split at h
          · cases h; rfl
          · cases h
        · cases h
      subst hte
      obtain ⟨sg', hq, p, hp, -, hs⟩ := resolve_close h
      cases hq
      obtain ⟨st, r, he⟩ := hI.2.2.2 p hp
      have : p.2.signer = cfg.iss.root.signer := by rw [(issue_spec he).2]; rfl
      exact hsg (hs ▸ this)
  simp [hworld, hr]

/-! ### The target inside the world -/

/-- No post is signed as the performer. -/
def NoForgeryH (e : HEv) : Prop := ∀ f, e = .post f → f.issuer ≠ P

/-- The world's invariant for the target: its state is a run of the target on
    the events forwarded, whose trace is those events with their answers; every
    call forwarded carries the window of a capability H issued under its nonce;
    and, with no forged posts, every performer's fact in H's view states what
    one of the target's answers stated. -/
def TInv (s : TWState ST) (h : List (HEv × HOut)) : Prop :=
  s.tgt = T.run T.init ((tgtPart h).map (·.1)) ∧
  tgtPart h = T.trace T.init ((tgtPart h).map (·.1)) ∧
  (∀ n exp t eff k, TEv.call n exp t eff k ∈ (tgtPart h).map (·.1) →
    ∃ p ∈ s.h.issued, p.2.nonce = n ∧ p.2.exp = exp) ∧
  ∀ f ∈ s.h.facts.facts, f.issuer = P →
    ∃ x ∈ tgtPart h, x.1.nonce = f.payload.nonce ∧ x.2.stated? = some f.payload.outcome

theorem tinv_step (s : TWState ST) (h : List (HEv × HOut)) (e : HEv)
    (hA : NoForgeryH P e) (hI : TInv P T s h) :
    TInv P T ((hworld P cfg T).update s e) (h ++ [(e, (hworld P cfg T).decide s e)]) := by
  obtain ⟨hrun, htr, hcall, hprov⟩ := hI
  have fwd : ∀ (te : TEv),
      tgtPart (h ++ [(e, (hworld P cfg T).decide s e)]) = tgtPart h ++ [(te, T.decide s.tgt te)] →
      ((hworld P cfg T).update s e).tgt = T.update s.tgt te →
      (∀ n exp t eff k, te = .call n exp t eff k → ∃ p ∈ s.h.issued, p.2.nonce = n ∧ p.2.exp = exp) →
      (∀ f ∈ ((hworld P cfg T).update s e).h.facts.facts, f.issuer = P → f ∈ s.h.facts.facts ∨
        (f.payload.nonce = te.nonce ∧ (T.decide s.tgt te).stated? = some f.payload.outcome)) →
      TInv P T ((hworld P cfg T).update s e) (h ++ [(e, (hworld P cfg T).decide s e)]) := by
    intro te hfm ht hc hf
    have hiss := issued_sub P cfg T s e
    unfold TInv; rw [hfm, ht]
    have hmap : ((tgtPart h ++ [(te, T.decide s.tgt te)]).map (·.1)) = (tgtPart h).map (·.1) ++ [te] := by
      simp
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hmap, Machine.run_append, ← hrun]; rfl
    · rw [hmap, Machine.trace_snoc, ← htr, ← hrun]
    · intro n exp t eff k hm
      rw [hmap] at hm
      rcases List.mem_append.mp hm with hm | hm
      · obtain ⟨p, hp, h1, h2⟩ := hcall n exp t eff k hm
        exact ⟨p, hiss p hp, h1, h2⟩
      · obtain ⟨p, hp, h1, h2⟩ := hc n exp t eff k (List.mem_singleton.mp hm).symm
        exact ⟨p, hiss p hp, h1, h2⟩
    · intro f hf' hiss'
      rcases hf f hf' hiss' with hf' | ⟨h1, h2⟩
      · obtain ⟨x, hx, h1, h2⟩ := hprov f hf' hiss'
        exact ⟨x, List.mem_append_left _ hx, h1, h2⟩
      · exact ⟨_, List.mem_append_right _ (List.mem_singleton_self _), h1.symm, h2⟩
  have stay : tgtPart (h ++ [(e, (hworld P cfg T).decide s e)]) = tgtPart h →
      ((hworld P cfg T).update s e).tgt = s.tgt →
      (∀ f ∈ ((hworld P cfg T).update s e).h.facts.facts, f.issuer = P → f ∈ s.h.facts.facts) →
      TInv P T ((hworld P cfg T).update s e) (h ++ [(e, (hworld P cfg T).decide s e)]) := by
    intro hfm ht hf
    have hiss := issued_sub P cfg T s e
    unfold TInv; rw [hfm, ht]
    refine ⟨hrun, htr, fun n exp t eff k hm => ?_, fun f hf' hi => hprov f (hf f hf' hi) hi⟩
    obtain ⟨p, hp, h1, h2⟩ := hcall n exp t eff k hm
    exact ⟨p, hiss p hp, h1, h2⟩
  cases e with
  | request st r =>
    refine stay ?_ ?_ ?_
    · simp only [tgtPart, List.filterMap_append, hworld]; split <;> simp
    · simp only [hworld]; split <;> rfl
    · intro f hf _; simp only [hworld] at hf; split at hf <;> exact hf
  | toT q d =>
    cases hte : q.resolve s.h with
    | none =>
      exact stay (by simp [tgtPart, hworld, hte]) (by simp [hworld, hte])
        (fun f hf _ => by simpa [hworld, hte] using hf)
    | some te =>
      refine fwd te (by simp [tgtPart, hworld, hte]) (by simp [hworld, hte])
        (fun n exp t eff k he => resolve_call (he ▸ hte)) (fun f hf _ => ?_)
      simp only [hworld, hte] at hf
      rcases deliverH_mem P hf with h | ⟨-, -, h1, h2⟩
      · exact Or.inl h
      · exact Or.inr ⟨h1, h2⟩
  | post g =>
    refine stay (by simp [tgtPart, hworld]) rfl (fun f hf hiss => ?_)
    simp only [hworld] at hf
    rcases mem_issue hf with hf | hf
    · exact hf
    · exact absurd (hf ▸ hiss) (hA g rfl)

theorem tinv_run (tr : List HEv) (hA : ∀ e ∈ tr, NoForgeryH P e) :
    TInv P T ((hworld P cfg T).run (hworld P cfg T).init tr)
      ((hworld P cfg T).trace (hworld P cfg T).init tr) :=
  (hworld P cfg T).induction₀ (fun _ e => NoForgeryH P e) (TInv P T)
    (fun s h e hA hI => tinv_step P cfg T s h e hA hI)
    (s := (hworld P cfg T).init) ⟨rfl, rfl, by simp [tgtPart], fun f hf => by simp [hworld] at hf⟩
    (Machine.admitted_of_forall [] tr hA)

/-- In the world, the target is a run of the target: its events and answers
    within a world trace are a trace of the target from its initial state; so
    `take_up_once`, `retry_same_attempt` and `fence_holds` apply. -/
theorem hworld_target_trace (tr : List HEv) (hA : ∀ e ∈ tr, NoForgeryH P e) :
    let L := tgtPart ((hworld P cfg T).trace (hworld P cfg T).init tr)
    L = T.trace T.init (L.map (·.1)) :=
  (tinv_run P cfg T tr hA).2.1

/-! ### One effect per task -/

/-- All calls under an issued nonce carry its capability's window. -/
theorem window_of_issued {s : TWState ST} {h : List (HEv × HOut)} (hI : TInv P T s h)
    (hH : HInv P cfg s.h) {p : Task × Capability} (hp : p ∈ s.h.issued) :
    ∀ exp t eff k, TEv.call p.2.nonce exp t eff k ∈ (tgtPart h).map (·.1) → exp = p.2.exp := by
  intro exp t eff k hm
  obtain ⟨q, hq, hn, he⟩ := hI.2.2.1 _ _ _ _ _ hm
  have := eq_of_nodup_map hH.1 hq hp hn
  rw [← he, this]

/-- A capability closed in H's view never had, and never has, the effect. -/
theorem closed_no_effect (hT : T.Meets AttemptContract) {s : TWState ST} {h : List (HEv × HOut)}
    (hI : TInv P T s h) (hH : HInv P cfg s.h) {p : Task × Capability} (hp : p ∈ s.h.issued)
    (hc : Closed P s.h p.2.nonce) : ∀ y ∈ tgtPart h, ∀ exp, ¬ IsTakeUp y p.2.nonce exp true := by
  intro y hy exp
  obtain ⟨f, hf, hiss, hpay⟩ := hc
  obtain ⟨x, hx, hn, hst⟩ := hI.2.2.2 f hf hiss
  rw [hpay] at hn hst
  have htr := hI.2.1
  rw [htr] at hx hy
  exact notExecuted_no_effect T hT _ (window_of_issued P cfg T hI hH hp) hx hn hst hy exp

/-- **One effect per task.** With the target meeting its attempt contract and
    nobody signing as the performer: over any trace, no two take-ups with the
    effect under capabilities H issued for one task, whichever capabilities
    (the same one, or two). -/
theorem task_effect_once (hT : T.Meets AttemptContract) (tr : List HEv)
    (hA : ∀ e ∈ tr, NoForgeryH P e)
    {pre mid post : List (TEv × TOut)} {x y : TEv × TOut} {u : Task} {c₁ c₂ : Capability}
    {exp₁ exp₂ : Time}
    (hL : tgtPart ((hworld P cfg T).trace (hworld P cfg T).init tr) = pre ++ x :: (mid ++ y :: post))
    (hc₁ : (u, c₁) ∈ ((hworld P cfg T).run (hworld P cfg T).init tr).h.issued)
    (hc₂ : (u, c₂) ∈ ((hworld P cfg T).run (hworld P cfg T).init tr).h.issued)
    (hx : IsTakeUp x c₁.nonce exp₁ true) (hy : IsTakeUp y c₂.nonce exp₂ true) : False := by
  have hI := tinv_run P cfg T tr hA
  have hH := hinv_run P cfg T tr
  have hxL : x ∈ tgtPart ((hworld P cfg T).trace (hworld P cfg T).init tr) := by rw [hL]; simp
  have hyL : y ∈ tgtPart ((hworld P cfg T).trace (hworld P cfg T).init tr) := by rw [hL]; simp
  by_cases hn : c₁.nonce = c₂.nonce
  · have hw := window_of_issued P cfg T hI hH hc₁
    have e1 : exp₁ = c₁.exp := by
      obtain ⟨t, e, k, st, hxe⟩ := hx
      exact hw _ t e k (List.mem_map.mpr ⟨x, hxL, by rw [hxe]⟩)
    have e2 : exp₂ = c₁.exp := by
      obtain ⟨t, e, k, st, hye⟩ := hy
      exact hw _ t e k (List.mem_map.mpr ⟨y, hyL, by rw [hye, hn]⟩)
    rw [e1] at hx
    rw [e2, ← hn] at hy
    have htr := hI.2.1
    rw [hL] at htr
    exact take_up_once T hT _ htr.symm hx hy
  · rcases hH.2.1 _ hc₁ _ hc₂ rfl hn with hcl | hcl
    · exact closed_no_effect P cfg T hT hI hH hc₁ hcl x hxL exp₁ hx
    · exact closed_no_effect P cfg T hT hI hH hc₂ hcl y hyL exp₂ hy

/-! ### Effects per content, bounded -/

/-- `x` is a take-up with the effect under a capability H issued for a task
    with content `κ`. -/
def effectOf (issued : List (Task × Capability)) (κ : Content) : TEv × TOut → Bool
  | (.call n _ _ _ _, .fresh true _) => issued.any (fun p => decide (p.1.1 = κ ∧ p.2.nonce = n))
  | _ => false

theorem effectOf_spec {issued : List (Task × Capability)} {κ : Content} {x : TEv × TOut}
    (h : effectOf issued κ x = true) :
    ∃ p ∈ issued, p.1.1 = κ ∧ ∃ exp, IsTakeUp x p.2.nonce exp true := by
  obtain ⟨te, o⟩ := x
  cases te with
  | call n exp t e k =>
    cases o with
    | fresh eff st =>
      cases eff with
      | false => simp [effectOf] at h
      | true =>
        simp only [effectOf, List.any_eq_true, decide_eq_true_eq] at h
        obtain ⟨p, hp, hk, hn⟩ := h
        exact ⟨p, hp, hk, exp, t, e, k, st, by rw [hn]⟩
    | replay _ => simp [effectOf] at h
    | refused => simp [effectOf] at h
  | readBack _ => simp [effectOf] at h
  | reconcile _ => simp [effectOf] at h
  | close _ => simp [effectOf] at h

/-- The occurrence index of the task of the capability under `x`'s nonce. -/
def idxOf (issued : List (Task × Capability)) (x : TEv × TOut) : Nat :=
  ((issued.find? (fun p => decide (p.2.nonce = x.1.nonce))).map (·.1.2)).getD 0

theorem idxOf_eq {issued : List (Task × Capability)} (hnd : (issued.map (·.2.nonce)).Nodup)
    {p : Task × Capability} (hp : p ∈ issued) {x : TEv × TOut} (hn : x.1.nonce = p.2.nonce) :
    idxOf issued x = p.1.2 := by
  unfold idxOf
  cases hf : issued.find? (fun q => decide (q.2.nonce = x.1.nonce)) with
  | none =>
    exfalso
    have := List.find?_eq_none.mp hf p hp
    simp [hn] at this
  | some q =>
    have hq := List.mem_of_find?_eq_some hf
    have hqn : q.2.nonce = x.1.nonce := by simpa using List.find?_some hf
    have := eq_of_nodup_map hnd hq hp (hqn.trans hn)
    simp [this]

theorem pairwise_of_split {α : Type} {R : α → α → Prop} :
    ∀ {l : List α}, (∀ pre a mid b post, l = pre ++ a :: (mid ++ b :: post) → R a b) → l.Pairwise R
  | [], _ => List.Pairwise.nil
  | z :: l, h => List.Pairwise.cons
      (fun b hb => by
        obtain ⟨mid, post, hs⟩ := List.append_of_mem hb
        exact h [] z mid b post (by rw [hs]; rfl))
      (pairwise_of_split (fun pre a mid b post hs => h (z :: pre) a mid b post (by rw [hs]; rfl)))

theorem length_filter_split {α : Type} (p : α → Bool) :
    ∀ l : List α, l.length = (l.filter p).length + (l.filter (fun x => !p x)).length
  | [] => rfl
  | a :: l => by
    have := length_filter_split p l
    cases h : p a <;> simp [List.filter_cons, h] <;> omega

theorem length_le_one {l : List Nat} {m : Nat} (hnd : l.Nodup) (h : ∀ x ∈ l, x = m) :
    l.length ≤ 1 := by
  match l, hnd, h with
  | [], _, _ => simp
  | [_], _, _ => simp
  | a :: b :: _, hnd, h =>
    have ha := h a List.mem_cons_self
    have hb := h b (List.mem_cons_of_mem _ List.mem_cons_self)
    exact absurd (by rw [ha, hb]; exact List.mem_cons_self) (List.nodup_cons.mp hnd).1

theorem nodup_length_le : ∀ (m : Nat) (l : List Nat), l.Nodup → (∀ x ∈ l, x < m) → l.length ≤ m
  | 0, [], _, _ => Nat.le_refl 0
  | 0, x :: _, _, h => absurd (h x List.mem_cons_self) (Nat.not_lt_zero x)
  | m + 1, l, hnd, h => by
    have h1 := nodup_length_le m (l.filter (fun x => decide (x < m))) (List.Pairwise.filter _ hnd)
      (fun x hx => by simpa using (List.mem_filter.mp hx).2)
    have h2 : (l.filter (fun x => !decide (x < m))).length ≤ 1 :=
      length_le_one (m := m) (List.Pairwise.filter _ hnd) (fun x hx => by
        obtain ⟨hx1, hx2⟩ := List.mem_filter.mp hx
        have := h x hx1
        simp at hx2
        omega)
    have h3 := length_filter_split (fun x => decide (x < m)) l
    omega

/-- **Effects per content are bounded.** With the target meeting its attempt
    contract and nobody signing as the performer: over any trace, the take-ups
    with the effect under capabilities H issued for tasks of content `κ` number
    at most `maxRepeat`, however B names its tasks. -/
theorem content_effects_bounded (hT : T.Meets AttemptContract) (tr : List HEv)
    (hA : ∀ e ∈ tr, NoForgeryH P e) (κ : Content) :
    ((tgtPart ((hworld P cfg T).trace (hworld P cfg T).init tr)).filter
      (effectOf ((hworld P cfg T).run (hworld P cfg T).init tr).h.issued κ)).length ≤ cfg.maxRepeat := by
  have hH := hinv_run P cfg T tr
  obtain ⟨iss, hiss⟩ : ∃ iss, ((hworld P cfg T).run (hworld P cfg T).init tr).h.issued = iss :=
    ⟨_, rfl⟩
  obtain ⟨L, hLd⟩ : ∃ L, tgtPart ((hworld P cfg T).trace (hworld P cfg T).init tr) = L := ⟨_, rfl⟩
  rw [hiss, hLd]
  obtain ⟨hnd0, -, hidx, -⟩ := hH
  rw [hiss] at hnd0 hidx
  have spec : ∀ a, effectOf iss κ a = true →
      ∃ p ∈ iss, p.1.1 = κ ∧ (∃ exp, IsTakeUp a p.2.nonce exp true) ∧ idxOf iss a = p.1.2 := by
    intro a ha
    obtain ⟨p, hp, hk, exp, hta⟩ := effectOf_spec ha
    refine ⟨p, hp, hk, ⟨exp, hta⟩, idxOf_eq hnd0 hp ?_⟩
    obtain ⟨_, _, _, _, rfl⟩ := hta
    rfl
  have hpw : L.Pairwise (fun a b => effectOf iss κ a = true → effectOf iss κ b = true →
      idxOf iss a ≠ idxOf iss b) := by
    apply pairwise_of_split
    intro pre a mid b post hsplit ha hb heq
    obtain ⟨p, hp, hpk, ⟨ea, hta⟩, hia⟩ := spec a ha
    obtain ⟨q, hq, hqk, ⟨eb, htb⟩, hib⟩ := spec b hb
    have hpq : p.1 = q.1 := Prod.ext (hpk.trans hqk.symm) (by rw [← hia, ← hib]; exact heq)
    exact task_effect_once P cfg T hT tr hA (u := q.1) (c₁ := p.2) (c₂ := q.2)
      (by rw [hLd]; exact hsplit) (by rw [hiss, ← hpq]; exact hp) (by rw [hiss]; exact hq) hta htb
  have hnd : ((L.filter (effectOf iss κ)).map (idxOf iss)).Nodup := by
    unfold List.Nodup
    rw [List.pairwise_map, List.pairwise_filter]
    exact hpw
  have hlt : ∀ i ∈ (L.filter (effectOf iss κ)).map (idxOf iss), i < cfg.maxRepeat := by
    intro i hi
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hi
    obtain ⟨p, hp, -, -, hia⟩ := spec a (List.mem_filter.mp ha).2
    rw [hia]; exact hidx p hp
  have := nodup_length_le cfg.maxRepeat _ hnd hlt
  simpa using this

end World

end AgentActivity.TaskIssuance
