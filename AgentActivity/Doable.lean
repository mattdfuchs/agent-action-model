import AgentActivity.UseCase

set_option linter.unusedSimpArgs false

/-!
# Safe is not enough: a delegation must also be doable

A delegation is checked two ways.

- **Safe**: it cannot derive anything outside its mandate. This is `Narrows`, and
  `Delegation parent` makes it a type. It is a universal property: every act the
  delegation permits, the mandate permits.
- **Doable**: it can derive its task. There is a run, in the world as the systems
  of record describe it, whose every act passes its goal. This is an existential
  property, and the only evidence for it is a witness: the run itself.

The first check alone is not enough. A delegation that permits nothing permits
nothing outside its mandate, so it narrows vacuously. It is a value of
`Delegation (mandate task)`, and no act can ever be performed under it.

`dPaths` below is such a delegation, and not a contrived one. A scopes d-1 by the
paths B needs to reach (the interviewer's calendar, the candidate's name) instead
of typing the references with views. Both paths cross a reference, so neither is
a resource in the schema, and coverage of each is empty (`coveredBy`). Every goal
of B's needs coverage, so every goal implies `False`
(`no_coverage_refuses_every_act`), in every world.

The real d-1 is doable: `d1_doable` exhibits the correct run of `UseCase.lean`
as the witness, decided against `w0`.

Doability is relative to a world. A delegation can be consistent (doable in some
world) and still undoable in this one, for example when no panel member is free
in the window. `dPaths` is undoable in every world.
-/

namespace AgentActivity.UseCase

open AgentActivity

/-! ## A resource that crosses a reference covers nothing -/

/-- If `pre` is not a path the schema types, `pre/**` covers no path at all. -/
theorem coveredBy_of_ill_typed {pre : List String} (h : typeAt pre = none) (p : List String) :
    coveredBy pre p = false := by
  unfold coveredBy
  cases hp : pre.isPrefixOf p
  · simp
  · obtain ⟨t, rfl⟩ := List.isPrefixOf_iff_prefix.mp hp
    cases t with
    | nil => simp [h]
    | cons x xs =>
      simp only [List.length_append, List.length_cons, Bool.and_eq_false_iff]
      right
      rw [List.all_eq_false]
      exact ⟨0, by simp, by simp [h]⟩

/-! ## A delegation that narrows, and permits nothing -/

/-- d-1, scoped by the paths B needs instead of by views: the interviewer's
    calendar, and the candidate's name. -/
def dPaths : Grant :=
  { d1 with resources := [tgt.ivPath ++ ["interviewer", "calendar"],
                          tgt.appPath ++ ["candidate", "name"]] }

-- Neither resource is a path in the schema: each crosses a reference.
#guard typeAt (tgt.ivPath ++ ["interviewer", "calendar"]) == none
#guard typeAt (tgt.appPath ++ ["candidate", "name"]) == none

/-- It is safe: it narrows the mandate and is well typed, so it is a delegation. -/
def dPathsTyped : Delegation (mandate task) := ⟨dPaths, by decide⟩

/-- It covers no path. -/
theorem dPaths_covers_nothing (p : Path) : ¬ dPaths.Covers p := by
  rintro ⟨r, hr, hc⟩
  simp only [dPaths, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl <;> rw [coveredBy_of_ill_typed (by decide +kernel)] at hc <;> simp at hc

/-- A grant that covers nothing refuses every act of B's, whatever the inputs. -/
theorem no_coverage_refuses_every_act (g : Grant) (hg : ∀ p, ¬ g.Covers p) :
    (∀ i : SetInterviewerInput, i.grant = g → ¬ CanSetInterviewer i) ∧
    (∀ i : ReadInput, i.grant = g → ¬ CanRead i) ∧
    (∀ i : OfferInput, i.grant = g → ¬ CanOffer i) ∧
    (∀ i : BookingInput, i.grant = g → ¬ CanBook i) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i hi h
    unfold CanSetInterviewer Grant.Permits at h
    exact hg _ (hi ▸ h.1.2.2)
  · intro i hi h
    unfold CanRead at h
    rcases h.2.2.2 with ⟨_, hc⟩ | ⟨hc, _⟩ <;> exact hg _ (hi ▸ hc)
  · intro i hi h
    unfold CanOffer CallOk Grant.Permits at h
    exact hg _ (hi ▸ h.1.2.2.2.2)
  · intro i hi h
    unfold CanBook CallOk Grant.Permits at h
    exact hg _ (hi ▸ h.1.2.2.2.2)

/-! ## Doable: a run that passes, in the world -/

/-- B's acts, one input each. -/
structure Run where
  set   : SetInterviewerInput
  read  : ReadInput
  offer : OfferInput
  book  : BookingInput

/-- The run is under grant `g`, on target `t`, and hangs together: it books the
    interviewer it set, offers against the free time it books against, and reads
    that free time. -/
def Run.Under (r : Run) (g : Grant) (t : Target) : Prop :=
  r.set.grant = g ∧ r.read.grant = g ∧ r.offer.grant = g ∧ r.book.grant = g ∧
  r.set.target = t ∧ r.offer.target = t ∧ r.book.target = t ∧
  r.set.chosen = r.book.interviewer ∧
  r.offer.chain = r.book.chain ∧
  r.read.read = [r.book.chain.calendar.value.id, "free"]

/-- Every act passes its goal. -/
def Run.Passes (r : Run) : Prop :=
  CanSetInterviewer r.set ∧ CanRead r.read ∧ CanOffer r.offer ∧ CanBook r.book

instance (r : Run) : Decidable r.Passes := by
  unfold Run.Passes; exact inferInstance

def FreeChain.agrees (w : World) (c : FreeChain) : Bool :=
  w.agrees c.interviewer && w.agrees c.calendar && w.agrees c.free

/-- Every fact the run cites is what the world holds. -/
def Run.Agrees (r : Run) (w : World) : Bool :=
  w.agrees r.set.panel && w.agrees r.set.level &&
  r.read.hops.all w.agrees &&
  w.agrees r.offer.candidate && FreeChain.agrees w r.offer.chain &&
  w.agrees r.book.candidate && w.agrees r.book.stage && w.agrees r.book.slot &&
  w.agrees r.book.panel && w.agrees r.book.level && w.agrees r.book.person &&
  w.agrees r.book.name && FreeChain.agrees w r.book.chain

/-- Grant `g` can accomplish the task on target `t` in world `w`. -/
def Doable (g : Grant) (t : Target) (w : World) : Prop :=
  ∃ r : Run, r.Under g t ∧ r.Passes ∧ r.Agrees w = true

/-- The correct run of `UseCase.lean`. -/
def correctRun : Run := ⟨step5, step6, step7, step10⟩

/-- d-1 is doable in `w0`: the correct run is the witness. -/
theorem d1_doable : Doable d1 tgt w0 :=
  ⟨correctRun, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, by decide +kernel, by decide +kernel⟩

/-- A grant that covers nothing is doable in no world, on no target. -/
theorem not_doable_of_no_coverage (g : Grant) (hg : ∀ p, ¬ g.Covers p) (t : Target) (w : World) :
    ¬ Doable g t w := by
  rintro ⟨r, ⟨hs, -⟩, ⟨h5, -⟩, -⟩
  exact (no_coverage_refuses_every_act g hg).1 r.set hs h5

/-- `dPaths` is safe and empty: a delegation from the mandate that can do nothing. -/
theorem dPaths_safe_and_empty :
    dPaths.Narrows (mandate task) ∧ ∀ t w, ¬ Doable dPaths t w :=
  ⟨dPathsTyped.property.1, not_doable_of_no_coverage dPaths dPaths_covers_nothing⟩

-- The correct run, step by step, against dPaths: every act refused.
#guard !decide (CanSetInterviewer { step5 with grant := dPaths })
#guard !decide (CanRead { step6 with grant := dPaths })
#guard !decide (CanRead { step6' with grant := dPaths })
#guard !decide (CanOffer { step7 with grant := dPaths })
#guard !decide (CanBook { step10 with grant := dPaths })

end AgentActivity.UseCase
