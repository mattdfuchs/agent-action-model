import AgentActivity.VerifierMachine
import AgentActivity.Facts

set_option linter.unusedSimpArgs false

/-!
# Replicated verifiers: single use through one shared store

**In brief.** The bank as several replicas, each checking tokens statelessly
(`Verifier.Valid`), with single use recorded as the consumption of a linear
fact, the capability's use (nonce and expiry), in one shared store; the
environment routes each attempt to a replica (`replicated`). `accepted_once`,
`accepted_caps_once` (for any store meeting `StoreContract`, no capability
accepted twice across replicas), `accepted_valid`; `perReplica_double_accept`,
`perReplica_not_once` (with a used set per replica, two replicas each accept the
same capability: a decided counterexample), `replicated_single_accept`;
`replicated_refines` (with the sequential store, a chronological trace and
nonces fresh within a capability's lifetime, the replicas allow exactly what the
single `Verifier` allows, whatever the routing).

The bank runs several replicas of its verifier. Each checks a token as
`Verifier.lean` does, statelessly (`Verifier.Valid`: the owner's signature, the
pin, the window, holder binding, the act), except for single use. Single use
is state, and a replica's own record of used nonces is not enough: a capability
presented to two replicas would be accepted by both. Here single use is
recorded in **one shared store** (`Facts.lean`) as the consumption of a linear
fact, the capability's **use**: one per capability, keyed by its nonce and
expiry (`useId`), consumed by the replica that accepts.

**The use fact.** The replica that receives a valid capability issues its use
fact (the store refuses a second issue of the same id, so it is issued at most
once per capability) and consumes it; it accepts only if the consume is
accepted. Only the bank has standing to issue use facts (`useStd`). (H could
instead issue the use fact at issuance; the theorems below would then need the
premise that it was issued before the capability is presented.) The two store
operations of a step need not be atomic with each other: an issue of an id
already issued is refused and changes nothing, and the theorem on single use
needs only the contract of each consume.

**The system** (`replicated`) is one machine: the shared store, any machine
`M` over the store's events, and the replicas, which keep no state of their
own. The environment chooses which replica receives each attempt
(`RAttempt.replica`), and every theorem is over arbitrary traces, so over
every routing.

**Theorems.**
* (1) `accepted_once`: for **any** store meeting `StoreContract` (for a
  replicated store: one that is linearizable), over any trace, no capability
  (no nonce and expiry) is accepted twice across all replicas; no clock
  premise is needed, since the store never prunes. `accepted_valid`: every
  accepted attempt passed the stateless check, so `owner_signed`,
  `holder_bound` and the rest carry over.
* (2) `perReplica_double_accept`, `perReplica_not_once`: with no shared
  store, each replica with its own used set (`perReplica`, each replica the
  `Verifier.machine`), two replicas each accept the same capability once: a
  concrete trace, checked by `decide`.
* (3) `replicated_refines`: with the store behaving as the sequential `store`
  (what a linearizable store guarantees: its behaviour is a run of it), over a
  trace in which the bank's clock does not run backwards and distinct
  capabilities sharing a nonce have disjoint windows (nonces fresh within a
  capability's lifetime), the replicated verifier allows exactly the attempts
  the single `Verifier` allows, in order, whatever the routing.

**Nonce reuse after `maxLife`.** Single use is per capability, nonce and
expiry, as in `Verifier`: a later capability reusing a nonce has a different
expiry and so a different use fact, and is allowed (the refinement's
disjoint-window premise is what `Verifier` assumes of nonces). The store keeps
use facts forever; a deployment may drop the facts of capabilities whose `exp`
has passed (the retention obligation, as for the target in
`Continuation.lean`), on a clock that does not run backwards.

Safety only: nothing says a replica answers, or that the store is available.
-/

namespace AgentActivity.Replicated

open AgentActivity.Runtime
open AgentActivity.Facts
open AgentActivity.Protocol
open AgentActivity.Capability

/-- A capability's use is keyed by its nonce and expiry. -/
abbrev UseId := String × Time

def useId (c : Capability) : UseId := (c.nonce, c.exp)

/-- Only the bank (any replica, signing as the bank) issues use facts. -/
def useStd (bank : String) : Standing Capability := fun iss _ => decide (iss = bank)

/-- The capability's use: a linear fact, issued by the bank, keyed by
    `useId`. -/
def useFact (bank : String) (c : Capability) : Fact UseId Capability := ⟨useId c, bank, .linear, c⟩

/-- An attempt, delivered by the environment to one replica. -/
structure RAttempt where
  replica : Nat
  att     : BankAttempt
deriving Repr

/-- The store operations of a replica's step: for a valid capability, issue its
    use fact and consume it; for an invalid one, none. -/
def useEvs (v : Verifier) (bank : String) (a : BankAttempt) : List (StoreEv UseId Capability) :=
  if v.Valid a.call a.cap a.t then [.issue (useFact bank a.cap), .consume (useId a.cap)] else []

/-- **The replicated verifier**: replicas with no state of their own, over one
    shared store `M`. A replica accepts a valid capability if the store accepts
    the consume of its use. -/
def replicated {S : Type} (v : Verifier) (bank : String) (M : Machine S (StoreEv UseId Capability) Bool) :
    Machine S RAttempt Bool where
  init := M.init
  decide s r := decide (v.Valid r.att.call r.att.cap r.att.t) &&
    M.decide (M.update s (.issue (useFact bank r.att.cap))) (.consume (useId r.att.cap))
  update s r := M.run s (useEvs v bank r.att)

theorem accepted_cons {S E : Type} (m : Machine S E Bool) (s : S) (e : E) (es : List E) :
    m.accepted s (e :: es) = (if m.decide s e then [e] else []) ++ m.accepted (m.update s e) es := by
  cases h : m.decide s e <;> simp [Machine.accepted, Machine.trace, h]

section
variable {S : Type} (v : Verifier) (bank : String) (M : Machine S (StoreEv UseId Capability) Bool)

/-- The accepted attempts' uses are the consumes the store accepted. -/
theorem accepted_ids : ∀ (s : S) (tr : List RAttempt),
    ((replicated v bank M).accepted s tr).map (fun r => useId r.att.cap) =
      consumedIds (M.trace s (tr.flatMap (fun r => useEvs v bank r.att)))
  | _, [] => by simp [Machine.accepted, Machine.trace, consumedIds]
  | s, r :: rs => by
    rw [accepted_cons, List.map_append, List.flatMap_cons, Machine.trace_append]
    have ih := accepted_ids ((replicated v bank M).update s r) rs
    have hu : (replicated v bank M).update s r = M.run s (useEvs v bank r.att) := rfl
    rw [ih, hu]
    simp only [consumedIds, List.filterMap_append]
    congr 1
    by_cases hv : v.Valid r.att.call r.att.cap r.att.t
    · have he : useEvs v bank r.att = [.issue (useFact bank r.att.cap), .consume (useId r.att.cap)] := by
        simp [useEvs, hv]
      rw [he]
      simp only [Machine.trace, replicated, hv, decide_true, Bool.true_and]
      cases M.decide (M.update s (.issue (useFact bank r.att.cap))) (.consume (useId r.att.cap)) <;>
        simp
    · have he : useEvs v bank r.att = [] := by simp [useEvs, hv]
      rw [he]
      simp [Machine.trace, replicated, hv]

/-- **(1) Single use across replicas.** For any store meeting the store
    contract, over any trace and any routing of attempts to replicas, no
    capability's use (its nonce and expiry) is accepted twice. Conditional on
    the store's contract (for a replicated store: on its being linearizable). -/
theorem accepted_once (hm : M.Meets (StoreContract (useStd bank))) (tr : List RAttempt) :
    (((replicated v bank M).accepted M.init tr).map (fun r => useId r.att.cap)).Nodup := by
  have := accepted_ids v bank M M.init tr
  have hinit : (replicated v bank M).init = M.init := rfl
  rw [this]
  exact consume_once_of_meets M (useStd bank) hm _

/-- In particular, no capability is accepted twice. -/
theorem accepted_caps_once (hm : M.Meets (StoreContract (useStd bank))) (tr : List RAttempt) :
    (((replicated v bank M).accepted M.init tr).map (fun r => r.att.cap)).Nodup := by
  have h := accepted_once v bank M hm tr
  rw [List.Nodup, List.pairwise_map] at h ⊢
  exact h.imp (fun hne he => hne (by rw [he]))

/-- Every accepted attempt passed the stateless check, so the protocol's
    guarantees that rest on it (`owner_signed`, `only_issued`, `holder_bound`)
    hold of the replicated verifier. -/
theorem accepted_valid : ∀ (s : S) (tr : List RAttempt),
    ∀ r ∈ (replicated v bank M).accepted s tr, r ∈ tr ∧ v.Valid r.att.call r.att.cap r.att.t
  | _, [] => by simp [Machine.accepted, Machine.trace]
  | s, r :: rs => by
    intro x hx
    rw [accepted_cons] at hx
    rcases List.mem_append.mp hx with hx | hx
    · split at hx
      · rename_i hd
        rw [List.mem_singleton.mp hx]
        refine ⟨List.mem_cons_self, ?_⟩
        simp only [replicated, Bool.and_eq_true, decide_eq_true_eq] at hd
        exact hd.1
      · simp at hx
    · obtain ⟨h1, h2⟩ := accepted_valid _ rs x hx
      exact ⟨List.mem_cons_of_mem _ h1, h2⟩

end

/-! ## (2) Without the shared store: a replica's own used set -/

/-- Each replica is the bank's `Verifier.machine`, with its own used set; the
    environment routes each attempt to one. -/
def perReplica (v : Verifier) : Machine (Nat → Used) RAttempt Bool where
  init := fun _ => []
  decide s r := (v.machine).decide (s r.replica) r.att
  update s r := fun i => if i = r.replica then (v.machine).update (s i) r.att else s i

/-- A bank holding H's account. -/
def exV : Verifier := { accounts := [(["bank:acct-h"], "H")], maxLife := 600 }

def exBody : Transfer := ⟨"acme-supplies", "USD", 12000⟩

/-- H's capability for B: one transfer, from 1100 to 1700. -/
def exCap : Capability :=
  { signer := "H", delegate := "B", parent := "m-1", action := "bank.transfer",
    resource := ["bank:acct-h"], pin := .exact exBody, nbf := 1100, exp := 1700, depth := 0,
    nonce := "n-1" }

def exCall : BankCall :=
  { actor := "B", action := "bank.transfer", resource := ["bank:acct-h"], body := exBody }

/-- The same capability presented to replica 0 and then to replica 1. -/
def exTrace : List RAttempt := [⟨0, ⟨exCall, exCap, 1200⟩⟩, ⟨1, ⟨exCall, exCap, 1201⟩⟩]

/-- **(2) Without a shared store, a capability is accepted twice**: replicas 0
    and 1 each accept it once. -/
theorem perReplica_double_accept :
    ((perReplica exV).accepted (perReplica exV).init exTrace).length = 2 := by decide

theorem perReplica_not_once :
    ¬ (((perReplica exV).accepted (perReplica exV).init exTrace).map (·.att.cap)).Nodup := by
  decide

/-- With the shared store, the same trace has one acceptance. -/
theorem replicated_single_accept :
    ((replicated exV "bank" (store (useStd "bank"))).accepted
      (replicated exV "bank" (store (useStd "bank"))).init exTrace).length = 1 := by decide

/-! ## (3) The replicated verifier allows what the single verifier allows -/

/-- Distinct capabilities sharing a nonce have disjoint windows: nonces are
    fresh within a capability's lifetime, the assumption `Verifier` makes of
    them. -/
def NonceFresh (l : List BankAttempt) : Prop :=
  ∀ x ∈ l, ∀ y ∈ l, x.cap ≠ y.cap → x.cap.nonce = y.cap.nonce →
    x.cap.exp ≤ y.cap.nbf ∨ y.cap.exp ≤ x.cap.nbf

/-- The shared store of the replicated verifier: every use fact issued is
    linear and consumed, and every consumed id was issued. -/
def SInv (s : Store UseId Capability) : Prop :=
  (∀ f ∈ s.facts, f.kind = .linear ∧ f.id ∈ s.spent) ∧ (∀ i ∈ s.spent, ∃ f ∈ s.facts, f.id = i)

/-- A replica's step on the shared store is a test-and-set of the use. -/
theorem tas {bank : String} {s : Store UseId Capability} (hI : SInv s) (c : Capability) :
    (store (useStd bank)).decide ((store (useStd bank)).update s (.issue (useFact bank c)))
        (.consume (useId c)) = decide (useId c ∉ s.spent) ∧
    (store (useStd bank)).update ((store (useStd bank)).update s (.issue (useFact bank c)))
        (.consume (useId c)) =
      (if useId c ∈ s.spent then s else ⟨s.facts ++ [useFact bank c], s.spent ++ [useId c]⟩) := by
  by_cases hm : useId c ∈ s.spent
  · have hiss : s.Issued (useId c) := hI.2 _ hm
    have hv : Store.verdict (useStd bank) s (.issue (useFact bank c)) = false := by
      unfold Store.verdict; exact decide_eq_false (fun h => h.2 hiss)
    have h1 : (store (useStd bank)).update s (.issue (useFact bank c)) = s := by
      rw [update_eq, hv]; rfl
    have hc : Store.verdict (useStd bank) s (.consume (useId c)) = false := by
      unfold Store.verdict; exact decide_eq_false (fun h => h.2 hm)
    rw [h1, if_pos hm]
    refine ⟨?_, ?_⟩
    · have : (store (useStd bank)).decide s (.consume (useId c)) = false := hc
      rw [this]; simp [hm]
    · rw [update_eq, hc]; rfl
  · have hniss : ¬ s.Issued (useId c) := fun ⟨f, hf, hid⟩ => hm (hid ▸ (hI.1 f hf).2)
    have hv : Store.verdict (useStd bank) s (.issue (useFact bank c)) = true := by
      simp only [Store.verdict, decide_eq_true_eq]
      exact ⟨by simp [useStd, useFact], hniss⟩
    have h1 : (store (useStd bank)).update s (.issue (useFact bank c)) =
        ⟨s.facts ++ [useFact bank c], s.spent⟩ := by
      rw [update_eq, hv]; rfl
    have hc : Store.verdict (useStd bank) ⟨s.facts ++ [useFact bank c], s.spent⟩ (.consume (useId c)) =
        true := by
      simp only [Store.verdict, decide_eq_true_eq, Store.Consumable]
      exact ⟨⟨useFact bank c, by simp, rfl, rfl⟩, hm⟩
    rw [h1, if_neg hm]
    refine ⟨?_, ?_⟩
    · have : (store (useStd bank)).decide ⟨s.facts ++ [useFact bank c], s.spent⟩
          (.consume (useId c)) = true := hc
      rw [this]; simp [hm]
    · rw [update_eq, hc]; rfl

theorem sinv_add {bank : String} {s : Store UseId Capability} (hI : SInv s) (c : Capability) :
    SInv ⟨s.facts ++ [useFact bank c], s.spent ++ [useId c]⟩ := by
  refine ⟨fun f hf => ?_, fun i hi => ?_⟩
  · rcases List.mem_append.mp hf with hf | hf
    · exact ⟨(hI.1 f hf).1, List.mem_append_left _ (hI.1 f hf).2⟩
    · rw [List.mem_singleton.mp hf]; exact ⟨rfl, by simp [useFact]⟩
  · rcases List.mem_append.mp hi with hi | hi
    · obtain ⟨f, hf, he⟩ := hI.2 i hi
      exact ⟨f, List.mem_append_left _ hf, he⟩
    · rw [List.mem_singleton.mp hi]; exact ⟨useFact bank c, by simp, rfl⟩

/-- The refinement, from any states related by the invariant. -/
theorem refines_from (v : Verifier) (bank : String) :
    ∀ (tr : List RAttempt) (s : Store UseId Capability) (st : Used) (A past : List BankAttempt),
      SInv s → s.spent = A.map (fun x => useId x.cap) →
      (∀ x ∈ A, x ∈ past ∧ v.Valid x.call x.cap x.t) →
      (∀ e ∈ st, ∃ x ∈ A, e = useId x.cap) →
      (∀ x ∈ A, useId x.cap ∈ st ∨ ∃ y ∈ past, x.cap.exp ≤ y.t) →
      (∀ y ∈ past, ∀ z ∈ tr, y.t ≤ z.att.t) →
      Chronological (tr.map (·.att)) →
      NonceFresh (past ++ tr.map (·.att)) →
      ((replicated v bank (store (useStd bank))).accepted s tr).map (·.att) =
        v.allowed st (tr.map (·.att))
  | [], _, _, _, _, _, _, _, _, _, _, _, _ => by simp [Machine.accepted, Machine.trace, Verifier.allowed]
  | ⟨rep, a⟩ :: rs, s, st, A, past, hI, hsp, hA, hst, hlive, htime, hchr, hfresh => by
    simp only [List.map_cons] at hchr hfresh ⊢
    obtain ⟨hle, hchr'⟩ := List.pairwise_cons.mp hchr
    rw [accepted_cons, List.map_append, Verifier.allowed_cons]
    -- the hypotheses for the rest, after `a`
    have htime' : ∀ y ∈ past ++ [a], ∀ z ∈ rs, y.t ≤ z.att.t := by
      intro y hy z hz
      rcases List.mem_append.mp hy with hy | hy
      · exact htime y hy z (List.mem_cons_of_mem _ hz)
      · rw [List.mem_singleton.mp hy]; exact hle z.att (List.mem_map.mpr ⟨z, hz, rfl⟩)
    have hfresh' : NonceFresh ((past ++ [a]) ++ rs.map (·.att)) := by
      simpa [List.append_assoc] using hfresh
    -- a refused step: the store is unchanged, the verifier prunes
    have refused : (replicated v bank (store (useStd bank))).update s ⟨rep, a⟩ = s →
        (((replicated v bank (store (useStd bank))).accepted
          ((replicated v bank (store (useStd bank))).update s ⟨rep, a⟩) rs).map (·.att) =
          v.allowed (prune a.t st) (rs.map (·.att))) := by
      intro hu
      rw [hu]
      refine refines_from v bank rs s (prune a.t st) A (past ++ [a]) hI hsp
        (fun x hx => ⟨List.mem_append_left _ (hA x hx).1, (hA x hx).2⟩)
        (fun e he => hst e (mem_prune.mp he).1) (fun x hx => ?_) htime' hchr' hfresh'
      rcases hlive x hx with h | ⟨y, hy, hy'⟩
      · rcases pruned_or_expired (t := a.t) h with h | h
        · exact Or.inl h
        · exact Or.inr ⟨a, by simp, h⟩
      · exact Or.inr ⟨y, List.mem_append_left _ hy, hy'⟩
    by_cases hv : v.Valid a.call a.cap a.t
    · -- the key equivalence: the nonce is live at the verifier iff the use is spent
      have key : a.cap.nonce ∈ (prune a.t st).map (·.1) ↔ useId a.cap ∈ s.spent := by
        obtain ⟨-, -, hnbf, hlt, -⟩ := hv
        constructor
        · intro hm
          obtain ⟨e, he, hen⟩ := List.mem_map.mp hm
          obtain ⟨he, hte⟩ := mem_prune.mp he
          obtain ⟨x, hx, rfl⟩ := hst e he
          rw [hsp]
          by_cases hcx : x.cap = a.cap
          · exact List.mem_map.mpr ⟨x, hx, by rw [hcx]⟩
          · exfalso
            obtain ⟨hxp, hxv⟩ := hA x hx
            obtain ⟨-, -, hxnbf, -, -⟩ := hxv
            have hxt := htime x hxp _ List.mem_cons_self
            rcases hfresh x (List.mem_append_left _ hxp) a (by simp) hcx hen with h | h
            · simp only [useId] at hte hxt; unfold Time at *; omega
            · simp only at hxt; unfold Time at *; omega
        · intro hm
          rw [hsp] at hm
          obtain ⟨x, hx, hxe⟩ := List.mem_map.mp hm
          simp only [useId, Prod.mk.injEq] at hxe
          rcases hlive x hx with h | ⟨y, hy, hy'⟩
          · refine List.mem_map.mpr ⟨useId x.cap, mem_prune.mpr ⟨h, ?_⟩, by simp [useId, hxe.1]⟩
            simp only [useId]; rw [hxe.2]; exact hlt
          · exfalso
            have := htime y hy _ List.mem_cons_self
            rw [hxe.2] at hy'
            simp only at this; unfold Time at *; omega
      have hdec : (replicated v bank (store (useStd bank))).decide s ⟨rep, a⟩ =
          decide (useId a.cap ∉ s.spent) := by
        simp only [replicated, decide_eq_true hv, Bool.true_and]
        exact (tas hI a.cap).1
      have hupd : (replicated v bank (store (useStd bank))).update s ⟨rep, a⟩ =
          (if useId a.cap ∈ s.spent then s else ⟨s.facts ++ [useFact bank a.cap], s.spent ++ [useId a.cap]⟩) := by
        simp only [replicated, useEvs, if_pos hv, Machine.run]
        exact (tas hI a.cap).2
      by_cases hm : useId a.cap ∈ s.spent
      · have hnA : ¬ v.Allows (prune a.t st) a.call a.cap a.t := fun h => h.2 (key.mpr hm)
        rw [if_neg hnA, hdec]
        simp only [hm, not_true_eq_false, decide_false, Bool.false_eq_true, if_false, List.map_nil,
          List.nil_append]
        exact refused (by rw [hupd, if_pos hm])
      · have hA' : v.Allows (prune a.t st) a.call a.cap a.t := ⟨hv, fun h => hm (key.mp h)⟩
        rw [if_pos hA', hdec]
        simp only [hm, not_false_eq_true, decide_true, if_true, List.map_cons, List.map_nil,
          List.singleton_append]
        congr 1
        rw [hupd, if_neg hm]
        refine refines_from v bank rs _ ((a.cap.nonce, a.cap.exp) :: prune a.t st) (A ++ [a])
          (past ++ [a]) (sinv_add hI a.cap) (by simp [hsp])
          (fun x hx => ?_) (fun e he => ?_) (fun x hx => ?_) htime' hchr' hfresh'
        · rcases List.mem_append.mp hx with hx | hx
          · exact ⟨List.mem_append_left _ (hA x hx).1, (hA x hx).2⟩
          · rw [List.mem_singleton.mp hx]; exact ⟨by simp, hv⟩
        · rcases List.mem_cons.mp he with rfl | he
          · exact ⟨a, by simp, rfl⟩
          · obtain ⟨x, hx, hxe⟩ := hst e (mem_prune.mp he).1
            exact ⟨x, List.mem_append_left _ hx, hxe⟩
        · rcases List.mem_append.mp hx with hx | hx
          · rcases hlive x hx with h | ⟨y, hy, hy'⟩
            · rcases pruned_or_expired (t := a.t) h with h | h
              · exact Or.inl (List.mem_cons_of_mem _ h)
              · exact Or.inr ⟨a, by simp, h⟩
            · exact Or.inr ⟨y, List.mem_append_left _ hy, hy'⟩
          · rw [List.mem_singleton.mp hx]; exact Or.inl List.mem_cons_self
    · have hnA : ¬ v.Allows (prune a.t st) a.call a.cap a.t := fun h => hv h.1
      have hdec : (replicated v bank (store (useStd bank))).decide s ⟨rep, a⟩ = false := by
        simp [replicated, hv]
      rw [if_neg hnA, hdec]
      simp only [Bool.false_eq_true, if_false, List.map_nil, List.nil_append]
      exact refused (by simp [replicated, useEvs, hv, Machine.run])

/-- **(3) The replicated verifier refines the single one, exactly.** With the
    shared store behaving as the sequential store (linearizable), over any
    trace whose clock does not run backwards and whose capabilities sharing a
    nonce have disjoint windows, and whatever replica receives each attempt,
    the attempts the replicas accept are, in order, those the single
    `Verifier` allows. So every theorem of `Verifier.lean` holds of the
    replicated bank. -/
theorem replicated_refines (v : Verifier) (bank : String) (tr : List RAttempt)
    (hc : Chronological (tr.map (·.att))) (hf : NonceFresh (tr.map (·.att))) :
    ((replicated v bank (store (useStd bank))).accepted
        (replicated v bank (store (useStd bank))).init tr).map (·.att) =
      v.allowed [] (tr.map (·.att)) :=
  refines_from v bank tr ⟨[], []⟩ [] [] [] ⟨by simp, by simp⟩ rfl
    (by simp) (by simp) (by simp) (by simp) hc (by simpa using hf)

end AgentActivity.Replicated
