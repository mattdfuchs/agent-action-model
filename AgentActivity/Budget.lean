import AgentActivity.Facts

set_option linter.unusedSimpArgs false

/-!
# Budgets: splitting a share, and a shared total

**In brief.** Budgets. A per-action maximum does not bound an aggregate; a
linear caveat ("at most $500 in total") narrows by splitting, not by
conjunction: the children's shares sum to at most the parent's, recorded by the
issuer at delegation time (escrow, demarcation). Kept separate from `Caveat`.
(a) Static splitting: a budget tree of split nodes and spending leaves; each
leaf enforced locally, from its own share and running total, with no shared
store (`spending`). `leaves_le`, `bound_of_spends`, `spending_bound` (over any
run, the total across the tree is within the root's budget); the issuer's check
(`addKid`, `resplit`): `resplit_refused` (an over-split is refused),
`leaf_cannot_split`; `resplit_ok`, `build_ok`, `chain_bound` (splitting composes
down the chain: every tree the issuer builds stays within the root's budget).
(b) A shared total: the budget issued as units, linear facts in the store; a
spend consumes the units it names, all or none (`shared`). For any store meeting
`StoreContract`: `contract_wf`, `conservation_of_meets` (issued = available +
consumed, from the contract alone), `shared_bound` (no unit spent twice, spent
at most issued, conservation). The bound is conditional on the store's contract
(linearizability).

A per-action maximum does not bound an aggregate: "at most $500 per transfer"
says nothing about how many transfers. Caveats that are **duplicable** ("the
payee is in this set") narrow by conjunction: a child keeps the parent's and
may add its own (`Intent.lean`'s `Caveat`, `Narrows`). A **linear** caveat
("at most $500 in total") cannot narrow that way: two children each keeping
"at most $500" spend $1000. It narrows by **splitting**: the shares given to
the children sum to at most the parent's share (escrow, O'Neil; demarcation,
Barbará and Garcia-Molina). Splitting is not local to one delegation (a
child's share is bounded by its siblings' too), so the issuer records the
shares once, at delegation time. This file keeps budgets separate from
`Caveat`, which it does not change.

**(a) Static splitting.** A budget tree (`BTree`): a `split` node is a share its
holder divides among its delegations, a `leaf` is a share its holder spends.
A holder who both spends and delegates gives itself a reserve leaf. A leaf
cannot be split further (as a capability has depth 0), so no share is both
spent and delegated. The issuer's check (`addKid`, `resplit`): a new
delegation under a split node is recorded only if the node's delegations,
with the new one, sum to at most its share, and its ids are fresh.
* `leaves_le`: in a well-split tree the leaves' shares sum to at most the
  root's share; `bound_of_spends`: so does any spending within the leaves'
  shares.
* `spending_bound`: each leaf's spending is enforced **locally**, by whoever
  enforces that leaf (the verifier of its capabilities), from the leaf's own
  share and its own running total, with no shared store (`spending`); over any
  run, in any interleaving of the leaves' spends, the total spent across the
  tree is at most the root's budget.
* `resplit_refused`: a re-split by a holder that would exceed its own share is
  refused; `leaf_cannot_split`: so is a re-split by a holder of a leaf share.
* `resplit_ok`, `build_ok`, `chain_bound`: splitting composes down the chain:
  a sub-delegation splits the child's share, the tree stays well split with the
  root's share unchanged, and the bound holds for every tree the issuer builds,
  at any depth.

**(b) A shared total.** Several spenders draw on one budget at once, with no
static split: the budget is issued as **units**, linear facts in the store of
`Facts.lean` (each unit one denomination; amounts are counted in units). A
spend names the units it consumes and consumes them **all or none**
(`shared`): the batch is tried on the store's state and committed only if every
consume is accepted. For **any** store meeting `StoreContract`:
* `contract_wf`, `conservation_of_meets`: the store's contract alone gives
  conservation, `issued = available + consumed`, over any trace;
* `shared_bound`: over any run of the shared budget, no unit is spent twice,
  the units spent are at most the units issued, and issued = available +
  spent.
**This bound is conditional on the store's contract**: every consume of a unit
is accepted only if the unit was issued and not consumed before, which a
replicated store meets only if it is linearizable. A store that is not
(two replicas each accepting the last unit) breaks it. All-or-nothing batches
are a further runtime guarantee (a transaction over several units); the bound
does not need it (a store that let a batch half-succeed would strand units, not
overspend), but without it two spenders racing for the last units can each get
part and neither enough.

Safety only.
-/

namespace AgentActivity.Budget

open AgentActivity.Runtime
open AgentActivity.Facts

/-! ## (a) Static splitting -/

/-- A budget tree: a `split` node is a share divided among its delegations; a
    `leaf` is a share its holder spends. Ids name the delegations. -/
inductive BTree
  | leaf (id : String) (share : Nat)
  | split (id : String) (share : Nat) (kids : List BTree)
deriving Repr

namespace BTree

def id : BTree → String
  | leaf i _ => i
  | split i _ _ => i

def share : BTree → Nat
  | leaf _ s => s
  | split _ s _ => s

/-- The delegations' shares, summed. -/
def kidsShare (ks : List BTree) : Nat := (ks.map share).sum

mutual
/-- The leaves, each with its share. -/
def leaves : BTree → List (String × Nat)
  | leaf i s => [(i, s)]
  | split _ _ ks => leavesL ks
def leavesL : List BTree → List (String × Nat)
  | [] => []
  | k :: ks => leaves k ++ leavesL ks
end

mutual
/-- Every id in the tree. -/
def ids : BTree → List String
  | leaf i _ => [i]
  | split i _ ks => i :: idsL ks
def idsL : List BTree → List String
  | [] => []
  | k :: ks => ids k ++ idsL ks
end

mutual
/-- The split nodes: id, share, delegations. -/
def splits : BTree → List (String × Nat × List BTree)
  | leaf _ _ => []
  | split i s ks => (i, s, ks) :: splitsL ks
def splitsL : List BTree → List (String × Nat × List BTree)
  | [] => []
  | k :: ks => splits k ++ splitsL ks
end

mutual
/-- **Well split**: at every split node the delegations' shares sum to at most
    the node's share. -/
def wellSplit : BTree → Bool
  | leaf _ _ => true
  | split _ s ks => decide (kidsShare ks ≤ s) && wellSplitL ks
def wellSplitL : List BTree → Bool
  | [] => true
  | k :: ks => wellSplit k && wellSplitL ks
end

theorem kidsShare_cons (k : BTree) (ks : List BTree) :
    kidsShare (k :: ks) = k.share + kidsShare ks := by
  simp [kidsShare]

theorem kidsShare_append (a b : List BTree) : kidsShare (a ++ b) = kidsShare a + kidsShare b := by
  simp [kidsShare, List.sum_append]

mutual
/-- **The leaves' shares sum to at most the root's share**, in a well-split
    tree. -/
theorem leaves_le : ∀ (t : BTree), t.wellSplit = true → (t.leaves.map (·.2)).sum ≤ t.share
  | leaf _ _, _ => by simp [leaves, share]
  | split _ s ks, h => by
    simp only [wellSplit, Bool.and_eq_true, decide_eq_true_eq] at h
    have := leavesL_le ks h.2
    simp only [leaves, share]; omega
theorem leavesL_le : ∀ (ks : List BTree), wellSplitL ks = true →
    ((leavesL ks).map (·.2)).sum ≤ kidsShare ks
  | [], _ => by simp [leavesL, kidsShare]
  | k :: ks, h => by
    simp only [wellSplitL, Bool.and_eq_true] at h
    have h1 := leaves_le k h.1
    have h2 := leavesL_le ks h.2
    simp only [leavesL, List.map_append, List.sum_append, kidsShare_cons]
    omega
end

theorem sum_map_le {α : Type} (f g : α → Nat) :
    ∀ (l : List α), (∀ x ∈ l, f x ≤ g x) → (l.map f).sum ≤ (l.map g).sum
  | [], _ => by simp
  | x :: xs, h => by
    have h1 := h x List.mem_cons_self
    have h2 := sum_map_le f g xs (fun y hy => h y (List.mem_cons_of_mem _ hy))
    simp only [List.map_cons, List.sum_cons]; omega

/-- **Spending within the leaves' shares stays within the root's.** Any
    spending in which each leaf spends at most its share totals at most the
    root's share, in a well-split tree. -/
theorem bound_of_spends (t : BTree) (hw : t.wellSplit = true) (spent : String → Nat)
    (hs : ∀ p ∈ t.leaves, spent p.1 ≤ p.2) : (t.leaves.map (fun p => spent p.1)).sum ≤ t.share :=
  Nat.le_trans (sum_map_le _ _ _ hs) (leaves_le t hw)

mutual
/-- The leaves' ids are among the tree's ids, in order. -/
theorem leafIds_sublist : ∀ (t : BTree), (t.leaves.map (·.1)).Sublist t.ids
  | leaf _ _ => by simp [leaves, ids]
  | split i _ ks => by
    simp only [leaves, ids]; exact (leafIdsL_sublist ks).cons i
theorem leafIdsL_sublist : ∀ (ks : List BTree), ((leavesL ks).map (·.1)).Sublist (idsL ks)
  | [] => by simp [leavesL, idsL]
  | k :: ks => by
    simp only [leavesL, idsL, List.map_append]
    exact (leafIds_sublist k).append (leafIdsL_sublist ks)
end

/-! ### The leaves' enforcement: local, no shared store -/

/-- A leaf's share, by id. -/
def shareOf (l : String) : List (String × Nat) → Option Nat
  | [] => none
  | p :: ps => if p.1 = l then some p.2 else shareOf l ps

theorem shareOf_mem {l : String} {sh : Nat} :
    ∀ {ps : List (String × Nat)}, shareOf l ps = some sh → (l, sh) ∈ ps
  | [], h => by simp [shareOf] at h
  | p :: ps, h => by
    unfold shareOf at h
    split at h
    · rename_i hp; cases h; rw [← hp]; exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (shareOf_mem h)

theorem shareOf_of_mem {l : String} {sh : Nat} :
    ∀ {ps : List (String × Nat)}, (ps.map (·.1)).Nodup → (l, sh) ∈ ps → shareOf l ps = some sh
  | [], _, h => by simp at h
  | p :: ps, hn, h => by
    rw [List.map_cons, List.nodup_cons] at hn
    unfold shareOf
    rcases List.mem_cons.mp h with rfl | h
    · simp
    · have : p.1 ≠ l := fun he => hn.1 (List.mem_map.mpr ⟨_, h, he.symm⟩)
      rw [if_neg this]; exact shareOf_of_mem hn.2 h

end BTree

/-- A spend: a leaf, and an amount, in the budget's smallest unit. -/
structure Spend where
  leaf   : String
  amount : Nat
deriving Repr, DecidableEq

/-- Add `a` to the running total of leaf `l`. -/
def bump (s : String → Nat) (l : String) (a : Nat) : String → Nat :=
  fun x => if x = l then s x + a else s x

/-- **The leaves' enforcement.** Each spend is decided by the enforcer of its
    leaf alone, from the leaf's share (fixed when the issuer recorded it) and
    the leaf's own running total: allowed if it stays within the share. A spend
    at an id that is no leaf is refused. No enforcer reads another's total. -/
def spending (t : BTree) : Machine (String → Nat) Spend Bool where
  init := fun _ => 0
  decide s e := match BTree.shareOf e.leaf t.leaves with
    | some sh => decide (s e.leaf + e.amount ≤ sh)
    | none => false
  update s e := match BTree.shareOf e.leaf t.leaves with
    | some sh => if s e.leaf + e.amount ≤ sh then bump s e.leaf e.amount else s
    | none => s

/-- The total of the accepted spends of a behaviour. -/
def spentTotal (h : List (Spend × Bool)) : Nat := ((h.filter (·.2)).map (·.1.amount)).sum

/-- **Locality.** A leaf's decision depends only on its share and its own
    running total. -/
theorem spending_local (t : BTree) (s s' : String → Nat) (e : Spend) (h : s e.leaf = s' e.leaf) :
    (spending t).decide s e = (spending t).decide s' e := by
  simp only [spending, h]

theorem map_bump_of_not_mem (s : String → Nat) (l : String) (a : Nat) :
    ∀ (ps : List (String × Nat)), l ∉ ps.map (·.1) →
      ps.map (fun p => bump s l a p.1) = ps.map (fun p => s p.1)
  | [], _ => rfl
  | p :: ps, h => by
    have h1 : p.1 ≠ l := fun he => h (by simp [he])
    have h2 : l ∉ ps.map (·.1) := fun hm => h (List.mem_cons_of_mem _ hm)
    rw [List.map_cons, List.map_cons, map_bump_of_not_mem s l a ps h2]
    simp [bump, h1]

theorem sum_bump (s : String → Nat) (l : String) (a : Nat) :
    ∀ (ps : List (String × Nat)), (ps.map (·.1)).Nodup → l ∈ ps.map (·.1) →
      (ps.map (fun p => bump s l a p.1)).sum = (ps.map (fun p => s p.1)).sum + a
  | [], _, h => by simp at h
  | p :: ps, hn, hm => by
    rw [List.map_cons, List.nodup_cons] at hn
    by_cases hp : p.1 = l
    · have hl : l ∉ ps.map (·.1) := hp ▸ hn.1
      rw [List.map_cons, List.map_cons, map_bump_of_not_mem s l a ps hl]
      simp only [List.sum_cons, bump, hp, if_true]; omega
    · have hl : l ∈ ps.map (·.1) := by
        rcases List.mem_cons.mp hm with h | h
        · exact absurd h.symm hp
        · exact h
      rw [List.map_cons, List.map_cons, List.sum_cons, List.sum_cons, sum_bump s l a ps hn.2 hl]
      have : bump s l a p.1 = s p.1 := by simp [bump, hp]
      rw [this]; omega

theorem sum_zero {α : Type} : ∀ (l : List α), (l.map (fun _ => (0 : Nat))).sum = 0
  | [] => rfl
  | _ :: l => by simp [sum_zero l]

/-- **The total over the tree is within the root's budget.** In a well-split
    tree with distinct leaf ids, over any run of the leaves' local enforcement,
    in any interleaving of spends the environment chooses, the accepted spends
    total at most the root's share; each leaf's total stays within its share. -/
theorem spending_bound (t : BTree) (hw : t.wellSplit = true) (hn : (t.leaves.map (·.1)).Nodup)
    (tr : List Spend) :
    spentTotal ((spending t).trace (spending t).init tr) ≤ t.share ∧
    ∀ p ∈ t.leaves, (spending t).run (spending t).init tr p.1 ≤ p.2 := by
  have key := (spending t).induction₀ (fun _ _ => True)
    (fun s h => (∀ p ∈ t.leaves, s p.1 ≤ p.2) ∧
      spentTotal h = (t.leaves.map (fun p => s p.1)).sum)
    (fun s h e _ ⟨hle, htot⟩ => by
      dsimp only
      have hsnoc : ∀ b, spentTotal (h ++ [(e, b)]) = spentTotal h + (if b then e.amount else 0) := by
        intro b; cases b <;> simp [spentTotal, List.filter_append, List.sum_append]
      cases hsh : BTree.shareOf e.leaf t.leaves with
      | none =>
        have hd : (spending t).decide s e = false := by simp [spending, hsh]
        have hu : (spending t).update s e = s := by simp [spending, hsh]
        rw [hd, hu, hsnoc]; exact ⟨hle, by simpa using htot⟩
      | some sh =>
        have hmem := BTree.shareOf_mem hsh
        by_cases hok : s e.leaf + e.amount ≤ sh
        · have hd : (spending t).decide s e = true := by simp [spending, hsh, hok]
          have hu : (spending t).update s e = bump s e.leaf e.amount := by simp [spending, hsh, hok]
          rw [hd, hu, hsnoc]
          refine ⟨fun p hp => ?_, ?_⟩
          · by_cases hpl : p.1 = e.leaf
            · have h1 := BTree.shareOf_of_mem hn hp
              rw [hpl, hsh] at h1
              have hp2 : sh = p.2 := Option.some.inj h1
              simp only [bump, hpl, if_true]; omega
            · simp only [bump, hpl, if_false]; exact hle p hp
          · have : e.leaf ∈ t.leaves.map (·.1) := List.mem_map.mpr ⟨_, hmem, rfl⟩
            rw [sum_bump s e.leaf e.amount t.leaves hn this, htot]; simp
        · have hd : (spending t).decide s e = false := by simp [spending, hsh, hok]
          have hu : (spending t).update s e = s := by simp [spending, hsh, hok]
          rw [hd, hu, hsnoc]; exact ⟨hle, by simpa using htot⟩)
    (s := (spending t).init) ⟨fun p _ => Nat.zero_le _, by
      simp only [spentTotal, spending, List.filter_nil, List.map_nil, List.sum_nil]
      exact (sum_zero t.leaves).symm⟩
    (Machine.admitted_true [] tr)
  refine ⟨?_, key.1⟩
  rw [key.2]; exact BTree.bound_of_spends t hw _ key.1

/-! ### The issuer's check: recording a re-split -/

namespace BTree

mutual
/-- Record delegation `kid` under the split node `pid`: refused unless the
    node's delegations, with `kid`, sum to at most its share. A leaf is never
    split. -/
def addKid (pid : String) (kid : BTree) : BTree → Option BTree
  | leaf _ _ => none
  | split i s ks =>
    if i = pid then
      if kidsShare ks + kid.share ≤ s then some (split i s (ks ++ [kid])) else none
    else (addKidL pid kid ks).map (split i s)
def addKidL (pid : String) (kid : BTree) : List BTree → Option (List BTree)
  | [] => none
  | k :: ks => match addKid pid kid k with
    | some k' => some (k' :: ks)
    | none => (addKidL pid kid ks).map (k :: ·)
end

/-- **The issuer's check** on a re-split: the new delegation is itself well
    split, its ids are distinct and fresh in the tree, and `addKid` accepts. -/
def resplit (t : BTree) (pid : String) (kid : BTree) : Option BTree :=
  if kid.wellSplit = true ∧ kid.ids.Nodup ∧ ∀ x ∈ kid.ids, x ∉ t.ids then addKid pid kid t
  else none

mutual
/-- An accepted re-split was under a split node `pid` whose delegations, with
    the new one, are within its share. -/
theorem addKid_some {pid : String} {kid : BTree} :
    ∀ {t t' : BTree}, addKid pid kid t = some t' →
      ∃ s ks, (pid, s, ks) ∈ t.splits ∧ kidsShare ks + kid.share ≤ s
  | leaf _ _, _, h => by simp [addKid] at h
  | split i s ks, t', h => by
    unfold addKid at h
    by_cases hi : i = pid
    · rw [if_pos hi] at h
      by_cases hs : kidsShare ks + kid.share ≤ s
      · exact ⟨s, ks, by rw [hi]; simp [splits], hs⟩
      · rw [if_neg hs] at h; cases h
    · rw [if_neg hi] at h
      cases hl : addKidL pid kid ks with
      | none => rw [hl] at h; cases h
      | some ks' =>
        obtain ⟨s', ks'', hm, hle⟩ := addKidL_some hl
        exact ⟨s', ks'', by simp [splits, hm], hle⟩
theorem addKidL_some {pid : String} {kid : BTree} :
    ∀ {ks ks' : List BTree}, addKidL pid kid ks = some ks' →
      ∃ s kk, (pid, s, kk) ∈ splitsL ks ∧ kidsShare kk + kid.share ≤ s
  | [], _, h => by simp [addKidL] at h
  | k :: ks, ks', h => by
    unfold addKidL at h
    split at h
    · rename_i k' hk
      obtain ⟨s, kk, hm, hle⟩ := addKid_some hk
      exact ⟨s, kk, by simp [splitsL, hm], hle⟩
    · cases hl : addKidL pid kid ks with
      | none => rw [hl] at h; cases h
      | some ks'' =>
        obtain ⟨s, kk, hm, hle⟩ := addKidL_some hl
        exact ⟨s, kk, by simp [splitsL, hm], hle⟩
end

/-- **An over-split is refused.** If the split node `pid` (every split node with
    that id) would exceed its own share with the new delegation, the re-split is
    refused. -/
theorem resplit_refused {t : BTree} {pid : String} {kid : BTree}
    (hover : ∀ s ks, (pid, s, ks) ∈ t.splits → s < kidsShare ks + kid.share) :
    t.resplit pid kid = none := by
  unfold resplit
  split
  · cases h : addKid pid kid t with
    | none => rfl
    | some t' =>
      obtain ⟨s, ks, hm, hle⟩ := addKid_some h
      have := hover s ks hm; omega
  · rfl

/-- **A leaf share cannot be split.** A re-split under an id that is no split
    node of the tree (a leaf's, or an unknown one) is refused. -/
theorem leaf_cannot_split {t : BTree} {pid : String} {kid : BTree}
    (hno : ∀ s ks, (pid, s, ks) ∉ t.splits) : t.resplit pid kid = none :=
  resplit_refused (fun s ks hm => absurd hm (hno s ks))

theorem addKid_share {pid : String} {kid : BTree} {t t' : BTree} (h : addKid pid kid t = some t') :
    t'.share = t.share := by
  cases t with
  | leaf _ _ => simp [addKid] at h
  | split i s ks =>
    unfold addKid at h
    split at h
    · split at h
      · cases h; rfl
      · cases h
    · cases hl : addKidL pid kid ks with
      | none => rw [hl] at h; cases h
      | some _ => rw [hl] at h; cases h; rfl

theorem wellSplitL_append : ∀ (a b : List BTree),
    wellSplitL (a ++ b) = (wellSplitL a && wellSplitL b)
  | [], _ => by simp [wellSplitL]
  | k :: ks, b => by
    simp only [List.cons_append, wellSplitL, wellSplitL_append ks b, Bool.and_assoc]

mutual
/-- **Splitting keeps the tree well split**, at any depth, and the root's share
    unchanged. -/
theorem addKid_wellSplit {pid : String} {kid : BTree} (hk : kid.wellSplit = true) :
    ∀ {t t' : BTree}, t.wellSplit = true → addKid pid kid t = some t' → t'.wellSplit = true
  | leaf _ _, _, _, h => by simp [addKid] at h
  | split i s ks, t', hw, h => by
    simp only [wellSplit, Bool.and_eq_true, decide_eq_true_eq] at hw
    unfold addKid at h
    split at h
    · split at h
      · rename_i _ hs
        cases h
        simp only [wellSplit, Bool.and_eq_true, decide_eq_true_eq]
        refine ⟨by rw [kidsShare_append, kidsShare_cons]; simp [kidsShare] at hs ⊢; omega, ?_⟩
        rw [wellSplitL_append]; simp [wellSplitL, hw.2, hk]
      · cases h
    · cases hl : addKidL pid kid ks with
      | none => rw [hl] at h; cases h
      | some ks' =>
        rw [hl] at h; cases h
        obtain ⟨h1, h2⟩ := addKidL_wellSplit hk hw.2 hl
        simp only [wellSplit, Bool.and_eq_true, decide_eq_true_eq]
        exact ⟨h2 ▸ hw.1, h1⟩
theorem addKidL_wellSplit {pid : String} {kid : BTree} (hk : kid.wellSplit = true) :
    ∀ {ks ks' : List BTree}, wellSplitL ks = true → addKidL pid kid ks = some ks' →
      wellSplitL ks' = true ∧ kidsShare ks' = kidsShare ks
  | [], _, _, h => by simp [addKidL] at h
  | k :: ks, ks', hw, h => by
    simp only [wellSplitL, Bool.and_eq_true] at hw
    unfold addKidL at h
    split at h
    · rename_i k' hk'
      cases h
      refine ⟨by simp [wellSplitL, addKid_wellSplit hk hw.1 hk', hw.2], ?_⟩
      rw [kidsShare_cons, kidsShare_cons, addKid_share hk']
    · cases hl : addKidL pid kid ks with
      | none => rw [hl] at h; cases h
      | some ks'' =>
        rw [hl] at h; cases h
        obtain ⟨h1, h2⟩ := addKidL_wellSplit hk hw.2 hl
        refine ⟨by simp [wellSplitL, hw.1, h1], ?_⟩
        rw [kidsShare_cons, kidsShare_cons, h2]
end

theorem idsL_append : ∀ (a b : List BTree), idsL (a ++ b) = idsL a ++ idsL b
  | [], _ => by simp [idsL]
  | k :: ks, b => by simp [idsL, idsL_append ks b]

mutual
/-- A re-split with fresh, distinct ids keeps the tree's ids distinct; the ids
    after are those before and the new delegation's. -/
theorem addKid_ids {pid : String} {kid : BTree} (hkn : kid.ids.Nodup) :
    ∀ {t t' : BTree}, addKid pid kid t = some t' → t.ids.Nodup → (∀ x ∈ kid.ids, x ∉ t.ids) →
      t'.ids.Nodup ∧ ∀ x, x ∈ t'.ids ↔ x ∈ t.ids ∨ x ∈ kid.ids
  | leaf _ _, _, h, _, _ => by simp [addKid] at h
  | split i s ks, t', h, hn, hf => by
    simp only [ids, List.nodup_cons] at hn
    have hfi : i ∉ kid.ids := fun hm => hf i hm (by simp [ids])
    have hfk : ∀ x ∈ kid.ids, x ∉ idsL ks := fun x hm hx => hf x hm (by simp [ids, hx])
    unfold addKid at h
    split at h
    · split at h
      · cases h
        simp only [ids, idsL_append, idsL, List.append_nil, List.nodup_cons, List.mem_append,
          List.mem_cons]
        refine ⟨⟨fun hm => hm.elim hn.1 hfi, List.nodup_append.mpr ⟨hn.2, hkn, ?_⟩⟩, ?_⟩
        · intro a ha b hb he; subst he; exact hfk a hb ha
        · intro x; constructor
          · rintro (h | h | h)
            · exact Or.inl (Or.inl h)
            · exact Or.inl (Or.inr h)
            · exact Or.inr h
          · rintro ((h | h) | h)
            · exact Or.inl h
            · exact Or.inr (Or.inl h)
            · exact Or.inr (Or.inr h)
      · cases h
    · cases hl : addKidL pid kid ks with
      | none => rw [hl] at h; cases h
      | some ks' =>
        rw [hl] at h; cases h
        obtain ⟨h1, h2⟩ := addKidL_ids hkn hl hn.2 hfk
        simp only [ids, List.nodup_cons, List.mem_cons]
        refine ⟨⟨fun hm => ((h2 i).mp hm).elim hn.1 hfi, h1⟩, fun x => ?_⟩
        rw [h2 x]
        constructor
        · rintro (h | h | h)
          · exact Or.inl (Or.inl h)
          · exact Or.inl (Or.inr h)
          · exact Or.inr h
        · rintro ((h | h) | h)
          · exact Or.inl h
          · exact Or.inr (Or.inl h)
          · exact Or.inr (Or.inr h)
theorem addKidL_ids {pid : String} {kid : BTree} (hkn : kid.ids.Nodup) :
    ∀ {ks ks' : List BTree}, addKidL pid kid ks = some ks' → (idsL ks).Nodup →
      (∀ x ∈ kid.ids, x ∉ idsL ks) →
      (idsL ks').Nodup ∧ ∀ x, x ∈ idsL ks' ↔ x ∈ idsL ks ∨ x ∈ kid.ids
  | [], _, h, _, _ => by simp [addKidL] at h
  | k :: ks, ks', h, hn, hf => by
    simp only [idsL, List.nodup_append] at hn
    obtain ⟨hnk, hnks, hdis⟩ := hn
    unfold addKidL at h
    split at h
    · rename_i k' hk'
      cases h
      obtain ⟨h1, h2⟩ := addKid_ids hkn hk' hnk (fun x hm hx => hf x hm (by simp [idsL, hx]))
      simp only [idsL, List.nodup_append, List.mem_append]
      refine ⟨⟨h1, hnks, fun a ha b hb he => ?_⟩, fun x => ?_⟩
      · subst he
        rcases (h2 a).mp ha with ha | ha
        · exact hdis a ha a hb rfl
        · exact hf a ha (by simp [idsL, hb])
      · rw [h2 x]
        constructor
        · rintro ((h | h) | h)
          · exact Or.inl (Or.inl h)
          · exact Or.inr h
          · exact Or.inl (Or.inr h)
        · rintro ((h | h) | h)
          · exact Or.inl (Or.inl h)
          · exact Or.inr h
          · exact Or.inl (Or.inr h)
    · cases hl : addKidL pid kid ks with
      | none => rw [hl] at h; cases h
      | some ks'' =>
        rw [hl] at h; cases h
        obtain ⟨h1, h2⟩ := addKidL_ids hkn hl hnks (fun x hm hx => hf x hm (by simp [idsL, hx]))
        simp only [idsL, List.nodup_append, List.mem_append]
        refine ⟨⟨hnk, h1, fun a ha b hb he => ?_⟩, fun x => ?_⟩
        · subst he
          rcases (h2 a).mp hb with hb | hb
          · exact hdis a ha a hb rfl
          · exact hf a hb (by simp [idsL, ha])
        · rw [h2 x]
          constructor
          · rintro (h | (h | h))
            · exact Or.inl (Or.inl h)
            · exact Or.inl (Or.inr h)
            · exact Or.inr h
          · rintro ((h | h) | h)
            · exact Or.inl h
            · exact Or.inr (Or.inl h)
            · exact Or.inr (Or.inr h)
end

/-- **An accepted re-split keeps the invariant**: well split, ids distinct,
    the root's share unchanged. -/
theorem resplit_ok {t t' : BTree} {pid : String} {kid : BTree} (hw : t.wellSplit = true)
    (hn : t.ids.Nodup) (h : t.resplit pid kid = some t') :
    t'.wellSplit = true ∧ t'.ids.Nodup ∧ t'.share = t.share := by
  unfold resplit at h
  split at h
  · rename_i hc
    exact ⟨addKid_wellSplit hc.1 hw h, (addKid_ids hc.2.1 h hn hc.2.2).1, addKid_share h⟩
  · cases h

/-- The issuer's record after a sequence of re-split requests (each a holder's
    split node and the delegation it asks for), the refused ones skipped. -/
def build (t : BTree) : List (String × BTree) → BTree
  | [] => t
  | (pid, kid) :: rs => match t.resplit pid kid with
    | some t' => build t' rs
    | none => build t rs

/-- **Splitting composes down the chain.** Whatever re-splits are requested, at
    any depth, the issuer's record stays well split with distinct ids and the
    root's share. -/
theorem build_ok : ∀ (t : BTree) (rs : List (String × BTree)), t.wellSplit = true → t.ids.Nodup →
    (t.build rs).wellSplit = true ∧ (t.build rs).ids.Nodup ∧ (t.build rs).share = t.share
  | t, [], hw, hn => ⟨hw, hn, rfl⟩
  | t, (pid, kid) :: rs, hw, hn => by
    unfold build
    split
    · rename_i t' h
      obtain ⟨hw', hn', hs'⟩ := resplit_ok hw hn h
      obtain ⟨a, b, c⟩ := build_ok t' rs hw' hn'
      exact ⟨a, b, c.trans hs'⟩
    · exact build_ok t rs hw hn

end BTree

/-- **The bound for every tree the issuer builds.** From a root budget `b`
    (holder `r`), after any re-split requests at any depth, and over any run of
    the leaves' local enforcement, the total spent is at most `b`. -/
theorem chain_bound (r : String) (b : Nat) (rs : List (String × BTree)) (tr : List Spend) :
    let t := (BTree.split r b []).build rs
    spentTotal ((spending t).trace (spending t).init tr) ≤ b := by
  intro t
  obtain ⟨hw, hn, hs⟩ := BTree.build_ok (.split r b []) rs (by simp [BTree.wellSplit, BTree.wellSplitL, BTree.kidsShare])
    (by simp [BTree.ids, BTree.idsL])
  have := (spending_bound t hw ((BTree.leafIds_sublist t).nodup hn) tr).1
  rw [hs] at this; exact this

/-! ## (b) A shared total: units as linear facts -/

section Shared

variable {I P : Type}

/-- The linear facts a behaviour issued. -/
def issuedLinear (h : List (StoreEv I P × Bool)) : List (Fact I P) :=
  (issuedFacts h).filter (fun f => f.kind = .linear)

/-- The linear facts a behaviour issued and did not consume. -/
def availableH [DecidableEq I] (h : List (StoreEv I P × Bool)) : List (Fact I P) :=
  (issuedFacts h).filter (fun f => f.kind = .linear ∧ f.id ∉ consumedIds h)

variable [DecidableEq I]

omit [DecidableEq I] in
/-- **What the store's contract gives**, over any trace of any store meeting
    it: issued ids are distinct, no id is consumed twice, and every consumed id
    is that of an issued linear fact. -/
theorem contract_wf {S : Type} (m : Machine S (StoreEv I P) Bool) (std : Standing P)
    (hm : m.Meets (StoreContract std)) (tr : List (StoreEv I P)) :
    let h := m.trace m.init tr
    ((issuedFacts h).map (·.id)).Nodup ∧ (consumedIds h).Nodup ∧
    ∀ i ∈ consumedIds h, ∃ f ∈ issuedFacts h, f.id = i ∧ f.kind = .linear := by
  intro h
  let W : List (StoreEv I P × Bool) → Prop := fun h =>
    ((issuedFacts h).map (·.id)).Nodup ∧ (consumedIds h).Nodup ∧
    ∀ i ∈ consumedIds h, ∃ f ∈ issuedFacts h, f.id = i ∧ f.kind = .linear
  have key : ∀ (l g : List (StoreEv I P × Bool)), (StoreContract std).HoldsFrom g l → W g →
      W (g ++ l) := by
    intro l
    induction l with
    | nil => intro g _ hw; simpa using hw
    | cons x xs ih =>
      intro g hc ⟨hi, hc', hs⟩
      have hstep : W (g ++ [x]) := by
        obtain ⟨e, b⟩ := x
        have hok := hc.1
        refine ⟨?_, ?_, ?_⟩
        · rw [issuedFacts_snoc]
          cases e with
          | issue f =>
            cases b with
            | true =>
              have := (hok rfl).2
              simp only [List.map_append, List.map_cons, List.map_nil]
              rw [List.nodup_append]
              refine ⟨hi, by simp, ?_⟩
              intro a ha c hc'' he
              rw [List.mem_singleton] at hc''; subst hc''; subst he
              obtain ⟨g', hg', hge⟩ := List.mem_map.mp ha
              exact this g' hg' hge
            | false => simpa using hi
          | consume _ => simpa using hi
          | read _ => simpa using hi
        · rw [consumedIds_snoc]
          cases e with
          | consume id =>
            cases b with
            | true =>
              have := (hok rfl).2
              rw [List.nodup_append]
              refine ⟨hc', by simp, ?_⟩
              intro a ha c hc'' he
              rw [List.mem_singleton] at hc''; subst hc''; subst he
              exact this ha
            | false => simpa using hc'
          | issue _ => simpa using hc'
          | read _ => simpa using hc'
        · intro i hi'
          rw [consumedIds_snoc] at hi'
          rw [issuedFacts_snoc]
          rcases List.mem_append.mp hi' with hi' | hi'
          · obtain ⟨f, hf, h1, h2⟩ := hs i hi'
            exact ⟨f, List.mem_append_left _ hf, h1, h2⟩
          · cases e with
            | consume id =>
              cases b with
              | true =>
                rw [List.mem_singleton.mp hi']
                obtain ⟨f, hf, h1, h2⟩ := (hok rfl).1
                exact ⟨f, List.mem_append_left _ hf, h1, h2⟩
              | false => simp at hi'
            | issue _ => cases b <;> simp at hi'
            | read _ => cases b <;> simp at hi'
      have := ih (g ++ [x]) hc.2 hstep
      simpa using this
  simpa using key _ [] (hm tr) (by simp [W, issuedFacts, consumedIds])

/-- **Conservation, from the contract alone.** Over any trace of any store
    meeting `StoreContract`, the linear facts issued are those available plus
    those consumed. -/
theorem conservation_of_meets {S : Type} (m : Machine S (StoreEv I P) Bool) (std : Standing P)
    (hm : m.Meets (StoreContract std)) (tr : List (StoreEv I P)) :
    let h := m.trace m.init tr
    (issuedLinear h).length = (availableH h).length + (consumedIds h).length := by
  intro h
  obtain ⟨h1, h2, h3⟩ := contract_wf m std hm tr
  exact count_split (issuedFacts h) (consumedIds h) h1 h2 h3

/-- A spend's units, consumed one after another. -/
def batch (us : List I) : List (StoreEv I P) := us.map .consume

/-- The shared budget's events: a unit issued (by whoever has standing), or a
    spend by `who` of the units `us`, all or none. -/
inductive BEv (I P : Type)
  | issue (f : Fact I P)
  | spend (who : String) (us : List I)
deriving Repr

/-- **The shared budget**, over any store `M`. An issue is the store's; a spend
    is tried on the store's state and committed only if every consume is
    accepted (all or none). -/
def shared {S : Type} (M : Machine S (StoreEv I P) Bool) : Machine S (BEv I P) Bool where
  init := M.init
  decide s e := match e with
    | .issue f => M.decide s (.issue f)
    | .spend _ us => (M.trace s (batch us)).all (·.2)
  update s e := match e with
    | .issue f => M.update s (.issue f)
    | .spend _ us => if (M.trace s (batch us)).all (·.2) then M.run s (batch us) else s

/-- The store events a shared-budget behaviour committed. -/
def storeEvs : List (BEv I P × Bool) → List (StoreEv I P) :=
  List.flatMap (fun x => match x with
    | (.issue f, _) => [.issue f]
    | (.spend _ us, true) => batch us
    | (.spend _ _, false) => [])

/-- The units a behaviour spent: those of the committed spends. -/
def spentUnits : List (BEv I P × Bool) → List I :=
  List.flatMap (fun x => match x with
    | (.spend _ us, true) => us
    | _ => [])

/-- The units a behaviour issued: the accepted issues. -/
def issuedUnits : List (BEv I P × Bool) → List (Fact I P) :=
  List.filterMap (fun x => match x with
    | (.issue f, true) => some f
    | _ => none)

omit [DecidableEq I] in
theorem batch_consumed {S : Type} (M : Machine S (StoreEv I P) Bool) :
    ∀ (s : S) (us : List I), (M.trace s (batch us)).all (·.2) = true →
      consumedIds (M.trace s (batch us)) = us ∧ issuedFacts (M.trace s (batch us)) = []
  | _, [], _ => by simp [batch, Machine.trace, consumedIds, issuedFacts]
  | s, u :: us, h => by
    simp only [batch, List.map_cons, Machine.trace, List.all_cons, Bool.and_eq_true] at h
    obtain ⟨h1, h2⟩ := h
    have ih := batch_consumed M (M.update s (.consume u)) us h2
    simp only [batch] at ih
    simp only [batch, List.map_cons, Machine.trace, consumedIds, issuedFacts, List.filterMap_cons,
      h1] at ih ⊢
    exact ⟨congrArg _ ih.1, ih.2⟩

/-- A run of the shared budget, with its decisions. -/
def sharedTrace {S : Type} (M : Machine S (StoreEv I P) Bool) (tr : List (BEv I P)) :
    List (BEv I P × Bool) := (shared M).trace (shared M).init tr

/-- The store's behaviour within a run of the shared budget: its trace on the
    committed events. -/
def sharedStore {S : Type} (M : Machine S (StoreEv I P) Bool) (tr : List (BEv I P)) :
    List (StoreEv I P × Bool) := M.trace M.init (storeEvs (sharedTrace M tr))

omit [DecidableEq I] in
/-- The shared budget's invariant: its state is the store's run on the
    committed events, whose consumed and issued facts are the spent and issued
    units. -/
theorem shared_inv {S : Type} (M : Machine S (StoreEv I P) Bool) (tr : List (BEv I P)) :
    (shared M).run (shared M).init tr = M.run M.init (storeEvs (sharedTrace M tr)) ∧
    consumedIds (sharedStore M tr) = spentUnits (sharedTrace M tr) ∧
    issuedFacts (sharedStore M tr) = issuedUnits (sharedTrace M tr) := by
  have := (shared M).induction₀ (fun _ _ => True)
    (fun s h => s = M.run M.init (storeEvs h) ∧
      consumedIds (M.trace M.init (storeEvs h)) = spentUnits h ∧
      issuedFacts (M.trace M.init (storeEvs h)) = issuedUnits h)
    (fun s h e _ ⟨hs, hc, hi⟩ => by
      cases e with
      | issue f =>
        have hev : storeEvs (h ++ [(BEv.issue f, (shared M).decide s (.issue f))]) =
            storeEvs h ++ [.issue f] := by simp [storeEvs]
        rw [hev, Machine.trace_snoc, ← hs]
        refine ⟨by rw [Machine.run_append, ← hs]; rfl, ?_, ?_⟩
        · rw [consumedIds_snoc, hc]; simp [spentUnits]
        · rw [issuedFacts_snoc, hi]
          simp only [shared, issuedUnits, List.filterMap_append, List.filterMap_cons,
            List.filterMap_nil]
          cases M.decide s (.issue f) <;> rfl
      | spend w us =>
        by_cases hall : (M.trace s (batch us)).all (·.2) = true
        · have hd : (shared M).decide s (.spend w us) = true := hall
          have hu : (shared M).update s (.spend w us) = M.run s (batch us) := by
            simp only [shared, hall, if_true]
          have hev : storeEvs (h ++ [(BEv.spend w us, true)]) = storeEvs h ++ batch us := by
            simp [storeEvs]
          rw [hd, hu, hev, Machine.trace_append, ← hs]
          obtain ⟨b1, b2⟩ := batch_consumed M s us hall
          refine ⟨by rw [Machine.run_append, ← hs], ?_, ?_⟩
          · simp only [consumedIds, List.filterMap_append] at hc b1 ⊢
            rw [hc, b1]; simp [spentUnits]
          · simp only [issuedFacts, List.filterMap_append] at hi b2 ⊢
            rw [hi, b2]; simp [issuedUnits]
        · have hd : (shared M).decide s (.spend w us) = false := by
            simpa [shared] using hall
          have hu : (shared M).update s (.spend w us) = s := by
            simp only [shared, hall]; simp
          have hev : storeEvs (h ++ [(BEv.spend w us, false)]) = storeEvs h := by
            simp [storeEvs]
          rw [hd, hu, hev]
          refine ⟨hs, ?_, ?_⟩
          · rw [hc]; simp [spentUnits]
          · rw [hi]; simp [issuedUnits])
    (s := (shared M).init) ⟨rfl, rfl, rfl⟩ (Machine.admitted_true [] tr)
  exact this

/-- **The shared budget's bound**, for any store meeting the store contract.
    Over any run, whatever the spenders and their interleaving: no unit is
    spent twice; the units spent are at most the linear units issued; and
    conservation holds, issued = available + spent. Conditional on the store's
    contract (for a replicated store: on its being linearizable). -/
theorem shared_bound {S : Type} (M : Machine S (StoreEv I P) Bool) (std : Standing P)
    (hm : M.Meets (StoreContract std)) (tr : List (BEv I P)) :
    (spentUnits (sharedTrace M tr)).Nodup ∧
    (spentUnits (sharedTrace M tr)).length ≤
      ((issuedUnits (sharedTrace M tr)).filter (fun f => f.kind = .linear)).length ∧
    ((issuedUnits (sharedTrace M tr)).filter (fun f => f.kind = .linear)).length =
      (availableH (sharedStore M tr)).length + (spentUnits (sharedTrace M tr)).length := by
  obtain ⟨-, hc, hi⟩ := shared_inv M tr
  have hw := contract_wf M std hm (storeEvs (sharedTrace M tr))
  have hcons := conservation_of_meets M std hm (storeEvs (sharedTrace M tr))
  unfold sharedStore at hc hi ⊢
  simp only at hw hcons
  obtain ⟨-, hnd, -⟩ := hw
  rw [hc] at hnd hcons
  simp only [issuedLinear, hi] at hcons
  exact ⟨hnd, by omega, hcons⟩

end Shared

end AgentActivity.Budget
