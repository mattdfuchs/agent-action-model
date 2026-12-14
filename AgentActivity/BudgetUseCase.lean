import AgentActivity.Budget

/-!
# Budgets in the purchasing scenario

**In brief.** H's $500 split to A $300 and a $200 reserve, A's to B $200 and C
$100; over-splits refused (A, H, B's leaf, a reused id); B's overspend refused;
the total $500 (`tree_total`). The shared total: five $100 units issued by H
only; two spenders racing for the last two units, one succeeds and the other
gets nothing; conservation.

H's mandate carries a budget of $500 in total. **Static splitting**: H gives
A $300 (d-A) and keeps a $200 reserve (h-reserve); A gives B $200 (d-B) and
C $100 (d-C). Each leaf's spending is enforced by the verifier of its own
capabilities, from its own share, with no shared store. **A shared total**:
H issues the budget as five $100 units, linear facts in one store; two
spenders draw on it at once.

The guards, in order:
1. the issuer's record: the four delegations, each within its holder's share;
2. over-splits refused: A giving more than its $300, H more than its $500, B
   (a leaf, which only spends) splitting at all, a reused id;
3. the leaves spend: B over its $200 refused, then within it allowed; A and
   H's root, which split and never spend, refused; the total is $500;
4. the theorem, for every run of this tree;
5. the shared total: units issued only by H, once each; two spenders racing
   for the last two units, one succeeds and the other gets nothing; a spend
   naming a unit never issued, refused whole; conservation;
6. the theorem, for every run of the shared budget.
-/

namespace AgentActivity.Budget.UseCase

open AgentActivity.Runtime
open AgentActivity.Facts
open AgentActivity.Budget

/-! ### 1. The issuer's record -/

/-- H's mandate m-1: $500 in total, not yet split. -/
def root : BTree := .split "m-1" 500 []

/-- The delegations, in the order the issuer recorded them. -/
def requests : List (String × BTree) :=
  [("m-1", .split "d-A" 300 []), ("m-1", .leaf "h-reserve" 200),
   ("d-A", .leaf "d-B" 200), ("d-A", .leaf "d-C" 100)]

def tree : BTree := root.build requests

#guard tree.leaves == [("d-B", 200), ("d-C", 100), ("h-reserve", 200)]
#guard tree.wellSplit
#guard tree.share == 500
-- every request was accepted
#guard (root.resplit "m-1" (.split "d-A" 300 [])).isSome
#guard ((root.build (requests.take 2)).resplit "d-A" (.leaf "d-B" 200)).isSome

/-! ### 2. Over-splits refused -/

-- A has split its whole $300: one more dollar is refused
#guard (tree.resplit "d-A" (.leaf "d-D" 1)).isNone
-- earlier, with $200 to B, $150 more to C is refused ($350 > $300)
#guard ((root.build (requests.take 3)).resplit "d-A" (.leaf "d-C" 150)).isNone
-- H has split its whole $500
#guard (tree.resplit "m-1" (.leaf "h-2" 1)).isNone
-- B's share is a leaf: it spends, and cannot be split
#guard (tree.resplit "d-B" (.leaf "d-B2" 50)).isNone
-- a delegation reusing an id is refused, even within the share
#guard ((root.build (requests.take 3)).resplit "d-A" (.leaf "d-B" 50)).isNone
-- a delegation not itself well split is refused
#guard ((root.build (requests.take 2)).resplit "d-A"
          (.split "d-X" 10 [.leaf "d-Y" 20])).isNone

/-! ### 3. The leaves spend, each enforced locally -/

def spends : List Spend :=
  [⟨"d-B", 150⟩, ⟨"d-C", 100⟩, ⟨"d-B", 60⟩, ⟨"d-B", 50⟩, ⟨"h-reserve", 200⟩,
   ⟨"d-A", 10⟩, ⟨"m-1", 1⟩, ⟨"d-C", 1⟩]

def oks (tr : List Spend) : List Bool := ((spending tree).trace (spending tree).init tr).map (·.2)

-- B: $150, then $60 (over its $200) refused, then $50; C its $100; H's reserve
-- its $200; A and m-1 split and never spend; C one dollar more, refused
#guard oks spends == [true, true, false, true, true, false, false, false]
#guard spentTotal ((spending tree).trace (spending tree).init spends) == 500
#guard (spending tree).run (spending tree).init spends "d-B" == 200

/-! ### 4. The theorem, for this tree -/

/-- Whatever the leaves attempt, in any interleaving, the total is at most $500. -/
theorem tree_total (tr : List Spend) :
    spentTotal ((spending tree).trace (spending tree).init tr) ≤ 500 :=
  chain_bound "m-1" 500 requests tr

/-! ### 5. A shared total: units in one store -/

/-- A unit: $100 of the budget, a linear fact. -/
abbrev UFact := Fact String String

/-- Only H issues units of its budget. -/
def unitStd : Standing String := fun iss _ => decide (iss = "H")

def unit (k : String) (issuer := "H") : UFact := ⟨k, issuer, .linear, "m-1/$100"⟩

def M := store (I := String) unitStd

def issueAll : List (BEv String String) := ["u1", "u2", "u3", "u4", "u5"].map (.issue ∘ unit)

def soks (tr : List (BEv String String)) : List Bool := (sharedTrace M tr).map (·.2)

-- B forges a unit; H re-issues u1: both refused
#guard soks (issueAll ++ [.issue (unit "u6" "B"), .issue (unit "u1")]) ==
  [true, true, true, true, true, false, false]

/-- X spends $300; then X and Y race for the last two units; the store orders
    X first. -/
def race : List (BEv String String) :=
  issueAll ++ [.spend "X" ["u1", "u2", "u3"], .spend "X" ["u4", "u5"], .spend "Y" ["u4", "u5"]]

#guard soks race == [true, true, true, true, true, true, true, false]
#guard spentUnits (sharedTrace M race) == ["u1", "u2", "u3", "u4", "u5"]
-- Y got nothing: all or none
#guard ((sharedTrace M race).filter (fun x => match x with
          | (.spend "Y" _, true) => true | _ => false)).length == 0

/-- The other order: Y first; and a spend naming a unit never issued (u6),
    refused whole, leaving u4 available. -/
def race2 : List (BEv String String) :=
  issueAll ++ [.spend "X" ["u1", "u2", "u3"], .spend "Y" ["u4", "u5"], .spend "X" ["u4", "u5"],
    .spend "X" ["u6"]]

#guard soks race2 == [true, true, true, true, true, true, true, false, false]

/-- A partial overlap: Y takes u5; X asking for u4 and u5 gets neither; u4 stays
    available. -/
def overlap : List (BEv String String) :=
  issueAll ++ [.spend "Y" ["u5"], .spend "X" ["u4", "u5"]]

#guard soks overlap == [true, true, true, true, true, true, false]
#guard (availableH (sharedStore M overlap)).map (·.id) == ["u1", "u2", "u3", "u4"]
-- conservation: 5 issued = 4 available + 1 spent
#guard (issuedUnits (sharedTrace M overlap)).length == 5
#guard (spentUnits (sharedTrace M overlap)).length == 1

/-! ### 6. The theorem, for this shared budget -/

/-- Over any run, whatever the spenders do: no unit spent twice, at most the
    units H issued spent, and conservation. Conditional on the store meeting
    its contract: here the sequential store, which does. -/
example (tr : List (BEv String String)) := shared_bound M unitStd (store_meets unitStd) tr

end AgentActivity.Budget.UseCase
