/-!
# Values: the world as a JSON-like tree

The systems of record are modelled as trees of `Val`s (`Signed.lean`,
`World.resolve`), so that a signed fact's path can be resolved against them and
its value compared with what is there. `ToVal` is the encoding: an id is its
string, an enumeration its constructor's name, a structure an object whose
fields are the schema's field names (`Ontology.fields`), a list an array, and an
absent optional `null`.

Both sides of every comparison come from this one encoding, so plain structural
equality is the right test.
-/

namespace AmepContinuity

inductive Val
  | null
  | str (s : String)
  | num (n : Int)
  | bool (b : Bool)
  | obj (fields : List (String × Val))
  | arr (elems : List Val)
deriving Repr, Inhabited

/-! Structural equality, written out rather than derived: a derived `BEq` on a
nested inductive is `partial`, so the kernel cannot evaluate it, and
`Doable.d1_doable` decides by kernel reduction that the world agrees with the
facts the run cites. -/

mutual
def Val.beq : Val → Val → Bool
  | .null, .null => true
  | .str a, .str b => a == b
  | .num a, .num b => a == b
  | .bool a, .bool b => a == b
  | .obj a, .obj b => Val.beqFields a b
  | .arr a, .arr b => Val.beqList a b
  | _, _ => false
def Val.beqFields : List (String × Val) → List (String × Val) → Bool
  | [], [] => true
  | (k, v) :: as, (k', v') :: bs => k == k' && Val.beq v v' && Val.beqFields as bs
  | _, _ => false
def Val.beqList : List Val → List Val → Bool
  | [], [] => true
  | v :: as, v' :: bs => Val.beq v v' && Val.beqList as bs
  | _, _ => false
end

instance : BEq Val := ⟨Val.beq⟩

/-- Look up a field of an object. -/
def Val.field? (fs : List (String × Val)) (k : String) : Option Val :=
  (fs.find? (·.1 == k)).map (·.2)

class ToVal (α : Type) where
  toVal : α → Val

export ToVal (toVal)

instance : ToVal String := ⟨.str⟩
instance : ToVal Int := ⟨.num⟩
instance : ToVal Nat := ⟨fun n => .num n⟩
instance : ToVal Bool := ⟨.bool⟩
instance [ToVal α] : ToVal (List α) := ⟨fun xs => .arr (xs.map toVal)⟩
instance [ToVal α] : ToVal (Option α) := ⟨fun | none => .null | some x => toVal x⟩

end AmepContinuity
