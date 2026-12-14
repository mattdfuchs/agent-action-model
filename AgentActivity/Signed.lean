import AgentActivity.Ontology

set_option linter.unusedSimpArgs false

/-!
# Signed facts: the input view

The LLM is a low-integrity channel. A fact it carries can be trusted only if the
system of record signed it. What is signed is the dependent pair placed in the
tree: the value, the type it was retrieved as, and its full path from a root.
"v-345 is on req-1042's panel" is a signed `Employee` at
`[ats:requisition/req-1042, panel, hris:employee/v-345]`. There are no per-kind fact
structures.

A signed fact is trusted until it expires and is never re-queried, by design.
Status checks before expiry are an extension, not part of this
example.

A path is a list of segments, root first. Ids contain `/`, so a joined string
would be ambiguous.

## AMEP

AMEP 0.3.9 has no kind for a fact about an argument, and its signer roles (issuer,
host, observer, approver, agent; §12.5) have none for a system of record
(`aria-amep.md` §1, X3 and X4). Proposed:

```json
{ "id": "f-7", "kind": "fact",
  "path": ["ats:requisition/req-1042", "panel", "hris:employee/v-345"],
  "type": "Employee", "value": "hris:employee/v-345",
  "iss": "ats", "iat": 20, "exp": 80,
  "proof": { "kid": "ats-1", "alg": "Ed25519", "sig": "…" } }
```

with a signer role `source`, held only by the root's provider (`providerAt`). An
invocation would name the facts it relied on in a proposed `fact_refs`.

## ARIA

A fact is a VC 2.0 credential (the AMEP wrapper profile, `eddsa-jcs-2022`, or ARIA's
`mldsa65-ed25519-2026`):

```json
{ "@context": ["https://www.w3.org/ns/credentials/v2"],
  "type": ["VerifiableCredential", "TreeFact"],
  "issuer": "did:web:ats.acme.example",
  "validFrom": "…iat…", "validUntil": "…exp…",
  "credentialSubject": {
    "id": "ats:requisition/req-1042",
    "path": ["panel", "hris:employee/v-345"],
    "type": "Employee", "value": "hris:employee/v-345" } }
```

The status extension would add `credentialStatus` (Bitstring Status List, ARIA §7).
-/

namespace AgentActivity

abbrev Path := List String

/-- A value of type `α`, signed by `iss` as the value at `path`. -/
structure Signed (α : Type) where
  path  : Path
  type  : String     -- the schema's type at `path` (`typeAt`)
  value : α
  iss   : String     -- ats | hris | calendar (`providerAt path`)
  iat   : Time
  exp   : Time
  sig   : String     -- over path, type, value, iss, iat, exp
deriving Repr, BEq

/-! ## Plan-time checks

The provider and the type at a path are facts about the schema, not about the
request. The fetch plan checks them once, for each path shape a goal uses. -/

/-- The fact is placed where the schema says, and signed by the right provider. -/
def Signed.WellPlaced (c : Signed α) : Prop :=
  providerAt c.path = some c.iss ∧ typeAt c.path = some c.type

instance (c : Signed α) : Decidable c.WellPlaced := inferInstanceAs (Decidable (_ ∧ _))

/-! ## Truth

`World.resolve` walks a path through the world's tree: a field by name, a list
element by its id (a node's `id` field, or a referenced id itself). The one trust
assumption, `Honest`, says that a fresh, well-placed, signed fact is what resolving
its path returns. -/

/-- The world as a tree of `Val`s, by root id. -/
def World.root? (w : World) (id : String) : Option Val :=
  let find {β} [ToVal β] (xs : List β) (key : β → String) :=
    (xs.find? (fun x => key x == id)).map toVal
  (find w.requisitions (·.id.id)).orElse fun _ =>
    (find w.employees (·.id.id)).orElse fun _ =>
      (find w.persons (·.id.id)).orElse fun _ =>
        find w.freeBusy (·.id.id)

private def elemId? : Val → Option String
  | .str s => some s
  | .obj fs => match fs.lookup "id" with
    | some (.str s) => some s
    | _ => none
  | _ => none

/-- Walk `segs` from `v`. After a list field, the next segment picks an element by
    id, unless the path ends there (the whole list). -/
def walkVal : Val → List String → Option Val
  | v, [] => some v
  | .obj fs, f :: rest =>
    match fs.lookup f, rest with
    | some (.arr es), id :: rest' =>
      match es.find? (fun e => elemId? e == some id) with
      | some e => walkVal e rest'
      | none => none
    | some v, rest' => walkVal v rest'
    | none, _ => none
  | _, _ => none

def World.resolve (w : World) : Path → Option Val
  | root :: segs => (w.root? root).bind (walkVal · segs)
  | [] => none

/-- The world agrees with a fact: resolving its path returns its value. -/
def World.agrees [ToVal α] (w : World) (c : Signed α) : Bool :=
  match w.resolve c.path with
  | some v => v == toVal c.value
  | none => false

/-- The signature checks against the provider's key. Assumed, not modelled:
    signatures are outside what is proved. The goals check a fact's issuer,
    path, type and freshness (`At`), not its signature. -/
opaque SigOk : Signed α → Prop

/-- Fresh at `now`: issued, not yet expired. -/
def Signed.Fresh (c : Signed α) (now : Time) : Prop := c.iat ≤ now ∧ now < c.exp

/-- The trust assumption. Each system of record signs only what is true.
    Stated for the record and used by no theorem: the goals rely on it
    informally (an act that passes its goal on honest facts is correct in the
    world), and nothing here proves it. -/
def Honest (w : World) : Prop :=
  ∀ (α : Type) [ToVal α] (c : Signed α) (now : Time),
    c.WellPlaced → c.Fresh now → SigOk c → w.resolve c.path = some (toVal c.value)

end AgentActivity
