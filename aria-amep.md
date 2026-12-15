# AMEP delegation continuity, written out in AMEP and ARIA

*Independent work: not part of AMEP or ARIA, not endorsed by their authors, and not
a work product of the [W3C Agent Identity Registry Protocol Community Group](https://www.w3.org/community/agent-identity/), which has not adopted
AMEP.*

This is the use case modelled in `AgentActivity/` (Lean), written out as the
artifacts each party would produce: AMEP 0.3.5 objects with our proposed extensions
(not AMEP), and the ARIA 1.0 side. The values are those of
`AgentActivity/UseCase.lean`.

- This is not the AMEP specification. The extensions are proposals, except X11,
  X15, X16 and part of X8, which AMEP has since adopted (§1, column "In AMEP").
- Versions. This write-up is a mapping onto AMEP 0.3.5. The code is pinned to
  AMEP 0.3.9, and where the two differ for this use case, the 0.3.9 verdict is
  given beside the 0.3.5 text.

  | Part | AMEP version | Source |
  |---|---|---|
  | This write-up (objects, field names, §7's rows) | 0.3.5 (stafordtituss/amep @9c4f4a3, suite v0.3.12); first written against v0.2 (@031945b) | `grants` (§5.3), `args_digest` (§5.8), call statements (§5.14) |
  | The revocation verdict, the after-the-fact verifier and the run vectors | 0.3.9 (tag v0.3.9, 17d9a6a) | `Revocation.lean`, `Evidence.lean`, `vectors/runs/` |

  Two claims of the 0.3.5 text do not hold of the signed runs at 0.3.9. B's read
  of the interviewer's free time through a view (step 6) is `violated` (I2):
  AMEP has no views, so the read is outside d-1's grants (the runs
  `correct-run-with-views--*`); without views, d-1 must name the panel's records
  (`HiringRun.lean`, "Without views"). And row 7 of §7, another employee's
  calendar, is refused by AMEP alone (`violated` I2, the runs `swapped-calendar--*`).
  Anything not in AMEP is marked `// EXT Xn` and listed in §1.
- ARIA terms (scope strings, `delegationDepth`, `maxDelegationDepth`, `hitlRequired`,
  Bitstring Status List, holder keys, RFC 9421 request signing) are ARIA 1.0's
  (§4, §6, §7). The JSON layout of the ARIA objects in §4 is illustrative. Field
  names are illustrative and unchecked against ARIA 1.0.
- Identifiers. The parties' DIDs are those of the runs (`HiringRun.lean`): A is
  `did:aria:acme.example:hiring-agent`, B `did:aria:acme.example:scheduling-agent`.
  The short key ids here (`issuer-1`, `h-1`, `host-a`, `host-b`, `ats-1`, …) are
  this write-up's; the runs use the delegation-continuity folder's ids (§3 maps
  them).
- Signatures are shown as `"…"`. Times are integers, as in the AMEP interop vectors.
- The code blocks are `jsonc`: JSON with `//` comments, which are not part of the
  objects.

Contents:
1. The extensions
2. The schema registry entry (EXT X1)
3. Keys and signer roles
4. ARIA: the agents and the delegation
5. The AMEP packet, step by step
6. What the verifier checks
7. The substitutions, and what refuses each
8. Gaps this write-up exposed
9. Lean ↔ AMEP ↔ ARIA

---

## 1. The extensions

| Id | Extension | Why | Lean | In AMEP |
|---|---|---|---|---|
| X1 | **A typed schema per namespace**, registered under §19.1, with each field's kind: `scalar`, `owned` or `ref`. | Today §19.1 registers namespace names only. Patterns cannot tell a subtree from a link to someone's personal record. | `Ontology.fields`, `typeAt` | No |
| X2 | **Resources as full paths** (arrays of segments, root first), and the pattern `pre/**`, which covers a path when `pre` is a prefix and the rest crosses no `ref` edge. | Ids contain `/`, so joined strings are ambiguous. `*` has no edge meaning. | `Ontology.coveredBy`, `Path` | No |
| X3 | **`kind: "fact"`**: a value, its type and its path, signed by the root's warrantor (X4). | AMEP signs authority, intent and effect, but nothing about an invocation's arguments. "Is v-345 on the panel?" has no evidence object. | `Signed`, `WellPlaced` | No |
| X4 | **Signer role `warrantor`** (the party that warrants a value; renamed from `source`, which AMEP §12.5.1 uses for a receipt's collector), held by the key registered for a root, permitted only for `fact` objects at paths under that warrantor's roots. A warrantor may be a system of record (here the ATS, HRIS and calendar), a device or a service. It is the party trusted for the value, not necessarily the one that produced it: a gateway may warrant its sensors' readings. Where a value came from could be recorded separately, as an optional `origin`. | The four roles (issuer, host, observer, approver) have none for a party that vouches for a value. | `providerAt`, `Signed.iss` | No |
| X5 | **`fact_refs` on an invocation**: the fact instances the decision used, as a flat list. It pins *which* fact was evaluated, since several may exist for one path (re-signed, refreshed, stale). Which argument each fact backs, and which constraint each supports, is not repeated per invocation: it follows from the tool contract's `bindings` (X12) and the facts' paths (X3). The arguments themselves are bound by AMEP's `args_digest` (§5.8 on the invocation, §5.14 on the call statement), salted or keyed where the arguments have few possible values. The PEP checks the call the agent sends against the facts; it does not build it. | The invocation carries the adapter's projection (`declared`), not the call's arguments, and nothing ties an argument to the fact that justifies it. | `args`, `RefsOk`, `checked_call_is_built` | No |
| X6 | **Role-relative data flows**: `<class>(<subject>)-><recipient>`, for example `pii(candidate)->candidate`. A role is a reference field reached from the invocation's resource (`candidate`: the owning application's `candidate`; `interviewer`: the interview's `interviewer`), and its type is another path (`req/panel/<e>`). A role is usable once bound, that is, once the signed facts at both paths exist: the interviewer only after step 5. A send must go to the role its flows name. The class `ref:resume` releases a reference, not content. | AMEP's flow grammar is `^[a-z_]+->[a-z_]+$` with classes self, internal, partner, external, public. There is no `pii` class, and `self` is undefined. | `Flow`, `sendTo` | No |
| X7 | **Caveats** (a placeholder): `caveats` in the claims, each a constraint on a value an act writes or relies on, typed by the schema field it constrains (`on: "Interview.slot"`). A child keeps every caveat of its parent's (I1; syntactic for now). The constraint language is for the facts-layer profile; the one here, an interval and a length, is ordered comparisons on one field, which narrows decidably. Earlier drafts proposed a `task` object; its requisition is the root of `resources`, its expiry the claims' `exp`, and the rest of the request is the prompt (X18). | AMEP 0.3.5 has `purpose` (checked at the effect, §5.8.3) and `limits` (quantities, §7.6), but nothing constrains the values an act sets. Caveats sit at claim level because §5.3 makes a grant that is not exactly `{actions, resources}` malformed. | `Caveat`, `Claims.caveats`, `SlotOk` | No |
| X8 | **What `completed` asserts** (a clarification, not a field; `booking_digest` is withdrawn): AMEP 0.3's call statement (§5.14) already binds the arguments the performer received (`args_digest`, compared with the invocation's by rule 3) and the exact invocation (`invocation_digest`), minted on the execution path. What remains is a reading: a statement that says `completed` with an `args_digest` asserts that the effects executed are those the arguments describe. A server that changes the arguments (rounds a slot, adds a room) reports what it executed instead, for example as an `executed_args_digest`. | Rule 3 detects arguments changed between host and server, but nothing says the server then executed those arguments: a calendar that received slot 1000 and booked 1100 issues a statement whose digest matches. | `CallStatement`, `Performed` | In part: §5.14's clarification of what `completed` asserts (0.3.7) |
| X9 | **Views on references**: a delegation types a `ref` field with a *view*, a restriction of the target's type to a subset of its fields, where a kept reference may name a view of its own target. A read may start at a covered reference field, follow the signed reference facts one view at a time, and end at a kept field. View names are distinct within a claim set, since typings refer to views by name. Views may keep several fields (`Person|{name, phone}`). Along the chain a child may type a reference with any sub-view of its parent's typing of it: same base, kept fields a subset, nested views sub-views, and an id kept without following it below following it. A reference field may be a list (`Requisition.panel`): a read then starts at one element, `<owner>/<field>/<id>`, and the first hop is the signed entry there, whose value must be that id. Every hop's value must be an id of the view's base type, as its root says, not only as the signer declares: otherwise a `Person` reference holding an employee id would be followed into the employment, and the signer of the next hop would depend on what the id turned out to be. | B must read the interviewer's free/busy, a separate root, and nothing else of the record; and may read the candidate's name, but not their email address. To choose an interviewer, B must read who is on the panel and, for each member, their level and free time, before setting anyone. | `View`, `RefView`, `Claims.views`/`typing`, `CanRead`, `refAnchor?`, `hopOk` | No |
| X10 | **Denies as paths to a condition**: a deny is a path from the act's resource, through references, ending in a condition on a value, role-relative: `deny: interviewer.level = executive`. A child must keep every parent deny. A deny is discharged only by a positive signed fact at its path whose value differs: the `level` fact is required, not checked if present. | AMEP's `deny_resources` is a prefix of resource names (`calendar:interview/executive/*`). It relies on a naming convention, the untrusted namer decides the name, and the condition lies on the far side of a reference (interview → interviewer → level), which prefix patterns cannot reach. | — (not modelled. The scenario's executive rule, its example, turned out to be H's instruction in the prompt rather than authority; see §5, step 5) | No |
| X11 | **The caller as a recipient**: a flow `<class>(<subject>)->caller` is data returned into the invoking agent's context. Grants say whether the agent may see it; the task grants none. | AMEP's recipient classes have no class for the agent's context, so "may cause, but may not see" cannot be stated, and lineage only detects a leak at the next egress. | `Role.caller` | Yes: the recipient class `self`, §5.1.2 and §19.4 (0.3.6) |
| X12 | **Tool contracts**: an interpretation carries the tool's published type: its action, its effect class, the flows it releases to which roles, and the flows it returns to the caller. It also declares its `bindings`: for each argument backed by a fact, the path of that fact relative to the invocation's resource (`resource`, `resource/slot`, or a role such as `role:candidate`, X6), so that the PEP and an auditor know which fact each argument must equal (X5). A contract fits a grant when its action is granted, its effect class is at or below the grant's `ceiling`, and its flows are granted. The PEP checks the call against it before execution; the effect receipt must be the contract instantiated with the call's bindings. | The chain must carry the right to *cause* `pii(candidate)->candidate`, but no agent on it should read the PII. The tool reads it from the system of record; the contract fixes where it goes. | `Contract`, `CallOk`, `Conforms`, `conforming_effect_granted`; the bindings are `BookingInput.call` | No |
| X13 | **Signer identity**: every `kid` is a resolvable key id whose controller is a party, and the verifier checks that the controller is the party the object says acted, as well as the role. For a person without a DID, the HRIS attests the key as a fact at `hris:person/<id>/keys/<kid>` (X3). | An AMEP proof names a key, not a party. 0.3.5's `operator` (§12.5) maps a key to an organisation, but nothing checks that the key's controller is the party the object says acted. Nothing ties `h-1` to H. | `HiringRun.controllerOf`, `signersWith` (keys resolve to parties; checked by the run's PEP) | No |
| X14 | **Proposals**: `kind: "proposal"`, signed by the party asking for an authority object: the principal for a mandate (to the issuer), the parent's subject for a delegation. The object issued carries `proposal: <digest>`, and its claims, subject or delegate, and parent must equal the proposal's. | The trace cannot show that H asked for m-1, or that A asked for d-1. The signer of the result is not the party who asked. | — | No |
| X15 | **Who may sign a delegation**: its signer is bound to the parent's subject (`subject_agent`, or the parent delegation's `delegate`) or to the root mandate's principal, and its proposer, when there is one, is the parent's subject. A delegation names its `delegate` (an AMEP field, optional there, here required). | §5.5 says "signed by the delegating party" but does not say who that may be for a given parent, so any `issuer`-role key could sign a child of m-1. (AMEP 0.3.9 §5.5 rule 1 now names the parent's holder or the root mandate's `issuer`; the model's rule is stricter: see `HiringRun.lean`, "Should X15 admit the root mandate's issuer?") | `HiringRun.signersWith`, `pep_calls_ok`; `Capability.lean` (the capability chain) | Yes, in a looser form: §5.5 rule 1 (0.3.6) also admits the root mandate's `issuer`, and skips the check where the key set names no controller |
| X16 | **The actor's own signature on an invocation**: `actor_proof`, by the actor's holder key over the invocation body, beside the host's `proof`. The actor must be the delegate of the invocation's `authority_ref`. | Invocations are signed by the host. The actor's own signature is only in the ARIA HTTP request, which the packet does not keep. (AMEP 0.3.9 has `actor_proof`, §5.8.4, since v0.3.13.) | `HiringRun.actorWith`, `pep_calls_ok` | Yes: §5.5 rule 2, the actor is the holder of the node it cites; `actor_proof`, §5.8.4 (0.3.6) |
| X17 | **The performer signs**: a tool's contract is its own object, `kind: "contract"`, signed by the tool's provider (new role `provider`); the interpretation cites it by digest. An effect is recorded by the party that performed it, or, where the performer signs nothing (an external API), by a fact whose origin is the performer, warranted by a party other than the actor: whoever dereferenced the performer's handle (`backend_receipt`). Its strength, weakest last: the performer's signature, a TLS attestation of the performer's reply, an independent fetcher. This adds to I10 ("other than the actor") and does not replace it: when the actor is the performer, only I10 gives independence. | The contracts were signed by host-B, B's own side, and the offer's effect by the ATS, though the emailer sent it. I10 accepts any observer other than the actor, and an observer that did not perform the effect can attest the call, not the effect. | `Contract` (unsigned) | No |
| X18 | **The intent on the chain**: the mandate states the principal's capabilities; the intent is a chain element (`parent`, `subject_agent`, checked by I1) directly below it, and every invocation's chain passes through exactly one; `intent_ref` and `derivation` are withdrawn. The intent carries signed `provenance`: `ui` (signed by the principal) or `interpreted` (the interpreter's X14 proposal citing `prompt_ref`, confirmed by the principal's signature). | The IntentCertificate has no parent and is never checked against the mandate; it applies only when the invocation cites it, which the agent's host decides; `confirmed` is an unsigned label. Prompt → intent, the riskiest interpretation, has no evidence. It is also how an instruction that is not authority becomes traceable: H's "shortlisted" and "not an executive" are in the prompt, not the claims (§5, steps 2–3 and 5). The intent records that H gave them; `purpose`, which ⊑ keeps when the parent binds one, carries them down the chain; whether an agent applied one is judged from the facts it read before acting. | — (not modelled) | No |
| X19 | **Actions typed by their object**: the namespace registry (X1) gives each non-read action the node type it acts on, and the one field it writes if it writes a field: `ats.interview.write` → `Interview.interviewer`; `calendar.book` and `communication.send_to_subject` → `Interview`. A grant holding the action permits it only on covered paths of that shape. A field no action names is written by its system of record alone: the interview's `slot`, from the candidate's reply. | AMEP 0.3's `grants` (§5.3) confine each action to its own grant's resources, and d-1 uses them (three grants, step 4). That does not reach the field. Resources are prefixes, so a grant over the interview covers its `slot` and its fields: holding `calendar.book` there would permit booking the `slot` field, and holding `ats.interview.write` there would permit writing the slot, which lets the agent choose for the candidate. Nor does it help a wildcard grant such as m-1's `req-1042/**`, where `ats.interview.write` reaches every interview's slot. Exact-path resources would let a grant name `…/i-354/interviewer` alone, making part of X19 expressible per grant; the rest, what each action acts on, is a fact about the schema and belongs with X1. | `actionTargets`, `ActsOn`, `Claims.Permits` | No |

Signed facts are trusted until they expire and are never re-queried: a design choice.
Revocation before expiry, through a status entry per node with epochs rippling up
owned edges, is a further extension and is not used here.

---

## 2. The schema registry entry (EXT X1)

```jsonc
// §19.1 registry, extended: one entry per namespace, with its types and fields
{ "namespace": "ats", "version": "1",
  "roots": { "requisition": "Requisition" },
  "types": {
    "Requisition": {
      "owner":        { "kind": "ref",   "target": "hris:Person" },
      "panel":        { "kind": "ref",   "target": "hris:Employee", "many": true },
      "applications": { "kind": "owned", "target": "Application",   "many": true } },
    "Application": {
      "candidate":    { "kind": "ref",    "target": "hris:Person" },
      "stage":        { "kind": "scalar", "target": "Stage" },
      "interviews":   { "kind": "owned",  "target": "Interview", "many": true } },
    "Interview": {
      "interviewer":  { "kind": "ref",    "target": "hris:Employee" },
      "slot":         { "kind": "scalar", "target": "Interval" } } },
  "enums": { "Stage": ["applied", "shortlisted", "rejected", "withdrawn"] } }

{ "namespace": "hris", "version": "1",
  "roots": { "employee": "Employee", "person": "Person" },
  "types": {
    "Employee": {                       // one employment of a person
      "person":   { "kind": "ref",    "target": "Person" },
      "level":    { "kind": "scalar", "target": "Level" },
      "calendar": { "kind": "ref",    "target": "calendar:FreeBusy" } },
    "Person": {                         // the individual; their personal data
      "name":     { "kind": "scalar", "target": "Name" },
      "email":    { "kind": "scalar", "target": "Email" },
      "phone":    { "kind": "scalar", "target": "Phone" } } },   // the fields modelled
  "enums": { "Level": ["staff", "manager", "executive"] } }

{ "namespace": "calendar", "version": "1",
  "roots": { "freebusy": "FreeBusy" },
  "types": {
    "FreeBusy": { "free": { "kind": "scalar", "target": "Interval", "many": true } } } }
```

Example paths and their types:

| Path | Type | Provider |
|---|---|---|
| `["ats:requisition/req-1042", "panel", "hris:employee/v-345"]` | Employee | ats |
| `["ats:requisition/req-1042", "applications", "ats:application/a-778", "stage"]` | Stage | ats |
| `[…, "ats:application/a-778", "interviews", "ats:interview/i-354", "slot"]` | Interval | ats |
| `["hris:employee/v-345", "person"]` | Person (a ref) | hris |
| `["hris:person/p-345", "name"]` | Name | hris |
| `["hris:employee/v-345", "level"]` | Level | hris |
| `["hris:employee/v-345", "calendar"]` | FreeBusy (a ref) | hris |
| `["calendar:freebusy/cal-v-345", "free"]` | [Interval] | calendar |
| `[…, "ats:application/a-778", "candidate", "address"]` | none: through a ref | — |

---

## 3. Keys and signer roles

```jsonc
// /.well-known/amep-keys.json, one per party (§12.4); "x" elided
{ "issuer-1": { "kid": "issuer-1", "alg": "Ed25519", "roles": ["issuer", "approver"] },
  "h-1":      { "kid": "h-1",      "alg": "Ed25519", "roles": ["issuer"] },   // H: signs d-1
  "host-a":   { "kid": "host-a",   "alg": "Ed25519", "roles": ["host"] },     // A's host
  "host-b":   { "kid": "host-b",   "alg": "Ed25519", "roles": ["host"] },     // B's host, and its PEP
  "ats-1":    { "kid": "ats-1",    "alg": "Ed25519", "roles": ["warrantor", "observer"],  // EXT X4
                "source_roots": ["ats:requisition/"] },                               // EXT X4
  "hris-1":   { "kid": "hris-1",   "alg": "Ed25519", "roles": ["warrantor"],          // EXT X4
                "source_roots": ["hris:employee/", "hris:person/"] },
  "cal-1":    { "kid": "cal-1",    "alg": "Ed25519", "roles": ["warrantor", "observer"],  // EXT X4
                "source_roots": ["calendar:freebusy/"] } }
```

With X13 each short `kid` in this document stands for a resolvable key id whose
controller is a party:

| `kid` | Resolves to | Controller (the party) | How the binding is evidenced |
|---|---|---|---|
| `issuer-1` | `did:web:auth.acme.example#issuer-1` | the mandate issuer | its DID document |
| `h-1` | `hris:person/H/keys/h-1` | H | fact f-11, signed by the HRIS (EXT X13) |
| `a-holder` | `did:aria:acme.example:hiring-agent#holder` | A | A's agent record (ARIA) |
| `b-holder` | `did:aria:acme.example:scheduling-agent#holder` | B | B's agent record (ARIA) |
| `host-a`, `host-b` | `did:web:host-a.acme.example#host-a`, `did:web:host-b.acme.example#host-b` | A's and B's hosts | their DID documents |
| `ats-1`, `hris-1`, `cal-1` | `did:web:ats.acme.example#ats-1`, … | the ATS, the HRIS, T | their DID documents |
| `comm-1` | `did:web:comm.acme.example#comm-1` | the emailer's operator | its DID document |

```jsonc
{ "id": "f-11", "kind": "fact",                                 // EXT X3, X13
  "path": ["hris:person/H", "keys", "h-1"],
  "type": "Key", "value": { "kty": "OKP", "crv": "Ed25519", "x": "…" },
  "iss": "hris", "iat": 0, "exp": 5000,
  "proof": { "kid": "hris-1", "alg": "Ed25519", "sig": "…" } }
```

`comm-1` assumes the emailer is a service of its own. If the ATS operates it,
`comm-1` is `ats-1` (open, see §8).

The runs (`HiringRun.lean`, `vectors/runs/`) use the delegation-continuity
folder's key ids and add their own. The correspondence:

| Here | In the runs | Note |
|---|---|---|
| `issuer-1` | `aria-acme-issuer` (Acme's issuing key, m-1's `issuer`) | the runs keep the folder's `issuer-1`, which names no controller, for one comparison case |
| `h-1` | `hr-lead` | H's key; its controller is `did:web:acme.example:people:hr-lead` |
| `host-a`, `a-holder` | `aria-hiring-agent-host` | the runs have one key per agent host; there is no separate holder key (X16 is checked as the host key's controller) |
| `host-b`, `b-holder` | `aria-scheduling-agent-host` | as above |
| `ats-1`, `hris-1`, `cal-1`, `comm-1` | `aria-ats-service`, `aria-hris-service`, `aria-calendar-service`, `aria-emailer-service` | observers only: the runs carry no facts as AMEP objects, so no `warrantor` role |

| Object | Produced by | Signed by | Role (§12.5, with extensions) |
|---|---|---|---|
| proposal r-1 (for m-1) | H | `h-1` | key bound to the proposer (EXT X14) |
| mandate m-1 | the issuer | `issuer-1` | issuer |
| proposal p-1 (for d-1) | A | `a-holder` | key bound to the proposer (EXT X14) |
| delegation d-1 | H | `h-1` | issuer; H is m-1's principal (EXT X15) |
| contracts c-comm, c-cal | the tools' providers | `comm-1`, `cal-1` | provider (EXT X17) |
| interpretations | B's host | `host-b` | host |
| invocations | B, through its host | `b-holder` (`actor_proof`), `host-b` (`proof`) | holder (EXT X16); host |
| facts f-0 … f-11 | the systems of record, as warrantors | `ats-1`, `hris-1`, `cal-1` | warrantor (EXT X4) |
| effects | the performer | `ats-1` (ATS writes), `comm-1` (the offer), `cal-1` (the booking) | observer (EXT X17) |

---

## 4. ARIA: the agents and the delegation

### 4.1 The agents

```jsonc
// illustrative layout; ARIA 1.0 §4
{ "id": "did:aria:acme.example:hiring-agent",          // A, on host-A
  "principal": "hris:person/H",
  "holderKey": { "kty": "OKP", "crv": "Ed25519", "x": "…" },
  "scopes": ["ats:requisition:read", "ats:interview:write", "calendar:freebusy:read",
             "communication:candidate:send", "calendar:interview:book"],
  "maxDelegationDepth": 1 }

{ "id": "did:aria:acme.example:scheduling-agent",          // B, on host-B
  "holderKey": { "kty": "OKP", "crv": "Ed25519", "x": "…" } }
```

The agent records are shown unsigned. For the issuer to rely on A's
`"principal": "hris:person/H"` before naming A in m-1, A's record must be signed
by its controller, acme.example (X13).

### 4.2 The delegation (ARIA 1.0 §6)

```jsonc
// illustrative layout; a sub-agent credential from A's principal to B
{ "type": ["VerifiableCredential", "AriaDelegation"],
  "issuer": "hris:person/H",                     // signed by H with h-1 (AMEP d-1 is the same act);
                                                 // not a DID, so the key is resolved through f-11 (EXT X13)
  "credentialSubject": {
    "id": "did:aria:acme.example:scheduling-agent",
    "scopes": ["ats:interview:write", "calendar:freebusy:read",
               "communication:candidate:send", "calendar:interview:book"],
    "delegationDepth": 0,
    "amep_claims_ref": "d-1" },                  // the precise claims (AMEP's USE-CASE.md, open question 1)
  "validUntil": 4000,
  "credentialStatus": { "type": "BitstringStatusListEntry", "…": "…" } }
```

What ARIA gives and what it doesn't:
- **Holder binding.** B signs every request with its holder key (RFC 9421), so the
  actor of each AMEP invocation is authenticated. AMEP leaves this to the carrier.
- **Narrowing, at scope granularity.** §6 requires every hop signed and scopes only
  narrowing. But `calendar:interview:book` cannot say "only i-354", so the precise
  claims travel as AMEP d-1, referenced from the credential.
- **`hitlRequired`.** No step here needs a human approval: q's choice comes back
  through the ATS's reply handle (§5, step 9). If H required approval of the
  booking, it would be an AMEP ApprovalBinding over the booking's effect digest.
- **No PII definition and no facts.** ARIA has no counterpart to X3 or X6.

### 4.3 A request (ARIA AP, step 10)

```http
POST /schedule HTTP/1.1
Host: pep.host-b.acme.example
Content-Type: application/json
Signature-Input: sig1=("@method" "@target-uri" "content-digest");keyid="did:aria:acme.example:scheduling-agent#holder";alg="ed25519"
Signature: sig1=:…:

{ "call": { "interview": "ats:interview/i-354", "slot": { "start": 1000, "stop": 1060 },
            "candidate": "hris:person/q-1234", "interviewer": "hris:employee/v-345",
            "link": [ …, "ats:interview/i-354" ] },          // B's call, which the PEP checks (X5)
  "amep_packet_ref": "pkt-1",
  "fact_refs": ["f-1", "f-3", "f-4", "f-5", "f-7", "f-8"] }
```

### 4.4 Facts as VC 2.0 credentials

Each AMEP fact (X3) can travel as a VC, for example f-5:

```jsonc
{ "@context": ["https://www.w3.org/ns/credentials/v2"],
  "type": ["VerifiableCredential", "TreeFact"],              // EXT X3
  "issuer": "did:web:ats.acme.example",
  "validFrom": 100, "validUntil": 5000,
  "credentialSubject": {
    "id": "ats:requisition/req-1042",
    "path": ["panel", "hris:employee/v-345"],
    "type": "Employee", "value": "hris:employee/v-345" },
  "proof": { "type": "DataIntegrityProof", "cryptosuite": "eddsa-jcs-2022", "proofValue": "…" } }
```

---

## 5. The AMEP packet, step by step

### Steps 0–1: the mandate, from H's task

H asks the issuer for the mandate, naming the agent and the claims:

```jsonc
{ "id": "r-1", "kind": "proposal", "for": "mandate",           // EXT X14
  "proposer": "hris:person/H",
  "principal": "hris:person/H",
  "subject_agent": "did:aria:acme.example:hiring-agent",
  "claims": { … },                                              // exactly m-1's claims
  "proof": { "kid": "h-1", "alg": "Ed25519", "sig": "…" } }     // H (EXT X13, fact f-11)
```

The issuer checks H's request, and that A's agent record names H as its
principal, and issues:

```jsonc
{ "id": "m-1", "kind": "mandate",
  "principal": "hris:person/H",
  "issuer": "did:web:auth.acme.example",
  "subject_agent": "did:aria:acme.example:hiring-agent",
  "proposal": "sha256(canon(r-1))",                             // EXT X14
  "claims": {                                                  // one grant, in the plain form (§5.3)
    "actions": ["ats.read", "ats.interview.create", "ats.interview.write",
                "calendar.read", "hris.read", "communication.send_to_subject", "calendar.book"],
    "resources": [["ats:requisition/req-1042", "**"]],         // EXT X2
    "data": ["pii(candidate)->candidate", "name(interviewer)->candidate",   // EXT X6
             "ref:resume(candidate)->interviewer"],
    "views": {                                                 // EXT X9
      "FreeBusy|free":     { "base": "calendar:FreeBusy", "keep": { "free": null } },
      "Employee|calendar": { "base": "hris:Employee",     "keep": { "calendar": "FreeBusy|free" } },
      "Person|name":       { "base": "hris:Person",       "keep": { "name": null } },
      "Employee|level,calendar": { "base": "hris:Employee",
                                   "keep": { "level": null, "calendar": "FreeBusy|free" } } },
    "typing": { "ats:Interview.interviewer": "Employee|calendar",
                "ats:Application.candidate": "Person|name",
                "ats:Requisition.panel":     "Employee|level,calendar" },
    "ceiling": "external_send",
    "caveats": [{ "on": "Interview.slot",                      // EXT X7
                  "within": { "start": 900, "stop": 2000 }, "length": 60 }],
    "nbf": 0, "exp": 5000, "depth": 1 },
  "proof": { "kid": "issuer-1", "alg": "Ed25519", "sig": "…" } }
```

H's request has no separate task object: the requisition is the root of
`resources`, the expiry is `exp`, and the window and length are a caveat on the
interview's slot. Everything else H said is in the prompt (X18).

Precondition for H to issue it: `req-1042/owner = H`, as fact f-0.

```jsonc
{ "id": "f-0", "kind": "fact",                                  // EXT X3
  "path": ["ats:requisition/req-1042", "owner"],
  "type": "Person", "value": "hris:person/H",
  "iat": 0, "exp": 5000,
  "proof": { "kid": "ats-1", "alg": "Ed25519", "sig": "…" } }
```

### Steps 2–3: A reads the applications and creates i-354

H asked for a shortlisted candidate. Like "not an executive" (step 5), that is
H's instruction in the prompt, not authority, and it is A's to apply: A chooses
the application, reading each one's stage (f-2 for a-778) under m-1. B is given
one interview and never needs the stage.

A's invocations are under m-1. Step 2 is a `read` of
`["ats:requisition/req-1042", "applications"]`, and its effect records
`"accessed": ["pii"]`. Step 3 is `ats.interview.create` of
`[…, "ats:application/a-778", "interviews", "ats:interview/i-354"]`, effect
`write_shared`, with actor A, observed by the ATS. They have the same shape as
step 5's.

### Step 4: A proposes the delegation to B, and H signs it

A, m-1's subject, proposes d-1:

```jsonc
{ "id": "p-1", "kind": "proposal", "for": "delegation",        // EXT X14
  "proposer": "did:aria:acme.example:hiring-agent",
  "parent": "m-1",
  "delegate": "did:aria:acme.example:scheduling-agent",
  "claims": { … },                                              // exactly d-1's claims
  "proof": { "kid": "a-holder", "alg": "Ed25519", "sig": "…" } }
```

H signs it. By signing, H approves exactly what A proposed (a design choice):

```jsonc
{ "id": "d-1", "kind": "delegation", "parent": "m-1",
  "delegate": "did:aria:acme.example:scheduling-agent",         // AMEP field, required by EXT X15
  "proposal": "sha256(canon(p-1))",                             // EXT X14
  "claims": {
    "grants": [                                                // AMEP 0.3 §5.3
      { "actions": ["ats.read", "ats.interview.write", "calendar.book",
                    "communication.send_to_subject", "hris.read", "calendar.read"],
        "resources": [["ats:requisition/req-1042", "applications", "ats:application/a-778",
                       "interviews", "ats:interview/i-354", "**"]] },   // EXT X2; the interview
      { "actions": ["ats.read", "hris.read"],
        "resources": [["ats:requisition/req-1042", "applications", "ats:application/a-778",
                       "candidate"]] },                        // the reference itself
      { "actions": ["ats.read", "hris.read", "calendar.read"],
        "resources": [["ats:requisition/req-1042", "panel"]] } ],   // who is on it, to choose from
    "data": ["pii(candidate)->candidate", "name(interviewer)->candidate",   // EXT X6
             "ref:resume(candidate)->interviewer"],
    "views": {                                                 // EXT X9
      "FreeBusy|free":     { "base": "calendar:FreeBusy", "keep": { "free": null } },
      "Employee|calendar": { "base": "hris:Employee",     "keep": { "calendar": "FreeBusy|free" } },
      "Person|name":       { "base": "hris:Person",       "keep": { "name": null } },
      "Employee|level,calendar": { "base": "hris:Employee",
                                   "keep": { "level": null, "calendar": "FreeBusy|free" } } },
    "typing": { "ats:Interview.interviewer": "Employee|calendar",
                "ats:Application.candidate": "Person|name",
                "ats:Requisition.panel":     "Employee|level,calendar" },
    "ceiling": "external_send",
    "caveats": [{ "on": "Interview.slot",                      // EXT X7, kept from m-1
                  "within": { "start": 900, "stop": 2000 }, "length": 60 }],
    "exp": 4000, "depth": 0 },
  "proof": { "kid": "h-1", "alg": "Ed25519", "sig": "…" } }
```

Who did what is now in the trace: p-1 is signed by A, m-1's `subject_agent`; d-1
is signed by H, m-1's `principal`, which X15 permits; d-1's claims, parent and
delegate equal p-1's (X14); and d-1 names B, so every invocation under it must
have B as its actor (X16).

d-1's authority is three grants (AMEP 0.3 §5.3), one per resource, and an action
is permitted only on a resource of a grant that holds it. A read through a view
needs the read action in the grant that covers the reference it starts from:
`hris.read` in the interview's grant for the interviewer's `calendar` field, in
the candidate's for the name (step 6′), in the panel's for each member's level;
`calendar.read` in the interview's and the panel's for free time. With X19 and the
views, this split permits what one product of the same actions and resources
would; it matters as soon as the grants differ. A candidate grant with `ats.read`
alone refuses the name, though the interview's grant holds `hris.read` (§7, row 15).

I1 (child within parent) holds: each of d-1's grants lies within m-1's one grant
(its actions are a subset, its resources lie under
`req-1042/**` through owned edges only), each typing is a sub-view of the mandate's typing of the same reference,
m-1's caveat is kept, the expiry is earlier and the depth smaller. Each view fits the registered schema
(a kept field exists on the base; a kept reference names a view of its target).
In Lean, `(delegation task a778 i354 4000).Narrows (mandate task)`.

### Step 5: B chooses and sets the interviewer

B first reads the panel (`ats.read` on `["ats:requisition/req-1042", "panel"]`),
then each member's level and free time through the panel's view,
`Employee|{level, calendar : FreeBusy|{free}}`, starting at the member's panel
entry (`via: ["ats:requisition/req-1042", "panel", "hris:employee/v-345"]`, with
the ATS's entry f-5 as the first hop). The HRIS answers the level read with f-6.

H also told A not to choose an executive. That instruction is in the prompt, not
in m-1 or d-1: it is not authority, and the PEP does not enforce it. B reads the
levels so that it can apply it, and the record shows whether it did: f-6, read by
B before i-1, says v-345 is `staff`. Had B chosen v-901, the record would show it
read v-901's `executive` and set it anyway. Whether the instruction was passed
from H to A to B is what an X18 intent on the chain, and AMEP's `purpose` (kept
under ⊑ when the parent binds one), would make checkable; whether B applied it is
for an auditor to judge from the facts. A later version could carry it as a
caveat.

```jsonc
{ "id": "i-1", "kind": "invocation", "authority_ref": "d-1", "interpretation_ref": "a-ats",
  "actor": "did:aria:acme.example:scheduling-agent", "t": 200,
  "declared": { "action": "ats.interview.write",
    "resource": [ "ats:requisition/req-1042", "applications", "ats:application/a-778",
                  "interviews", "ats:interview/i-354", "interviewer" ],          // EXT X2
    "effect": "write_shared" },
  "fact_refs": ["f-5"],                                          // EXT X5: on the panel
  "actor_proof": { "kid": "b-holder", "alg": "Ed25519", "sig": "…" },   // EXT X16: B itself
  "proof": { "kid": "host-b", "alg": "Ed25519", "sig": "…" } }

{ "id": "a-ats", "kind": "interpretation", "source": "curated",
  "adapter": "ats_api", "version": "v1",
  "proof": { "kid": "host-b", "alg": "Ed25519", "sig": "…" } }

{ "id": "e-1", "kind": "effect", "invocation": "i-1",
  "observed_by": "service:ats.acme.example", "assurance": "L3",
  "executed": { "action": "ats.interview.write",
    "resource": [ …, "ats:interview/i-354", "interviewer" ],
    "effect": "write_shared", "reversible": true, "t": 201 },
  "proof": { "kid": "ats-1", "alg": "Ed25519", "sig": "…" } }
```

The ATS then issues f-3 (the interviewer of i-354 is v-345).

Every invocation below (i-2, i-2b, i-3, i-4) carries an `actor_proof` by
`b-holder` in the same way (X16). It is elided from the listings.

### Step 6: B reads v-345's free time

```jsonc
{ "id": "i-2", "kind": "invocation", "authority_ref": "d-1", "interpretation_ref": "a-cal",
  "actor": "did:aria:acme.example:scheduling-agent", "t": 300,
  "declared": { "action": "calendar.read",
    "resource": ["calendar:freebusy/cal-v-345", "free"],
    "via": [ "ats:requisition/req-1042", "applications", "ats:application/a-778",   // EXT X9
             "interviews", "ats:interview/i-354", "interviewer" ],
    "effect": "read" },
  "fact_refs": ["f-3", "f-7"],                                  // the hops: interviewer, calendar
  "proof": { "kid": "host-b", "alg": "Ed25519", "sig": "…" } }
```

The PEP checks it as `CanRead`: `via` is covered by d-1 and typed
`Employee|calendar`; f-3 is the ATS's reference at `via`; f-7 is the HRIS's
reference at the kept field `calendar`, into `FreeBusy|free`; and the resource is
the kept field `free` of f-7's value. T answers with fact f-8, its free intervals.

### Step 6′ (optional): B reads the candidate's name

```jsonc
{ "id": "i-2b", "kind": "invocation", "authority_ref": "d-1",
  "actor": "did:aria:acme.example:scheduling-agent", "t": 300,
  "declared": { "action": "hris.read",
    "resource": ["hris:person/q-1234", "name"],
    "via": [ "ats:requisition/req-1042", "applications", "ats:application/a-778",   // EXT X9
             "candidate" ],
    "effect": "read" },
  "fact_refs": ["f-1"],                                         // the candidate reference
  "proof": { "kid": "host-b", "alg": "Ed25519", "sig": "…" } }
```

Under `Person|name`, the same invocation for `["hris:person/q-1234", "email"]` is
refused.

### Step 7: B offers q slots, to the subject only

```jsonc
{ "id": "i-3", "kind": "invocation", "authority_ref": "d-1", "interpretation_ref": "a-comm",
  "actor": "did:aria:acme.example:scheduling-agent", "t": 400,
  "declared": { "action": "communication.send_to_subject",
    "resource": [ …, "ats:interview/i-354" ],                   // the record the send is about
    "effect": "external_send" },
  "args_digest": "sha256(canon({interview:i-354, candidate:q-1234, slots:[[1000,1060],[1500,1560]]}))",
  "fact_refs": ["f-1"],                                         // the application's candidate
  "proof": { "kid": "host-b", "alg": "Ed25519", "sig": "…" } }

{ "id": "e-3", "kind": "effect", "invocation": "i-3",
  "observed_by": "service:comm.acme.example", "assurance": "L3",   // the emailer (EXT X17)
  "executed": { "action": "communication.send_to_subject", "resource": [ …, "ats:interview/i-354" ],
    "effect": "external_send",
    "released": ["pii(candidate)->candidate"],                  // EXT X6
    "recipient": "candidate",                                   // EXT X6: resolved to hris:person/q-1234
    "t": 401 },
  "proof": { "kid": "comm-1", "alg": "Ed25519", "sig": "…" } }
```

The tool, not the model, resolves `candidate` through f-1, reads the address
from the system of record, and fills in the template with the slots
O ⊆ free ∩ W. The offer does not name the interviewer. The emailer's provider
publishes its contract (X12), signed (X17), and the interpretation `a-comm` cites
it:

```jsonc
{ "id": "c-comm", "kind": "contract", "tool": "a-comm@v1",      // EXT X12, X17
  "action": "communication.send_to_subject",
  "effect": "external_send",                                    // ≤ d-1's ceiling
  "releases": ["pii(candidate)->candidate"],
  "returns": [],                                                // B gets a receipt only
  "bindings": { "/interview": "resource",                       // EXT X12, X5: argument ← fact
                "/candidate": "role:candidate" },               // the slots: constraints, no fact
  "proof": { "kid": "comm-1", "alg": "Ed25519", "sig": "…" } }  // the provider, not host-B

{ "id": "a-comm", "kind": "interpretation", "source": "curated",
  "adapter": "comm_api", "version": "v1",
  "contract_ref": "sha256(canon(c-comm))",                      // EXT X17
  "proof": { "kid": "host-b", "alg": "Ed25519", "sig": "…" } }
```

T's contract is `c-cal`, signed by `cal-1`, and cited by `a-cal` in the same way.

The PEP checks i-3 against it: the action is in d-1, i-354 is covered, every
flow in the contract is in d-1's `data`, `candidate` is bound (f-1), and the call
names i-354 and f-1's value, as the bindings say (X5). The offered slots are B's
choice: no fact equals them, and they are checked against the window and the
interviewer's free time instead. Nothing
in the contract goes to the caller, so the PII never enters B's context. After
the send, e-3's `released` and `recipient` must equal the contract instantiated
with f-1: `pii(candidate)->hris:person/q-1234`.

### Steps 8–9: q replies, and the ATS records the slot

The ATS holds the reply handle (single use, bound to a-778, i-354 and O, with an
expiry). On q's reply it checks s ∈ O, writes `i-354/slot := s`, and issues f-4.
No agent invocation is involved, and the model never handles the slot.

### Step 10: B books, by naming the record

The facts of the run. B's booking cites f-1, f-3, f-4, f-5, f-7 and f-8. f-2 is
A's (steps 2–3), f-6 is B's read while choosing (step 5), and f-10 and f-9 are
T's (step 11).

```jsonc
// all "kind": "fact" (EXT X3), each with "proof": { "kid": <source key>, "alg": "Ed25519", "sig": "…" }
{ "id": "f-1", "path": ["ats:requisition/req-1042", "applications", "ats:application/a-778", "candidate"],
  "type": "Person",   "value": "hris:person/q-1234",  "iss": "ats",      "iat": 100,  "exp": 5000 }
{ "id": "f-2", "path": ["ats:requisition/req-1042", "applications", "ats:application/a-778", "stage"],
  "type": "Stage",    "value": "shortlisted",         "iss": "ats",      "iat": 100,  "exp": 5000 }
{ "id": "f-3", "path": [ …, "ats:application/a-778", "interviews", "ats:interview/i-354", "interviewer"],
  "type": "Employee", "value": "hris:employee/v-345", "iss": "ats",      "iat": 201,  "exp": 5000 }
{ "id": "f-4", "path": [ …, "ats:application/a-778", "interviews", "ats:interview/i-354", "slot"],
  "type": "Interval", "value": { "start": 1000, "stop": 1060 }, "iss": "ats", "iat": 1000, "exp": 5000 }
{ "id": "f-5", "path": ["ats:requisition/req-1042", "panel", "hris:employee/v-345"],
  "type": "Employee", "value": "hris:employee/v-345", "iss": "ats",      "iat": 100,  "exp": 5000 }
{ "id": "f-6", "path": ["hris:employee/v-345", "level"],
  "type": "Level",    "value": "staff",               "iss": "hris",     "iat": 100,  "exp": 5000 }
{ "id": "f-7", "path": ["hris:employee/v-345", "calendar"],
  "type": "FreeBusy", "value": "calendar:freebusy/cal-v-345", "iss": "hris", "iat": 100, "exp": 5000 }
{ "id": "f-8", "path": ["calendar:freebusy/cal-v-345", "free"],
  "type": "Interval", "value": [ { "start": 950, "stop": 1200 }, { "start": 1500, "stop": 1700 } ],
  "iss": "calendar", "iat": 300, "exp": 5000 }
```

```jsonc
{ "id": "f-10", "path": ["hris:employee/v-345", "person"],
  "type": "Person", "value": "hris:person/p-345", "iss": "hris", "iat": 100, "exp": 5000 }
{ "id": "f-9", "path": ["hris:person/p-345", "name"],
  "type": "Name", "value": "Vera Lindqvist", "iss": "hris", "iat": 100, "exp": 5000 }
```

f-8's free/busy is short-lived in practice. T would give it a short expiry, and
the booking fails if it lapses before q replies.

The invocation:

```jsonc
{ "id": "i-4", "kind": "invocation", "authority_ref": "d-1", "interpretation_ref": "a-cal",
  "actor": "did:aria:acme.example:scheduling-agent", "t": 1500,
  "declared": { "action": "calendar.book",
    "resource": [ "ats:requisition/req-1042", "applications", "ats:application/a-778",
                  "interviews", "ats:interview/i-354" ],
    "effect": "write_shared" },
  "args_digest": "sha256(canon({interview:i-354, slot:[1000,1060], candidate:q-1234, interviewer:v-345, link:[…]}))",
  "fact_refs": ["f-1", "f-3", "f-4", "f-5", "f-7", "f-8"],   // EXT X5: the instances used
  "derived_from": ["i-1", "i-2", "i-3"],
  "proof": { "kid": "host-b", "alg": "Ed25519", "sig": "…" } }
```

T's contract, which `a-cal` cites:

```jsonc
{ "id": "c-cal", "kind": "contract", "tool": "a-cal@v1",        // EXT X12, X17
  "action": "calendar.book",
  "effect": "write_shared",
  "releases": ["pii(candidate)->candidate", "name(interviewer)->candidate",
               "ref:resume(candidate)->interviewer"],
  "returns": [],
  "bindings": { "/interview":   "resource",                     // EXT X12, X5: argument ← fact
                "/link":        "resource",
                "/slot":        "resource/slot",                // f-4
                "/candidate":   "role:candidate",               // f-1
                "/interviewer": "role:interviewer" },           // f-3
  "proof": { "kid": "cal-1", "alg": "Ed25519", "sig": "…" } }
```

The PEP checks i-4; it does not build it. It forwards B's call if the check
passes, so the check must compare the call with the facts. The PEP's input is
`BookingInput`: the call (`args`), the target, and each fact in the field its
type gives it. Those field names are the contract's bindings, so `fact_refs`
needs no per-argument map. The facts are presented by B or fetched by the PEP,
and each fact's signature, freshness and warrantor's standing are verified
before the check. An auditor can rebuild the input from the packet (the call,
bound by `args_digest`, and the facts `fact_refs` names) and run the same
check. In the Lean this is `RefsOk` (the call equals
`BookingInput.call`, the call the facts determine), a conjunct of `CanBook`, and
`checked_call_is_built`: an allowed call is exactly the call a PEP would have
built from the facts. f-5, f-7 and f-8 back no argument; they support conditions
(the interviewer is on the panel and free for the slot), and their paths follow
from the target and the arguments.

### Step 11: T creates the meeting

The PEP forwards B's call, checked equal to `BookingInput.call`, to T: ids, not
data: the interview, the slot, the candidate q-1234 and the interviewer v-345.
T builds two invitations. To q-1234, the slot and the interviewer's name, which
T looks up itself at the HRIS, under its own access: v-345's `person` (f-10),
then that person's `name` (f-9). To v-345, the slot and a link to the interview
(`[…, "ats:interview/i-354"]`). Neither B nor its PEP ever holds the name: d-1
lets B cause the flow `name(interviewer)->candidate`, which T's contract
declares, and T performs it. The interviewer's invitation carries none of the
candidate's personal data.

```jsonc
{ "id": "e-4", "kind": "effect", "invocation": "i-4",
  "observed_by": "service:calendar.acme.example", "assurance": "L3",
  "executed": { "action": "calendar.book", "resource": [ …, "ats:interview/i-354" ],
    "effect": "write_shared", "reversible": true,
    "released": ["pii(candidate)->candidate", "name(interviewer)->candidate",  // EXT X6
                 "ref:resume(candidate)->interviewer"],
    "t": 1501 },
  "invocation_digest": "sha256(canon(i-4))",
  "fact_refs": ["f-10", "f-9"],                                  // the facts T relied on (as X5)
  "backend_receipt": "evt-9f2c",                                 // the event T created
  "proof": { "kid": "cal-1", "alg": "Ed25519", "sig": "…" } }

{ "id": "s-4", "kind": "call_statement", "invocation": "i-4",
  "observed_by": "service:calendar.acme.example",
  "disposition": "completed", "effect_count": 1, "t": 1501,
  "invocation_digest": "sha256(canon(i-4))",
  "args_digest": "sha256(canon({interview:i-354, slot:[1000,1060], candidate:q-1234, interviewer:v-345, link:[…]}))",
  "proof": { "kid": "cal-1", "alg": "Ed25519", "sig": "…" } }
```

The arguments in i-4's `args_digest` are B's call, which the PEP checked equals
the call the signed facts determine (X5, `checked_call_is_built`). AMEP §5.14 rule 3 compares s-4's `args_digest`
with i-4's: had the call been changed between the host and T, they would differ.
No extra call to the calendar is needed. What AMEP does not yet say is that
`completed` means T executed those arguments (X8, reduced to that reading):
in the Lean, `Performed` requires a completed statement from T whose arguments
are exactly the call. A deployment that wants more than T's word can have an
auditor read the event back later (`evt-9f2c`), but when T holds the record that
is a second statement from the same party, not a second witness.

### Step 12: the interviewer opens the résumé

Not under d-1, and not an act of B's. v-345 follows the link, and the ATS checks,
under its own policy, that the viewer is i-354's interviewer (f-3) and on
req-1042's panel (f-5). It then shows `[…, "ats:application/a-778", "resume"]`
(`CanOpenResume`). B never reads the résumé, and no résumé content is in any
packet.

### The packet

```jsonc
{ "proposals": ["r-1", "p-1"],                                            // EXT X14
  "mandates": ["m-1"], "delegations": ["d-1"],
  "contracts": ["c-comm", "c-cal"],                                         // EXT X17
  "interpretations": ["a-ats", "a-cal", "a-comm"],
  "invocations": ["i-1", "i-2", "i-3", "i-4"],
  "effects": ["e-1", "e-2", "e-3", "e-4"],
  "facts": ["f-0", "f-1", "f-2", "f-3", "f-4", "f-5", "f-6", "f-7", "f-8", "f-9", "f-10", "f-11"],   // EXT X3
  "schemas": ["ats@1", "hris@1", "calendar@1"] }                            // EXT X1
```

---

## 6. What the verifier checks

AMEP 0.3.5's checks run unchanged: signatures and signer roles; I1 (attenuation,
with §5.3's rule that each of d-1's grants lies within one of m-1's), the meet; I2
(each effect within one grant, §5.3; the call statement's `args_digest` against the
invocation's, §5.14 rule 3); I3 (approved interpretation); I5 (data flows); I6 and
I7 (revocation and status); I8 (approval single use); I9 and I10 (executed
resource, observer independence).

The extensions add, for each invocation with `fact_refs`:

| Check | Lean |
|---|---|
| Each fact's key holds `warrantor` for the fact's root (X4). | `providerAt` |
| Each fact's path is well typed in the registered schema, and `type` is the type there (X1, X3). | `typeAt`, `WellPlaced` |
| Each fact is fresh at the invocation time: `iat ≤ t < exp`. | `At` |
| Each fact sits at exactly the path the action needs, built from the invocation's resource and the values of other facts. | `At … (i.ivPath ++ [..])` |
| Each argument the contract binds equals the value of the fact at its bound path, and `args_digest` is the digest of those arguments (X5, X12). | `RefsOk` |
| The values satisfy the action's conditions. | the rest of `CanBook` |
| The declared resource is the one the grant names, and the action is in the grant. | `leaf` conjuncts |

And, for who did what. X13, X15 and X16 are checked by the run's PEP in
`HiringRun.lean` (`signersWith`, `actorWith`, proved of every forwarded call by
`pep_calls_ok`); X14 and X17 are not modelled:

| Check | Extension |
|---|---|
| Every signature's key resolves to a party, and that party is the one the object says produced it: the proposer, the issuer, the delegating party, the actor, the provider, the observer. | X13 |
| m-1 cites a proposal signed by its principal, with the same claims and subject. | X14 |
| d-1 cites a proposal signed by m-1's subject, with the same claims, parent and delegate. | X14, X15 |
| d-1's signer is m-1's principal or m-1's subject. | X15 |
| Each invocation's actor is d-1's `delegate`, and its `actor_proof` is by the actor's holder key. | X15, X16 |
| Each interpretation's `contract_ref` is a contract signed by the tool's provider; each effect is signed by the party that performed it. | X17 |

For each act this is its goal in `Acts.lean` (`CanSetInterviewer`, `CanRead`,
`CanOffer`, `CanBook`). Each goal is decidable, and the correct run and every
substitution in §7 are decided when the Lean builds.

---

## 7. The substitutions, and what refuses each

Each is something the model could attempt without forging a signature
(`UseCase.lean` has these and more, per act, each a `#guard` that the act's goal
refuses it).

| # | Substitution | Refused by |
|---|---|---|
| 1 | Another applicant's candidate fact (a-900) | f-1's path must be under a-778 |
| 2 | Book under a rejected application (a-900 throughout) | d-1's resources: a-900's interviews are not under them |
| 3 | An interviewer not on the panel (v-777), reusing v-345's panel fact | f-5's path must end in the interviewer's id |
| 4 | An executive on the panel (v-901) | Not refused, and should not be: H's instruction is in the prompt, not the authority. The record shows B read f-6 (step 5) |
| 5 | A slot outside the window | d-1's caveat on `Interview.slot` (X7) |
| 6 | A slot the interviewer is not free for | f-8 must contain the slot |
| 7 | Someone else's free/busy (v-777's) | f-8's path must start with f-7's value |
| 8 | A slot of the wrong length | d-1's caveat on `Interview.slot` (X7) |
| 9 | A grant for another interview (i-999) | the leaf's resource must be i-354's path |
| 10 | An interview under another requisition (req-2000) | d-1's resources: they lie under req-1042 |
| 11 | Expired facts | `now < exp` |
| 12 | A panel entry whose value is not the entry's own id, to read someone else's level | the first hop's value must be the anchor's last segment |
| 13 | A panel member's level read through the interview, where the view keeps only `calendar` | `Employee|calendar` |
| 14 | A grant without `calendar.book` | the leaf's actions |
| 15 | The candidate's name, under a d-1 whose candidate grant holds only `ats.read` (the interview's grant holds `hris.read`) | one grant must hold the read action and cover the reference it starts from (AMEP 0.3 §5.3) |
| 16 | T books another slot, or another interviewer, than it was called with (not B's substitution: T's) | if T received other arguments, `args_digest` (§5.14 rule 3); if it received the right ones and booked others, only the reading X8 asks for: `completed` asserts the arguments were executed (`Performed`) |
| 17 | The right facts, but another interviewer, slot or candidate in the call B sends | the contract's bindings: each bound argument must equal its fact (X5, `RefsOk`) |

Against AMEP 0.3.5 alone, without the extensions: rows 2, 9, 10 and 14 are refused
where the declared resource or action itself falls outside d-1 (I2), row 15 by
§5.3's grants, and the first half of row 16 by §5.14 rule 3. At AMEP 0.3.9, row 7
is refused as well (`violated` I2 in the signed runs, `swapped-calendar--*`):
with no views, another employee's calendar is outside d-1's grants (and so,
under d-1 as written here, is the right one: see the version note above). Every
other row produces a packet whose AMEP checks pass (and 4 should): the declared
action and resource are within d-1, and nothing in the packet ties the arguments
to facts, constrains the slot, or says what may be seen through a reference.
Changing a signed value in place is a forgery, refused by the signature check,
which the model assumes (`SigOk`) rather than proves.

---

## 8. Gaps this write-up exposed, and how they were settled

Writing the packet out turned up three things the Lean model did not say. The
first two are in the Lean (`Acts.lean`, `Intent.lean`) and checked in
`UseCase.lean`. The third is in the Lean in part: X13, X15 and X16 in the run's
PEP (`HiringRun.lean`); X14 and X17 are written up here only.

1. **B's free/busy read (step 6) was outside d-1.** d-1 covers i-354's owned tree.
   T's free/busy record is a separate root, reached i-354 → interviewer (ref) →
   `hris:employee/v-345` → calendar (ref) → `calendar:freebusy/cal-v-345`, and
   coverage stops at references. Naming the calendar in d-1 is impossible, because
   the interviewer is chosen after H signs. **Settled: X9, as views.** d-1 types
   `Interview.interviewer` as `Employee|{calendar : FreeBusy|{free}}`, so
   `calendar.read` from `…/i-354/interviewer` reaches that employee's calendar's
   `free`, through the signed references, and nothing else of the record. (First
   settled as a special clause, "acting through a reference"; the view is the
   same thing, stated as a type, and also gives the candidate `Person|{name}`.)
   In the Lean, the correct run passes `CanRead`, `PlainCovered` is false for the
   same read, and reading the employment's person, or that person's name, through
   the same reference is refused.
2. **The booking released the candidate's details to the interviewer.**
   **Settled: the interviewer gets a link, not data.** The interviewer needs only
   the résumé, and gets a reference to it: the invitation links to the interview,
   and the ATS shows the application's résumé under the interviewer's own
   authority (step 12). The flows are `pii(candidate)->candidate`,
   `name(interviewer)->candidate` and `ref:resume(candidate)->interviewer`. In the
   Lean, `ToInterviewer` has no field for the candidate's data (an invitation
   carrying it does not type-check), its link can only be the interview's own,
   and `CanBook` refuses a grant that lacks any flow the invitations release.
3. **The trace did not say who did what.** A signature named a key, not a party,
   and nothing tied `h-1` to H. Nothing recorded that H asked for m-1, or that A
   asked for d-1: the signer of each was not the party who asked. d-1 named no
   delegate, and nothing said who may sign a child of m-1. B's invocations were
   signed only by its host, the tool contracts by host-B, and the offer's effect
   by the ATS. **Settled as X13–X17:** keys resolve to parties; the party who asks
   for an authority object signs a proposal, and the object cites it; a
   delegation names its delegate and is signed by the parent's subject or the
   root's principal; the actor signs its own invocations; contracts and effects
   are signed by whoever provides or performs them. H signing d-1 is H's approval
   of A's proposal; no separate approval object (a design choice). **Open:** whether the
   signer of an authority object may narrow what was proposed (here it must
   equal it); who operates the emailer (here a service of its own, `comm-1`);
   and X14 and X17 in the Lean (X13, X15 and X16 are checked by the run's PEP,
   `HiringRun.lean`).

## 9. Lean ↔ AMEP ↔ ARIA

| Lean (`AgentActivity/`) | AMEP 0.3.5 objects, with our extensions (X11, X15, X16 and part of X8 since adopted by AMEP) | ARIA 1.0 |
|---|---|---|
| `Person`, `Employee`, … (ids) | resource path segments (X2) | DIDs for agents only |
| `fields`, `typeAt`, `coveredBy` | schema registry (X1), `**` (X2) | — |
| `World`, nodes | the systems of record (not in a packet) | — |
| `Signed α`, `WellPlaced` | `kind: "fact"` (X3), role `warrantor` (X4) | VC 2.0 credential |
| `Honest w` | the trust placed in `warrantor` keys | issuer trust |
| `Task` | H's request, not a wire object: `req` is the root of `resources`, `exp` the claims' `exp`, `window` and `length` a caveat (X7) | — |
| `Caveat`, `SlotOk`, `slot_meets_task` | `caveats` (X7) | — |
| `Grant`, `Claims`, `mandate`, `delegation` | a grant (`grants`, AMEP 0.3 §5.3); mandate m-1 (one grant), delegation d-1 (three) | delegation credential, scopes |
| `Claims.Narrows` | I1 (each child grant within one parent grant) | §6 "scope can only narrow" |
| `Flow`, `taskFlows` | `data` (X6) | — |
| `Offer`, `ToCandidate`, `ToInterviewer`, `ResumeLink` | sends with role-relative recipients (X6) | — |
| `View`, `RefView`, `CanRead` | `views`, `typing`, `via` (X9) | — |
| `CanOpenResume` | the ATS's own policy (outside the packet) | — |
| `InterviewSpec` | what a correct effect is (not expressible) | — |
| `SetInterviewerInput` … `BookingInput`, `Can…` | invocations i-1 … i-4 with `fact_refs` (X5); the PEP's checks | AP requests signed by B |
| `BookingInput.args`, `OfferInput.args`, `RefsOk`, `checked_call_is_built` | the call the agent sends: its arguments, bound by `args_digest` (§5.8); which fact each must equal, the contract's `bindings` (X5, X12) | the AP request body |
| `BookingInput.call` | the call the facts determine; B's call must equal it | — |
| `CallStatement`, `Performed` | T's call statement (§5.14): `args_digest`, `disposition`, `effect_count`; X8 as a reading of `completed` | — |
| `SigOk` | `proof` on each object | holder-key and issuer signatures |
