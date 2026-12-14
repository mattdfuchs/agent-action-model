import AgentActivity.Val
import AgentActivity.Ontology
import AgentActivity.Signed
import AgentActivity.Intent
import AgentActivity.Acts
import AgentActivity.UseCase
import AgentActivity.Doable
import AgentActivity.Revocation
import AgentActivity.RevocationVectors
import AgentActivity.AmepJson
import AgentActivity.HiringRun
import AgentActivity.RevocationUseCase
import AgentActivity.Capability
import AgentActivity.CapabilityUseCase
import AgentActivity.Verifier
import AgentActivity.Issuance
import AgentActivity.IssuanceUseCase
import AgentActivity.AP2
import AgentActivity.AP2UseCase
import AgentActivity.Machine
import AgentActivity.VerifierMachine
import AgentActivity.Facts
import AgentActivity.Continuation
import AgentActivity.ContinuationUseCase
import AgentActivity.TaskIssuance
import AgentActivity.TaskIssuanceUseCase
import AgentActivity.Budget
import AgentActivity.BudgetUseCase
import AgentActivity.ReplicatedVerifier
import AgentActivity.ReplicatedVerifierUseCase
import AgentActivity.Evidence

/-!
# agent-action-model: the module map

Importing this module builds every module, so `lake build` checks every theorem
and every `#guard`. The modules, in dependency order:

* **The world and the authority.** `Val` (the world as a JSON-like tree),
  `Ontology` (ids, node types, the schema), `Signed` (signed facts and the
  assumptions about them), `Intent` (H's task, AMEP claims as grants, views,
  caveats, `Narrows`, `Delegation`), `Acts` (roles, tool contracts, one goal
  per act).
* **The scenario.** `UseCase` (the concrete world, the correct run, every
  substitution refused), `Doable` (a safe delegation must also be doable).
* **Revocation and AMEP's vectors.** `Revocation` (liveness after AMEP 0.3.9
  §5.12), `RevocationVectors` (40 vectors by hand), `AmepJson` (the JSON
  decoder), `RevocationUseCase` (the scenario's revocation cases).
* **The run and its evidence.** `HiringRun` (the hiring flow as a machine with
  a PEP, and the AMEP packet it leaves), `Evidence` (the after-the-fact
  verifier for whole packets).
* **Approval as a capability.** `Capability`, `CapabilityUseCase`, `Verifier`
  (the bank as a token verifier), `Issuance`, `IssuanceUseCase` (H's issuing
  policy, an untrusted relay).
* **AP2.** `AP2`, `AP2UseCase` (our reading of Google's Agent Payments Protocol
  v0.2).
* **The runtime.** `Machine` (the runtime contract and its induction lemma),
  `VerifierMachine`, `Facts` (the linear store), `Continuation`,
  `ContinuationUseCase` (attempts and continuations), `TaskIssuance`,
  `TaskIssuanceUseCase` (H as the gate), `Budget`, `BudgetUseCase`,
  `ReplicatedVerifier`, `ReplicatedVerifierUseCase`.

The executables (`AmepVectors`, `AmepRuns`, `AmepRunsCheck`) sit beside this
library; see `README.md`.
-/
