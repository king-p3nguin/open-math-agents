# Verification report for Erdős Problem 508

We checked the published proof and the port separately, using the source manifests in the [reproduction instructions](README.md). We used the network to obtain dependencies and ran the proof builds, certificate generation and comparisons in a network-isolated environment.

The SHA-256 digest of [Adapt508.lean](Adapt508.lean) is `aaf38df6fa9bcb256bfc4419f06950ff53091efe9f45d77c950849aafb430bfa`.

| Check | Result | Evidence |
| --- | --- | --- |
| OpenAI’s published proof, Lean 4.34.1 | All four axiom checks passed, including the final theorem and the exclusion of six colors | [Lean output](evidence/openai.log) |
| Port to the pinned Formal Conjectures statement, Lean 4.33.1 | The solution matched the required type and passed all six axiom checks | [Lean output](evidence/guard.log) |
| Published theorem against the isolated statement, Lean 4.34.1 | 279,979 declarations accepted in the solution | [Comparison log](evidence/compare434.log) |
| Ported theorem against the isolated statement, Lean 4.33.1 | 279,712 declarations accepted in the solution | [Comparison log](evidence/compare433.log) |
| Direct numerical theorem for the specified graph, Lean 4.33.1 | 279,709 declarations accepted | [Checker log](evidence/direct433.log) |

The independent checks used [con-leche](https://github.com/leanprover/con-leche/commit/80cb2127a8f3c8682cf2e6df4715a0b0052b3506) in `--verified` mode. The comparison statement was isolated from the solution under test. The logs include the lines relevant to each result.

## What the axiom checks establish

- **Published answer.** OpenAI’s [Erdos508.lean](openai/OAI/Geometry/PlaneColoring/Erdos508.lean) defines `HadwigerNelsonProblem.answer` as 7. [AuditOpenAI.lean](checks/AuditOpenAI.lean) also checks that the theorem proves the equality with the literal value 7.
- **Direct numerical theorem.** The port uses the [pinned problem statement](formal/FormalConjectures/ErdosProblems/508.lean) unchanged. The theorem `plane_seven_508` proves directly that the graph in that statement has chromatic number 7. Lean reports exactly `propext`, `Classical.choice` and `Quot.sound` as its axioms.
- **Answer placeholder.** The pinned statement uses `sorry` as the body of the answer placeholder. Consequently, applying ordinary `#print axioms` to `OMA.solution` in [Audit508.lean](Audit508.lean) also lists the upstream `sorryAx`. We used the project’s `#oma_guard value` and `#oma_axioms` to check the solution while excluding only the body of that placeholder. The direct numerical theorem was checked without exclusions.

## Source files and certificates

The final published theorem imports 1,085 OAI modules, including transitive imports.

| Input | Files | Bytes |
| --- | ---: | ---: |
| Lean sources tracked in Git | 796 | 4,922,283 |
| Generated Lean sources | 289 | 130,289 |
| Generated certificates | 385 | 4,773,285,524 |

The two builds generated all 674 Lean sources and certificates independently. The corresponding SHA-256 digests matched for every file. The [inventory](evidence/certificate-counts.txt) records the counts, byte totals and manifest hashes.

The port adapts [120 source files](changes/ported-paths.txt) to the pinned Mathlib API. Changes include lemma names for case splits, pushforwards of measures and the topology on probability measures. The finite certificate generators are unchanged.

In each build, Mathlib and its dependencies occupied nine repositories. We checked that all nine were at the specified revisions with no edits to tracked files. The [provenance script](checks/check-revisions.py) also matched the Git objects for 1,232 files from OpenAI, 290 from Formal Conjectures and four from Left to Solve.

The checks above ran in a multi-file environment. The extra OAI imports fall outside the rules for an ordinary Left to Solve proof pull request.
