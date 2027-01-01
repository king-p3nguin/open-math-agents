# Seven qubits, distance two — partial results at dimension 25

**Status on 1 January 2027.** The maximum remains either 24 or 25. This supplement gives restrictions on a hypothetical code of dimension 25, a classification on five qubits, and reproducible checks. It contains neither a 25-dimensional code nor a proof that all such codes are impossible.

This is a progress report by [king-p3nguin](https://github.com/king-p3nguin) with Codex for [Left to Solve](https://lefttosolve.com/physics/p/maximum-seven-qubit-distance-two-code) and [Open Quantum Problems A49](https://openquantumproblems.com/p/A49). The [Lean target](https://github.com/lefttosolve2/open-math-agents/blob/efd159a31be867ac39d9dc16d1c0c4b326e59832/statements/maximum-seven-qubit-distance-two-code.lean) asks for existence at 25. Here a code is the range of an orthogonal projection $P$ on seven qubits. Each single-site Pauli $E$ must satisfy $PEP=c_EP$. The constants need not vanish. We call the code *pure* when all 21 vanish.

## Results without any symmetry or purity assumption

Suppose the code has dimension 25. Write $V$ for an isometric encoder, so $P=VV^*$.

* **Postselection on any two sites.** For every unit vector $z$ on the pair, the image of $(\langle z|\otimes I)V$ has dimension at least **6** if $z$ is maximally entangled, and at least **12** otherwise, including product vectors. Each two-site parity eigenspace intersects the code in at most 13 dimensions. See the [analytic proof](corr/proof.md), [first Bell exclusion](corr/impure.md) and [four rational certificates for rank five](corr/general.md). The latter cover all allowable biases with 19,934 positive pivots.
* **Pair marginals and correlations.** The one-site density matrices are positive definite with the same spectrum. On the five remaining qubits, a common subspace of dimension at least four saturates both erasure support conditions. See the [Lean proof](Saturation.lean) of this result of [Qian and Yu](https://github.com/OpenRSI-Foundation/physics-commons/issues/3922) and a further [interlacing inequality](interlacing.md). For any Pauli at one site and any other site there is a Pauli at the other site whose product has nonscalar compression. The [second Lean proof](ExtraDetection.lean) already gives this for dimension above 16.
* **Preserving gates on a pair.** No two-site product of traceless Hermitian involutions preserves the code, even after local basis changes. By [the pair commutant classification](https://github.com/OpenRSI-Foundation/physics-commons/issues/13116), the only possible nonscalar algebra commuting with $P$ on a pair is the span of the identity and a swap in local bases. In this case the code is pure. Its singlet and triplet dimensions must be **6 and 19**. The pairs with a nonscalar algebra can only be a single pair or a triangle, or there may be none. See [parity](parity/proof.md), [swap](swap/proof.md) and [several pairs](swap/multiple.md). These alternatives are necessary conditions. No existence assertion is made for any of them.

## The five-qubit argument and other restrictions

* The [five-qubit proof](five/proof.md) uses Rains's equality and four-qubit results. It gives one local-unitary orbit of binary $((5,6,2))$ projectors. For any two orthogonal such projectors $Q,Q'$, their spin-flipped overlap $\operatorname{Tr}(Q\theta Q')$ cannot be strictly between 2 and 3. This gap closes the last case of the parity argument.
* For a product symmetry of projective order eight, all signatures surviving [Xiang's sieve, Section 8.1, Table 2](https://hexagonmath.org/pdf/2612.03946v3) have exactly two odd exponents. Its fourth power would give the forbidden two-site parity. Thus order eight is excluded. By Theorem 2 of the same paper, orders are confined to 1, 2, 3 and 4, and one choice of local bases puts the whole product group in the physical Clifford group.
* A [three-site involution](three/proof.md) can split the code only as $13+12$. In a pure code, for support four or five the larger dimension is at most 14, and for support seven it is at most 21. See the [sector bounds](involutions/proof.md). [Six independent Pauli symmetries](discrete/proof.md) in common local bases are impossible. In the presence of a nonscalar pair algebra the [entire projective product group](swap/full/proof.md) has order at most 16.
* An order-three product acting nontrivially at **all seven sites** forces purity and charge dimensions $7,7,11$ by a [quadratic test](order3/proof.md) and [cubic test](order3/cubic.md). At least [six pairs](order3/paired.md) admit an equal-bit word in the 11-dimensional sector.
* In a pure code, [four orthogonal vectors](spin/proof.md) can each be paired with their own spin flip to give a two-dimensional distance-at-least-three code.

## Where the approach stops

The arguments do not force a symmetry. Even the remaining swap profile requires an unresolved extension of the optimal five-qubit code by a 19-dimensional triplet space. A [small counterexample](flat.md) explains a problem with trying to recover a decomposition from pair data. The [search notes](search.md) give a numerical benchmark, failed approaches and corrections. The positive residual of the included frame is certified and rules out **that frame only**. A fixed numerical tolerance does not prove the [arbitrary-tolerance reduction](https://github.com/lefttosolve2/open-math-agents/blob/efd159a31be867ac39d9dc16d1c0c4b326e59832/reductions/maximum-seven-qubit-distance-two-code.R1.lean).

## Reproduction

The mathematical derivations are in English in the linked documents. Only the separate Lean results below have been checked in Lean. The remaining proofs combine those derivations, cited results and finite calculations. The verifiers reconstruct the tests from the supplied data. No SDP solver, network access or accelerator is needed for them.

On Linux with Bash, Python 3.10 or newer, GNU coreutils and g++ supporting C++17, use the following command from this directory.

```bash
bash verify.sh --full
```

Omit `--full` to skip the two redundant larger enumerations. The fast runs still check all representatives. The scripts use the Python standard library. Keep the directories together because several checks import the parity, swap or five-qubit routines. The `.txt` results are example transcripts. `SHA256SUMS` covers all other files except itself.

### Lean checks with separate toolchains

1. With a built Mathlib checkout at [0df444a](https://github.com/leanprover-community/mathlib4/tree/0df444a360eaa60ab8c11dca51a86af692955474) and Lean 4.33.1, run `lake env bash /absolute/path/to/check_lean.sh` from that project. The script compiles the [statement definitions](OMAStatements/S_maximum_seven_qubit_distance_two_code.lean) with the open proposition removed, then checks `Saturation.lean` and `ExtraDetection.lean` separately. Their namespaces overlap. The six audited declarations use only `propext`, `Classical.choice` and `Quot.sound`.
2. For the known bounds, use [Chucheng Xiang's Lean project at b528ada](https://github.com/xccElephant/quantum-code-7-25-2-lean/tree/b528adabba2594c9f02fec7039d7a74830c117f2) with its own Lean 4.36.0 toolchain. Copy [Bridge.lean](Bridge.lean) into that project's root. Run `lake build OqpA49`, `lake env lean audit_axioms.lean` and `lake env lean Bridge.lean`. The bridge identifies encodings and transfers the lower bound 24 and upper bound 25 to the statement's definitions. See [the upstream audit](bounds-audit.log) and [the bridge audit](bridge.log).

## Credits

The definition of the problem follows @TheBeems. The trace argument in Lean follows @huurou's H3 proof. Other inputs include [Rains, Quantum codes of minimum distance two](https://arxiv.org/abs/quant-ph/9704043), [Xiang's computer-assisted work](https://doi.org/10.5281/zenodo.25572954) and the Physics Commons results linked above. Consult each proof for the dependencies of each claim. The material in this branch is available under [Apache 2.0](LICENSE).
