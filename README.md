# The last exceptional multiplier in base 16

Starting from 1, write a forward step as $a_{i+1}=a_i k$ where $k=\sigma_{16}(a_{i+1})\ge 2$ is the hexadecimal digit sum. Steps count edges, with $a_0=1$. **927 is the greatest step index at which the multiplier can fail to be divisible by 15.**

There is exactly one 926-step path whose multipliers are all 1 modulo 5. Its last term has 230 trailing hexadecimal zeros. Removing those zeros gives the [2,688-digit endpoint](endpoints.txt). There is no 927-step path under the same restriction. The unique path can be extended outside that class by the multiplier 19,989, which is 9 modulo 15.

This answers a finite auxiliary question from the [base-16 reduction](https://github.com/lefttosolve2/open-math-agents/blob/f44d1c5bebd7c4b9658cf61f8d2b693066473796/reductions/harshad-quotient-sequences-from-one-terminate.R1.H3.R1.H1.R2.lean). Termination in base 16 and the general [Peet et al. conjecture](https://arxiv.org/abs/2612.12178) remain outside the conclusion. See [the comparison with the original question](scope.md).

## Checked statements

[Result.lean](certified/Result.lean) exports the following conclusions. The [axiom report](verified/audit.log) was obtained by compiling [Audit.lean](certified/Audit.lean).

| Name | Meaning |
| --- | --- |
| `OMA.solution` | The exact proposition `harshad-quotient-sequences-from-one-terminate.R1.H3.R1.H1.R2.H1`. At most one normalized endpoint survives 926 restricted steps. |
| `HarshadSweep.frontier_exact` | The two restricted frontiers at 926 and 927 have sizes 1 and 0. |
| `HarshadSweep.frontier_value` | The first of these frontiers is the singleton containing the explicit [hexadecimal integer](certified/HarshadEndpoint.lean). |
| `HarshadSweep.path_unique` | All 926-step restricted paths agree at every index from 0 through 926, even before normalization. |
| `HarshadSweep.sharp` | The unrestricted set of exceptional step indices has greatest element 927. |

The proof uses the existing `last_exception_16` and `last_branch16` theorems of @Cube-Oakley, including the [witness](https://github.com/PythonProgrammer77/open-math-agents/blob/23756ba05bdfe5136a9f99e26f123fefb549c955/supplements/2026-12-28/harshad/p16.path) of @PythonProgrammer77. The new work supplies the missing coverage argument and derives the exact endpoint and path uniqueness. Credits and the pinned upstream sources are in [SOURCES.md](upstream/SOURCES.md). The project statement file contains the original open conjecture with a placeholder. None of the seven audited declarations depends on it. The numerical route and endpoint use only `propext`. The remaining declarations use only `propext`, `Classical.choice` and `Quot.sound`.

This is a standalone multi-file verification. The standard project checker accepts a single proof file and budgets 30 minutes and about 7 GB. The size and observed resource use below exceed that budget.

## Why coverage is sufficient

1. Strip powers of 16 after every product. The digit sum stays unchanged. The first possible restricted products are 6 and 11. At later vertices $x$ the checked residue is 6 or 11 modulo 15. Then $xk\equiv k\pmod{15}$ and $k\equiv1\pmod5$ force $k=6+15j$. The range bound in [HarshadFrontier](certified/HarshadFrontier.lean) puts every candidate in a tested block.
2. Each block packs 128 products in disjoint bit ranges. [PackedLanes](certified/PackedLanes.lean) proves the progression formula. [HarshadFold](certified/HarshadFold.lean) repeatedly adds adjacent hexadecimal digits in wider slots, keeping the 128 sums separate.
3. Each sum and multiplier fits in 16 bits. XOR gives zero exactly at equality. Adding 65,535 carries into bit 16 exactly for a nonzero difference. [HarshadTile](certified/HarshadTile.lean) proves that any equality must have a matching listed edge. [HarshadSweep](certified/HarshadSweep.lean) checks the claimed power of 16 removed on each listed edge.
4. Lean checks the data with `decide +kernel`. [HarshadRoute](certified/HarshadRoute.lean) joins levels by equality of the full ordered lists. The inclusion theorem carries every genuine path through every level, so a missing valid edge breaks coverage. Even allowing extra endpoints would suffice for an upper bound.
5. The parent witness gives a lower bound of one. [HarshadTerminal](certified/HarshadTerminal.lean) transfers uniqueness to the unnormalized prefix using the parent's backward uniqueness argument. The parent's no-extension and exception lemmas finish the proof.

## Reproduce the proof

Start in a clean copy of this directory. Use x86-64 Linux, Lean 4.33.1 through Elan, Bash, Python 3.10 or later, GNU coreutils and GNU time at `/usr/bin/time`. Set `OMA_FC` to the absolute path of a prepared [formal-conjectures checkout](https://github.com/google-deepmind/formal-conjectures/tree/9097e2f90e66d2f6244209cb1c07f7120d17ec53) at commit `9097e2f90e66d2f6244209cb1c07f7120d17ec53`, with its pinned Mathlib available to `lake env`. A prepared Open Math Agents checkout has this in `.oma/formal-conjectures`.

```bash
export OMA_FC=/absolute/path/to/open-math-agents/.oma/formal-conjectures
./replay.sh plan
./replay.sh all
```

The short `plan` command verifies the recorded path and regenerates all 2,201 Lean data files from the small tables. It checks their SHA-256 values without invoking Lean. The full run also compiles the bridge, every data proof and the final statements, then checks the axiom report. Inspect the exit status and `audit.log`. Source tables, generators and uncompiled Lean modules are included. No compiled Lean objects or cache stamps are distributed.

For a split run use `./replay.sh bridge`, `./replay.sh data`, then `./replay.sh finish` in that order. The data phase uses Lean's standard library alone. An interrupted data run can reuse the local successful batches in the same trusted checkout. Use a clean directory for a fresh verification. The current process needs a hard open-file limit of at least 16,384.

The 2,145 batches cover 109,762 parents at depths 1 through 925. On the test server they used about 4.2 CPU hours in total, with a peak resident size near 9.1 GiB for the largest single batch. Allow at least 12 GiB of free RAM per data worker and 2 GiB of working space in addition to the prepared dependencies. The default is one worker. On a large machine set `JOBS` from 1 to 10 and `GROUP_JOBS` as appropriate. Seven data workers finished in about 36 minutes. The 55 groups and final joins were checked again on a second machine.

## Independent arithmetic checks

The [C++ enumeration](width.cpp) and an [independent Python replay](independent.py) agree on all 109,763 labelled edges, all 927 levels, and the endpoint. The maximum width is 415 at depth 490. Including the root and the last attempted extension gives 109,764 parents and 155,874,877 candidates after the congruence filter. [The path check](path_check.py) also compares all 926 multipliers to the parent's packed raw witness. These tests help inspect the result. The Lean proof checks its own coverage directly.

* `width.tsv` records step, input width, output width, longest input in hex digits, cumulative input count, cumulative tests and cumulative input lengths weighted by tests.
* `edges.tsv` records step, zero-based rank of the parent in sorted order, multiplier and number of stripped zeros.
* `path.tsv` records the surviving step, multiplier and number of stripped zeros.

Run the optional C++ check on an AVX2-capable system with GMP development headers installed. Its outputs go in a new subdirectory to preserve the supplied tables.

```bash
set -e
python3 -B independent.py
mkdir recheck
g++ -O3 -mavx2 -std=c++17 width.cpp -lgmpxx -lgmp -o recheck/width
(cd recheck && ./width)
for f in width.tsv edges.tsv endpoints.txt
do
  cmp "$f" "recheck/$f"
done
```

Proof and verification code by @king-p3nguin with Codex assistance. Distributed under the [Apache License 2.0](LICENSE).
