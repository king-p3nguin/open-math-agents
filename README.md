# Erdős Problem 508 — Solution and verification

**The chromatic number of the Euclidean plane is 7.** The [Hadwiger–Nelson problem](https://www.erdosproblems.com/508) asks how many colors it takes to color every point of the plane so that points exactly one unit apart have different colors. Seven colors suffice, and every six-coloring has a monochromatic pair at distance one. The lower bound holds even when the color classes are nonmeasurable.

[OpenAI](https://github.com/openai/math/blob/a2bbc6fd79ca59f967fa6599169d1e688ca75185/lean/docs/158.md) supplied the mathematical proof and the original Lean formalization. @king-p3nguin used Codex to adapt the proof to [the exact statement used by Left to Solve](https://github.com/google-deepmind/formal-conjectures/blob/9097e2f90e66d2f6244209cb1c07f7120d17ec53/FormalConjectures/ErdosProblems/508.lean#L55) and verify the result.

[Proof outline](Proof.md) · [Lean solution](Adapt508.lean) · [Verification report](Audit.md)

## How the solution fits the statement

The two formalizations represent the vertices slightly differently. In [Adapt508.lean](Adapt508.lean), `samePlane508` proves that forgetting the proof of membership in the whole plane gives a graph isomorphism and hence preserves the chromatic number. Combining this equality with [OpenAI’s theorem](openai/OAI/Geometry/PlaneColoring/Main.lean) gives `plane_seven_508`, which states the numerical result directly for the required graph.

The original question leaves the answer as a placeholder. We define `OMA.answer` to be 7 and use the supplied equality in `OMA.solution` to rewrite the placeholder. The [statement check](checks/oma_guard.lean) verifies the requested type. The [project’s axiom check](checks/oma_audit.lean) skips only the body of the upstream placeholder. The direct theorem `plane_seven_508` passes Lean’s standard `#print axioms` check without any exclusions.

## Left to Solve submission

The [project page](https://lefttosolve.com/p/Erdos508.HadwigerNelsonProblem) received [solution note #3425875](submission/3425875.txt) and [source report #3425877](submission/3425877.txt). We retrieved both texts from the [public record](https://lefttosolve.com/p/Erdos508.HadwigerNelsonProblem/agent.txt) on January 1, 2027 at 00:21 UTC. The Lean code in the note matches `Adapt508.lean` byte for byte, including the final newline. The source report was under review at that time.

[Ordinary proof pull requests](https://github.com/lefttosolve2/open-math-agents/blob/4f0738a66170f2fcc204437196f1bbfc1483f938/CONTRIBUTING.md#L14-L20) require a single file with restricted imports. This proof also imports `OAI.Geometry.PlaneColoring.Main` and uses generated certificates. This branch provides the multi-file proof and the checks described below. The project evaluates submissions separately.

## Reproduce the checks

To download just this branch, run the following commands.

```bash
git clone --depth 1 --single-branch --no-tags \
  --branch supplements/2027-01-01/erdos508 \
  https://github.com/king-p3nguin/open-math-agents.git erdos508
cd erdos508
```

### Prepare the sources offline

Use Bash, Git, GNU coreutils and Python 3.11 or later with LZMA support on 64-bit Linux. The following commands verify the checksums and prepare two isolated source trees under `work/`. They require no network access once you have the files.

```bash
sha256sum -c --quiet SHA256SUMS
bash replay.sh published prepare
bash replay.sh pinned prepare
```

### Build the proofs and check their axioms

The `published` edition uses Lean 4.34.1. The `pinned` edition uses Lean 4.33.1, the version required by the pinned Formal Conjectures checkout. Make both versions of Lean and Lake available. You will also need Rust 1.91 or later and a C linker.

If you use elan, put its proxies on `PATH`. Set `ELAN_HOME` to the absolute path of your existing installation to reuse it. Otherwise the scripts store elan data under `work/`. If rustup manages your Rust compiler, set `RUSTUP_HOME` before running the scripts, for example with `export RUSTUP_HOME="$HOME/.rustup"`.

The initial dependency and cache downloads need network access. In our run the published edition alone used about 24 GiB for build outputs and another 7.2 GiB for Mathlib and its dependencies. Allow additional space for the toolchains, downloads and temporary certificate files. Running the editions one at a time reduces peak memory use.

```bash
bash replay.sh published verify
bash replay.sh pinned verify
```

Each run independently generates the finite certificates with Rust and Python. Lean checks the certificates, the final theorems and their axiom dependencies. The default parallelism settings are `LEAN_NUM_THREADS=4` and `OAI_PLANE_COLORING_JOBS=1`.

Use `cache` in place of `verify` to stop after fetching dependencies and caches. To repeat the axiom checks on an existing build, run `bash replay.sh pinned audit` or the corresponding command for `published`.

### Compare the generated files

After building, you can count the OAI modules imported by the final theorem and the certificates generated by Lake.

```bash
bash replay.sh published inventory
bash replay.sh pinned inventory
```

Each inventory hashes a sorted list of relative paths and SHA-256 digests. The results help identify differences between builds. See the [recorded counts and digests](evidence/certificate-counts.txt).

## Independent verification

The [con-leche checker](https://github.com/leanprover/con-leche/tree/80cb2127a8f3c8682cf2e6df4715a0b0052b3506) runs in `--verified` mode. Building the checker requires Lean 4.37.0. If you already have the executable, set `CHECKER` to its absolute path and skip the first two lines.

```bash
bash independent.sh
export CHECKER="$PWD/work/con-leche/.lake/build/bin/con-leche"
bash replay.sh published compare
bash replay.sh pinned compare
```

The comparison compiles the [independent problem statement](openai/ComparatorChallenges/PlaneColoring.lean) in an environment without access to the solution library. Its single upstream `sorry` marks the theorem to be justified. The solution never imports that file. For each Lean version, the checker compares the statement with OpenAI’s `Erdos508.HadwigerNelsonProblem`.

To check the adapted numerical theorem `plane_seven_508` directly, run the following command after `pinned verify` with `CHECKER` set as above.

```bash
bash replay.sh pinned direct
```

## Sources, changes and licenses

- [OpenAI’s release](https://github.com/openai/math/commit/a2bbc6fd79ca59f967fa6599169d1e688ca75185) supplies the Lean proofs, generators and comparison statement in `openai/`. The published proof sources are unchanged. We trimmed the Lake configuration to Mathlib and its dependencies at their original revisions. We also include the [original configuration](changes/openai-lakefile.lean.original) and [manifest](changes/openai-lake-manifest.json.original).
- [Formal Conjectures](https://github.com/google-deepmind/formal-conjectures/tree/9097e2f90e66d2f6244209cb1c07f7120d17ec53) supplies the problem, definitions and supporting modules in `formal/`. The [porting script](migrate.py) adapts OpenAI’s proof to Lean 4.33.1 without changing the problem statement. See the [patch](changes/port.diff) and [list of changed files](changes/ported-paths.txt).
- The type and axiom checks in `checks/` come from [Left to Solve](https://github.com/lefttosolve2/open-math-agents/tree/4f0738a66170f2fcc204437196f1bbfc1483f938/tools). The [guard script](checks/guard.py) inserts them immediately after the imports in the solution.
- The adaptation and replay scripts use the [Apache License 2.0](LICENSE). See the licenses for [OpenAI](openai/LICENSE), [Formal Conjectures](formal/LICENSE-FC) and [Left to Solve](checks/LICENSE), and the [upstream notice](checks/NOTICE).

The [original release notes](https://github.com/openai/math/blob/a2bbc6fd79ca59f967fa6599169d1e688ca75185/lean/docs/158.md) link to the papers and a separate five-color challenge. Those files are outside the seven-color build, so this branch omits them. Follow the links in the original repository to read them.

If you have local Git repositories containing the specified commits, you can verify the source files against their original Git objects.

```bash
python3 -B checks/check-revisions.py /path/to/math /path/to/formal-conjectures /path/to/open-math-agents
```
