# A Lean 4 proof of the Rule 115 period conjecture

This repository proves Conjecture 3 of Formenti and Kamilya for reversible second-order cellular automaton Rule 115. For every integer $i \ge 0$, start with a single memory bit at the origin and the centered current word $1(01)^{2i}$, with zeros elsewhere. The conjecture says that the least positive time at which both rows return on the full integer lattice is

$$
P(2i)=\frac{2\cdot4^{2i+2}-7\cdot4^{i+1}+5}{3}.
$$

**Lean theorem.** `Rule115.conjecture3_least` proves this exact least-return statement. `Rule115.conjecture3` expresses it with Mathlib’s `Function.minimalPeriod`. The formalization also proves that every return time is a multiple of the displayed period. [Lean source](Conjecture.lean) · [Original conjecture statement](CONJECTURE.md)

**Original paper.** Enrico Formenti and Supreeti Kamilya, *The Curious Case of Reversible Elementary Second Order Cellular Automaton 115*, arXiv:2606.13159v1 (2026), §6.3, Conjecture 3. ConjectureBench indexes it as `cb-0105`. No earlier proof was identified in our literature search. [Paper](https://arxiv.org/html/2606.13159v1#S6.SS3) · [Benchmark entry](https://github.com/bespokelabsai/conjecture-bench/blob/8d494791ace5894b860585d67ba8e69dbfed6376/problems/conjectures/cb-0105.json)

## Proof in brief

A three-phase encoding makes the exterior constant and exposes a fixed separator. On each side, legal words form a tree whose edges are colored by the letter removed to obtain the parent. Each phase acts by the disjoint transpositions of one color. A three-step round uses every edge once, so it acts as a single cycle on each word space. Counting the two spaces gives coprime round periods. The exterior forces every physical return to occur at a multiple of three, and the two sides must both return. [Mathematical proof](PROOF.md) · [Discovery methodology](DISCOVERY.md) · [Experiments](experiments/README.md)

## Reproduce the verification

From the repository root on Linux or WSL, with Bash, Git, curl, and Elan installed, run the following commands. [Elan installation](https://github.com/leanprover/elan#installation)

```bash
sha256sum -c SHA256SUMS
elan toolchain install "$(cat lean-toolchain)"
bash fetch-cache.sh
bash verify.sh
```

This snapshot pins Lean `v4.35.0-rc2` and Mathlib commit `065356127b1dc0016f66b7283ce0ce2c4055aa55`. The Lake manifest locks every transitive dependency. On a fresh checkout, you can skip `fetch-cache.sh` to build the dependencies from source. [Toolchain](lean-toolchain) · [Dependency lockfile](lake-manifest.json)

**Verification status.** All nine modules compiled from a fresh project extraction and passed local kernel replay on WSL ARM64 using the pinned dependencies and cached Mathlib artifacts. Both final statements depend on `propext`, `Classical.choice`, and `Quot.sound`. Separately, the research lead reported that a mathematical review found no substantive errors. Independent replication of the Lean build is invited. [Original release transcript](verification.log) · [Review and discovery record](DISCOVERY.md)

## Credits

**Saad Hijazi** led the research, set its direction, and coordinated the mathematical review. **OpenAI Codex** screened candidates, ran the discovery experiments, developed the tree argument, drafted the proof exposition, and implemented and checked the Lean formalization. [Contribution details](DISCOVERY.md)

## License and citation

The MIT license covers the original project code and its associated documentation. Lean, Mathlib, and their dependencies are fetched separately under their upstream licenses. The original conjecture quotation in `CONJECTURE.md` is attributed to Formenti and Kamilya and remains under the paper’s CC BY 4.0 license. [MIT license](LICENSE) · [Mathlib license](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/LICENSE) · [Paper](https://arxiv.org/html/2606.13159v1#S6.SS3) · [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/)

Use `CITATION.cff` to cite version 1.0.0 of the proof and formalization. [Citation metadata](CITATION.cff)

## Palomar verification

The proof was first published in v1.0.0 on November 28, 2026 at 21:13:02 UTC, commit `df1684e330fa625e9b91f75011ff9c7aed4529f1`. This snapshot adapts the released development to Palomar's module and toolchain requirements. The proof was completed independently of Left to Solve. [Original release](https://github.com/saadhij/rule115-conjecture-proof/releases/tag/v1.0.0)

The Challenge states the physical update directly from the Rule 115 bit table and specifies the two initial rows on the full integer lattice. Comparator checks the least positive return statement and the characterization of all returns, including time zero, against the Solution. [Challenge](Challenge.lean) · [Solution](Solution.lean) · [Comparator configuration](comparator.json) · [Provenance and AI disclosure](formalization.yaml)

From Linux or WSL with Bubblewrap and Python 3 installed, run the following after fetching the pinned toolchain and dependency cache.

```bash
bash verify-palomar.sh
```

The script builds the project and runs the toolchain's Comparator with Lean's kernel, NanoDa, and con-ron. Lean and NanoDa are mandatory in Palomar's verifier. The Challenge's two deliberate proof holes are expected during the build. The original verification transcript records the v1.0.0 build and toolchain. [Palomar verification transcript](palomar-verification.log) · [Palomar submission requirements](https://palomar-registry.org/how-to-submit)
