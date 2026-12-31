# Global classical solutions of the repulsive relativistic Vlasov–Poisson system

Lean 4 formalization of **Theorem 1.1** in the paper by Feimin Huang, Jingpeng Wu and Hang Xiong, [arXiv:2611.01004v3](https://arxiv.org/abs/2611.01004v3).

[Statement in Lean](Main.lean#L26-L75) · [Proof](Main.lean#L135-L137) · [Numbered results](CORRESPONDENCE.md) · [Paper, p. 3](https://arxiv.org/pdf/2611.01004v3#page=3)

The entry point is **`RVP.theorem_1_1`** in [Main.lean](Main.lean). For every nonnegative initial datum satisfying (1.5) with $a>1$ and $b>3$, the theorem gives a unique global classical solution in the class (1.6) for each of the two repulsive systems. It requires bounded first derivatives of the initial datum. The algebraic weight applies only to the function value. There are no assumptions of smallness, symmetry, compact support, finite mass or finite energy.

## Verify from source

Use a fresh checkout with Git, Python 3.8 or later and [elan](https://github.com/leanprover/elan) or the official Lean 4.33.1 toolchain. At the repository root, run

```sh
python3 verify.py
```

This fetches the nine locked source revisions, runs the default Lake build, checks the numbered declarations and proof dependencies, then replays `Verification` and its imports in an empty Lean environment. The first run needs network access and can take several hours. Progress and detailed logs are written to the terminal and `.lake/verification/`, respectively. A subsequent run can reuse build products. The last line on success is

```text
PASS arXiv:2611.01004v3 / RVP.theorem_1_1 / fresh kernel replay
```

To check the identity of a local copy of the [v3 PDF](https://arxiv.org/pdf/2611.01004v3) as part of the same run, use `python3 verify.py --pdf /path/to/rVP.pdf`. Its SHA-256 is `b8251e1c8648c3597bb3c14aac1eb35e350824450ca94fdea75436f3965a1357`.

The project also supports the standard Lean workflow. Keep [lean-toolchain](lean-toolchain) and [lake-manifest.json](lake-manifest.json) at their committed versions. Use the root toolchain for Mathlib and all project files.

```sh
lake build
lake env lean Verification.lean
lake env leanchecker --fresh -v Verification
```

To inspect the theorem after building, open a Lean file in this project containing

```lean
import Main
#check RVP.theorem_1_1
#print axioms RVP.theorem_1_1
```

## Reading the formalization

- [Main.lean](Main.lean#L26-L75) spells out the positive Coulomb kernel, both velocities, the two weights in (1.4) and the two uniqueness assertions. The local notation expands to a statement expressed entirely in Lean and Mathlib.
- [Coordinates.lean](Coordinates.lean#L76-L159) proves that grouping six Euclidean coordinates into position and momentum preserves volume and the gradient norm. The [solution comparison](Coordinates.lean#L176-L240) works for each candidate on every closed time interval.
- [Steps45.lean](Steps45.lean#L1395-L1405) combines the two existence and uniqueness proofs. [Verification.lean](Verification.lean) checks the actual theorem types, selected dependencies and axioms. The permitted axioms are `propext`, `Classical.choice` and `Quot.sound`.
- [CORRESPONDENCE.md](CORRESPONDENCE.md) links the 33 numbered results to Lean declarations and explains where intermediate arguments differ. The formal verification concerns the mathematical statements. Comparing them with the written paper requires mathematical judgment.

The 146 modules in `HFM/` are unchanged from the source archive labelled `923b274`. Their comments use the preprint filename `rVP-final.pdf`. The mathematical text matches v3. The public arXiv file carries the v3 identifier in the first-page margin. Additional proofs, checks and documentation were prepared with AI assistance.
