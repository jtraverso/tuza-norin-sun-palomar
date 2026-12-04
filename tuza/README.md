# Tuza’s conjecture for split graphs

**Ongoing investigation.** The public [research draft v0.4](../manuscript/tuza-split-draft.md) is the manuscript reference for this package.

[Comparator](comparator.json) selects these statements in [Challenge.lean](Challenge.lean), with proofs in [Solution.lean](Solution.lean).

| Statement | Scope |
| --- | --- |
| `eventual_split` | Theorem 1 for a specified split partition with a sufficiently large clique part and unrestricted host neighborhoods. |
| `eventual_residual_cut` | Theorem 1a, the eventual residual cut implication. |
| `split_at_reference_cutoff` | The explicit cutoff of Appendix A. |
| `split_at_tower58` | The reference bound of height 58. |

Corollary 2 at height 19 is supported by Appendix C and the [exact arithmetic checker](../manuscript/verify_tuza_height_19.py). Theorem 3 through order 14 uses written reductions and a separate finite certificate archive. These two results are outside the selected Lean statements.

The Lean proofs use the companion [independent Norin–Sun development](../norin-sun/) and the pinned [Haxell–Rödl formalization](https://github.com/jtraverso/asymptotic-triangle-packing/tree/760e503972aad8ca9da7904ce72e5cce405f5991), also recorded in [Palomar entry PALOMAR-2026-10-15-000011 v2](https://palomar-registry.org/entry?id=PALOMAR-2026-10-15-000011&version=2).

From this directory, `lake build` builds the challenge and solution with the pinned Lean toolchain.
