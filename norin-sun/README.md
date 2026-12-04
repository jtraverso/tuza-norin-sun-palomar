# Norin–Sun

**Ongoing investigation.** This independent Lean development formalizes the inequality in Sergey Norin and Yue Ru Sun's [Theorem 4](https://arxiv.org/abs/1602.04370). The proof follows their paper and uses the repository's finite graph infrastructure. L. Luccioli and Aristotle's [earlier Lean formalization](https://github.com/plby/lean-proofs/blob/cecc3fc4b7725db36692f0eca3c24712a481cfba/src/latest/ErdosProblems/Erdos621.lean) is a separate development.

[Comparator](comparator.json) selects three statements in [Challenge.lean](Challenge.lean), whose proofs are in [Solution.lean](Solution.lean).

| Statement | Formulation |
| --- | --- |
| `cut_bound` | Four times the sum of the triangle-independent maximum and the bipartization number is at most the squared vertex count. |
| `balanced_join_attains` | For any finite family encoded by the fibers of `block : U → K`, its join of balanced complete bipartite graphs on `U × Bool` attains equality. This direction is credited to Puleo in the source paper. |
| `marked_components_induced` | At equality, an ambient edge between vertices joined by a walk of marked edges is itself marked. This is one step in the converse. |

The full converse in Theorem 4 remains open in this Lean development. From this directory, `lake build` builds the challenge and solution with the pinned Lean toolchain.
