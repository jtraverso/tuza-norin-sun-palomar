# Split-graph Tuza and Norin–Sun

**Ongoing investigation.** Public research snapshot maintained by Juan Pablo Traverso Gianini for Palomar. The [Tuza research draft v0.4](manuscript/tuza-split-draft.md) describes the mathematical results and is available for review.

[Paper II — explicit clique cutoff 1,656, preliminary manuscript](manuscript/explicit-bound/README.md). The quantitative proof uses external exact certificates. Its Lean frontier and transfer are available alongside the draft.

| Lean project | Scope |
| --- | --- |
| [Norin–Sun](norin-sun/) | The cut inequality from Theorem 4, equality for joins of complete balanced bipartite graphs, and an induced-component condition in the converse. |
| [Split-graph Tuza](tuza/) | Eventual split-graph Tuza, the eventual residual cut bound, and the explicit reference cutoff bounded by a tower of height 58. |

The draft's Corollary 2 gives a height-19 cutoff by written proof and an [exact arithmetic checker](manuscript/verify_tuza_height_19.py). Its order-14 result uses a separate computational companion. Work on the smaller quantitative bounds and the remaining part of the Norin–Sun equality characterization continues. See each project for the statements selected for Comparator and their sources.

The [Apache 2.0 license](LICENSE) applies to the Lean code. The research draft is by Juan Pablo Traverso Gianini.

