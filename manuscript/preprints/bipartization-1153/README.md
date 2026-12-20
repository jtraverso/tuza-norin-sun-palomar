# An explicit bipartization bound in terms of triangle packing

Juan Pablo Traverso Gianini · Preprint v1.0 · December 20, 2026

[Preprint PDF](bipartization-1153.pdf) · [LaTeX source](bipartization-1153.tex) · [Checksums](SHA256SUMS.txt)

For every finite simple graph on $n\ge 1{,}153$ vertices with $e$ edges and triangle packing number $r$, the hypothesis $2e\ge\binom n2+2r+1$ implies that deleting at most $2r$ edges makes the graph bipartite. Tuza's inequality for split graphs with clique size at least 1,153 follows by lifting a cut of the residual graph.

The preprint presents the written proof with the [public rational certificate archive](https://github.com/jtraverso/tuza-norin-sun-palomar/tree/ff6cb41ea764a0e308badfa88495d7c4a1aa6f5c/ongoing-investigation/tuza-1153). For this version the archived-record check and the fourteen Certo certificates were replayed. The [historical-input manifest](../../../ongoing-investigation/tuza-1153/INPUTS.md) identifies the input still pending public distribution for a full physical replay. Complete Lean verification of the cutoff 1,153 is open.

The [Palomar entry](https://delphi.science/r/palomar/PALOMAR-2026-12-04-000062) records the eventual cut and split theorems and the reference bound of tower height 58. The [asymptotic draft v0.4](../../tuza-split-draft.md) and the [explicit-bound draft v0.2](../../explicit-bound/README.md) remain available. Lemma 2 identifies the cut-lifting method that [Hicks](https://hexagonmath.org/pdf/2612.03200v1#page=2) credits to the explicit-bound draft and uses in his argument for all finite split graphs.

