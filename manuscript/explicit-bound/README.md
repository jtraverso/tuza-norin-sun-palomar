# An explicit bound for Tuza’s conjecture on split graphs

**Juan Pablo Traverso Gianini**  
**Paper II. Preliminary manuscript · Work in progress · 5 December 2026**

## Abstract

For a finite simple graph $G$, let $\tau_3(G)$ be the least number of edges meeting every triangle and let $\nu_3(G)$ be the largest number of pairwise edge-disjoint triangles. We obtain $\tau_3(G)\le2\nu_3(G)$ whenever $G$ is split and its specified clique part has at least $1{,}656$ vertices. The independent part and its neighbourhoods are arbitrary. The proof uses descending induction on the order of a residual graph and exact finite certificates. Work on the constant continues.

## 1. Main result

**Theorem.** Let $V(G)=K\sqcup I$ be a specified split partition of a finite simple graph, where $K$ is a clique and $I$ is an independent set. If $|K|\ge1{,}656$, then $\tau_3(G)\le2\nu_3(G)$.

[Paper I](../tuza-split-draft.md) proves the asymptotic result and gives a reference cutoff bounded by a tower of height 58. The proof here uses a smaller finite seed, downward inductive extensions and exact tables of local graph configurations. The numerical theorem is supported by a written argument and external exact readers. The [Lean transfer module](../../tuza/ExplicitBoundTransfer.lean) states the residual input needed to derive the smaller numerical bound.

## 2. Reduction to a residual cut

Let $n=|K|$, $q=\binom n2$, and choose a maximum packing of $h$ triangles meeting $I$. Delete their distinct bases from $K$ to obtain $J$. Write $e=e(J)$, $r=\nu_3(J)$ and $b(J)$ for the least number of internal edges of a bipartition. We have $\nu_3(G)\ge h+r$. If $q\le2(h+r)$, the clique edges form a cover of the required size.

If $b(J)\le2r$, take the deleted bases and the internal edges of a minimum cut of $J$. For each $x\in I$, the remaining possible bases through $x$ cross the cut within $N(x)$. Their bipartite matching number is at most the number $h_x$ of triangles chosen through $x$, since a larger matching would increase the exterior packing. Kőnig’s theorem supplies at most $h_x$ incident edges covering the triangles that remain through $x$. The total cover has size at most $2h+2r$. Since $e=q-h$, it suffices to exclude
$$
2(e-r)\ge q+1,\qquad b(J)\ge2r+1
\tag{1}
$$
for all $n\ge1{,}656$.

## 3. Descending induction

Suppose (1) holds at order $n$ and has been excluded at order $n+1$. Add a vertex joined precisely to an independent set of maximum size $\alpha$. This creates no triangles and cannot decrease the minimum internal cut cost. The enlarged graph has $e+\alpha$ edges and packing number $r$, so its residual antecedent must fail. Thus
$$
e-r\le n(n+1)/4-\alpha.
\tag{2}
$$
Put $y=r/n^2$, $g_N=(N-1)/(4N)$, and $x_N=(e-r)/n^2-g_N$ for $N\le n$. Equations (1)–(2) and $b(J)\le e/2$ give
$$
\max\{0,3y-g_N\}\le x_N\le 1/(2N).
\tag{3}
$$

For the sharp finite frontier, choose a maximal family of $t$ vertex-disjoint induced three-vertex paths. The remaining $u=n-3t$ vertices form $c$ disjoint cliques of sizes $s_i$. Properly colour each path and the pairs of a maximum matching in each remaining clique. Independently flip every block, including unmatched singletons. The $2t+\sum_i\lfloor s_i/2\rfloor$ selected edges always cross, and all other edges cross with probability $1/2$. Applying (1) and (2) gives
$$
3r\le\lfloor n(n+1)/4\rfloor-2-2t-\alpha-\sum_i\lfloor s_i/2\rfloor.
\tag{4}
$$
The independent set bound $\alpha\ge c$ implies $\alpha+\sum_i\lfloor s_i/2\rfloor\ge\lceil(u+c)/2\rceil$, and this sum is at least one. In a clique of size $s_i$, pack the triples of distinct residues modulo $s_i$ with sum zero. Each pair occurs at most once and at most $s_i$ pairs have a repeated third vertex. Summing over cliques gives $\sum_i s_i^2\le6r+3u$. When $u>0$, Cauchy–Schwarz gives $c\ge\lceil u^2/(6r+3u)\rceil$.

The [frontier check](frontier.py) first uses $c\ge1$ when $u>0$ and $c=0$ when $u=0$ to bound $r$ in (4). It substitutes that upper bound in the denominator of the lower bound on $c$ and refines (4). Finally, among the $q-\binom u2$ pairs that touch the paths, at least $t$ are absent. Thus
$$
\lfloor q/2\rfloor+1-2r\le e-3r
\le u+q-\binom u2-t .
\tag{5}
$$
It discards cases where (5) fails even at the refined upper bound on $r$. Taking the maximum over $0\le t\le\lfloor n/3\rfloor$ and $1{,}656\le n\le1{,}663$ gives $y\le114743/1377800$. The upper bound is attained in the calculation for $n=1{,}660$. The finite inequalities in this calculation are also checked by the [Lean frontier module](../../tuza/ExplicitBoundFrontier.lean) without axioms.

## 4. Closing the last eight orders

The predecessor certificate archive proves the residual implication for all $n\ge1{,}664$ and the region $y\le17/250$ throughout the last eight orders. For the last descent we retain five certificate profiles and reconstruct the prices, weights and finite sampling coefficients. Each profile combines valid inequalities with nonnegative multipliers. The two exact readers independently reconstruct the coefficient table and evaluate the rational inequality on each unlabelled nine-vertex type and at the vertices of the parameter region. On each cell the expression is affine. The strictly positive lower bound contradicts the nonpositive expectation required of a residual failure.

| Closed range of $y$ | Comparisons per reader | Minimum margin, rounded |
| --- | ---: | ---: |
| $[17/250,3/40]$ | 1,098,672 | 2.389062e-07 |
| $[3/40,39/500]$ | 1,098,672 | 4.231207e-07 |
| $[39/500,81/1000]$ | 1,098,672 | 1.602733e-07 |
| $[81/1000,33/400]$ | 1,098,672 | 8.993855e-08 |
| $[33/400,114743/1377800]$ | 1,098,672 | 1.055065e-07 |

Together with the inherited low-density region and the refined frontier from (4)–(5), the five bands in the [exact verification record](verification-1656.log) cover every candidate density at each order of the window. Descending induction proves the residual implication down to $1{,}656$. Section 2 gives the split-graph result.

## 5. Reproduction and formal scope

The [reader driver](replay_window.py) requires Python 3.11 or later, NumPy, C++17, and the frozen predecessor archive `Tuza_split_1664_autonomo.zip`, with SHA-256 `9eba475741855e4a2f908f8d7844b966e9fc62b35adac70501c3444fc96e7364`. Run it as follows.

```sh
python -B replay_window.py /path/to/Tuza_split_1664_autonomo.zip 1656
```

The predecessor archive supplies the inherited proofs, catalogue, reader implementations and certificate data. It is required for a full public replay and is pending inclusion in this preliminary distribution. Lean 4.35.0-rc3 checks the arithmetic frontier and the transfer from `ResidualCut K`. From the `tuza/` project run `lake build Solution`, then `lake env lean ExplicitBoundFrontier.lean` and `lake env lean ExplicitBoundTransfer.lean`. For the numerical theorem to enter Palomar, Lean must prove that input for every order at least $1{,}656$, including the soundness and coverage of the certificate checks.
