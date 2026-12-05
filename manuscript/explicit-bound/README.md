# An explicit bound for Tuza's conjecture on split graphs

**Juan Pablo Traverso Gianini**  
Independent researcher, Santiago, Chile  
[jtraverso@gmail.com](mailto:jtraverso@gmail.com) · [ORCID 0009-0003-6068-4096](https://orcid.org/0009-0003-6068-4096)

**Paper II · Work in progress · Research draft v0.2**

## Abstract

Tuza conjectured that a graph with at most $r$ pairwise edge-disjoint triangles has a set of at most $2r$ edges meeting every triangle. We prove the conjecture for finite split graphs with a specified clique part of size at least $1{,}656$. The independent set can have any size, and its vertices can have arbitrary neighborhoods. A maximum packing through the independent set reduces the problem to a cut in the graph left on the clique. Pair designs transfer packings in small induced subgraphs to this residual graph. Descending induction restricts the edge count of a possible counterexample, and exact inequalities on nine sampled positions exclude the remaining cases.

## 1. Triangle covers in split graphs

Write $\tau_3(G)$ for the least size of an edge set meeting every triangle of a finite simple graph $G$, and $\nu_3(G)$ for the largest size of a family of pairwise edge-disjoint triangles. Taking all the edges of a maximum packing gives $\tau_3(G)\le 3\nu_3(G)$. The factor two in Tuza's conjecture [1] is already attained by $K_4$.

**Theorem 1 (an explicit clique bound).** Let $G$ be a finite simple graph with a specified split partition $V(G)=K\sqcup I$, where $K$ is a clique and $I$ is an independent set. If $|K|\ge1{,}656$, then $\tau_3(G)\le2\nu_3(G)$.

Paper I [2] proves the conjecture when the clique part is sufficiently large. Its large-packing argument obtains a cut from fractional triangle prices and uses the conversion from fractional to integral packings of Haxell and Rödl [3]. The reference cutoff compared in Lean is at most a tower of twos of height 58. Paper I also gives a written estimate of height 19. Throughout the present paper the order parameter is $|K|$. Adding isolated vertices to $I$ can increase the order of $G$ without changing either triangle parameter.

### From the tower bound to $1{,}656$

The split reduction stays the same throughout the quantitative work. The first change was to make the sampling and rounding estimates explicit, which brought the cutoff down to the ordinary integer $2^{46}$. The next step worked directly on the residual graph. A robust form of the Norin–Sun cut inequality allowed marked edges to share triangles, with an error controlled by their conflict degrees. This gave the cutoff $6.8$ billion, more than a factor of $10^4$ below $2^{46}$. Finer estimates for cuts and capped triangle packings brought the bound through $5{,}000{,}000$ and then to $1{,}300{,}000$ [4].

The descent from the millions used fractional packings on small samples. On seven sampled positions, the capacity of an edge was allowed to depend on the graph on the other five positions. Averaging those capacities gives the same mean at every edge of the residual graph, so one can transfer the local weights back to it. This construction appeared in the proof at $1{,}200{,}000$. Combining the resulting packing inequalities with cut inequalities and conditioning on sampled vertices eventually gave eight certificates covering the full density range from order $50{,}000$. That cutoff is one hundredth of the five-million bound and falls below $65{,}536$, the fourth level of the tower used in Paper I [4].

The cutoff $3{,}072$ added an integral packing estimate. A design in which no vertex pair occurs in two blocks allows separate packings on the blocks to be used together in the residual graph. Section 4 gives the estimate and the correction that lets it be used with nine independent sampled labels. Combining it with the cut and fractional packing inequalities led to further cutoffs of $2{,}304$ and $2{,}000$ [4].

Starting from the bound at $2{,}000$, descending induction gave a different way to control the edge count. If the cut implication is known one order higher, adding a vertex with an independent neighborhood bounds the excess edges of a possible counterexample. This restriction was used to reach $1{,}920$ and then, through further finite windows, $1{,}664$. The last descent uses $1{,}664$ as its base and closes orders $1{,}656$ through $1{,}663$. The induced paths in Section 3 bound the density range that remains. The five certificates in Section 4 cover it after their coefficients have been recomputed for the new window. Section 5 lists the inherited inputs and the files needed to repeat the calculation.

## 2. Lifting a cut from the clique

Set $n=|K|$ and $q=\binom n2$. Each triangle meeting $I$ has one vertex in $I$, its *host*, and one edge in $K$, its *base*. Choose a maximum packing of $h$ host triangles. Let $F$ be the set of their bases, and let $J=K_n-F$. Write $e=|E(J)|$, $r=\nu_3(J)$, and $b(J)$ for the least number of internal edges of a bipartition of $J$. The $h$ host triangles and a maximum packing in $J$ together give $\nu_3(G)\ge h+r$.

**Lemma 2 (split reduction).** If $q\le 2(h+r)$ or $b(J)\le2r$, then $\tau_3(G)\le2\nu_3(G)$.

*Proof.* If $q\le2(h+r)$, take all the clique edges. For the other case, take the bases in $F$ and the internal edges of a cut that attains $b(J)$. Every clique triangle meets this set because the graph consisting of the remaining clique edges is bipartite.

Fix a host $x$. The uncovered bases of triangles through $x$ lie in the crossing graph on its neighborhood. If this bipartite graph had a matching larger than the number $h_x$ of triangles chosen through $x$, we could replace those $h_x$ triangles by the larger family. The new bases belong to $J$, and the matching keeps their edges incident to $x$ distinct. This would contradict the choice of $h$. Kőnig's theorem therefore supplies a vertex cover of the crossing graph of size at most $h_x$. Take the edges from $x$ to the vertices of that cover. They meet all remaining triangles through $x$.

The cost is at most $h+b(J)+\sum_{x\in I}h_x=2h+b(J)$. If $b(J)\le2r$, this is at most $2(h+r)$, as required.

Since $e=q-h$, failure of both alternatives forces
$$
2(e-r)\ge q+1,\qquad b(J)\ge2r+1.
\tag{1}
$$
We call a graph satisfying (1) a *residual counterexample*. Write $R(n)$ for the assertion that there is no residual counterexample on $n$ vertices. Theorem 1 follows if $R(n)$ holds for every $n\ge1{,}656$.

## 3. Descending induction

Suppose $J$ satisfies (1) and $R(n+1)$ holds. Choose a maximum independent set in $J$, of size $\alpha$, and join one new vertex precisely to its members. No triangle contains the new vertex. The enlarged graph has packing number $r$, and every cut restricts to a cut of $J$ of no greater cost. Its cut cost is therefore at least $2r+1$. By $R(n+1)$ the enlarged graph must fail the edge-count inequality in (1). As its edge count is $e+\alpha$, we get
$$
e-r\le \frac{n(n+1)}4-\alpha.
\tag{2}
$$
The same reasoning applies to a result restricted to $r/n^2\le a$, provided the bound $a$ is valid at order $n+1$. The new vertex leaves $r$ unchanged and reduces the normalized packing number.

For a reference order $N\le n$, put
$$
y=\frac{r}{n^2},\qquad g_N=\frac{N-1}{4N},\qquad
x_N=\frac{e-r}{n^2}-g_N,\qquad p=\frac{2e}{n^2}.
$$
The first inequality of (1) gives $(e-r)/n^2\ge g_N$. A uniformly random cut gives $b(J)\le e/2$, so the other inequality of (1) gives $e\ge4r+2$. By (2),
$$
\max\{0,3y-g_N\}\le x_N\le\frac1{2N}.
\tag{3}
$$
For the upper bound, after division by $n^2$ and subtraction of $g_N$, the right side of (2) is $1/(4n)+1/(4N)-\alpha/n^2$. We will use the equivalent edge-density coordinate $p=2(g_N+y+x_N)$ in the certificates.

### Induced paths and the upper end of the density range

Choose a maximal family of $t$ vertex-disjoint induced paths on three vertices. The remaining $u=n-3t$ vertices form $c$ disjoint cliques of sizes $s_1,\ldots,s_c$. Indeed, a noncomplete connected component would contain an induced three-vertex path along a shortest path between two nonadjacent vertices.

Properly color each chosen path with two colors. In each remaining clique, pair the vertices by a maximum matching and give the two endpoints of each pair opposite colors. Flip the colors independently on every path, every pair, and every unmatched singleton. Put $m=\sum_i\lfloor s_i/2\rfloor$. The $2t+m$ edges in the paths and pairs always cross. Every other edge lies between two independently flipped blocks and is internal with probability $1/2$. Hence
$$
2r+1\le b(J)\le \frac{e-2t-m}{2}.
$$
The right inequality gives $4r+2+2t+m\le e$. Substituting the integer form of (2) yields
$$
3r\le\left\lfloor\frac{n(n+1)}4\right\rfloor-2-2t-\alpha-\sum_i\lfloor s_i/2\rfloor.
\tag{4}
$$

One vertex from each remaining clique gives an independent set, so $\alpha\ge c$. Since $\lfloor s_i/2\rfloor\ge(s_i-1)/2$ and the sum is integral, $\alpha+m\ge\lceil(u+c)/2\rceil$. Also $\alpha+m\ge1$ because $n\ge1$. This second bound applies when all vertices belong to the chosen paths and $u=c=m=0$.

To bound $c$ when $u>0$, label each clique of size $s_i$ by residues modulo $s_i$. Take all triples of distinct residues with sum zero. An edge with labels $a,b$ has a unique candidate for the third label, namely $-a-b$. Thus these triangles are pairwise edge-disjoint. A pair is unused only if its third label repeats an endpoint. Every such pair has the form $\{a,-2a\}$ for some $a$, so there are at most $s_i$ unused pairs in this clique. Combining the packings gives $\sum_i\binom{s_i}{2}\le3r+u$. Equivalently $\sum_i s_i^2\le6r+3u$, and Cauchy–Schwarz gives
$$
c\ge\left\lceil\frac{u^2}{6r+3u}\right\rceil\quad (u>0).
$$

The same bound on the edges of the remaining cliques sharpens the total edge count. There are $q-\binom u2$ pairs that touch the chosen paths. The endpoints of each path give one missing pair, and these $t$ pairs are distinct. Adding the at most $3r+u$ edges within the remaining cliques gives $e\le3r+u+q-\binom u2-t$. Together with (1) this becomes
$$
\lfloor q/2\rfloor+1-2r\le e-3r\le u+q-\binom u2-t.
\tag{5}
$$

For each $n$ and $0\le t\le\lfloor n/3\rfloor$, first use (4) with $c\ge1$ when $u>0$ and $c=0$ otherwise. Write $r_0$ for the resulting upper bound on $r$. When $u>0$, substituting $r_0$ in the denominator of the bound on $c$ gives a lower bound on $c$ that depends only on $n,t$. Use it in (4) to obtain a second upper bound $r_1$. Discard cases with $r_0<0$ or in which (5) fails even at $r=r_1$. The left side of (5) decreases with $r$, so this last discard is valid. The maximum of $r_1/n^2$ over the surviving cases in $1{,}656\le n\le1{,}663$ is $114743/1377800$. The maximum in this arithmetic calculation occurs at $n=1{,}660$. [Frontier calculation](frontier.py).

## 4. Certificates on nine sampled positions

### Transferring integral packings

For $s\le9$, let $\mu_s$ be the expected packing number on $s$ distinct vertices sampled uniformly from $J$. A family of blocks is admissible when each vertex pair of $J$ occurs in at most one block. After a uniform permutation of the vertices, the union of maximum packings on the blocks is a packing of $J$. Also, restricting a maximum packing on nine distinct sampled vertices to a uniformly chosen $s$-set preserves any one triangle with probability $(s)_3/(9)_3$, where $(s)_3=s(s-1)(s-2)$. Consequently, for any distribution on admissible block families with block sizes at most nine,
$$
r\ge \mathbb E\sum_B\mu_{|B|}
   \ge\frac{\mu_9}{(9)_3}\,\mathbb E\sum_B(|B|)_3.
\tag{6}
$$
This argument uses edge-disjointness on the same graph $J$. One may build the block families from lines of finite geometries or from transversal designs, in which each pair in different groups belongs to exactly one transversal block. Blocks placed recursively inside groups then use disjoint pairs. Uniform restriction to the required group sizes preserves pair-disjointness and gives a count of surviving triples by expectation. The window computation uses rational lower bounds $S(n)$ for $\mathbb E\sum_B(|B|)_3$. Write $\gamma_n=S(n)/(7n^2)$. Since $(9)_3=504$, (6) gives $\gamma_n\mu_9\le72y$.

Choose nine independent uniform labels from $V(J)$ and write $D$ for the graph on the nine positions. Two positions are adjacent exactly when their labels are adjacent in $J$. Write $(n)_9=n(n-1)\cdots(n-8)$, so $P_n=(n)_9/n^9$ is the probability that the labels are distinct. For $j=0,\ldots,6$, let $C_j(D)$ be
$$
j!\sum_{\substack{U\subseteq[9]\\|U|=9-j}}
\;\sum_{\substack{a_1+\cdots+a_{9-j}=9\\a_i\ge1}}
\frac{\nu_3(D[U]^{(a_1,\ldots,a_{9-j})})}{a_1\cdots a_{9-j}},
$$
where the superscript replaces the $i$th vertex of $D[U]$ by $a_i$ independent copies with the same adjacency to the other classes. The order on $U$ is inherited from $[9]$. The identity used by the readers is
$$
P_n\mu_9=\mathbb E\left[\sum_{j=0}^{6}
             \frac{(-1)^j}{n^j}C_j(D)\right].
\tag{7}
$$
To see this, expand the indicator of distinct labels over the partitions of the nine positions. A partition with $k$ blocks contributes the indicator of equal labels within each block, with coefficient $(-1)^{9-k}$ times the product of the $(|B|-1)!$ over its blocks. The coefficients count the signed permutations with these cycle supports. Within each class of equal labels the sum of signs vanishes if the class has size at least two. Conditional on equality in the blocks of a given partition, their labels are independent and uniform. Grouping by the ordered sizes gives the factor $j!/(a_1\cdots a_k)$ after averaging over the $k$-subsets of positions, where $j=9-k$. Partitions with at most two blocks have zero packing number. This proves (7).

For the window $N\le n\le M$, the readers use a single value $V_{N,M}(D)$ per type. It is the minimum over the orders of $\gamma_n P_n^{-1}\sum_{j=0}^6(-1)^j C_j(D)/n^j$, rounded down to a multiple of $10^{-8}$. The integer-packing row evaluated in the certificate is
$$
L_{\rm int}(D;y)=V_{N,M}(D)-72y.
\tag{8}
$$
At the actual order $n$, its expectation is at most $\gamma_n\mu_9-72y\le0$. The first reader obtains the collision coefficients by dynamic programming and induced subgraph counts. The second groups the permutations by cycle type. They compare the resulting integer tables before evaluating the certificates.

### Fractional packing and the affine inequality

The integral row supplies one estimate on $y$. Other rows supply estimates for cuts and fractional triangle weights. To construct a fractional row on an eight-position sample graph $B$, assign a nonnegative weight $z_T$ to each of its triangles. For a sample edge $ij$, require
$$
\sum_{T\ni ij}z_T\le g_6(B-\{i,j\}).
$$
The positive function $g_6$ is a local capacity on six-position types. A nonnegative function $k_5$ on five-position types bounds $z_T$ by $k_5(B-T)$. Thus the price profile controls the load at each sample edge and the weight of each triangle. The readers verify both inequalities on the local types. They also check bounds for the ratio of the expected cap to the expected capacity.

For example, put $H=\mathbb E g_6>0$. For a triangle $xyz$ of the physical graph give it weight $6\,\mathbb E[z_{123}\mid x,y,z]/(nH)$, with the labels at positions $1,2,3$ fixed to $x,y,z$. Average the local weights over relabelings before this transfer. To bound the load of a physical edge, fix its two labels, sum over the third label and use symmetry of the six free positions. The load is at most $\mathbb E g_6/H=1$. The weight of each physical triangle is at most $6\,\mathbb E k_5/(nH)$. For a profile with $6\,\mathbb E k_5\le aH$ this gives a fractional packing with cap $a/n$. If $m_8(B)=\sum_T z_T$, the mass of this packing divided by $n^2$ is $\mathbb E m_8(B)/(56H)$. A certified rounding factor $\rho$ for the cap gives $\rho\,\mathbb E m_8(B)\le56yH$. Therefore a row on eight positions, at the normalization used by the readers, is
$$
\frac34\rho\,m_8(B)-42y\,H_B,\qquad
H_B=\frac1{28}\sum_{i<j}g_6(B-\{i,j\}).
\tag{9}
$$
Indeed $\mathbb E H_B=H$. Averaging (9) over the nine deletions from $D$ retains its expectation. For several rows the readers also check a direct assignment on nine positions and its improvement over the averaged assignment, with the same load and cap requirements.

An edge-density row on nine positions is $e(D)/36-p$, of expectation zero. Cut rows use the expected cost of a cut chosen from sampled vertices and (1) to obtain the nonpositive sign. Conditional-square rows enter with a minus sign. Two extensions with independent labels given the fixed labels give the square of a conditional mean in expectation. The stored multipliers weight these inequalities and the packing rows. They are distinct from the triangle weights $z_T$.

For each density band the object evaluated by both readers is
$$
\Phi(D;y,p)=\frac{1}{W}
  \left(\sum_{j}w_j L_j(D;y,p)+w_{\rm int}\,[V_{N,M}(D)-72y]\right),
\qquad W=\sum_jw_j+w_{\rm int}.
\tag{10}
$$
Here the $L_j$ are the other rows after averaging their smaller samples to nine positions, including the checked adjustments from assignments on nine positions. All multipliers in the stored list are positive. At a fixed band and type, the expression is $A_D+B_D y+C_D p$ with rational coefficients. Under (1) its expectation is at most zero. Positivity at every type and vertex of the parameter polygon gives positivity throughout the polygon by affinity. The sample then has strictly positive expectation, a contradiction. Each reader reports the minimum of (10), including the division by $W$.

### The last eight orders

The inherited certificate archive gives $R(n)$ for $n\ge1{,}664$ and excludes $y\le17/250$ at all orders in the final window. For the rest use $N=1{,}656$, $M=1{,}663$. In each band the readers use the polygon (3), with $p=2(g_N+y+x_N)$. They check all its vertices, including any change of slope of the lower bound on $x_N$. The revised order-dependent packing column (8) and the fractional rounding factors enter the five re-evaluated combinations.

| Closed interval for $y$ | Comparisons per reader | Minimum margin, rounded |
| --- | ---: | ---: |
| $[17/250,3/40]$ | 1,098,672 | $2.389062\times10^{-7}$ |
| $[3/40,39/500]$ | 1,098,672 | $4.231207\times10^{-7}$ |
| $[39/500,81/1000]$ | 1,098,672 | $1.602733\times10^{-7}$ |
| $[81/1000,33/400]$ | 1,098,672 | $8.993855\times10^{-8}$ |
| $[33/400,114743/1377800]$ | 1,098,672 | $1.055065\times10^{-7}$ |

There are 274,668 isomorphism types on nine positions. Both readers report the same five rational minima in 5,493,360 type-and-vertex comparisons each. The displayed intervals meet at their endpoints, and the last upper endpoint is the bound from Section 3. Hence, whenever $R(n+1)$ holds for an order in the descent, (1) is impossible at order $n$. Starting with $R(1{,}664)$ proves $R(n)$ for the eight orders in descending order. Lemma 2 now proves Theorem 1. [Exact verification record](verification-1656.log).

## 5. Reproducibility and formal status

The proof uses two inherited inputs. The first is the full residual assertion for $n\ge1{,}664$. The second is the residual assertion in the range $y\le17/250$ for $1{,}656\le n\le1{,}663$. The inherited seed at $2{,}304$ combines the separate low-density argument with seven- and nine-position certificates and the uniform-cut estimate for $y\ge1/8$. Later certificates bring the seed down to $2{,}000$. The successive applications of the order extension in Section 3 and the finite checks between $2{,}000$ and $1{,}664$, along with the inherited low-density window, are part of the predecessor distribution. The final calculation supplies the five certificates above $17/250$ in the last window. It takes the precursor file `Tuza_split_1664_autonomo.zip`, with SHA-256

    9eba475741855e4a2f908f8d7844b966e9fc62b35adac70501c3444fc96e7364

The [replay driver](replay_window.py) needs Python 3.11 or later, NumPy, and a C++17 compiler. It verifies the file digest and the internal manifest before reconstructing the design bounds, comparing the two integer tables, and running the readers of (10).

```sh
python -B replay_window.py /path/to/Tuza_split_1664_autonomo.zip 1656
```

The preliminary distribution contains the driver and the recorded output. The full predecessor file is required to repeat the entire computation from public materials and is pending inclusion.

Lean 4.35.0-rc3 checks the finite numerical inequalities underlying the density bound of Section 3 without axioms. It also checks the transfer from a residual cut hypothesis to the split-graph inequality. The latter uses the standard Lean axioms `propext`, `Classical.choice`, and `Quot.sound`. The certificate inequalities, coverage and residual assertion at $1{,}656$ still use the written proofs and the external exact readers. Palomar is a public registry of statements whose proofs are checked in Lean. The comparator for Paper I covers the asymptotic theorem and the tower-58 reference cutoff. A separate entry for Theorem 1 would require formal verification of the numerical residual assertion. [Arithmetic module](../../tuza/ExplicitBoundFrontier.lean) · [Transfer module](../../tuza/ExplicitBoundTransfer.lean) · [Palomar](https://palomar-registry.org/about).

## 6. Remarks

The order estimate in (3) narrows the range of edge densities to test at each step. The induced-path estimate further limits the packing density at the upper end. Both estimates continue to apply below $1{,}656$. A smaller universal cutoff will require positive certificates, or a further structural argument, for every density that remains in the additional orders.

## Acknowledgments

The author is deeply grateful to his wife María Paz and his children Lucas, Juan Cristóbal, Francisca, Raimundo and Benjamín for their love, patience and support.

## Use of artificial intelligence and computational tools

Claude, by Anthropic, and ChatGPT/Codex, by OpenAI, were used to explore and check arguments and to prepare the manuscript.

The author remains responsible for the arguments, citations, code and presentation. No AI system is listed as an author.

## References

[1] Z. Tuza. A conjecture on triangles of graphs. *Graphs and Combinatorics* **6** (1990), 373–380. <https://doi.org/10.1007/BF01787705>.

[2] J. P. Traverso Gianini. *Tuza's conjecture for split graphs with a sufficiently large clique part*. Research draft v0.4, 2026. [Manuscript](../tuza-split-draft.md).

[3] P. E. Haxell and V. Rödl. Integer and fractional packings in dense graphs. *Combinatorica* **21** (2001), 13–38. <https://doi.org/10.1007/s004930170003>.

[4] J. P. Traverso Gianini. Quantitative certificates for split-graph Tuza, 2026. The predecessor archive in Section 5 incorporates the earlier dossiers. The five-million and $6.8$-billion checkpoints are recorded in the nested archives under `cinco_millones/`. The report on the research branch indexes the later universal checkpoints and their verification records. [Research archive](https://github.com/jtraverso/tuza/blob/803012163c6e1059ae4fa08c75ca53e1b94f742d/archives/reduccion-constante-split/seguimiento-2026-12-04/continuacion/PROGRESO.md).
