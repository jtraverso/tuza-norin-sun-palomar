---
title: "Tuza's conjecture for split graphs with a sufficiently large clique part"
author: Juan Pablo Traverso Gianini
date: December 3, 2026 — research draft v0.4
lang: en-US
---

> **Ongoing investigation · Palomar research snapshot.** This draft records the written arguments and finite evidence current at version 0.4. The [registry project](../tuza/README.md) gives the exact Lean scope of this snapshot.

## Abstract

Tuza conjectured that a finite graph with at most $p$ edge-disjoint triangles has a set of at most $2p$ edges meeting every triangle. We prove the conjecture for every split graph whose clique part is sufficiently large. The independent set can have any size, and its vertices can have arbitrary neighborhoods. A maximum packing of triangles through the independent set leaves a graph on the clique. Unless all clique edges already give the required cover, we find a cut of the remaining graph with at most two internal edges per packed triangle in that graph. For a small packing we construct the cut by exchanging triangles through common neighbors. For a large packing we use a fractional triangle cover to find disjoint four-cliques and edges that lie in no triangle. The explicit threshold exceeds the eighteenth level of the tower of twos and is at most the nineteenth. A separate computer-assisted proof covers clique parts of size at most fourteen.

## 1. Triangle covers in split graphs

An *edge cover of the triangles* of a finite simple graph $G$ is a set of edges meeting each triangle. Write $\tau_3(G)$ for its minimum size and $\nu_3(G)$ for the maximum number of pairwise edge-disjoint triangles. Tuza's conjecture [8] asks whether $\tau_3(G)\le 2\nu_3(G)$ for every $G$. A maximum packing supplies a cover of size $3\nu_3(G)$ by taking all its edges. Reaching the factor two requires some edges to cover triangles other than those that supplied them. The complete graph on four vertices attains the factor two.

Throughout, a split partition $K\sqcup I$ is specified: $K$ is a clique and $I$ is an independent set. Write $n=|K|$. Each triangle meeting $I$ contains exactly one vertex $x$ of $I$, its *host*. The other two vertices form its *base*, an edge of $K$. Distinct triangles with the same host can occur in a packing precisely when their bases form a matching. Different hosts may share clique vertices, but their selected bases must be distinct.

**Theorem 1 (large clique parts).** There is an integer $N_0$ such that every finite split graph with a specified clique part of size $n\ge N_0$ satisfies $\tau_3(G)\le 2\nu_3(G)$.

The factor two holds without an additive error throughout this range. The threshold places no bound on $|I|$. An order condition on $|V(G)|$ alone would have a different force: adding isolated vertices to $I$ leaves both parameters unchanged.

Section 5 proves Theorem 1 using the asymptotic packing theorem of Haxell and Rödl, then gives an explicit choice of threshold in Corollary 2. At the other end of the range, a separate computer-assisted proof establishes the same inequality for $n\le14$ (Theorem 3).

Bonamy and coauthors [9] proved the conjecture for threshold graphs, the split graphs with no induced path on four vertices. Their theorem applies at every clique size. Chahua and Gutiérrez [3] proved Tuza's inequality for split graphs of minimum degree at least $3|V(G)|/5$. A host in Theorem 1 can have degree two even when the clique is arbitrarily large. The independent set can be arbitrarily large, so the edge density of the whole graph can tend to zero. Krivelevich [21] proved $\tau_3(G)\le 2\nu_3^*(G)$, where $\nu_3^*$ is the fractional packing number. Combined with Haxell–Rödl [1], this gives an additive error $o(|V(G)|^2)$. The cut argument below needs an exact inequality on the $n$ clique vertices, even when $|I|$ grows much faster than $n$. For dense graphs in general, Baron and Kahn [22] constructed examples with cover-to-packing ratio arbitrarily close to two.

There are also finite results in which the number of distinct neighborhoods is restricted. Call a neighborhood *active* if it contains at least two clique vertices. Zijian Zeng [10] gave exact reductions for packing and covering in arbitrary split graphs and a sufficient condition in terms of a maximum cut. At order eight his criterion applies when at most seven clique pairs have a common host. He also settled the case of two active neighborhood types at that order, and Huang and coauthors [11, Appendix A.13] report the case of three. The formalization in [12] treats two active types at every clique order. Theorem 3 allows all neighborhood types simultaneously, with arbitrary multiplicities.

The proof turns on the cost of a cut. For a graph $J$, let $b(J)$ be the minimum, over all bipartitions of its vertices, of the number of edges whose endpoints lie on the same side. Removing those edges leaves a bipartite graph. Although every such set covers the triangles, the reverse implication can fail: a cycle of length five has $\tau_3=0$ and $b=1$. We need the stronger conclusion about the cut because it lets us apply the bipartite matching theorem separately at each host.

Lemma 4 uses a cut of the graph left on the clique after a maximum packing of host triangles. The resulting cut theorem applies to arbitrary graphs.

**Theorem 1a (a bipartite cut in a dense graph).** For all sufficiently large $n$, let $J$ be a simple graph on $n$ vertices and put $r=\nu_3(J)$. If $2|E(J)|\ge\binom n2+2r+1$, then $J$ can be made bipartite by deleting at most $2r$ edges.

Under this hypothesis $e(J)\ge n^2/4-n/4+r+1/2$. Thus the edge-count theorem of Liu and Qinghou Zeng [4, Theorem 1.3], with $c=1/4$, already gives $\tau_3(J)\le 2r$ for large $n$. Theorem 1a puts the same bound on the cost of meeting *every odd cycle*. This is the property used at each host in Lemma 4. For the upper range, Section 4 constructs the cut by rounding fractional triangle prices, applying the inequality of Norin and Sun, and restoring the removed four-cliques.

## 2. Lifting a cut from the clique

Choose a packing consisting only of host triangles, of maximum possible size $h$. Write $M_x$ for its matching at $x$, $F$ for the set of all its bases, and $J=K_n-F$. Let $Q$ be a maximum triangle packing in $J$, and put $r=|Q|$, $q=\binom n2$, and $e=|E(J)|=q-h$.

**Lemma 4 (split reduction).** If $q\le 2(h+r)$ or $b(J)\le 2r$, then $\tau_3(G)\le 2\nu_3(G)$. Consequently it suffices to prove the following assertion for arbitrary graphs $J$ on $n$ vertices:
$$
                 2e\ge \binom n2+2r+1 \quad\Longrightarrow\quad b(J)\le 2r .
                 \tag{1}
$$

*Proof.* The $h$ host triangles and the $r$ triangles of $Q$ form one packing. All $q$ clique edges form a cover, which proves the first alternative. If it fails, $q\ge2h+2r+1$. Substituting $h=q-e$ gives the hypothesis in (1).

Fix a bipartition of $K$. Select the edges in $F$ and the internal edges of $J$. This meets every clique triangle. The triangles at $x$ that remain have bases in the bipartite graph formed by the crossing edges of $J[N(x)]$. A matching of size greater than $|M_x|$ in this graph would replace all the triangles at $x$ and increase $h$: the new bases avoid every edge in $F$, and all the spokes at $x$ are available after the replacement. By König's theorem the crossing graph has a vertex cover of size at most $|M_x|$. Select the spoke from $x$ to each vertex of this cover. Summing over the hosts costs at most $h$ spokes. A cut of minimum cost therefore gives $\tau_3(G)\le h+b(J)+h$. This proves the second alternative. $\square$

Does (1) hold for every finite simple graph, at every order? An affirmative answer would settle Tuza's conjecture for all split graphs by Lemma 4. Appendix B.1 verifies (1) for all graphs through order ten and for every eleven-vertex graph with at least 42 edges. The proof of Theorem 3 for the other finite cases uses information about the hosts.

The same maximum host packing supplies both inequalities. From here through Section 5, only the graph $J$ occurs. We first prove (1) when $340r\le n^2$. For larger $r$, a fractional triangle cover within $n^2/(5.9\cdot10^9)$ of $r$ suffices. Haxell and Rödl give such a cover for all sufficiently large $n$. Appendix A gives a quantitative argument for this upper range.

## 3. A cut from common neighbors

Let $H=J-E(Q)$, the graph left after deleting the edges of the $r$ triangles. The maximality of $Q$ makes $H$ triangle-free. Write $D=n^2/4-e(H)$ and $b=b(H)$. The density hypothesis gives
$$
                     D\le 2r+n/4-1/2 .
                     \tag{2}
$$
We also have $0\le b\le D$. Indeed, if a vertex of maximum degree $d$ is separated with all its neighbors on one side, that side is independent. The sum of the degrees on the other side is $e(H)$ plus the cost of this cut, and is at most $d(n-d)\le n^2/4$.

**Lemma 5 (a core with three common neighbors).** There are disjoint sets $B,C$ and an exceptional set $A=V(J)\setminus(B\cup C)$ with the following properties. Both $B$ and $C$ are independent in $H$. Any two distinct vertices in either have at least three common $H$-neighbors in the other. If $a=|A|$ and $u=|B||C|-e_H(B,C)$, then
$$
 u+a(n/4-1)-a^2/8\le D+b,\qquad
 b(J)\le r+a\lfloor\sqrt u\rfloor+a^2,\qquad
 b\le a\lfloor\sqrt u\rfloor+a^2 .                         \tag{3}
$$

*Proof.* Start with a cut $L,R$ of $H$ having $b$ internal edges. If two vertices in one side have at most two common neighbors in the other, delete whichever misses more of that opposite side. When the opposite side has size $t$, the deleted vertex misses at least $(t-2)/2$ vertices. If $u'$ denotes the current number of missing crossing edges, then
$$
                 2u'-|L||R|+2(|L|+|R|)
$$
never increases: deleting a vertex with $d'$ missing neighbors changes it by $t-2d'-2\le0$. At the start $u'=|L||R|-e(H)+b$. At the end $|B||C|\le(n-a)^2/4$. Substitution gives the first inequality in (3). The stopping rule gives the three common neighbors. An edge of $H$ within either side would now lie in a triangle of $H$.

No member of $Q$ lies entirely in $B$ or entirely in $C$. Otherwise two of its edges could be closed with different common neighbors across the cut. The four arms of these new triangles lie in $H$, so removing one member of $Q$ and adding the two new triangles would increase the packing.

The following exchange extends the common-neighbor argument of Liu and Zeng [4] to a core with missing crossing edges. Fix $x\in A$. In $B$ mark every $H$-neighbor of $x$. Also mark both endpoints of each pair $v,v'$ in $B$ for which $xvv'\in Q$. Form the same two kinds of marks in $C$. No $H$-edge joins opposite marks. To see this, suppose $v\in B,w\in C$ are marked and $vw\in E(H)$. The triangle $xvw$ is available after removing the members of $Q$ that supply $xv$ or $xw$. A removed triangle $xvv'$ can be replaced by $vv'z$ with $z\in C$ a common $H$-neighbor. Avoid $w$ and, if present, the second $C$-vertex of the other removed triangle. Three choices suffice. Replace a removed triangle on the $C$ side in the same way, avoiding the $B$-vertices of the first. These choices use distinct arms, avoid $vw$, and leave $xvw$ as one extra triangle. With no removed triangle, $xvw$ itself is an augmentation. Both possibilities contradict the choice of $Q$.

The two marked sets therefore span a rectangle of missing edges, and their smaller size is at most $\lfloor\sqrt u\rfloor$. Place $x$ on the side with fewer marks, doing this independently for each exceptional vertex. Count one internal edge for each member of $Q$ as a baseline. A monochromatic member needs two more. One with a single exceptional vertex charges its two marks on that side. These marks are disjoint at a fixed $x$, and they are disjoint from its same-side $H$-neighbors, since $Q$ uses neither a repeated spoke nor an edge of $H$. The cost accounted for at all such vertices is at most $a\lfloor\sqrt u\rfloor$. Every remaining monochromatic triangle uses a different pair in $A$. The edges of $H[A]$ are disjoint from those pairs. Together these two costs are at most $2\binom a2$. This proves the second bound in (3). Applying the same counting argument to $H$ with the empty packing and the same $B,C$ proves the last one. $\square$

![An exchange at an exceptional vertex. The two old triangles supply the arms at $x$. If the dashed edge $vw$ were present in the leave, their two opposite bases could be closed again, leaving $xvw$ as a third triangle.](figures/exchange.png){width=90%}

**Proposition 6 (the lower range).** If $n\ge 30\,000\,000$, $340r\le n^2$, and $J$ satisfies the hypothesis of (1), then $b(J)\le2r$.

*Proof.* First suppose $r\le n/16$. Then $D\le3n/8$. If $H$ has a shortest odd cycle of length $l$, it is induced, $l\ge5$, and each outside vertex has at most $(l-1)/2$ neighbors on it. Mantel's bound on the remaining graph gives
$$
 e(H)\le l+(l-1)(n-l)/2+(n-l)^2/4\le n^2/4-n/2+5/4 .
$$
This contradicts the bound on $D$. In a bipartition of $H$ the smaller side has at least $n/2-\sqrt D$ vertices, and at most $D$ crossing pairs are missing. Any pair on the same side has at least $n/2-\sqrt D-D\ge3$ common neighbors across the cut. The exchange in Lemma 5 excludes monochromatic members of $Q$, so this cut costs $r$.

Next suppose $r>n/16$ and $10^6r\le n^2$. By (2), $D\le6r$. The first inequality of (3), together with $b\le D$ and $a\le n$, gives $u\le12r$ and $a(n/8-1)\le12r$. In particular $a\le100r/n$. Hence
$$
        (a\sqrt u+a^2)/r
        \le100\sqrt{12r/n^2}+10^4r/n^2<1 .
$$
The second inequality of (3) finishes this range.

It remains to take $10^6r>n^2\ge340r$. Now $r\ge25n$ and $D/r\le2.01$. Put $X=u/r$, $Y=an/r$, $A_0=a/n$, $W=\lfloor\sqrt u\rfloor/n$ and $B_0=b/r$. We have $340A_0\le Y$, $340W^2\le X$, and $B_0\le\min\{2.01,Y(W+A_0)\}$. Inequality (3) gives
$$
 X+(1/4-1/n-A_0/8)Y\le 2.01+B_0.
$$
Initially $A_0\le1$, so $Y\le33$ and $A_0\le1/10$. Substitution yields $X+0.23Y\le2.01+B_0$. The tangent bound $(W-1/25)^2\ge0$ gives $W\le5X/136+1/50$. Thus
$$
 W+A_0\le (2.01+B_0)5/136+1/50-3Y/544 .
$$
Start with $B_0\le2.01$. The constant term is at most $0.169$, giving $B_0\le\max_{Y\ge0}(0.169Y-3Y^2/544)<1.3$. Use $B_0\le1.3$ in the same inequality. The new constant term is at most $0.143$, and the corresponding maximum is less than one. It follows that $a\lfloor\sqrt u\rfloor+a^2\le r$. This is the amount needed in (3). $\square$

## 4. A cut from fractional triangle prices

A *fractional cover* assigns a price $z_e\ge0$ to each edge, with total price at least one on each triangle. Prices may be capped at one. Write $\lambda$ for the least total price. The dual program assigns weights to triangles, with total weight at most one on each edge. Its maximum is also $\lambda$. Write $\mathcal T(J)$ for the set of triangles of $J$. Throughout this section $Q$ is a packing of size $r$ and $J$ has $e$ edges on $n$ vertices. Put $x=n^2$.

**Lemma 7 (rounding the prices).** For any fractional cover of total price $\lambda'$, let $S=\sum_{e'}(3z_{e'}-1)_+$. Then
$$
                  b(J)\le x/4-e+3\lambda'-S/2.                \tag{4}
$$

*Proof.* Choose $t$ uniformly in $[0,1/3]$. Mark edges of price below $t$ and delete edges of price above $1-2t$. Two marked edges cannot belong to a surviving triangle, since its third edge would have price greater than $1-2t$. Norin and Sun's cut theorem [2] gives a cut in the surviving graph with internal cost at most $x/4$ minus the number of marks. Restoring the deleted edges adds at most their number to this cost.

For an edge of price $z\le1/3$, the expected number of marks minus deletions is $1-3z$. For $z>1/3$ it is $-\min\{1,(3z-1)/2\}\ge-(3z-1)/2$. The expected sum is at least $e-3\lambda'+S/2$. Some threshold attains at least the mean. $\square$

To improve this estimate we need edges with a stronger property. Call an edge *bare* if it belongs to no triangle of the graph under consideration. An endpoint pair of a bare edge has disjoint neighborhoods. This lets a single pair save one unit every time a four-clique is restored to a cut.

**Lemma 8 (restoring four-cliques).** Let $J'$ have $n$ vertices and a set $L$ of bare edges. Suppose $J'$ contains $p$ vertex-disjoint four-cliques and, outside their vertices, a matching of $s$ edges of $L$. Then
$$
                     b(J')+|L|\le n^2/4-p(s+2).                \tag{5}
$$

*Proof.* Remove the four-cliques. The remaining marked edges are triangle-independent, so the assertion with $p=0$ follows from Norin and Sun. Restore a four-clique $U$ and split it uniformly into two sets of two, keeping the exterior cut fixed. Inside $U$ exactly two edges are internal and none is marked. For an exterior vertex $v$ its expected contribution to the internal cost plus the restored marks is $d_U(v)/2+\ell_U(v)$, where $\ell_U(v)$ counts marks from $v$ into $U$. This contribution is at most two. Indeed, if $v$ has a mark into $U$, its marked neighbor is its only neighbor there.

For each of the $s$ pairs, the two neighborhoods in $U$ are disjoint. When both endpoints send a mark into $U$, their combined contribution is three. With one such mark it is at most $3/2+3/2=3$. With none it is at most two. Thus the matching saves at least $s$ against the bound of two per exterior vertex. With $m$ vertices now present, the increase is at most $2+2(m-4)-s$, whereas $m^2/4-(m-4)^2/4=4+2(m-4)$. Some placement attains the average bound at each step. Adding these inequalities proves (5). $\square$

**Proposition 9 (the upper range).** Suppose $n\ge1.5\cdot10^{12}$, $340r\ge x$, and $2e\ge\binom n2+2r$. If $J$ admits a fractional triangle cover of cost at most $r+x/E$, with $E=5\,900\,000\,000$, then $b(J)\le2r$.

*Proof.* Suppose $b(J)>2r$. A uniform random cut has expected internal cost $e/2$, so $4r\le e$. Put $y=r/x$. The density hypothesis supplies the second of the bounds
$$
        e/x\ge4y,\qquad e/x\ge 1/4+y-1/(4n).                 \tag{6}
$$

**The edges to keep.** Use an optimal fractional cover in (4). It gives $S\le n/2+6x/E$. Set $\delta=36582/(3\cdot113\cdot10^7)$. Delete edges of price greater than $1/3+\delta$; write $d$ for their number. Mark those of price below $1/3-2\delta$; write $\ell$ for their number. A marked edge is bare in the surviving graph $J'$, since the other two edges of a surviving triangle would together have price at most $2/3+2\delta$. Each deletion contributes at least $3\delta$ to $S$. Summing $1-3z_e$ over all edges also gives $\ell\ge e-3\lambda-6\delta e$. Since $e\le x/2$, it follows that
$$
 d\le D_1x,\qquad \ell\ge e-3r-D_2x,\qquad
 D_1=31425/10^9,\quad D_2=32375/10^9 .                       \tag{7}
$$
For the first bound use $(1/(2n)+6/E)/(3\delta)\le D_1$; for the second use $3/E+3\delta\le D_2$. At least $r'=|Q\cap\mathcal T(J')|\ge r-d$ of the original triangles survive.

**Finding the four-cliques.** Give each edge of $J'$ weight two, with one extra on every mark. Its total weight is $w=2(e-d)+\ell$. Remove a maximal family of $P$ vertex-disjoint four-cliques. From the remaining $N=n-4P$ vertices remove a maximal family of $T$ vertex-disjoint triangles. These families have two useful bounds:
$$
 2r'\le n(4P+3T),\qquad
 4w+2NT\le3n^2+8nP+3T^2 .                                    \tag{8}
$$
For the first, every surviving packing triangle touches a removed vertex, and a vertex belongs to at most $n/2$ such triangles. For the second, track the weight against $3m^2/4$ on $m$ vertices. When four vertices of a four-clique are restored to $m$ others, each outside vertex contributes at most eight: a marked edge to the block is its only edge there. Each of the six internal edges belongs to a triangle of the four-clique, so none is bare. These edges contribute exactly $6\cdot 2=12$. The weight increases by at most $8m+12$, while the comparison term increases by $3((m+4)^2-m^2)/4=6m+12$. The excess is at most $2m\le 2n$.

In the four-clique-free remainder, restoring a triangle to $m$ vertices costs at most $4m+6$. An outside vertex with two neighbors on the triangle has no marks to it and contributes four. One with a single neighbor contributes at most three. The increase in $3m^2/4$ exceeds this cost by $m/2+3/4$. The final triangle-free graph has weight at most three times its edge count, hence at most three quarters of the square of its order by Mantel. Adding the differences over the $T$ triangles gives $NT/2-3T^2/4$; adding the four-clique costs proves (8).

The following rates specify how many four-cliques and marked pairs we need. Write $b_0,t_0,s_0$ for the three columns, respectively.

| Packing density $y$ | $b_0$ | $t_0$ | $s_0$ |
|:---|---:|---:|---:|
| $1/340\le y<1/113$ | $3/10000$ | $15/10000$ | $22/100$ |
| $y\ge1/113$ | $119474/(113\cdot10^6)$ | $504991/(113\cdot10^6)$ | $1209/20000$ |

For these rates, (6) and (7) imply
$$
\begin{aligned}
 x(4b_0+3t_0)&\le 2r',\\
 (3+8b_0)x&<4w+t_0(2(1-4b_0)-3t_0)x,\\
 s_0x+4(b_0x+n)&\le\ell,\\
 x/4+d-\ell-2r&<b_0s_0x .
\end{aligned}\tag{9}
$$
To verify the first line of (9), use $r'/x\ge y-D_1$ at the lower endpoint of each row. In the second use $w/x\ge 3/4-3/(4n)-2D_1-D_2$. In the third line use $\ell/x\ge1/4-2/113-1/(4n)-D_2$ in the first row. In the second, use the maximum of $y$ and $1/4-2y-1/(4n)$, which is at least $1/12-1/(12n)$, before subtracting $D_2$. In the last line the left side divided by $x$ is at most $1/(4n)+D_1+D_2$. Substituting $n=1.5\cdot10^{12}$ in these lower and upper bounds gives the stated inequalities; each bound improves as $n$ grows.

If $P<b_0 n$, the first lines of (8) and (9) give $T\ge t_0 n$. Since $T\le N/3$, the function $z(2N-3z)$ increases on $[0,T]$. Thus $T(2N-3T)\ge t_0 n(2N-3t_0 n)$, and $N>(1-4b_0)n$. The second inequality of (8) now contradicts the second line of (9). We can therefore reserve $p=\lceil b_0n\rceil$ disjoint four-cliques.

**Choosing the marked pairs.** A maximal matching of marked edges has at least $\ell/n$ members. In fact, the neighbors of the two ends of each matched edge are disjoint, so at most $n$ marked edges meet that pair; maximality accounts for every mark. At most $4p$ members touch the reserved four-cliques. The third line of (9) leaves a matching of size $s\ge s_0n$ outside them. Apply Lemma 8 to this matching and those four-cliques, then restore the $d$ deleted edges to the resulting cut. Its cost is at most $x/4-\ell-p(s+2)+d\le2r$ by the last line of (9), a contradiction. $\square$

## 5. Proof of the large-clique theorem

Fix $E=5\,900\,000\,000$. By the integer–fractional packing theorem of Haxell and Rödl [1], for every $\varepsilon>0$ and every sufficiently large $n$, every graph on $n$ vertices has fractional triangle packing number at most $\nu_3+\varepsilon n^2$. The order bound is uniform over graphs. Take $\varepsilon=1/E$. Linear programming duality gives the cover required in Proposition 9 for every graph of that order.

Choose $N_0$ large enough for this application and for the two order bounds in Propositions 6 and 9. Consider any graph $J$ of order at least $N_0$ satisfying the hypothesis of (1), with $r=\nu_3(J)$. When $340r\le n^2$, Proposition 6 gives $b(J)\le2r$. When $340r\ge n^2$, the density assumption in (1) exceeds that of Proposition 9 by one, so that proposition gives the same conclusion. These two ranges exhaust the possibilities, which proves Theorem 1a. For a split graph choose the host packing of Lemma 4. Either all clique edges already give a cover of the required size, or its residual satisfies (1). In the second case Lemma 4 lifts the cut from Theorem 1a to a cover of $G$. This proves Theorem 1. $\square$

### 5.1. An explicit choice of threshold

The preceding argument proves existence before making any choice of threshold. To obtain an explicit value we refine both cut estimates. A randomized placement of the exceptional vertices treats $104r\le n^2$. On the complementary range it suffices to approximate the fractional packing number within $n^2/4750$. Appendix C proves these assertions and obtains the required approximation in fifteen entropy refinements. The [arithmetic companion](verify_tuza_height_19.py) checks the low-density estimate on 35,929 rational boxes, the upper range on sixteen intervals, and the numerical bounds for all fifteen refinements.

**Corollary 2 (explicit threshold).** Put
$$
 a_0=2^{58},\qquad a_{i+1}=2^{\,2^{443}a_i^2},\qquad
 N_{19}=\left\lceil\frac{2^{394}a_{14}^3}{3\,648\,000}\right\rceil .
$$
The conclusion of Theorem 1a holds for every $n\ge N_{19}$. Consequently Theorem 1 holds with $N_0=N_{19}$. If $T_0=1$ and $T_{j+1}=2^{T_j}$, then $T_{18}<N_{19}\le T_{19}$.

The height comparison concerns this explicit sufficient threshold. Appendix A gives the previously formalized estimate and the selection and refinement arguments used in Appendix C.

## 6. The small clique parts

**Theorem 3 (small clique parts, computer-assisted).** Every finite split graph with a specified clique part of size $n\le14$ satisfies $\tau_3(G)\le 2\nu_3(G)$.

We prove Theorem 3 by a finite argument on the clique. There is no bound on the number of hosts. For $v\in K$, form a bipartite graph with one part consisting of the hosts adjacent to $v$ and the other consisting of $K\setminus\{v\}$. Join $x$ to $u$ if $xu$ is an edge of the split graph. Its matching number $t_v$ is the *star rank* of $v$. Each matching of size $d$ produces $d$ edge-disjoint triangles with bases at $v$: the partners in the clique and the hosts are both distinct.

**Covering from a set of centers.** For $A\subseteq K$, $a=|A|$, select all clique edges with both ends on the same side of the cut $A,K\setminus A$. For $v\in A$, restrict its bipartite graph to clique partners outside $A$. A minimum vertex cover has at most $t_v$ vertices by König's theorem. Replace a host in this cover by the spoke $vx$, and a partner $u$ by the edge $vu$. A crossing base at $v$ now has every host triangle covered. Every triangle in the clique already has a selected internal edge. In particular,
$$
           \tau_3(G)\le \binom n2-a(n-a)+\sum_{v\in A}t_v.      \tag{10}
$$

**Removing one center.** Suppose a matching at $v$ supplies $d$ pairs $(x_i,u_i)$. Delete $v$ and the $d$ spokes $x_iu_i$ to form the child. Any packing in the child extends by the $d$ triangles $vx_iu_i$. A cover in the child extends by buying the $n-1$ clique edges incident with $v$ and the $d$ deleted spokes. Every lost triangle either contains one of those spokes or uses $v$ and a clique edge there. Thus the two directions of the transfer apply whatever additional neighbors the $x_i$ have.

Appendix B derives the finite alternatives used here and gives the domains of the certificate readers. The tables give positive witnesses, including triangle lists, cuts and relabelings; the domain checks establish which inputs the witnesses cover.

| Specified clique part | Input to the finite argument |
|:---|:---|
| Through ten | The small-order reductions and the nine- and ten-vertex catalogs cover the required deleted-base graphs up to relabeling. The host matching and cover arguments lift their alternatives to every host system. |
| Eleven | The fixed-order reductions partition the remaining packing budgets. The certificates supply packings and cuts; eight refutation trees settle the remaining exclusions for the near-extremal profiles. |
| Twelve | For each remaining packing budget, the star rank and the cover bound for the smaller graph obtained by deleting the center give either a larger packing or a cover within twice the budget. The final two cut tables have 1,522 and 33 entries. |
| Input from twelve for thirteen | Every split graph with a specified clique part of size twelve admits 28 edge-disjoint triangles or an edge cover of its triangles of size at most 42. This stronger alternative has its own certificate. |

For example, at twelve clique vertices and packing number $28$, the unconditional eleven-vertex profiles leave only the case in which every center has rank at most six. If some center has rank six, its child has packing number at most $22$ and every rank at most six. The conditional child bound of $39$ lifts to $39+11+6=56$. If every rank is at most five, (10) with three centers gives $66-27+15=54$. In the nine-vertex catalog, completeness has a different proof: the reader checks an explicit relabeling for every one-vertex extension up to order eight, and all $12,346\cdot256$ extensions at order nine. This argument allows any number of hosts in both orders.

The last row matters. Tuza's inequality for a twelve-vertex clique alone would give a cover of size 54 for a child of packing number 27. We need the bound 42 to lift its cover at the cost of the removed center. The separate finite companion gives the tables and their readers.

**Thirteen.** Let $n=13$, $p=\nu_3(G)$ and $t=\max_v t_v$. Label the clique by $\mathbb Z/13\mathbb Z$. The translates of $\{0,1,4\}$ and $\{0,2,7\}$ form 26 triangles partitioning its edges. The undirected differences of the two triples are $1,3,4$ and $2,5,6$. Translation covers each of the thirteen edges of each difference once. This gives $p\ge26$.

If $t\ge2$, take two matching pairs at one center. Their clique bases are $vu$ and $vw$. Relabel a triple of the partition onto $\{v,u,w\}$, remove this triple and retain the other 25. Adding the two host triangles gives $p\ge27$. Hence if $p=26$, every $t_v\le1$. Taking any three centers in (10) gives $\tau_3(G)\le78-30+3=51\le2p$.

Suppose $p\ge27$. If $t\ge p-27$, remove a center with $d=p-27$ reserved pairs. The child has packing number at most 27, so the last row of the table gives a cover of size at most 42. Its lift costs at most $42+12+d=p+27\le2p$. If $t<p-27$, then $t\le p-28$. Taking any two centers in (10) gives $\tau_3(G)\le78-22+2(p-28)=2p$. This proves the assertion for thirteen.

**Fourteen.** Write $p=\nu_3(G)$. Removing one point from the binary Steiner triple system on fifteen points leaves 28 edge-disjoint triangles, so $p\ge28$. If $p\ge46$, the 91 clique edges form a cover of size at most $2p$. For the intervening values the following bounds are in increasing order of $p$ within each row.

| Packing number $p$ | Upper bounds on the cover size |
|:---|:---|
| 28 through 35 | 55, 57, 58, 60, 62, 63, 65, 68 |
| 36 through 41 | 71, 73, 75, 77, 79, 82 |
| 42 through 45 | 84, 85, 87, 89 |

The first row uses two finite packing statements. Deleting at most thirteen pairs from $K_{13}$ leaves nineteen edge-disjoint triangles, and deleting at most fifteen leaves eighteen. On fourteen vertices, pad a set of deleted pairs to sixteen or eighteen, respectively. Some vertex has deleted degree at least three. Removing it leaves a graph on thirteen vertices to which the corresponding statement applies. Thus sixteen deletions on fourteen vertices still leave nineteen triangles, and eighteen deletions still leave eighteen.

Take a maximum packing through the hosts and write $h$ for its size. If $28\le p\le34$ and $h\ge p-18$, retain $p-18$ host triangles. Their bases use at most sixteen pairs, so the nineteen surviving core triangles extend them to $p+1$, a contradiction. Hence $h\le p-19$. For $p=35$ the same reasoning with eighteen host triangles and eighteen core triangles gives $h\le17$. In a uniformly chosen balanced cut, each core pair is internal with probability $6/13$. Applying the cover construction of Lemma 4 to this cut gives a cover of size at most
$$
 2h+\left\lfloor (91-h)\,6/13\right\rfloor
 =42+\left\lfloor20h/13\right\rfloor .
$$
This gives the first row. The remaining rows use the one-center transfer above. The certified thirteen-vertex alternatives (packing size, cover size) are $(31,52),(32,54),(33,57),(34,62)$. Given such an alternative $(q,c)$, take $d=p+1-q$. A matching of size $d$ at a center forces its child to have a cover of size at most $c$, and this lifts at cost $13+d$. If every center has rank at most $d-1$, (10) bounds the cover by $\min_a[91-a(14-a)+a(d-1)]$, where $a$ ranges from zero to fourteen. For $p=36,\ldots,41$ use $q=31,32,32,33,33,33$, respectively. For $42\le p\le45$ use $q=34$. The larger of the two cover bounds in each case is the entry displayed in the table. Every entry is at most $2p$.

The separate order-fourteen certificate gives the reductions, complete domains and positive packing witnesses for the two deleted-pair statements and the four child alternatives. It covers arbitrary host neighborhoods and multiplicities. This proves Theorem 3. The interval between the two general results is $15\le n<N_{19}$. $\square$

## Appendix A. The reference entropy argument

For comparison with the existing formal proof, this appendix uses the sequence $a_0=2^{102}$, $a_{i+1}=2^{2^{742}a_i^2}$ and the threshold $N_*=\lceil 2^{969}a_{53}^3/18\rceil$. The sequence in this appendix is local to the height-58 argument. Appendix C reuses the selection and local entropy estimates below with a different auxiliary construction. Let $J$ be the residual in Lemma 4, of order $n$, and let $r=\nu_3(J)$. Assume the edge-count hypothesis of (1) in the body of the paper. Proposition 6 treats $340r\le n^2$. In the remaining range $340r\ge n^2$, the price-to-cut estimate applies when $n\ge1.5\cdot10^{12}$ and a fractional triangle cover of cost at most $r+n^2/E$ is available, where $E=5\,900\,000\,000$. We show that if $n\ge N_*$ this residual admits the required cut. We use natural logarithms throughout.

### Rounding a fractional packing with bounded weights

A fractional triangle packing assigns weights $x_t\ge0$ to the triangles, with $\sum_{t\ni e}x_t\le1$ for every edge $e$, where $t\ni e$ means that the triangle uses $e$. Write $\lambda$ for its maximum total weight. By finite linear programming duality $\lambda$ is also the minimum cost of a fractional triangle cover. Put
$$
 R=1000E,\qquad T=20R\cdot46,\qquad
 d=(16TR)^{-2},\qquad \beta=2^{-141}d .
$$
We first show that weights bounded by $\beta$ with total mass $W$ give an integral packing of size at least $W-e(J)/R$.

View the graph edges as resources and each triangle as a three-element set of resources. Two distinct resources occur together in at most one such set. Write $v=e(J)$, $\theta=1/(20R)$, $\pi=e^{-\theta}$ and $\eta=1/(8TR)$. In a round with weights $x_t\le d$, let $\ell_e=\sum_{t\ni e}x_t$. Give each triangle an independent Poisson mark count of mean $\theta x_t$ and each resource a separate independent mark count of mean $\theta(1-\ell_e)$. Accept a triangle if it has exactly one mark and no other mark touches its three resources. Delete all marked resources, including the resources of every marked triangle, from subsequent rounds. Accepted triangles are disjoint. Since the sum of rates touching a triangle is at most $3\theta$, its probability of acceptance is at least $\theta x_t\pi^3$.

A resource survives with probability $\pi$. A set of $j$ distinct resources survives with probability between $\pi^j$ and $\pi^j\exp(\binom j2\theta d)$. Indeed the total rate hitting the set is at most $j\theta$ and at least $j\theta-\binom j2\theta d$, because each pair shares at most one mark source. Multiply surviving triangle weights by $\pi^{-2}$. Their expected total is at least $\pi W$. Condition on the survival of $e$ and write $Z_e$ for its load before adjustment. The three-resource lower bound gives $\mathbb E Z_e\ge\ell_e$. Two different triangles through $e$ use five resources between them. Thus the off-diagonal terms of $\mathbb E Z_e^2$ are bounded by $e^{10\theta d}\ell_e^2$, and the diagonal terms by $\pi^{-4}d$. Consequently
$$
 \mathbb E[(Z_e-\ell_e)^2\mid e\text{ survives}]
 \le (e^{10\theta d}-1)\ell_e^2+\pi^{-4}d\le2d.
$$
The last inequality follows from $0\le d\le1$, $\theta\le 1/100$ and $e^{10\theta d}-1\le (e^{1/10}-1)d$. Reduce the weights incident to each overloaded resource until its load is one. The sum of the initial overloads bounds the total weight removed, since earlier reductions only decrease later loads. Cauchy–Schwarz gives expected loss at most $v\sqrt{2d}\le v\eta$.

These two expectation estimates can be iterated on the same random outcomes. If $W_j$ is the mass before round $j$, then $\mathbb E(W_{j+1}\mid W_j)\ge\pi W_j-v\eta$, while the expected number accepted is at least $cW_j$, where $c=\theta\pi^3$. The largest weight increases by at most $\pi^{-2}$ per round and $\beta\pi^{-2T}\le d$, since $e^{92}\le2^{141}$. For $g_j=c(1-\pi^j)/(1-\pi)$, summing the inequalities gives at least $g_TW-v\eta\sum_{j<T}g_j$ expected accepted triangles. Now $c\le1-\pi$ by $1+\theta\le e^\theta$, so $g_j\le1$. Also $1-\pi\le\theta$, $\pi^3\ge1-3\theta$ and $\pi^T=e^{-46}\le1/(8R)$. It follows that $g_T\ge1-3\theta-1/(8R)$. Since $W\le v$ and $3\theta+1/(8R)+T\eta\le1/R$, some outcome gives at least $W-v/R$ triangles. This is the compensated random selection underlying the rounding step. For the related matching method in regular linear hypergraphs see Alon, Kim and Spencer [5].

### Choosing a price level

Let $\lambda_\beta$ be the optimum with the extra restrictions $x_t\le\beta$. Its dual optimum can be written
$$
 \lambda_\beta=\sum_e z_e+\beta\sum_t d_t,\qquad
 d_t=\max\left(0,1-\sum_{e\in t}z_e\right),\qquad 0\le z_e\le1 .
$$
This follows by eliminating the dual variable for each upper bound. Truncating a price at one preserves feasibility. We have $\beta\sum_t d_t\le\lambda_\beta\le n^2/6$, since three resource units are charged per triangle. Fix an optimum uncapped packing $u_t$. For $0<s\le1$, set $H(s)=\sum_{t:d_t\ge s}u_t$. Then
$$
 \lambda-\lambda_\beta\le\sum_t u_t d_t=\int_0^1 H(s)\,ds,\qquad
 H(s)\le n^2/6.
$$
Indeed $\sum_tu_t\sum_{e\in t}z_e\le\sum_ez_e$. Write $M=\lceil3/s\rceil$ and $B_M=0.844+1.107/M$. Unless some level satisfies
$$
 H(s)>\frac{3M B_M}{198E}\,n^2,                                      \tag{A.1}
$$
we have $H(s)/n^2\le\min(1/6,A/(Es)+D/E)$, where $A=9(0.844)/198$ and $D=3(0.844+1.107)/198$. Splitting the integral of $\min(1/6,A/(Es))$ at $6A/E$ gives
$$
 \frac{\lambda-\lambda_\beta}{n^2}
 \le\frac{A(1+\log(E/(6A)))+D}{E}<\frac{0.99}{E}.
$$
Here $\log(E/(6A))<24$ and $25A+D<0.99$. The rounding estimate gives $r\ge\lambda_\beta-n^2/(2R)$, so $\lambda\le r+n^2/E$. It remains to exclude (A.1) if the cut has not already been found.

### A tripartite auxiliary with a prescribed distribution of differences

Fix a level satisfying (A.1) and abbreviate $H=H(s)$, $q=M-1$, $L=2M$. For each graph edge put $i(e)=\lceil Mz_e\rceil$. If $d_t\ge s$, then $\sum_{e\in t}i(e)<M(1-s)+3\le M$. Raise the three integer labels on that triangle, if necessary, to nonnegative integers $j_t(e)\ge i(e)$ summing to $q$. The new labels belong to the specified triangle only.

Make three parts, each a copy of $V(J)\times\mathbb Z/L\mathbb Z$. For parts $01$ and $12$, allow an edge over $e$ if the forward difference of its cyclic coordinates has representative in $[i(e),q]$. For parts $02$, require that this representative plus $i(e)$ be at most $q$. Only pairs projecting to graph edges are allowed. Call the resulting graph $\mathcal A$ and put $N=3Ln$. For each triangle of the level, each ordering $(a,b,c)$ of its vertices and each $x\in\mathbb Z/L\mathbb Z$, take the triangle in parts $0,1,2$ above $a,b,c$ at coordinates
$$
 x,\qquad x+j_t(ab),\qquad x+j_t(ab)+j_t(bc).
$$
Give this reference triangle weight $u_t$. The $02$ difference equals $q-j_t(ac)$, so all three edges belong to $\mathcal A$. Each edge of $\mathcal A$ has load $W(e)\le1$ under these weights. Its two vertices specify two positions of the ordering and determine the shift once the original triangle is fixed. Thus any original triangle through its projected edge contributes at most once. The total reference mass is $pN^2=6LH$, with the same mass on the edges between each pair of parts. In particular $p=H/(3Mn^2)>B_M/(198E)>2^{-41}$.

Any triangle of $\mathcal A$ projects to a triangle of $J$. Its two consecutive forward differences add without wraparound because $2q<L$, so $\sum i(e)\le q$ on the projection. Its projected deficit is at least $1/M$. There are at most $Mn^2/(6\beta)$ such projections, and each has at most $6L^3$ lifts. From (A.1) and $H\le n^2/6$ we obtain $3\le M<14E$. The definitions then give
$$
 3L<2^{39},\qquad
 |\mathcal T(\mathcal A)|\le (ML^3/\beta)n^2\le 2^{600}N^2.           \tag{A.2}
$$
For the last estimate one can substitute $M<14E$, $L<28E$, and $\beta^{-1}=2^{141}(16TR)^2$ directly.

Assign weight zero to missing edges between parts. For a partition $\mathcal P$ refining the three parts, let $d(X,Y)$ denote the average of $W$ on $X\times Y$. Set
$$
 \Phi(\mathcal P)=N^{-2}\sum_{X,Y}|X||Y|\,d(X,Y)\log d(X,Y),
$$
where the sum takes each pair from different parts once in increasing order, and $0\log0=0$. This normalization gives $\Phi\le0$. Convexity of $x\log x$ gives monotonicity under refinement, separately on each original rectangle.

Initially partition by part and cyclic coordinate. Let $J_0$ be the integer obtained by choosing a physical level triangle proportionally to $u_t$ and choosing one of its edges uniformly, then taking its adjusted label. Thus $0\le J_0\le q$ and $\mathbb E J_0=q/3$. The six orderings distribute this law over each of the three pairs of parts, with $q-J_0$ for the $02$ difference. For a fixed difference the normalized area of the $L$ possible shift rectangles is $1/(9L)$. The mass in them is $p\,\mathbb P(J_0=j)$, with reversed indexing on $02$. Jensen therefore bounds each pair's contribution below by $p[\log(9Lp)-\mathcal H(J_0)]$, where $\mathcal H(J_0)=-\sum_j\mathbb P(J_0=j)\log\mathbb P(J_0=j)$. Comparison with the distribution proportional to $e^{-2j/q}$ gives
$$
 \mathcal H(J_0)\le \tfrac23+\log\sum_{j=0}^q e^{-2j/q}
 \le \tfrac23+\log(1+q(1-e^{-2})/2)\le\log(MB_M).
$$
For the last inequality use $0.432<(1-e^{-2})/2<0.433$ and $e^{2/3}<1.948$, so the exponentiated bound is at most $1.948(0.433M+0.568)<MB_M$. The initial potential, and hence any refinement of it, satisfies
$$
 \Phi>3p\log(1/(11E))>-3(24.9)p,                                    \tag{A.3}
$$
since $9Lp/(MB_M)=18p/B_M>1/(11E)$.

### The gain on three regular classes

Put $u=10^{-6}$, $\alpha=u^2p$ and $\Delta=\alpha^3/2^{126}$. Consider three classes of size $m$, one in each part, whose three pair densities are at least $up$. Suppose they span at most $\Delta m^3$ triangles of $\mathcal A$. On each of the three pairs use the uniform probability measure. Denote the weight matrix by $W_i$, its mean by $d_i$, and its average on the rectangles of a vertex partition by $\overline W_i$.

Starting with one class on each side, whenever a rectangle $S\times T$ has $|\mathbb E[(W_i-\overline W_i)1_{S\times T}]|>\Delta$, split by $S$ and $T$. This raises $\mathbb E\overline W_i^2$ by more than $\Delta^2$. Indeed the old and new conditional means are orthogonal to their respective residuals, and Cauchy–Schwarz on the test rectangle bounds the squared difference of means below by the squared correlation. The other two energies do not decrease. Their total is at most three, so at most $2^{740}$ rounds suffice, since $\Delta>2^{-369}$ and $3/\Delta^2<2^{740}$. Once all tests pass, replacing all three matrices by their block means changes their triangle density by at most $3\Delta$. To see this, replace one factor at a time, fix the third vertex, and express the other two $[0,1]$-valued factors as integrals of indicators. The original weighted triangle density is at most $\Delta$ by the support count.

Keep the pairs with block mean greater than $\alpha$. Their tripartite graph has triangle density at most $4\Delta/\alpha^3=2^{-124}$. If its three edge densities are $b_1,b_2,b_3$, we claim $b_1b_2b_3\le0.2501$. Regard each part as a probability space. In one part each vertex has three statistics: the weights of its neighborhoods in the other two parts and the conditional probability of a triangle through it. By Carathéodory's theorem, their mean is a convex combination of at most four of the same three-dimensional vectors. Replacing the distribution by that combination preserves the three edge densities and the triangle density. Repeat on the other parts. In the resulting graph, erase edges at every vertex with mass less than $2^{-40}$, leaving the vertex weights fixed. A surviving triangle would have weight at least $2^{-120}$. There are at most four vertices in each part, so each pair density drops by at most $8\cdot2^{-40}$ and the product by at most $24\cdot2^{-40}$. By Theorem 3 of Bondy, Shen, Thomassé and Thomassen [6], in a weighted triangle-free tripartite graph some cyclic inequality $ab+c\le1$ holds among its three densities. Hence $abc\le c(1-c)\le1/4$. Adding back $24\cdot2^{-40}$ proves the claim.

On pair $i$, a proportion $c_i=\min(1-b_i,3/4)$ of its area has block mean at most $\alpha\le u d_i$; one may take a fractional part of a block of equal mean to obtain exactly this area. If $c_i>0$, let $t_i d_i$ be the average weight on this portion, so $0\le t_i\le u$. Jensen applied to the portion and its complement gives
$$
 g_i:=\frac{\mathbb E[\overline W_i\log\overline W_i]-d_i\log d_i}{d_i}
 \ge c_it_i\log t_i+
 (1-c_it_i)\log\frac{1-c_it_i}{1-c_i}
 \ge-\log(1-c_i)-17u.
$$
The last inequality uses $t_i\log t_i\ge-14u$, $(1-x)\log(1-x)\ge-x$, and $|\log(1-c_i)|\le\log4<2$. For $c_i=0$ use $g_i\ge0$. If any $c_i=3/4$, this pair alone gains at least $\log4-17u>1.385$; otherwise $1-c_i=b_i$ on every pair. Thus in either case
$$
 \sum_{i=1}^3g_i>1.385,                                             \tag{A.4}
$$
using $\log(1/0.2501)-51u>1.385$ in the second case.

### One partition for all triples

Write $D_0=10^6\,2^{41}$. We may assume $N\ge D_0$ throughout. For a provisional coloring with $k$ labels, split each color into pieces of size $m=\max(1,\lfloor N/(D_0k)\rfloor)$ and one possibly empty remainder. This gives at most $(2D_0+1)k<2^{63}k$ labels, all classes have size at most $m$, and both $m$ and the total size of the remainders are at most $N/D_0$. Indeed, if $D_0k\le N$, then $N/m<2D_0k$ and the remainders contain fewer than $km$ vertices. Otherwise $m=1$ and there are no remainder vertices. Call the resulting partition balanced and its full pieces regular. Balancing the initial part-and-shift coloring gives at most $2^{102}$ labels by (A.2) and preserves (A.3). For any balanced partition with $k$ labels we have $N\le km$.

Discard reference triangles that use two vertices in the same class, touch a remainder vertex, or have some pair in an old rectangle of density less than $up$. To bound the discarded mass, count the first two events on ordered vertex pairs with unit load bound. There are at most $Nm$ pairs internal to classes and at most $N$ times the total remainder size pairs with first endpoint exceptional. The total load on sparse ordered rectangles is at most $upN^2$. Each discarded reference triangle supplies an ordered pair witnessing one of the three events. Thus the reference mass retained is at least $(1-3u)pN^2$.

Suppose now that
$$
 2^{969}k^3\le N.                                                     \tag{A.5}
$$
The total count (A.2), together with $N\le km$, gives $2^{600}N^2\le2^{-369}m^3\le\Delta m^3$. Therefore (A.4) applies to every triple of old classes reached by a retained triangle. Choose one local partition per such triple. At a vertex, record its old class and all the local labels corresponding to ordered pairs of classes on the other two sides. There are at most $k^2$ slots. Each local round needs at most two bits per slot, recording the membership tests on that vertex. Fill unused positions with zeros. This yields a common refinement with at most $k\,4^{\,2^{740}k^2}$ labels. Balance this refinement. Its new number $k'$ of labels satisfies
$$
 k'\le 2^{63}k\,4^{\,2^{740}k^2}\le 2^{\,2^{742}k^2}.               \tag{A.6}
$$
Membership in the local tests can still be read from each new class.

To see why the local gains add, let $B$ be an old rectangle between two parts, $m_B$ its total edge load, and $G_B$ its entropy gain under the common refinement, measured before division by $N^2$. For $m_B>0$, charge $G_B/m_B$ per unit of reference mass through $B$. A triple using $B$ obtains at least its local normalized gain on $B$, because the common refinement refines the local one on this rectangle and Jensen applies there. Over all retained triangles the total mass charged to $B$ is at most $m_B$, by the definition of edge load. Rectangles with $m_B=0$ need no charge. Summing (A.4) with these weights gives the increment
$$
 \Phi(\mathcal P')-\Phi(\mathcal P)\ge 1.385(1-3u)p.                 \tag{A.7}
$$
The estimates (A.5)–(A.7) concern a single partition of the auxiliary. The use of $x\log x$ and refinement by deficient rectangles follows Fox's entropy-increment proof of graph removal [7].

### The last input size

Set $C=2^{969}$. If $N\ge C a_{53}^3$, we may start with $k_0\le a_0$ and use (A.5)–(A.7) for $i=0,\ldots,53$. In fact $a_i$ is increasing, and $k_i\le a_i$ implies (A.5) at step $i$ and $k_{i+1}\le a_{i+1}$ by (A.6). After these 54 refinements (A.3) and (A.7) give
$$
 \Phi(\mathcal P_{54})
 >p\big[-3(24.9)+54(1.385)(1-3\cdot10^{-6})\big]
 =0.08977563\,p>0.
$$
This contradicts $\Phi\le0$. Stage 53 is the last one at which (A.5) is needed. Since $L=2M\ge6$, the auxiliary has $N=3Ln\ge18n$ vertices. Hence $n\ge N_*$ suffices to exclude (A.1). Also $N_*\ge D_0$, since $18D_0\le 2^{969}$ and $a_{53}\ge1$. This meets the order requirements of both cut estimates. Lemma 4 now gives the split-graph inequality at the reference threshold on the original graph.

Finally, put $H_i=\operatorname{twr}_{i+5}$. We have $a_0^4=2^{408}\le H_0=2^{65536}$ and $(4\cdot2^{742})^2=2^{1488}\le H_0$. If $a_i^4\le H_i$, then $4\cdot2^{742}a_i^2\le H_i$, whence
$$
 a_{i+1}^4=2^{\,4\cdot2^{742}a_i^2}\le2^{H_i}=H_{i+1}.
$$
In particular $a_{53}^4\le\operatorname{twr}_{58}$. Also $C^4=2^{3876}\le H_0$, so $C a_{53}^3\le\max(C^4,a_{53}^4)\le\operatorname{twr}_{58}$. This proves the tower bound.

## Appendix B. The finite proof on the specified clique

Write $k=|K|$, $p=\nu_3(G)$ and $q=\binom{k}{2}$. In this appendix a pair $(P,C)$ at order $k$ means that every instance has either a packing of size at least $P$ or a cover of size at most $C$. Thus a child with packing number at most $P-1$ has a cover of size at most $C$. The distinction of one unit is important in the transfer to thirteen.

### B.1. Two uses of a residual certificate

Choose the maximum host packing of Lemma 4. Let $h$ be its size, $F$ its bases and $J=K_k-F$. A list of $s$ disjoint triangles in $J$ gives $h+s$ disjoint triangles in $G$. A cut with $c$ internal edges in $J$ gives a cover of $G$ of size at most $2h+c$. In particular, let $B=q-\lfloor k^2/4\rfloor$. A uniform balanced cut leaves each clique edge internal with probability $B/q$, so some cut gives a cover of size at most
$$
             2h+\left\lfloor B(q-h)/q\right\rfloor .
$$
Here $k\ge2$. A second way to use a packing certificate is to retain just $d\le h$ host triangles. If their bases form $D$, a packing of size $s$ in $K_k-D$ gives $d+s$ triangles, even if it uses some of the discarded bases. A cut certificate on $K_k-D$ can be used in the first calculation when $D=F$.

For $k\le9$ the certificate is a cut and a packing of size $s$ in each residual $J$, satisfying either $c\le 2s$ or $2|E(J)|\le q+2s$. In the first case Lemma 4 gives a cover of size $2h+2s$. In the second, substituting $|E(J)|=q-h$ gives $q\le2(h+s)$, and all clique edges suffice. To see why the tables cover every residual, start with the graph on zero vertices. From each representative on $i$ vertices attach a new vertex with each of its $2^i$ possible neighborhoods. Through order eight the reader checks a permutation carrying each extension to a listed graph, including its nonedges. Deleting the last vertex of any graph and then restoring its neighborhood proves coverage by induction. At nine there is a record for each of the $12{,}346\cdot256$ extensions of order eight. The reader reconstructs its edges and checks the cut and every triangle directly. Orders zero and one have no triangles.

**The residual assertion at ten.** To test (1) independently of the hosts, start with the 12,346 certified eight-vertex representatives and add two vertices successively. At each insertion keep the extension precisely when the new vertex has minimum degree in the enlarged graph. This rule covers every graph on ten vertices: deleting a minimum-degree vertex twice takes it to an eight-vertex parent, and reversing those deletions is one of the tested extensions. Ties may produce repeated graphs.

For an extension with $e$ edges, a packing of size $s\ge e-22$ gives $2e\le45+2s$, so the premise of (1) fails. A cut of cost at most $2s$ proves its conclusion. A uniformly chosen $5$-against-$5$ cut has expected internal cost $4e/9$. The reader first attempts these two tests with a greedy packing. If necessary it computes the minimum internal cost $b$ over all 512 cuts up to exchanging sides, and searches the triangle list for $\min\{e-22,\lceil b/2\rceil\}$ edge-disjoint members. All 65,537,440 extensions pass. Only 20,896 require this last packing search.

**The dense range at eleven.** The eight-deletion table for $K_{11}$ gives fourteen edge-disjoint triangles in every graph with 47 edges. Passing to a subgraph with 47 edges gives the same packing lower bound for $e\ge47$. For $42\le e<47$, adding $47-e$ edges and then discarding triangles that use them leaves at least $e-33$ disjoint triangles. A balanced cut has expected internal cost $5e/11$. For $43\le e\le46$, its integer lower-cost realization has at most $2(e-33)$ internal edges. For $e\ge47$ the cost is at most $25$, and twice the packing lower bound is $28$.

At $e=42$ the packing lower bound is nine. If the graph is connected, Edwards's bound [18] gives a cut crossing at least $\lceil42/2+10/4\rceil=24$ edges, leaving at most eighteen internal edges. A disconnected eleven-vertex graph with 42 edges has an isolated vertex, since a split into components with at least two vertices on either side permits at most $\binom92+1=37$ edges. Deleting the isolated vertex preserves the packing number and the cut cost, and the hypothesis of (1) at eleven implies its hypothesis at ten. The order-ten verification therefore covers this case as well.

### B.2. Ten clique vertices

The following table gives the complete inputs for order ten and its nine-vertex children. An entry $(d,s,c)$ means that after deleting any $d$ clique edges one can pack $s$ triangles or find a cut of internal cost at most $c$. A dash means that every record gives a packing. Each deleted graph is covered by transporting its restriction on eight vertices to the preceding catalog and enumerating the neighborhoods of the remaining one or two vertices. The reader retains the extensions with exactly $d$ edges and tests its witness in the complement.

| Order | $(d,s,c)$ |
|---|---|
| 9 | $(4,9,-), (5,9,-), (7,8,-), (8,8,10), (9,7,-)$ |
| 10 | $(3,12,-), (7,11,-), (10,10,14), (11,9,12), (12,8,-)$ |

For example the order-nine alternative $(P,C)=(16,26)$ follows in three steps. For $h\le7$, balanced cuts in B.1 cost at most $16+\lfloor14h/9\rfloor\le26$. For $h=8$, the fourth entry gives sixteen triangles in total or a cover of cost $16+10$. For $h\ge9$, keep nine bases and add seven clique triangles. Applying the same calculation to the other entries gives $(13,20),(14,22),(15,25)$ at nine and $(15,23),(18,29),(20,34)$ at ten. For the last of these, $h\le9$ is covered by averaging, $h=10,11$ by the two cut alternatives, and $h\ge12$ by retaining twelve bases.

A packing of thirteen in $K_{10}$ gives $p\ge13$. The three order-ten alternatives cover $13\le p\le19$, and the 45 clique edges suffice for $p\ge23$. Fix a center of rank $t$ as in Section 6. Its star cover and the other clique edges cost at most $36+t$. If this exceeds $2p$ at $p=20,21,22$, remove the center and its $t$ opposite spokes. The child has packing number at most $p-t$ and a cover there lifts at cost $9+t$. At $p=20$, the possible ranks are $5,6,7,8,9$. The first four give child costs at most $26,25,22,20$, respectively. Rank nine would leave a child of packing number at most eleven although $K_9$ contains twelve disjoint triangles. At $p=21$ the remaining ranks $7,8,9$ give lifted costs $41,39,38$. At $p=22$ only rank nine remains and costs at most $40$. This exhausts the packing numbers.

### B.3. Eleven clique vertices

At eleven a clique packing of seventeen leaves a four-cycle. The deleted-base tables give fifteen residual triangles after five deletions, fourteen after seven, and fourteen after eight. Retain those numbers of host triangles whenever available. Otherwise the balanced-cut bound is $25+\lfloor17h/11\rfloor$. We obtain the alternatives $(20,31),(21,34),(22,35)$, which cover $17\le p\le21$. For $p\ge28$ all 55 bases suffice. At $p=25,26,27$, consider the star cover $45+t$. If this exceeds $2p$, use the ten-vertex child. At $p=25$ the remaining ranks $6,\ldots,10$ give lifted costs $50,49,47,48,49$. At $p=26$ ranks $8,9,10$ give $50,48,49$, and at $p=27$ rank ten gives $49$. Here the additional order-ten alternative $(19,32)$ follows from ten residual triangles after nine deletions, with averaging when $h\le8$.

We describe the finite reductions for the middle three values of $p$. Write $r=\nu_3(J)$ and $e=55-h$. A counterexample must satisfy $h+r\le p$, $2h+b(J)>2p$ and $25+\lfloor17h/11\rfloor>2p$. For the remaining numerical bound, partition the edges of any graph of order $k$ into at most $\lfloor k^2/4\rfloor$ single edges and triangles by the decomposition theorem of Erdős, Goodman and Pósa [20]. For the induction on $k$, remove a vertex of minimum degree $d$. If $d\le\lfloor k/2\rfloor$, its edges cost at most that many extra pieces. Otherwise its neighborhood has minimum degree at least $2d-k$. A maximal matching there has size at least $d-\lfloor k/2\rfloor$: if there is an unmatched vertex, its neighbors are among the matched vertices, and if the matching is perfect the bound follows from $d\le k-1$. Reserve that many link edges and their triangles at the center, then apply induction after deleting the center and the reserved link edges. The new pieces at the center cost at most $\lfloor k/2\rfloor$, exactly the difference of the two successive bounds. At $k=11$ a partition with $s$ triangles costs $e-2s\le30$, and $s\le r$. Thus $2r\ge e-30$.

The next reduction obtains a cut from a triangle cover. If removing at most $2r$ edges leaves more than 26 edges, the remaining triangle-free graph on eleven vertices is bipartite. Indeed, take a shortest odd cycle of length $s$ in a triangle-free nonbipartite graph. If an exterior vertex had three or more neighbors on that cycle, their successive gaps would all have length at least two. An odd gap would give a shorter odd cycle through the exterior vertex. Hence each exterior vertex has at most two neighbors on the cycle. Mantel's bound on the remaining vertices gives at most $s+2(11-s)+\lfloor(11-s)^2/4\rfloor\le26$ edges. The strict inequality at 26 matters. For $r\le3$, Parker [17, Corollary 1.3] supplies a cover of size $2r$. For $e\le38$ and $r\le7$, apply Puleo [16]. To check the maximum-average-degree hypothesis, any subgraph of average degree at least seven must have at least eight vertices. On eight vertices it must be complete and contains eight disjoint triangles. On nine it has at least 32 edges, so at least eight of a twelve-triangle packing survive the four possible deletions. On ten it has at least 35 edges; the 36-edge packing table supplies ten triangles at 36 edges and at least nine after losing one more edge. All three cases contradict $r\le7$, and the whole graph has average degree at most $76/11<7$.

For $p=22$, the frontier leaves $e=42,41,40,39$ with $h=55-e$. In those four rows the ten-vertex packing tables give at least $10,9,8,7$ triangles in $J$, respectively. For example, at $e=42$ a vertex of degree at most six leaves at least 36 edges on ten vertices, enough for ten triangles. Otherwise a vertex of minimum degree has degree seven and its link has minimum degree at least three. Two disjoint link edges close two triangles there. Removing the vertex and these two edges leaves 33 edges on ten vertices, enough for eight more triangles. The ten triangles and thirteen host triangles contradict $p=22$. In each other row the same sum is at least 23. For $p=23$, the rows $e=40,39,38$ require $9,8,7$ residual triangles. Deleting a vertex of minimum degree reduces to the ten-vertex tables, except for the high-minimum-degree rows at 40 and 39. There the complement has maximum degree three and the two complete subcubic tables supply nine and eight triangles.

At $p=24$ the ten-vertex child bounds from B.2 and the alternative $(19,32)$ give $t_v\in\{4,5\}$ for every center: for every other rank either $45+t_v\le48$ or the lift from a child of budget $24-t_v$ costs at most 48. Thus $\delta(J)\ge5$. Testing $0\le h\le55$ and $0\le r\le24-h$ against the inequalities above leaves $h=16,17,18,19$. For $h=19$ the residual has 36 edges and $r=5$. Its triangle cover of size at most ten leaves at least 26 edges. In the nonbipartite case equality in the shortest-cycle bound forces a five-cycle and a $K_{3,3}$ outside it. Each exterior vertex sees two nonconsecutive cycle vertices. The disjointness graph of the five possible pairs is a five-cycle, so the two sides of $K_{3,3}$ cannot both use two different pairs. Up to reflection the leave is a blow-up of the cycle with consecutive class sizes $(4,4,1,1,1)$ or $(3,4,2,1,1)$. A cut leaving only the edge between the two specified consecutive singleton classes internal crosses 25 edges. In each form a singleton at that edge has cross degree at most two. Either an added edge already crosses this cut or moving that singleton gains at least $5-2\cdot2=1$ edge. The resulting cut leaves at most ten edges internal, as required.

For $e=37,38$, deleting a vertex of degree five leaves at least seven or eight triangles on ten vertices, respectively. For $e=39$, a degree-five vertex with an edge in its link gives one triangle at the center and eight in the child after reserving that link edge. If the link is empty, the child lies in the join of a five-clique and a five-vertex independent set and lacks only one edge of the join. Its five disjoint near-perfect matching rounds on the clique give ten triangles by assigning each round to a different exterior vertex. Losing one edge destroys at most one triangle. Together with the preceding ten-vertex bounds, these observations reduce the problem to the following three rows.

For $p=24$, the remaining triples $(h,e,r)$ after the degree reductions are $(18,37,6)$, $(17,38,7)$ and $(16,39,8)$, all with minimum degree at least six. An extra residual triangle contradicts $p=24$. Internal cut costs $12,14,16$, respectively, give a cover of size 48. In the last row take an induced path $abc$ in $J$. Its complement in the vertex set induces a connected graph on eight vertices. Otherwise minimum degree three there forces two copies of $K_4$, each vertex of which must see all three path vertices. This gives $12+24+2=38$ edges instead of 39. Write $t$ for the number of edges from the path to the eight vertices. The Edwards–Erdős bound [18] gives a cut of the latter graph of size at least $(39-2-t)/2+7/4$. Put $a,c$ on one side and $b$ on the other. One of the two orientations crosses at least $t/2$ further edges, as well as the two path edges. The cut size is at least $89/4$, hence at least 23.

For the other two rows, removing a triangle cover of size at most $2r$ leaves a triangle-free graph with at least 25 or 24 edges. A bipartite leave supplies the cut directly. In a nonbipartite leave with this many edges the shortest odd cycle has length five by the preceding bound. Its six exterior vertices each see at most two nonconsecutive cycle vertices. Enumerating these neighborhoods subject to triangle-freeness gives 194 labeled forms in the 25-edge enumeration and 548 in the 24-edge enumeration, with explicit relabelings to ten and 29 representatives. A leave of size 26 has a cut crossing at least 25 edges. Most smaller forms also supply the required cut, either directly or by moving one vertex of cross degree at most two when its degree in $J$ is at least six. Two forms of size 25 and six of size 24 require a further check.

In each exceptional form the binary variables are the edges added to the leave. A counterexample must have the prescribed total size and minimum degree, and every cut must fall short of the target. For the two size-25 forms it must also avoid every listed packing of seven triangles. Each packing is verified on its actual edges. The reader checks both values at each branching variable, the cardinality inequality used in each forced step and a violated inequality at every leaf. This excludes all completions of each exceptional form. The companion separates the initial frontier, the degree reductions and these eight trees. The tree check by itself concerns only the last eight forms.

### B.4. Twelve clique vertices and the input for thirteen

For an eleven-vertex child let $U(b)$ be the following upper bound on its cover whenever its packing number is at most $b$.

| $b$ | 17 | 18 | 19 | 20 | 21 | 22 | 23 | $b\ge24$ |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| $U(b)$ | 25 | 26 | 29 | 32 | 35 | 41 | 42 | $2b$ |

The bounds improve on doubling the child budget. For example any two edges on eleven vertices fit into a four-cycle and hence into a relabeling of the leave of the seventeen-triangle packing. Two host triangles would therefore give nineteen triangles in total. If the budget is at most eighteen there is at most one host triangle in a host packing, and the balanced-cut bound is at most 26. For $b=19,20$, the five- and seven-deletion certificates force $h\le4,6$ respectively. A deleted graph with at most four edges fits inside a $5$ by $6$ bipartition with no deleted edge crossing. For at most six edges one crossing suffices. To verify this, group its components by size. The reader checks the 29 partitions of eleven allowed by the edge count. The sole size pattern for which a component has to be split is $7+1+1+1+1$; that component is a tree and a leaf can be separated. The resulting bounds are $25+4=29$ and $26+6=32$. For budgets 22 and 23 the finite packing inputs are eleven triangles at 42 edges and ten at 41 edges on eleven vertices. They bound $h$ by 11 and 12, respectively: retain twelve or thirteen host triangles and pack on the remaining 43 or 42 edges. For $h\le10$, averaging costs at most 40. When $h=11$, the residual has 44 edges. If it is connected, Edwards–Erdős gives a cut of size at least $\lceil44/2+10/4\rceil=25$. Otherwise it is a vertex and a $K_{10}$ missing one edge, with a balanced cut of the ten vertices that keeps the missing edge internal. Thus $2h+b(J)\le22+44-25=41$. For $h=12$ we need a cut of size 25 among 43 edges. The clique-block argument below for 45 edges also applies at 43: equality without a positive gain would require one even part giving 55 edges or several giving at most 39. A connected graph therefore improves strictly on 24. In the disconnected case, a balanced cut of the ten-vertex component keeps both missing edges internal and crosses 25. The bound on the cover is $24+43-25=42$.

At twelve a clique packing of twenty is obtained by deleting one vertex from the 26-triangle system of Section 6. For $p\ge33$ the 66 clique edges suffice. For each center of rank $t$, compare $2p$ with $55+t$ and with $U(p-t)+11+t$ from the actual child. A child budget below seventeen is impossible. If all ranks left by these comparisons are at most $c$, choose $a=\lfloor(12-c)/2\rfloor$ in (10). The resulting bound is $66-\lfloor(12-c)^2/4\rfloor$. The table gives the maximum remaining rank before using this last inequality.

| Packing number $p$ | Maximum remaining rank | Packing number $p$ | Maximum remaining rank |
|---:|---:|---:|---:|
| 20, 21 | 1 | 27 | 5 |
| 22, 23 | 2 | 28 | 6 |
| 24, 25 | 3 | 29 | 7 |
| 26 | 4 | 30 | 6 |
| | | 31, 32 | none |

Only $p=28,29$ need extra care. The rank bounds hold at *every* vertex and survive passage to the child. For an eleven-vertex child of packing number at most 22, the rank-six condition gives a cover of cost 39 and the rank-seven condition gives 40. Thus a parent center attaining rank six at $p=28$ costs $39+11+6=56$. At $p=29$ a center of rank seven costs $40+11+7=58$. If no such center exists, reduce $c$ by one and apply (10).

For the tighter child bound, suppose that all ranks are at most six. Then $d_F(v)\le6$ since the bases at $v$ have distinct hosts. Twelve host triangles would leave a 43-edge residual on their unused bases. The eleven-vertex packing bound at 42 edges guarantees eleven more triangles there, contradicting a budget of 22. Thus $h\le11$. Averaging suffices for $h\le9$. At $h=10$ the residual has 45 edges and minimum degree at least four. It is connected since disconnected components of orders five and six would have at most 25 edges. The Edwards–Erdős bound [18] gives 25. Bylka, Idzik and Tuza [19] studied refinements of this bound. Here we rule out equality at 25 using the block structure. By the reduction rules of Crowston, Jones and Mnich [15, Lemmas 5–6], a run with no gain of at least $1/4$ could only remove even numbers $a_i$ of vertices in pendant clique blocks. This would give $\sum a_i=10$ and $\sum a_i(a_i+1)/2=45$. One part gives 55, while two or more give at most $36+3=39$ by convexity. Hence the cut has at least 26 edges and the lifted cost is at most $20+45-26=39$. At $h=11$ a packing of twelve in the residual exceeds the budget. The remaining low-link domains have 1,522 and 33 records, each giving a cut crossing at least 27 edges. Its lift costs $22+44-27=39$. The rank-seven profile requires only cost 40 and is checked with its own link domains.

Finally, the conclusion at twelve does not by itself supply the $(28,42)$ alternative needed at thirteen. To see what its separate reader proves, if $h\ge12$ retain twelve host triangles and use the deletion catalog to add sixteen. If $h\le8$, a balanced cut costs at most $30+\lfloor17h/11\rfloor\le42$. At $h=9,10,11$ the catalog is exhaustive by adding each missing base to every representative and verifying the relabeling. For a host with matching $M$ its possible neighborhoods have the form $V(M)\cup U$, where $U$ is a clique of $F$ disjoint from $V(M)$. Two vertices of $U$ joined in $J$ would enlarge $M$. The reader therefore enumerates all possible neighborhoods of every used host.

For a common cut $S$, let $\mu_x(S)$ be the maximum matching size on the crossing residual bases in the neighborhood of host $x$. The cover costs at most $2h+c_J(S)-\sum_x(|M_x|-\mu_x(S))$. A certificate can specify a packing, a cut, an exchange of a host base followed by either witness, or a distribution on cuts. In the last case it supplies rational prices on the bases and verifies for each admissible host state that its total price is at most its expected saving on that distribution. The $M_x$ partition $F$, so their prices may be summed for the *same* random cut. The largest certified expectation in these 189 rows is $3303/77<43$, giving an integer cost at most 42. When the proof requires a host with a particular property, the reader either tests all states owning a specified base or checks by recursion on subsets that the other matchings cannot partition $F$. For a deleted star of size $h=9$ or 10, its bases have distinct owners and every owner sees at most one further vertex by maximality. Take a balanced side containing the center, all $11-h$ nonleaves, and $h-6$ leaves chosen uniformly. Its internal residual cost is $36-h$. A degree-two owner saves one spoke. An owner whose extra vertex is a nonleaf saves a spoke with probability at least $(h-6)/h$. With a third vertex among the leaves the probability is at least $((h-6)(h-7)+30)/(h(h-1))$, which is at least $(h-6)/h$ in both cases. The expected cost is at most $2h+36-h-(h-6)=42$.

The last four deleted graphs have eleven edges, even degrees and at most one triangle. Replacing an owned base by a free one produces odd degrees and leaves this list. If no replacement is possible, any unused neighbor of an owner must see both ends of each owned base in $F$. Otherwise a replacement would be available. Since $F$ has at most one triangle, either the neighborhood consists of the matched endpoints or the host owns one base and its entire three-vertex neighborhood spans a triangle of $F$. For either type the saving on a cut with side $S$ is at least $|V(M_x)\cap S|-|M_x|$. Summing over the owners gives a cover of cost at most $3h+c_J(S)-\sum_{v\in S}d_F(v)$. The four recorded cuts have bounds 38, 38, 38 and 40, respectively. No sampling assumption on the hosts enters the argument. Section 6 now applies $(28,42)$ to its twelve-vertex child.

**Reproduction.** The finite companion's reader accepts the scopes 9, 10, 12-full and 13. The first two check the extension catalogs. The third reads the eleven- and twelve-vertex tables and the exceptional trees. The last replays the stronger twelve-vertex input as well as its transfer. Each scope verifies the input archive hashes. The archived notes identify the individual cases and each reader's domain. The mathematical implication also uses the rank and lifting arguments above.

## Appendix C. The improved explicit threshold

We prove Corollary 2. Throughout this appendix, $a_i$ denotes the sequence from Section 5.1 and $T_i$ denotes the tower of twos starting with $T_0=1$. By Lemma 4 it suffices to produce the cut in Theorem 1a. Sections C.1–C.4 treat the two packing-density ranges, and Section C.5 supplies the fractional cover used in the upper range.

### C.1. A randomized placement in the low-density range

**Proposition C.1.** Let $J$ be a simple graph on $n\ge30{,}000{,}000$ vertices. Let $Q$ be a maximum packing of edge-disjoint triangles, let $r=|Q|$, and let $b(J)$ be the minimum number of edges internal to a bipartition. If $2e(J)\ge\binom n2+2r+1$ and $104r\le n^2$, then $b(J)\le 2r$.

*Proof.* Proposition 6 handles $r/n^2\le1/340$. Write $y=r/n^2\in[1/340,1/104]$ for the remaining interval. Delete the packed edges to obtain the triangle-free graph $H$. Write $D=n^2/4-e(H)$, let $A,B,C$ be the exceptional set and two core classes from Lemma 5, and let $u=|B||C|-e_H(B,C)$ and $a=|A|$. The core estimate gives
$$
 u+a(n/4-1)-a^2/8\le D+b(H),\qquad b(H)\le D.
$$
If $a=0$, the core cut costs at most $r$. Assume $a>0$.

**Placement and expected costs.**

For $i\in A$, write $b_i,c_i$ for its numbers of marks in $B,C$ as in Lemma 5. These marks include its $H$-neighbors in the core. They also include both other vertices of each packed triangle whose only exceptional vertex is $i$ and whose remaining two vertices lie on the same side of the core. The opposite marked sets span a rectangle of missing crossing edges, so $b_i c_i\le u$.

Place the exceptional vertices independently. Put $i$ on the $B$ side with probability $c_i/(b_i+c_i)$, and on the $C$ side otherwise. When $b_i=c_i=0$, use a fair coin. The absolute bias $z_i$ equals $|b_i-c_i|/(b_i+c_i)$ if the denominator is positive and zero otherwise. Either prescribed side has probability at most $(1+z_i)/2$. The expected number of marks on the chosen side is at most $\sqrt{u}\sqrt{1-z_i^2}$. Indeed, for positive denominator the expectation equals
$$
 \frac{2b_ic_i}{b_i+c_i}=\sqrt{b_ic_i}\sqrt{1-z_i^2}.
$$
Let $m=a^{-1}\sum_{i\in A}z_i$, $k=\sqrt{1-m^2}$, and $v=(1+m)^2/4$. Concavity of $\sqrt{1-z^2}$ shows that the total expected same-side mark count is at most $a\sqrt{u}\,k$.

Count one internal edge for each packed triangle as a baseline. A monochromatic triangle needs two additional edges. With no exceptional vertex, the exchange in Lemma 5 rules out a monochromatic triangle. With one exceptional vertex, the two additional edges are accounted for by its marks. These charges and the charges for $H$-edges from $A$ to its core use distinct marked neighbors at each vertex.

For each unordered pair $\{i,j\}\subseteq A$, allow an expected charge of $(1+z_i)(1+z_j)/2$. An edge $ij$ of $H[A]$ contributes at most $(1+z_i z_j)/2$ in expectation. A packed triangle with precisely two exceptional vertices $i,j$ has a prescribed core side, and its expected extra cost is twice the probability that both choose that side. Independence bounds that cost by the allowed charge on $\{i,j\}$. For a triangle with three exceptional vertices, divide its extra cost equally among its three pairs. Each pair receives expected charge at most $\frac23\Pr(i,j\text{ choose the same side})\le(1+z_i z_j)/3$. This also fits the allowance. Every pair is charged by at most one packed triangle or one leave edge. Summing the allowances gives at most $(\sum_i(1+z_i))^2/4=a^2v$. Thus
$$
 b(J)\le r+a\sqrt u\,k+a^2v.
$$

For $H$ alone, its edges inside $A$ have expected internal cost at most
$$
 \frac12 e(H[A])+\frac12\sum_{ij\in E(H[A])}z_i z_j
 \ \le\ \frac{a^2}{8}(1+m^2).
$$
The first sum satisfies Mantel's bound. The second satisfies its weighted form $\sum_{ij\in E}z_i z_j\le(\sum_i z_i)^2/4$. To see this, replace each vertex by an independent set of size proportional to its rational weight and use Mantel's bound on the resulting triangle-free graph. This applies directly to the rational biases here. As $B,C$ are independent in $H$, the same random placement gives
$$
 b(H)\le a\sqrt u\,k+\frac{a^2}{8}(1+m^2).
$$
Each minimum is bounded by its own expectation.

**Reduction to a rational inequality.**

Put $A_0=a/n$, $t=\sqrt u/a$, $h=1/4-1/n$, and $\varepsilon=10^{-5}$. The density hypothesis gives $D/n^2\le2y+1/(4n)\le(2+\varepsilon)y$. Write $G=tk+v$. If $b(J)>2r$, the bound on $b(J)$ gives $A_0^2G>y$. Meanwhile the core inequality gives
$$
 A_0(h-A_0/8)\le(4+2\varepsilon)y,\qquad
 hA_0+\left(t^2-tk-\frac{2+m^2}{8}\right)A_0^2\le(2+\varepsilon)y.
$$
In the first inequality, $A_0\le1$ gives $A_0<0.31$ and substituting this gives $A_0<0.183$. The quadratic coefficient in the second inequality is at least $-5/8$, since $k\le1$ and $m\le1$. Its left side is strictly increasing for $0\le A_0\le0.183$. Substitute the strictly smaller $\sqrt{y/G}$ for $A_0$ and multiply by $G/y$. It follows that
$$
 \frac h{\sqrt y}\sqrt G
 <
 (3+\varepsilon)t k+(2+\varepsilon)v+(2+m^2)/8-t^2.
$$
We have $h/\sqrt y\ge h\sqrt{104}>2.5494$. Write $F$ for the right side. It remains to show $2.5494\sqrt G>F$.

For $t\ge3$, use $k\ge1-m$ and $v=(1+m)^2/4$ to obtain $G\ge3(1-m)+(1+m)^2/4\ge1$. Also $(3+\varepsilon)t-t^2$ decreases on this interval, so $F\le 3\varepsilon+(2+\varepsilon)+3/8<2.5494$.

On $0\le t\le3$, set $m=2w/(1+w^2)$ and $k=(1-w^2)/(1+w^2)$ for $0\le w\le1$. This parametrizes the entire quarter circle. Both $m$ and $v$ increase with $w$, while $k$ decreases. On a closed box $w\in[l,r]$, $t\in[c,d]$, rational interval bounds are
$$
 G_{\min}=c\,k(r)+v(l),\qquad
 F_{\max}=(3+\varepsilon)d\,k(l)+(2+\varepsilon)v(r)+(2+m(r)^2)/8-c^2.
$$
Accept a box if $F_{\max}\le0$ or $(2.5494)^2G_{\min}>F_{\max}^2$. In the first case $G>0$ since $v\ge1/4$. In the second case the required strict inequality follows by the nonnegative square root. Bisect both intervals in each remaining box. The accompanying exact rational checker exhausts $[0,1]\times[0,3]$ in 35,929 accepted boxes with maximum depth 11, counting the root as depth zero. This contradicts the strict inequality forced by $b(J)>2r$ and proves the proposition. $\square$

### C.2. The price bound on the leave

Write $x=n^2$, $e=e(J)$, $y=r/x$, $g=x/E$, and suppose for contradiction that $b(J)>2r$. The density assumption of Proposition 9 gives $e/x\ge 1/4+y-1/(4n)$, and the random cut gives $e/x\ge 4y$. Let $Q$ be a maximum edge-disjoint triangle packing. Let $z$ be a fractional triangle cover of cost $\lambda\le r+g$. Summing its constraints on the disjoint triangles in $Q$ gives
$$
  \sum_{e'\notin E(Q)} z_{e'}\le g.
$$
From Lemma 7 and the density inequality,
$$
 S=\sum_{e'}(3z_{e'}-1)_+\le n/2+6g.
$$
Take a uniform random $t\in[0,1/6]$. Delete edges priced above $1/3+t$. Among the edges outside $Q$, mark those priced below $1/3-2t$. Let $d$ be the deletion count and $h$ the number of unmarked edges outside $Q$, including any deleted ones. A marked edge is bare in the surviving graph $J'$, since a triangle through it would have total price below one. The deletion probability of each edge is at most $2(3z_{e'}-1)_+$; the probability of missing a leave edge is at most $3z_{e'}$. Therefore some common choice gives
$$
 d+h\le 2S+3g\le n+15g.
$$
Put $\rho=10^{-10}$, $A=15/E+\rho$. For $n\ge 1.5\cdot10^{12}$ this yields $d+h\le Ax$. The marked count is $\ell=e-3r-h$. At least $r'\ge r-d$ triangles of $Q$ survive.

### C.3. Restoring blocks to a cut and to an edge count

Partition the upper density range into intervals $l\le y\le u$, with the rational rates tabulated below. Put
$$
 \ell_0=\max\{1/12-\rho,\,1/4-2u-\rho,\,l\}-A.
$$
The preceding estimates give $\ell/n^2\ge\ell_0$, since $\max(y,1/4-2y-1/(4n))\ge1/12-1/(12n)$. Reserve $j$ disjoint four-cliques, put $p=j/n$, and let $F$ be the graph of bare marked edges on their common exterior $X$. Write $n_X=(1-4p)n$. Each exterior vertex has at most one mark into any four-clique and the clique contains no mark. Therefore $|F|/n^2\ge\ell_0-p$. The following three estimates use this same exterior.

* **Matching.** A maximal matching of size $s$ in $F$ gives $|F|\le s(n_X-s)$. The unmatched vertices form an independent set. Each sends at most one edge to each matched pair, and Mantel bounds the edges on the $2s$ matched vertices by $s^2$. Hence $m(1-4p-m)<\ell_0-p$, $mn\le n_X/2$, guarantees a matching of at least $mn$ pairs.
* **Cut savings.** At a restored four-clique $U$, write $j_v=|N(v)\cap U|$, and let $h_v$ count marks from $v$ into $U$. If $h_v=1$, then $j_v=1$. The saving in expected internal edges plus marks for a uniform two-against-two split is $c_v=2-j_v/2-h_v\ge0$. Put $d_c=\sum_{X}c_v/n_X$. Let $a,b',c'$ be the proportions of $X$ with four, one to three, and zero neighbors in $U$. Their costs are zero, at least one half, and two. If $d_c<1/2$, then $b'+4c'\le2d_c$ implies $a\ge c'$. Bare neighbors of the first class can only lie in the last class. For every bare edge inside the last class, its ends have disjoint neighborhoods in the first. Summing the missing incidences gives $|A'|e_F(C')\le|C'|\,\overline e_F(A',C')$ for the first and last classes $A',C'$. Thus $e_F(C')\le\overline e_F(A',C')$, including when both sets are empty. Mantel on the middle class gives
$$
 \frac{|F|}{n_X^2}\le c'(1-c')+(b')^2/4
 \le c'(1-c')+(d_c-2c')^2
 \le\max\{d_c^2,(d_c/2)(1-d_c/2)\}.
$$
The last inequality is the endpoint bound for a convex quadratic on $[0,d_c/2]$. Hence a target $cn\le n_X/2$ is achieved if $|F|/n^2>\max(c^2,(1-4p)c/2-c^2/4)$.
* **Weighted edge count.** Give every surviving edge weight one and every mark an additional weight $\omega=1/3$. The saved exterior weight per vertex of a four-clique is $d_v=4-j_v-\omega h_v\ge0$. Endpoints of a bare edge have disjoint neighborhoods in $U$, so their deficits dominate, up to order, one of $(0,4),(1,3-\omega),(2,2)$. For $v_0>0$, put $k=\min(v_0(v_0+4),(v_0+1)(v_0+3-\omega))$. The triangle-free case of the Motzkin–Straus inequality [23], applied to $F$, gives
$$
 4k|F|\le(v_0 n_X+\textstyle\sum_X d_v)^2 .
$$
Indeed, every edge product is at least $k$. The sum of the edge products for any nonnegative vertex weights is at most one quarter of the total weight squared. One proof transfers the mass of one of any two nonadjacent positive vertices to the other with larger weighted neighborhood, until the positive support is a clique of size at most two. Thus a row verifying $(v_0(1-4p)+w)^2<4k(\ell_0-p)$ guarantees a saving of at least $wn$ per block. Comparison of a convex quadratic with an affine function allows an endpoint check for $0\le p\le b$. The matching test is affine in $p$. Already restored vertices outside $X$ make nonnegative additional savings.

### C.4. The upper range at $E=4750$

Take a maximal family of $P$ disjoint four-cliques in $J'$. If $P\ge\lceil bn\rceil$, reserve $\lceil bn\rceil$ of them. Here $\rho=10^{-10}>2/n$. The checker uses $c\le(1-4b)/2-\rho$, so $cn\le(n-4\lceil bn\rceil)/2$ even after rounding. It also subtracts $\rho$ in the lower bound for the surviving marks. Restoring the cliques using the cut bound above gives a saving of at least $cn$ per clique, in addition to the two units inside each clique in Lemma 8. The base case on the common exterior is the application of Norin–Sun. Restoring the deleted edges adds at most $d$. Therefore
$$
 b(J)-2r\le n^2/4-\ell+d-2r-bc n^2
 \le (A+1/(4n)-bc)n^2<0 .
$$

Suppose instead $P<bn$, put $p=P/n$, and keep the matching of size at least $mn$ in the common exterior. After deleting the $P$ four-cliques, take a maximal family of $T$ disjoint triangles in the four-clique-free remainder. Assign each of the $r'$ surviving packing triangles to the first block it meets. It accounts for at least two distinct edge incidences there, and assigned packing triangles use distinct edges. At each four-clique, the ends of a fixed exterior pair have combined degree into the block at most four in place of eight. With the twelve internal incidences, the sum of current degrees of the block is at most $4(1-m)n$. At a triangle in the four-clique-free remainder each exterior vertex sees at most two vertices of the block. Including its six internal incidences gives at most $2n$. There is no triangle left after all blocks have been deleted. Hence
$$
 T/n\ge t(p)=\max\{0,\,[2(l-A)-4(1-m)p]/2\}.
$$

Let $W=e-d+\omega\ell$ and $B(s)=(1+\omega)s^2/4$. From $e/n^2\ge\max(4y,1/4+y-1/(4n))$ and $d+h\le An^2$,
$$
 \frac{W-B(n)}{n^2}\ge S_l-A-\frac{1+\omega}{4n},\qquad
 S_l=\max\{(1-2\omega)l,\,(4+\omega)l-(1+\omega)/4\}.
$$
The terminal triangle-free graph costs at most $B(s)$ on its $s$ vertices. Restore blocks in reverse order. A restored four-clique with $s$ exterior vertices adds at most $4s+6-wn$. Its excess over $B(s+4)-B(s)$ is at most $[2(1-\omega)-w]n$. A restored triangle in the four-clique-free remainder adds at most $2s+3$. At $\omega=1/3$ this is exactly $B(s+3)-B(s)$.

For a surviving matched pair in the triangle restoration, its ends have disjoint neighborhoods on the triangle. Their total incident weight is at most $3+\omega$ against the allowance four. If both send a mark it is at most $2+2\omega$; if neither does, at most three. In the $j$th restoration counted back from the last triangle restoration, at least $mn-3j$ matched pairs have both ends already present outside the block. Choose $q=\min(t(p),m/3)$ and $k=\lfloor qn\rfloor$. Summing over the last $k$ such restorations saves at least
$$
 (1-\omega)\,[k mn-3k(k+1)/2].
$$
Dividing by $n^2$, this is at least $(1-\omega)q(m-3q/2)-2/n$; use that $v\mapsto v(m-3v/2)$ is increasing and $m$-Lipschitz up to $m/3$. Combining the lower and upper estimates for $W$ forces
$$
 S_l+(1-\omega)q(m-3q/2)-[2(1-\omega)-w]p\le A+3/n.
$$
The certificate checks the strict reverse inequality. On each interval where $t(p)$ is affine, the left side is concave: the capped quadratic is increasing up to its maximum and constant afterwards. It suffices to test $0,b$ and the zero of the affine expression defining $t$, when internal. The listed intervals exhaust $1/104\le r/n^2\le1/6$. This proves the upper-range cut proposition.

The first two columns give $16/l$ and $16/u$. The next four columns give the numerators of $b,m,c,w$ with denominator $10^6$, and the last gives $4v_0$. In the cut test replace the listed $c$ by its minimum with $(1-4b)/2-\rho$.

| $16/l$ | $16/u$ | $b$ | $m$ | $c$ | $w$ | $4v_0$ |
|---:|---:|---:|---:|---:|---:|---:|
| 1664 | 1600 | 29995 | 347821 | 443673 | 1389958 | 20 |
| 1600 | 1280 | 7127 | 332195 | 463372 | 1328768 | 16 |
| 1280 | 960 | 7545 | 308972 | 453831 | 1234941 | 12 |
| 960 | 720 | 8798 | 281819 | 439998 | 1123274 | 12 |
| 720 | 512 | 10248 | 243219 | 417244 | 972747 | 8 |
| 512 | 384 | 12341 | 201895 | 388801 | 792433 | 8 |
| 384 | 288 | 14711 | 153680 | 307361 | 614606 | 4 |
| 288 | 224 | 17372 | 104907 | 209816 | 417645 | 2 |
| 224 | 216 | 21639 | 94036 | 188074 | 376040 | 2 |
| 216 | 208 | 21957 | 85983 | 171967 | 343506 | 2 |
| 208 | 200 | 22267 | 77477 | 154956 | 306881 | 2 |
| 200 | 196 | 22832 | 72659 | 145319 | 285056 | 2 |
| 196 | 194 | 23126 | 70185 | 140371 | 273512 | 2 |
| 194 | 193 | 23298 | 68910 | 137822 | 268674 | 1 |
| 193 | 192 | 23370 | 67721 | 135443 | 264717 | 1 |
| 192 | 96 | 23485 | 67612 | 135226 | 264334 | 1 |

### C.5. Fifteen entropy increments

Set $E=4750,\ R=1000E,\ T=315R,\ \theta=1/(20R),\ d=(16TR)^{-2}$ and $\beta=2^{-46}d$. In the Poisson selection argument of Appendix A, take $\eta=1/(8TR)$. The required maximum-weight and loss estimates follow from
$$
 e^{2\theta T}<2^{46},\qquad e^{-\theta T}<18/(25R),\qquad
 3\theta+18/(25R)+T\eta<1/R .
$$
All single-round variance and overload estimates of that argument still apply with these parameters. Thus the optimum with every triangle weight capped at $\beta$ satisfies $\lambda_\beta\le r+n^2/(2R)$.

Suppose $\lambda>r+n^2/E$. Let $u_t$ be an optimal uncapped packing and $z_e$ optimal capped dual edge prices. Write $d_t=(1-\sum_{e\in t}z_e)_+$. The two dual inequalities from Appendix A give
$$
 \sum_tu_td_t\ge\lambda-\lambda_\beta>
 \left(1/E-1/(2R)\right)n^2,\qquad
 \beta\sum_t d_t\le n^2/6 .
$$
Also $\sum_tu_t\le n^2/6$. We use a single scale $M=128E=608000$, $q=M-1$, $L=2M$. Take three copies of $V(J)\times\mathbb Z/L\mathbb Z$, giving auxiliary order $N=3Ln$. As in Appendix A, write $i_e=\lceil Mz_e\rceil$. Allow forward differences in $[i_e,q]$ on parts 01 and 12. On parts 02 the nonnegative representative of the forward difference must be at most $q-i_e$. In all cases the projection must be a physical edge of $J$.

**Multiple allocations per triangle.** Fix an order on the three physical edges of each triangle and write $D=q-\sum i_e$. For $D<0$ set $m_t=0$. Otherwise write $D=3k+s$ with $0\le s\le2$. For $0\le j\le2k$ set $h_j=(j+k)\bmod(2k+1)$, and add
$$
     \big(j,\ h_j,\ 3k-j-h_j+s\big)
$$
to the three lower labels. Each allocation has sum $q$ and is coordinatewise admissible. Each coordinate is injective as $j$ varies. In the last coordinate, before adding $s$, the first run is $2k,2k-2,\ldots,0$ and the second is $2k-1,2k-3,\ldots,1$. Thus $m_t=2k+1$. For $d_t>0$ we have $D>Md_t-4$. If $D<0$, this implies $Md_t<3$. If $D\ge0$, then $m_t\ge2D/3-1/3$. Including $d_t=0$, this proves
$$
                 m_t\ge (2/3)M d_t-3 .
$$

The allocations are chosen on physical edges before the three vertex roles are ordered. For each allocation, each vertex order $(a,b,c)$ of $t$, and each shift $x$, put weight $u_t$ on the auxiliary triangle with coordinates $x,x+j_t(ab),x+j_t(ab)+j_t(bc)$, where $j_t$ denotes that allocation's adjusted labels. A fixed auxiliary edge and fixed physical triangle fix the vertex order, then the allocation, since its difference fixes the label in one coordinate, and finally the shift. This also holds for pair 02, whose difference specifies $q-j_t(ac)$. Consequently each auxiliary edge has load at most one. The normalized reference mass $p$ satisfies
$$
 p=\frac{\sum_t m_tu_t}{3Mn^2}>P_0=
 \frac29\left(\frac1E-\frac1{2R}\right)-\frac1{6M}
 =\frac{3347}{72000000}.
$$
The injective allocation method has leading coefficient $2/3$ even in the extremal finite allocation problem. For $m$ nonnegative integer triples each summing to $D$, injectivity in each coordinate forces $mD\ge3m(m-1)/2$.

**Initial entropy and support count.** For a uniformly chosen edge of a reference triangle sampled by weight, the adjusted label has mean $q/3$. Its law appears on each pair of parts by the six vertex orders, reversed on pair 02. The Jensen and Gibbs estimates in (A.3) thus give
$$
   \Phi_0\ge3p\log(18p/B_M),\qquad
   B_M=0.844+1.107/M.
$$
All logarithms are natural. A physical triangle with $D\ge0$ has at most $6L\binom{D+2}{2}$ lifts in the support graph: after the shift is fixed, its two successive excess differences are nonnegative with sum at most $D$. There is no wraparound since $2q<L$. For such a triangle $D+1\le M d_t$ and $D+2\le M+1$. The entire auxiliary, including triangles used with reference weight zero, therefore spans at most
$$
  3LM(M+1)\sum_t d_t\ \le\ \frac{M+1}{36\beta}\,N^2 .
$$

**Partition parameters.** Use $u=10^{-6}$, $\alpha=u^2p$, $\Delta_0=(u^2P_0)^3/2^{57}$, $D_0=22{,}000{,}000{,}000$. The auxiliary's weighted and unweighted support tests on a local triple use tolerance $\Delta_0$. The high-block triangle density is then at most $4\Delta_0/\alpha^3\le2^{-55}$. In the four-point Carathéodory reduction of Appendix A, erase incidences at atoms of mass below $2^{-18}$. A surviving triangle would have mass at least $2^{-54}$. Each pair density drops by at most $8\cdot2^{-18}$, so the density product is at most $1/4+24\cdot2^{-18}<0.2501$. This retains the gain $1.385$ in (A.4).

The balancing parameter satisfies $D_0uP_0\ge1$, so the total reference mass available for charging is at least $(1-3u)pN^2$ as in (A.7). The initial class count is at most $3L(2D_0+1)<2^{58}$. A local partition needs at most $3/\Delta_0^2$ splitting rounds. For a partition with $k\ge1$ classes, taking the common refinement and balancing costs at most
$$
 (2D_0+1)k\,4^{(3/\Delta_0^2)k^2}
 \ \le\ 2^{\,2^{443}k^2}.
$$
Here $2D_0+1<2^{37}$ and $38+6/\Delta_0^2<2^{443}$. The support-count coefficient satisfies $(M+1)/(36\beta\Delta_0)<2^{394}$. Consequently $N\ge2^{394}k^3$ suffices for the local triangle bound in all triples of full classes: their common size is at least $N/k$. The local increments charge to the same reference edge loads as in Appendix A. Each common refinement gains at least $gp$, with $g=1.385(1-3\cdot10^{-6})$.

The verifier bounds the exponential on each side by rational Taylor sums and checks
$$
             18P_0 e^{14g/3}<B_M<18P_0 e^{15g/3}.
$$
At the stated order the input to the fifteenth refinement has at most $a_{14}$ classes. After that refinement $\Phi_{15}>0$, whereas $W_e\le1$ on every auxiliary edge implies $\Phi\le0$. This proves $\lambda\le r+n^2/E$ at the claimed order and completes the application of Lemma 4.

**Height of this explicit number.** Put $H_i=T_{i+5}$. The seed satisfies $a_0^4\le H_0$ and $(4\cdot2^{443})^2\le H_0$. As in Appendix A, $a_i^4\le H_i$ implies $4\cdot2^{443}a_i^2\le H_i$, and therefore $a_{i+1}^4\le H_{i+1}$. Also $(2^{394})^4\le H_0$, giving $2^{394}a_{14}^3\le H_{14}=T_{19}$. Conversely $a_0>T_4$, $a_{i+1}>2^{a_i}$, and $N_{19}>a_{14}>T_{18}$. The threshold exceeds $1.5\cdot10^{12}$ and $D_0$ directly from its seed. These inequalities establish the exact integer tower height of this witness. The smallest clique order sufficient for the conjecture is still unknown.

## Formal verification

The Lean development verifies the asymptotic theorem, the dense-cut argument at the reference threshold of Appendix A, and the split-graph conclusion at that threshold. The declared graph-level endpoint in the audited development has tower height 58. Corollary 2 at height 19 rests on the written proof in Appendix C. Its companion verifier checks the rational inequalities in both density ranges and the constants of the entropy iteration. The graph-level Lean port of Appendix C is in progress.

| Result | Evidence for the stated conclusion |
|---|---|
| Theorems 1 and 1a | Written proofs and Lean declarations for the split graph and the residual cut. |
| Reference threshold of Appendix A | Lean checks the cut and the split conclusion at this threshold. |
| Corollary 2 | Written graph proof and rational certificates. Lean also checks the exact tower height, the packing price bound, the marked-edge estimate, the allocation lemma and the numerical entropy contradiction. The graph-level implication at this threshold remains to be formalized. |
| Theorem 3 | Written reductions and exhaustive finite certificates. The Lean checks at order thirteen cover the cyclic seed, the star cut and the numerical transfer. |

The Lean proof uses the companion Norin–Sun development [24], which is included in the Tuza package. The package applies the cut inequality from that development through an adapter and imports the author's formalization of the Haxell–Rödl packing estimate [14]. Luccioli and Aristotle [13] produced a separate earlier formalization of the Norin–Sun inequality. Theorem 3 uses finite certificate readers. Lean additionally checks the cyclic seed, star cut and numerical transfer for order thirteen. The order-fourteen extension uses the written reductions and exhaustive certificates described in Section 6.

## Use of artificial intelligence and computational tools

Claude, by Anthropic, and ChatGPT/Codex, by OpenAI, were used to explore and check arguments and to prepare the manuscript.

The author remains responsible for the arguments, citations, code and presentation. No AI system is listed as an author.

## References

\small
\setlength{\parskip}{0.18em}

[1] P. E. Haxell and V. Rödl. Integer and fractional packings in dense graphs. *Combinatorica* **21** (2001), 13–38. <https://doi.org/10.1007/s004930170003>.

[2] S. Norin and Y. R. Sun. Triangle-independent sets vs. cuts (2016). [arXiv:1602.04370](https://arxiv.org/abs/1602.04370).

[3] L. Chahua and J. Gutiérrez. On Tuza's conjecture in dense graphs. *Discrete Applied Mathematics* **377** (2025), 225–233. <https://doi.org/10.1016/j.dam.2025.06.049>.

[4] Z. Liu and Q. Zeng. Tuza's conjecture under an edge-count condition (2026). [arXiv:2610.15539](https://arxiv.org/abs/2610.15539).

[5] N. Alon, J.-H. Kim and J. Spencer. Nearly perfect matchings in regular simple hypergraphs. *Israel Journal of Mathematics* **100** (1997), 171–187. <https://doi.org/10.1007/BF02773639>.

[6] A. Bondy, J. Shen, S. Thomassé and C. Thomassen. Density conditions for triangles in multipartite graphs. *Combinatorica* **26** (2006), 121–131. <https://doi.org/10.1007/s00493-006-0009-y>.

[7] J. Fox. A new proof of the graph removal lemma. *Annals of Mathematics* **174** (2011), 561–579. <https://doi.org/10.4007/annals.2011.174.1.17>.

[8] Z. Tuza. A conjecture on triangles of graphs. *Graphs and Combinatorics* **6** (1990), 373–380. <https://doi.org/10.1007/BF01787705>.

[9] M. Bonamy, Ł. Bożyk, A. Grzesik, M. Hatzel, T. Masařík, J. Novotná and K. Okrasa. Tuza's conjecture for threshold graphs. *Discrete Mathematics & Theoretical Computer Science* **24** (2022). <https://doi.org/10.46298/dmtcs.7660>.

[10] Z. Zeng. Tuza’s conjecture for split graphs with an eight-vertex clique part and two neighborhood types. Unrefereed preprint (2026). <https://www.preprints.org/manuscript/202608.1304/v1>.

[11] Y. Huang et al. Épi: Towards a persistent, self-improving agent for autonomous research. Technical report (2026), Appendix A.13. <https://arxiv.org/abs/2610.24944>.

[12] MathIsEvenEasier. Tuza’s inequality for two neighborhood types. Manuscript and Lean formalization (2026). <https://github.com/MathIsEvenEasier/tuza-two-types>.

[13] L. Luccioli and Aristotle. Formalization of the Norin–Sun inequality, Erdős Problem 621. Source revision cecc3fc (2026). <https://github.com/plby/lean-proofs/blob/cecc3fc4b7725db36692f0eca3c24712a481cfba/src/latest/ErdosProblems/Erdos621.lean>.

[14] J. P. Traverso Gianini. Formalization of the Haxell–Rödl triangle packing estimate. Palomar entry PALOMAR-2026-10-15-000011, version 2. <https://palomar-registry.org/entry?id=PALOMAR-2026-10-15-000011&version=2>. Source revision 760e503 (2026), Apache License 2.0. <https://github.com/jtraverso/asymptotic-triangle-packing/tree/760e503972aad8ca9da7904ce72e5cce405f5991>.

[15] R. Crowston, M. Jones and M. Mnich. Max-Cut parameterized above the Edwards–Erdős bound. *Algorithmica* **72** (2015), 734–757. <https://doi.org/10.1007/s00453-014-9870-z>. Lemma numbering in Appendix B follows <https://arxiv.org/abs/1112.3506v3>.

[16] G. J. Puleo. Tuza’s conjecture for graphs with maximum average degree less than 7. *European Journal of Combinatorics* **49** (2015), 134–152. <https://doi.org/10.1016/j.ejc.2015.03.006>.

[17] A. Parker. New bounds on a generalization of Tuza’s conjecture (2024, revised 2025). <https://arxiv.org/abs/2406.06501v3>.

[18] C. S. Edwards. Some extremal properties of bipartite subgraphs. *Canadian Journal of Mathematics* **25** (1973), 475–485. <https://doi.org/10.4153/CJM-1973-048-x>.

[19] S. Bylka, A. Idzik and Z. Tuza. Maximum cuts: Improvements and local algorithmic analogues of the Edwards–Erdős inequality. *Discrete Mathematics* **194** (1999), 39–58. <https://doi.org/10.1016/S0012-365X(98)00115-0>.

[20] P. Erdős, A. W. Goodman and L. Pósa. The representation of a graph by set intersections. *Canadian Journal of Mathematics* **18** (1966), 106–112. <https://doi.org/10.4153/CJM-1966-014-3>.

[21] M. Krivelevich. On a conjecture of Tuza about packing and covering of triangles. *Discrete Mathematics* **142** (1995), 281–286. <https://doi.org/10.1016/0012-365X(93)00228-W>.

[22] J. D. Baron and J. Kahn. Tuza's conjecture is asymptotically tight for dense graphs. *Combinatorics, Probability and Computing* **25** (2016), 645–667. <https://doi.org/10.1017/S0963548316000067>.

[23] T. S. Motzkin and E. G. Straus. Maxima for graphs and a new proof of a theorem of Turán. *Canadian Journal of Mathematics* **17** (1965), 533–540. <https://doi.org/10.4153/CJM-1965-053-6>.

[24] J. P. Traverso Gianini. Norin–Sun triangle-independent sets and cuts. Palomar entry PALOMAR-2026-12-04-000042, version 1. <https://palomar-registry.org/entry?id=PALOMAR-2026-12-04-000042&version=1>.
