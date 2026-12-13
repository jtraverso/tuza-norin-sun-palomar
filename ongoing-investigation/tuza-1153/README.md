# Split-graph Tuza at clique order 1,153

**Ongoing investigation · public proof snapshot · December 13, 2026**  
Juan Pablo Traverso Gianini

## Statement and verification

Let $G$ be a finite split graph with a specified partition $V(G)=K\sqcup I$, where $K$ is a clique and $I$ is independent. For $|K|\ge 1153$, the written proof and its exact certificates establish
$$
\tau_3(G)\le 2\nu_3(G).
$$
Here $\tau_3$ is the minimum number of edges meeting every triangle and $\nu_3$ is the maximum number of edge-disjoint triangles. The independent set and its clique neighborhoods are unrestricted.

This snapshot records the written result of December 12, 2026, with the two rational readers and a separate Certo audit of the recorded vertex margins. Full Lean formalization of the numerical result is open. The [Palomar entry for Paper I](https://palomar-registry.org/entry?id=PALOMAR-2026-12-04-000062&version=1) covers the asymptotic theorem, the eventual residual cut implication and the tower-height-58 reference bound.

## Proof ledger

Let $h$ be the size of a maximum packing of triangles through $I$. Their distinct clique bases form a set $F$. Delete $F$ from $K$ to obtain $J$, and write $n=|K|$, $e=e(J)$, $r=\nu_3(J)$ and $q=\binom n2$. Then $h=q-e$ and $\nu_3(G)\ge h+r$.

| Step | Claim and dependency | Evidence |
| --- | --- | --- |
| 1 | It suffices to show $2(e-r)>q\Rightarrow b(J)\le 2r$ for every residual graph $J$ on $n\ge1153$ vertices. Here $b(J)$ is the minimum number of edges internal to a bipartition. | Split-graph reduction below |
| 2 | The strong residual implication already holds from order 1,167. Any failure above the new cutoff has a maximum order $n$ in $1153,\ldots,1166$. | Predecessor at revision $\texttt{586c9b97f254673b85db7de24123afa74988a5d6}$, in the archive under $\texttt{resultado1167/}$ |
| 3 | At a failure of maximum order, $e-r\le\lfloor n(n+1)/4\rfloor-\alpha(J)$. The finite graph bounds constrain its normalized coordinates $y=r/n^2$ and $p=2e/n^2$ to the certified polygons. The upper endpoint for $y$ is $112987/1357225$. | Argument below and $\texttt{resultado1153/TEOREMA-1153.md}$ in the archive |
| 4 | The inherited low-density proof handles $y\le33/1000$. The fourteen new certificates cover the remaining admissible $y,p$, including boundaries. An affine lower envelope is concave, so a positive lower bound at every vertex gives the same lower bound throughout each polygon. | [Exact certificate](CERTIFICADO-1153.json), [coverage by order](COBERTURA.csv), and the archived derivation of the physical rows |
| 5 | Both exact readers agree at 140 rational vertices after 38,453,520 comparisons per reader. The cover contains all 945,796 residual pairs under consideration with zero gaps. | [Replay of archived records](VERIFY-RECORDS.txt), [full proof archive](Tuza_split_1153_certificado.zip) |
| 6 | The verified polygon inequalities exclude the maximum-order failure. Steps 1–5 give the split-graph inequality for every $n\ge1153$. | Detailed [reproduction instructions](REPRODUCCION.md) and the proof files in the archive |

If $2(e-r)\le q$, then $q\le2(h+r)$ and the clique edges meet all triangles of $G$. Otherwise, take a cut of $J$ with at most $2r$ internal edges. Select those edges and the $h$ edges of $F$. For each $x\in I$, the surviving crossing edges in $J[N(x)]$ form a bipartite graph. Its matching number is at most the number of triangles through $x$ in the chosen packing. A larger matching would replace the triangles through $x$ and increase $h$, since its base edges lie outside $F$. By König’s theorem, a vertex cover of this bipartite graph gives the same number of edges incident to $x$ in $G$. Over all $x$, these edges cost at most $h$. The cover therefore costs at most $2h+2r\le2\nu_3(G)$.

For the maximum-order argument in Step 3, add a vertex adjacent exactly to a maximum independent set of $J$, of size $\alpha(J)$. This creates no new triangle, keeps $r$ fixed and cannot decrease $b(J)$. The enlarged graph therefore still has $b>2r$. By maximality of $n$, its edges obey $2(e+\alpha(J)-r)\le\binom{n+1}2$, which gives the claimed ceiling. The remaining inequalities, the physical normalization of each card and the exact polygons are given in the written archive.

## Certo audit

For each card, let $m_0,\ldots,m_d$ be the archived rational margins at its polygon vertices and let $\epsilon=1/20{,}000{,}000$. Certo checks the nonnegativity on $[0,1]$ of the polynomial
$$
\sum_{j=0}^d (m_j-\epsilon)\binom dj x^j(1-x)^{d-j}.
$$
The certificate recomputes the Bernstein coefficients at degree $d$, so it verifies $m_j\ge\epsilon>0$ for each of the 140 stored margins. This audit starts from the archived exact margins. Their computation from the physical rows and the proof of the polygon coverage are supplied by the original rational readers. All 14 Certo certificates passed complete verification in Certo 0.40.0. [Certo bundle](Certo-1153.zip) · [Verification output](CERTO-VERIFY.txt)

## Reproduction and provenance

- [Proof archive and exact readers](Tuza_split_1153_certificado.zip). The detailed theorem is in $\texttt{resultado1153/TEOREMA-1153.md}$, with its dependency chain and the original certificates.
- [Reproduction instructions](REPRODUCCION.md) identify the three historical inputs by SHA-256. With the archives in $\texttt{inputs/}$, use Python 3.11 or later, NumPy and a C++17 compiler for a fresh physical replay.
- [1240 supplement](inputs/Tuza_split_1240_suplemento.zip) and [1400 supplement](inputs/Tuza_split_1400_suplemento.zip). The 1420 archive was recovered and its SHA-256 verified. Its public distribution is tracked in the [input manifest](INPUTS.md).
- For a quick independent check, unpack the proof archive and run $\texttt{python -I -B resultado1153/verificar_registros.py}$. To replay the auxiliary sign audit, unpack the Certo bundle into a separate directory and run $\texttt{python -B certo/replay.py --verify-only}$ with Certo 0.40.0 available.
- The written snapshot is recorded in source revision $\texttt{eb5380d661e3404802c27332322b6829806d3fc0}$. The archived proof descends from 1,167 to 1,153. Its next lower unresolved order is 1,152.

For citations, use the immutable GitHub commit URL for this ledger. The GitHub snapshot records the statement, proof materials and verification status as of this release.
