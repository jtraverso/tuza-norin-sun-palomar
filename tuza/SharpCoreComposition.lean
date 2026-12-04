module

public import SharpBlockPeel

@[expose] public section


namespace TuzaSplit.WeightedCore

open Finset TuzaSplit.SplitResidual TuzaSplit.ResidualGraph TuzaSplit.VertexReservations

variable {V : Type*} [DecidableEq V] [Fintype V]

/-- The same maximal family of fours and the same subsequent family of
triangles satisfy both the weighted deletion bound and the packing count. -/
theorem successive_peels {E L : Finset (Sym2 V)} (hE : E ⊆ cliqueEdges)
    (hL : L ⊆ E) (bare : ∀ A, IsPureTriangle E A → Disjoint A L)
    {Q : Finset (Finset (Sym2 V))} (hQ : PurePacking E Q) :
    ∃ B ⊆ (graph E).cliqueFinset 4, (↑B : Set (Finset V)).PairwiseDisjoint id ∧
    ∃ P : Finset (Finset V), (↑P : Set (Finset V)).PairwiseDisjoint id ∧
      let X := (univ : Finset V) \ B.biUnion id
      let n := Fintype.card V
      (∀ T ∈ P, T ∈ (graph E).cliqueFinset 3 ∧ T ⊆ X) ∧
      X.card + 4*B.card = n ∧ 3*P.card ≤ X.card ∧
      2*Q.card ≤ n*(4*B.card+3*P.card) ∧
      4*weight E L univ + 2*X.card*P.card ≤
        3*n^2 + 8*n*B.card + 3*P.card^2 := by
  classical
  let n := Fintype.card V
  obtain ⟨B,hB,hd,hmax⟩ := maximal_family ((graph E).cliqueFinset 4) id
    (fun A hA => card_pos.mp (show 0 < A.card by
      rw [(SimpleGraph.mem_cliqueFinset_iff.mp hA).2]; decide))
  let D := B.biUnion id
  let X := (univ : Finset V) \ D
  have hc : D.card = B.card * 4 := card_vertices hd fun A hA =>
    (SimpleGraph.mem_cliqueFinset_iff.mp (hB hA)).2
  have hxn : X.card+D.card = n := card_sdiff_add_card_eq_card (subset_univ D)
  have h4 : (graph E).CliqueFreeOn (↑X : Set V) 4 := by
    intro C hCX hcl
    apply hmax C (SimpleGraph.mem_cliqueFinset_iff.mpr hcl)
    exact disjoint_left.mpr fun v hv => (mem_sdiff.mp (hCX hv : v ∈ X)).2
  obtain ⟨P,hP,hpx,hmaxP,hsize,hweight⟩ := maximal_triangles_weight hE hL bare X h4
  have sep : Disjoint X D := disjoint_left.mpr (fun _ hv => (mem_sdiff.mp hv).2)
  have charge := four_peel hE hL bare X B hd sep (fun A hA => hB hA)
  have hx : X ∪ B.biUnion id = univ := sdiff_union_of_subset (subset_univ D)
  rw [hx,card_univ] at charge
  refine ⟨B,hB,hd,P,hP,hpx,by change X.card+4*B.card=n; omega,hsize,?_,by
    change 4*weight E L univ + 2*X.card*P.card ≤ 3*n^2 + 8*n*B.card + 3*P.card^2
    change 4*weight E L univ+3*X.card^2 ≤ 4*weight E L X+3*n^2+8*n*B.card at charge
    omega⟩
  let U := D ∪ P.biUnion id
  have hUcard : U.card ≤ 4*B.card+3*P.card := by
    have pc := card_vertices hP (fun T hT => (SimpleGraph.mem_cliqueFinset_iff.mp (hpx T hT).1).2)
    have h := card_union_le D (P.biUnion id)
    change (P.biUnion id).card = P.card*3 at pc
    change U.card ≤ _ at h
    omega
  obtain ⟨F,hF,hcl,hpair⟩ := triples_of_packing hQ
  have hcard : ∀ T ∈ F, T.card = 3 :=
    fun T hT => (SimpleGraph.mem_cliqueFinset_iff.mp (hcl hT)).2
  have hempty : outside F id U = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro T hT
    obtain ⟨ht,hdis⟩ := mem_filter.mp hT
    have hsub : T ⊆ X := fun v hv => mem_sdiff.mpr
      ⟨mem_univ _,fun hD => disjoint_left.mp hdis hv (mem_union_left _ hD)⟩
    exact hmaxP T (hcl ht) hsub (hdis.mono_right subset_union_right)
  have count := card_outside F id U (n/2) (fun v _ => by
    have h := triple_incidence F v hcard hpair
    change 2*(F.filter fun T => v ∈ T).card ≤ n at h
    change (F.filter fun T => v ∈ T).card ≤ n/2
    omega)
  rw [hempty,card_empty,zero_add,hF] at count
  calc
    2*Q.card ≤ 2*(U.card*(n/2)) := Nat.mul_le_mul_left _ count
    _ = (2*(n/2))*U.card := by ring
    _ ≤ n*U.card := Nat.mul_le_mul_right _ (by omega)
    _ ≤ _ := Nat.mul_le_mul_left _ hUcard

/-- Real lower bounds on the second family can be substituted before
integer rounding. This preserves the sharp coefficient of the quadratic saving. -/
theorem lower_triangle_quota {n m b q t W : ℝ} (hqt : t ≤ q) (hqm : 3*q ≤ m)
    (hb : 4*W + 2*m*q ≤ 3*n^2 + 8*n*b + 3*q^2) :
    4*W + t*(2*m-3*t) ≤ 3*n^2 + 8*n*b := by
  have h := mul_nonneg (sub_nonneg.mpr hqt) (show 0 ≤ 2*m-3*q-3*t by linarith)
  nlinarith only [hb,h]

/-- Force a family of fours using a real target for the size of each
peel. The two scalar tests are the packing constraint and the weighted
Mantel contradiction evaluated at those targets. -/
theorem sharp_extract {E L : Finset (Sym2 V)} (hE : E ⊆ cliqueEdges)
    (hL : L ⊆ E) (bare : ∀ A, IsPureTriangle E A → Disjoint A L)
    {Q : Finset (Finset (Sym2 V))} (hQ : PurePacking E Q)
    {b t : ℝ} (ht : 0 ≤ t) (hn : 0 < Fintype.card V)
    (reserve : (Fintype.card V : ℝ)*(4*b+3*t) ≤ 2*(Q.card : ℝ))
    (mass : 3*(Fintype.card V : ℝ)^2+8*(Fintype.card V : ℝ)*b <
      4*(weight E L univ : ℝ)+t*(2*((Fintype.card V : ℝ)-4*b)-3*t)) :
    ∃ B ⊆ (graph E).cliqueFinset 4, (↑B : Set (Finset V)).PairwiseDisjoint id ∧
      b ≤ (B.card : ℝ) := by
  obtain ⟨B,hB,hs,P,_,_,xsize,psize,pcount,pweight⟩ := successive_peels hE hL bare hQ
  refine ⟨B,hB,hs,?_⟩
  let X := (univ : Finset V) \ B.biUnion id
  let n : ℝ := Fintype.card V
  have hp : 0 < n := by dsimp only [n]; exact_mod_cast hn
  have x : (X.card : ℝ)+4*(B.card : ℝ) = n := by dsimp only [n,X]; exact_mod_cast xsize
  have p : 3*(P.card : ℝ) ≤ (X.card : ℝ) := by exact_mod_cast psize
  have cnt : 2*(Q.card : ℝ) ≤ n*(4*(B.card : ℝ)+3*(P.card : ℝ)) := by dsimp only [n]; exact_mod_cast pcount
  have wt : 4*(weight E L univ : ℝ)+2*(X.card : ℝ)*(P.card : ℝ) ≤
      3*n^2+8*n*(B.card : ℝ)+3*(P.card : ℝ)^2 := by dsimp only [n,X]; exact_mod_cast pweight
  change n*(4*b+3*t) ≤ _ at reserve
  change 3*n^2+8*n*b < 4*(weight E L univ : ℝ)+t*(2*(n-4*b)-3*t) at mass
  by_contra! small
  have qq : t ≤ (P.card : ℝ) := by
    have h := (le_of_mul_le_mul_left (reserve.trans cnt) hp)
    linarith
  have py := lower_triangle_quota qq p wt
  have xlow : n-4*b ≤ (X.card : ℝ) := by linarith
  nlinarith only [py,mass,mul_le_mul_of_nonneg_left xlow ht,
    mul_le_mul_of_nonneg_left small.le hp.le]

/-- Each reservation of a bare edge charges at most n marked edges meeting
its endpoints, since these endpoints have disjoint neighbourhoods. -/
theorem bare_matching_outside {E L : Finset (Sym2 V)} (hE : E ⊆ cliqueEdges)
    (hL : L ⊆ E) (bare : ∀ A, IsPureTriangle E A → Disjoint A L)
    (D : Finset V) :
    ∃ S ⊆ L, (↑S : Set (Sym2 V)).PairwiseDisjoint Sym2.toFinset ∧
      (∀ e ∈ S, Disjoint e.toFinset D) ∧
      L.card ≤ Fintype.card V * (S.card + D.card) := by
  classical
  let G := graph E
  let close (e : Sym2 V) := L.filter fun u => ¬ Disjoint u.toFinset e.toFinset
  have cap (e) (he : e ∈ L) : (close e).card ≤ Fintype.card V := by
    induction e using Sym2.inductionOn with
    | _ a b =>
      have hb := bare_of_disjoint_triangles hE hL bare he
      have da : Disjoint (G.neighborFinset a) (G.neighborFinset b) := by
        simp only [SimpleGraph.neighborFinset_eq_filter]
        exact BlockSavings.disjoint_links G univ hb
      have inc : close s(a,b) ⊆ G.incidenceFinset a ∪ G.incidenceFinset b := by
        intro u hu
        obtain ⟨huL,huab⟩ := mem_filter.mp hu
        obtain ⟨v,hvu,hv⟩ := not_disjoint_iff.mp huab
        have eg : u ∈ G.edgeSet := by
          apply SimpleGraph.mem_edgeFinset.mp
          rw [show G.edgeFinset = E from edgeFinset_eq hE]
          exact hL huL
        have incv : u ∈ G.incidenceFinset v := SimpleGraph.mem_incidenceFinset.mpr
          ⟨eg, Sym2.mem_toFinset.mp hvu⟩
        rcases Sym2.mem_iff.mp (Sym2.mem_toFinset.mp hv) with rfl | rfl
        · exact mem_union_left _ incv
        · exact mem_union_right _ incv
      have dd := card_le_univ (G.neighborFinset a ∪ G.neighborFinset b)
      rw [card_union_of_disjoint da] at dd
      exact (card_le_card inc).trans ((card_union_le _ _).trans (by
        simpa only [SimpleGraph.card_incidenceFinset_eq_degree,
          SimpleGraph.card_neighborFinset_eq_degree] using dd))
  obtain ⟨P,hP,hs,hmax⟩ := maximal_family L Sym2.toFinset (fun e _ => by
    induction e using Sym2.inductionOn with | _ a b => exact ⟨a,by simp⟩)
  have cover : L ⊆ P.biUnion close := by
    intro e he
    obtain ⟨v,hv,hvP⟩ := not_disjoint_iff.mp (hmax e he)
    obtain ⟨p,hp,hvp⟩ := mem_biUnion.mp hvP
    exact mem_biUnion.mpr ⟨p,hp,mem_filter.mpr ⟨he,not_disjoint_iff.mpr ⟨v,hv,hvp⟩⟩⟩
  have count := (card_le_card cover).trans
    (card_biUnion_le_card_mul P close (Fintype.card V) (fun p hp => cap p (hP hp)))
  obtain ⟨hs',hcnt⟩ := disjoint_outside hs D
  refine ⟨outside P Sym2.toFinset D,(filter_subset _ _).trans hP,hs',
    fun e he => (mem_filter.mp he).2,?_⟩
  exact count.trans ((Nat.mul_comm _ _).le.trans (Nat.mul_le_mul_left _ hcnt))

#print axioms successive_peels
#print axioms lower_triangle_quota
#print axioms sharp_extract
#print axioms bare_matching_outside

end TuzaSplit.WeightedCore
