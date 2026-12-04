module

public import WeightedCore

@[expose] public section


namespace TuzaSplit.K4Extraction

open Finset TuzaSplit.SplitResidual TuzaSplit.ResidualGraph
open TuzaSplit.WeightedCore TuzaSplit.VertexReservations

private theorem impossible_small_reserve (n m d p w z : ℝ) (hn : 0 < n) (hd : 0 ≤ d)
    (hp : 0 ≤ p) (hpart : m+d = n) (hsmall : 64000000*d < n)
    (htri : n^2 ≤ 1000000*n*(d+3*p)) (hsize : 3*p ≤ m)
    (hmass : 3*n^2 ≤ 4*w+n^2/100000000) (hcost : w ≤ z+3*d*n)
    (hpeel : 4*z+2*m*p ≤ 3*m^2+3*p^2) : False := by
  have hcover : n ≤ 1000000*(d+3*p) := by
    by_contra! h
    nlinarith only [htri,mul_pos hn (sub_pos.mpr h)]
  have hp' : n/4000000 ≤ p := by linarith
  have hm : 9*n/10 ≤ m := by linarith
  have hm' : m ≤ n := by linarith
  have hprod : (9/40000000)*n^2 ≤ m*p := by
    nlinarith only [mul_nonneg hp (sub_nonneg.mpr hm),
      mul_nonneg hn.le (sub_nonneg.mpr hp')]
  have hcap : m*p ≤ 2*m*p-3*p^2 := by nlinarith only [mul_nonneg hp (sub_nonneg.mpr hsize)]
  have hdiff : m^2 ≤ n^2 := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr hm') (show 0 ≤ n+m by linarith)]
  have hdel : 64000000*d*n ≤ n^2 := by nlinarith only [mul_le_mul_of_nonneg_right hsmall.le hn.le]
  nlinarith only [hmass,hcost,hpeel,hprod,hcap,hdiff,hdel,sq_pos_of_pos hn]

variable {V : Type*} [DecidableEq V] [Fintype V]

/-- Near-extremal weight and a quadratic edge packing force a linear
family of vertex-disjoint copies of K4 in the same marked graph. -/
theorem extract {E L : Finset (Sym2 V)} (hE : E ⊆ cliqueEdges) (hL : L ⊆ E)
    (hfree : ∀ A, IsPureTriangle E A → Disjoint A L)
    {Q : Finset (Finset (Sym2 V))} (hQ : PurePacking E Q)
    (hn : 0 < Fintype.card V)
    (htri : (Fintype.card V)^2 ≤ 2000000*Q.card)
    (hmass : 100000000*(3*(Fintype.card V)^2) ≤
      100000000*(4*weight E L (univ : Finset V))+(Fintype.card V)^2) :
    ∃ B ⊆ (graph E).cliqueFinset 4, (↑B : Set (Finset V)).PairwiseDisjoint id ∧
      Fintype.card V ≤ 256000000*B.card := by
  let n := Fintype.card V
  let A := (graph E).cliqueFinset 4
  have h4 : ∀ C ∈ A, C.card = 4 := fun _ hC => (SimpleGraph.mem_cliqueFinset_iff.mp hC).2
  obtain ⟨B,hB,hsep,hmax⟩ := maximal_family A id (fun C hC =>
    card_pos.mp (show 0 < C.card by rw [h4 C hC]; decide))
  refine ⟨B,hB,hsep,?_⟩
  by_contra! hsmall
  let D := B.biUnion id
  let X := (univ : Finset V) \ D
  have hd : D.card = B.card*4 := card_vertices hsep (fun C hC => h4 C (hB hC))
  have hx : X.card+D.card = n := card_sdiff_add_card_eq_card (subset_univ D)
  have hx' : (X.card : ℝ)+(D.card : ℝ) = (n : ℝ) := by exact_mod_cast hx
  have hdsmall : 64000000*D.card < n := by
    change 256000000*B.card < n at hsmall
    omega
  have hX : (graph E).CliqueFreeOn (↑X : Set V) 4 := by
    intro C hCX hcl
    refine hmax C (SimpleGraph.mem_cliqueFinset_iff.mpr hcl) (disjoint_left.mpr ?_)
    intro x hx hD
    exact (mem_sdiff.mp (hCX hx : x ∈ X)).2 hD
  obtain ⟨P,hPd,hP,hPmax,hPsize,hPmass⟩ := maximal_triangles_weight hE hL hfree X hX
  let U := D ∪ P.biUnion id
  have hucard : U.card ≤ D.card+3*P.card := by
    have hp := card_vertices hPd
      (fun T hT => (SimpleGraph.mem_cliqueFinset_iff.mp (hP T hT).1).2)
    change (P.biUnion id).card = P.card*3 at hp
    have hu := card_union_le D (P.biUnion id)
    change U.card ≤ _ at hu
    omega
  obtain ⟨F,hF,hcl,hedge⟩ := triples_of_packing hQ
  have hcard : ∀ T ∈ F, T.card = 3 :=
    fun _ hT => (SimpleGraph.mem_cliqueFinset_iff.mp (hcl hT)).2
  have hU : outside F id U = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro T hT
    obtain ⟨hTF,hdis⟩ := mem_filter.mp hT
    have hsub : T ⊆ X := by
      intro v hv
      exact mem_sdiff.mpr ⟨mem_univ _,fun hD => disjoint_left.mp hdis hv (mem_union_left _ hD)⟩
    exact hPmax T (hcl hTF) hsub (hdis.mono_right subset_union_right)
  have hcount := card_outside F id U (n/2) (fun v _ => by
    have h := triple_incidence F v hcard hedge
    change 2*(F.filter fun T => v ∈ T).card ≤ n at h
    change (F.filter fun T => v ∈ T).card ≤ n/2
    omega)
  rw [hU,card_empty,zero_add,hF] at hcount
  have hmul : 2*Q.card ≤ n*(D.card+3*P.card) := by
    calc
      _ ≤ 2*(U.card*(n/2)) := Nat.mul_le_mul_left 2 hcount
      _ = (2*(n/2))*U.card := by ring
      _ ≤ n*U.card := Nat.mul_le_mul_right _ (by omega)
      _ ≤ _ := Nat.mul_le_mul_left _ hucard
  have htri' : (n : ℝ)^2 ≤ 1000000*(n : ℝ)*((D.card : ℝ)+3*(P.card : ℝ)) := by
    have ht : (n : ℝ)^2 ≤ 2000000*(Q.card : ℝ) := by exact_mod_cast htri
    have h : 2*(Q.card : ℝ) ≤ (n : ℝ)*((D.card : ℝ)+3*(P.card : ℝ)) := by exact_mod_cast hmul
    linarith only [ht,h]
  have hd' := weight_delete hE hL (univ : Finset V) D
  have hweight : (weight E L (univ : Finset V) : ℝ) ≤
      (weight E L X : ℝ)+3*(D.card : ℝ)*(n : ℝ) := by exact_mod_cast hd'
  have hmass' : 3*(n : ℝ)^2 ≤ 4*(weight E L (univ : Finset V) : ℝ)+(n : ℝ)^2/100000000 := by
    have h : 100000000*(3*(n : ℝ)^2) ≤
        100000000*(4*(weight E L (univ : Finset V) : ℝ))+(n : ℝ)^2 := by exact_mod_cast hmass
    linarith only [h]
  exact impossible_small_reserve _ _ _ _ _ _ (by exact_mod_cast hn)
    (Nat.cast_nonneg _) (Nat.cast_nonneg _) hx' (by exact_mod_cast hdsmall)
    htri' (by exact_mod_cast hPsize) hmass' hweight (by exact_mod_cast hPmass)

#print axioms extract

end TuzaSplit.K4Extraction
