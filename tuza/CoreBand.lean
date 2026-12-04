module

public import DenseCore
public import CoreCutBudget
public import LargeCliqueBands

@[expose] public section


namespace TuzaSplit.CoreBand

open Finset SimpleGraph TuzaSplit.SplitResidual TuzaSplit.PackingLeave TuzaSplit.ResidualGraph
open TuzaSplit.DenseCore TuzaSplit.DenseBipartiteLeave TuzaSplit.CoreExchange TuzaSplit.CoreCutBudget
open scoped Sym2

universe u v

variable {V : Type u} [DecidableEq V] [Fintype V]

theorem two_clique_edges (hn : 0 < Fintype.card V) :
    2*(cliqueEdges : Finset (Sym2 V)).card + Fintype.card V = (Fintype.card V)^2 := by
  let n := Fintype.card V
  rw [card_cliqueEdges]
  change 2*n.choose 2 + n = n^2
  rw [Nat.choose_two_right, Nat.mul_div_cancel' (even_iff_two_dvd.mp (Nat.even_mul_pred_self n))]
  have he := congrArg (n * ·) (Nat.sub_add_cancel hn)
  simp only [Nat.mul_add,Nat.mul_one,pow_two] at *
  omega

set_option maxHeartbeats 800000 in
/-- The core of the leave pays all exceptional vertices in the
subquadratic residual band. -/
theorem core_residual_band {E : Finset (Sym2 V)} (hE : E ⊆ cliqueEdges)
    {Q : Finset (Finset (Sym2 V))} (hq : PurePacking E Q)
    (hm : ∀ Z, PurePacking E Z → Z.card ≤ Q.card)
    (hn : 100 ≤ Fintype.card V)
    (hmed : Fintype.card V ≤ 16*Q.card)
    (hsmall : 1000000*Q.card ≤ (Fintype.card V)^2)
    (hd : (cliqueEdges : Finset (Sym2 V)).card + 2*Q.card + 1 ≤ 2*E.card) :
    ∃ cut, (internal E cut).card ≤ 2*Q.card := by
  classical
  let F := leave E Q
  let G := graph F
  let n := Fintype.card V
  let r := Q.card
  let D := deficit G
  have hF : F ⊆ cliqueEdges := sdiff_subset.trans hE
  have hg : G.CliqueFree 3 := by
    intro t ht
    exact no_triangle_in_leave hq hm
      (triangle_of_clique F (mem_cliqueFinset_iff.mpr ht))
  have hq' : F.card+3*r = E.card := card_leave hq
  have hcl : 2*(cliqueEdges : Finset (Sym2 V)).card + n = n^2 :=
    two_clique_edges (show 0 < Fintype.card V by omega)
  change n ≤ 16*r at hmed
  have hdense : n^2 ≤ 4*F.card+24*r := by omega
  have he : G.edgeFinset = F := edgeFinset_eq hF
  have hD : D ≤ 24*(r : ℤ) := by
    have h : (n : ℤ)^2 ≤ 4*(G.edgeFinset.card : ℤ)+24*(r : ℤ) := by
      rw [he]
      exact_mod_cast hdense
    change deficit G ≤ _
    unfold deficit
    simp only [edgeFinset_card, ←Nat.card_eq_fintype_card] at h ⊢
    have hn' : Nat.card V = n := Nat.card_eq_fintype_card
    rw [hn']
    omega
  have hDn : 1000*D ≤ (n : ℤ)^2 := by
    have h : 1000000*(r : ℤ) ≤ (n : ℤ)^2 := by exact_mod_cast hsmall
    omega
  obtain ⟨U,inst,f,hc⟩ := core_exists G hg hn hDn
  let _ : Fintype U := inst
  let K := G.comap f
  obtain ⟨hA,cut,hcut,hcentres⟩ := core_has_structure G f n D hn hDn hg hc
  let L := (side cut false).map f
  let R := (side cut true).map f
  let X := (univ : Finset V) \ (L ∪ R)
  have side_mem {u : U} {b : Bool} : u ∈ side cut b ↔ cut u = b := by simp [side]
  have disj : Disjoint L R := by
    apply Finset.disjoint_left.mpr
    intro a ha hb
    obtain ⟨x,hx,rfl⟩ := mem_map.mp ha
    obtain ⟨y,hy,hf⟩ := mem_map.mp hb
    obtain rfl := f.injective hf
    have h := (side_mem.mp hx).symm.trans (side_mem.mp hy)
    contradiction
  have adj_iff {x y : U} : s(f x,f y) ∈ F ↔ s(x,y) ∈ K.edgeFinset := by
    rw [mem_edgeFinset]
    change s(f x,f y) ∈ F ↔ s(f x,f y) ∈ F ∧ f x ≠ f y
    exact ⟨fun h => ⟨h,Sym2.mk_isDiag_iff.not.mp (mem_filter.mp (hF h)).2⟩,And.left⟩
  have split (b : Bool) : CommonCentres F ((side cut b).map f) ((side cut (!b)).map f) := by
    intro a ha b' hb hne S hS
    obtain ⟨u,hu,rfl⟩ := mem_map.mp ha
    obtain ⟨v,hv,rfl⟩ := mem_map.mp hb
    let B := (univ : Finset U).filter fun x => f x ∈ S
    have hb' : B.card ≤ 2 := by
      have him : B.map f ⊆ S := by
        intro w hw
        obtain ⟨x,hx,rfl⟩ := mem_map.mp hw
        exact (mem_filter.mp hx).2
      have hle := (card_le_card him).trans hS
      rwa [card_map] at hle
    obtain ⟨x,hx,hxc,hux,hvx⟩ := hcentres u v ((side_mem.mp hu).trans (side_mem.mp hv).symm) B hb'
    refine ⟨f x,mem_map_of_mem f (side_mem.mpr ?_),?_,?_,?_⟩
    · rw [side_mem.mp hu] at hxc
      exact Bool.eq_not_of_ne hxc
    · exact fun h => hx (mem_filter.mpr ⟨mem_univ _,h⟩)
    · exact adj_iff.mpr (mem_edgeFinset.mpr hux)
    · exact adj_iff.mpr (mem_edgeFinset.mpr hvx)
  have independent (b : Bool) : ∀ x ∈ (side cut b).map f,
      ∀ y ∈ (side cut b).map f, s(x,y) ∉ F := by
    intro a ha b' hb hab
    obtain ⟨x,hx,rfl⟩ := mem_map.mp ha
    obtain ⟨y,hy,rfl⟩ := mem_map.mp hb
    exact hcut (mem_edgeFinset.mp (adj_iff.mp hab)) ((side_mem.mp hx).trans (side_mem.mp hy).symm)
  obtain ⟨c,hc'⟩ := core_cut hE hq hm L R disj (independent false) (independent true)
    (split false) (split true)
  have hcardX : X.card+Fintype.card U=n := by
    have hun : (L ∪ R).card = Fintype.card U := by
      rw [card_union_of_disjoint disj]
      simp only [L,R,card_map]
      exact card_side_sum cut false
    have hc := card_sdiff_add_card_eq_card (subset_univ (L ∪ R))
    simpa [X,hun,n] using hc
  have haN : (n : ℤ)*(X.card : ℤ) ≤ 240*(r : ℤ) := by
    have h := congrArg (fun x : ℤ => (n : ℤ)*x)
      (show (X.card : ℤ)+(Fintype.card U : ℤ)=(n : ℤ) by exact_mod_cast hcardX)
    nlinarith
  have hholes : (crossHoles F L R).card = (holes K.edgeFinset cut false).card := by
    let fp : U × U ↪ V × V := f.prodMap f
    have heq : (holes K.edgeFinset cut false).map fp = crossHoles F L R := by
      ext p
      constructor
      · intro hp
        obtain ⟨⟨x,y⟩,hxy,rfl⟩ := mem_map.mp hp
        obtain ⟨hs,hno⟩ := mem_filter.mp hxy
        obtain ⟨hx,hy⟩ := mem_rectangle.mp hs
        exact mem_filter.mpr ⟨mem_product.mpr
          ⟨mem_map_of_mem f (side_mem.mpr hx),mem_map_of_mem f (side_mem.mpr hy)⟩,
          fun h => hno (adj_iff.mp h)⟩
      · rintro h
        rcases p with ⟨a,b⟩
        obtain ⟨hp,hno⟩ := mem_filter.mp h
        obtain ⟨ha,hb⟩ := mem_product.mp hp
        obtain ⟨x,hx,rfl⟩ := mem_map.mp ha
        obtain ⟨y,hy,rfl⟩ := mem_map.mp hb
        exact mem_map.mpr ⟨(x,y),mem_filter.mpr
          ⟨mem_rectangle.mpr ⟨side_mem.mp hx,side_mem.mp hy⟩,fun h => hno (adj_iff.mpr h)⟩,rfl⟩
    rw [←heq,card_map]
  have hhole : 4*((crossHoles F L R).card : ℤ) ≤ D := by
    rw [hholes]
    have hK : deficit K ≤ D := by
      unfold CoreCondition at hc
      obtain ⟨hh,_,hb⟩ := hc
      have ha : (Fintype.card U : ℤ) ≤ n := by exact_mod_cast hh
      change 10*deficit K + (n : ℤ)*((n : ℤ)-Fintype.card U) ≤ 10*D at hb
      linarith [mul_nonneg (Nat.cast_nonneg n : (0 : ℤ) ≤ n) (sub_nonneg.mpr ha)]
    have h := card_holes K.edgeFinset cut false
      (TuzaSplit.TriangleFreeBipartite.internal_empty K cut hcut)
    have h' : ((holes K.edgeFinset cut false).card : ℤ)+K.edgeFinset.card =
        ((side cut false).card : ℤ)*(side cut true).card := by exact_mod_cast h
    have hs : ((side cut false).card : ℤ)+(side cut true).card = Fintype.card U := by
      exact_mod_cast (card_side_sum cut false)
    have hin : 4*((side cut false).card : ℤ)*(side cut true).card ≤ (Fintype.card U : ℤ)^2 := by
      rw [←hs]
      nlinarith [sq_nonneg (((side cut false).card : ℤ)-(side cut true).card)]
    unfold deficit at hK
    simp only [edgeFinset_card, ←Nat.card_eq_fintype_card] at h' hK hin ⊢
    linarith
  let u := (crossHoles F L R).card
  have hu : (u.sqrt : ℝ)^2 ≤ 6*(r : ℝ) := by
    have hx : (u : ℤ) ≤ 6*(r : ℤ) := by omega
    have hy : u ≤ 6*r := by exact_mod_cast hx
    have hz := (Nat.sqrt_le' u).trans hy
    exact_mod_cast hz
  have hcutN : (X.card : ℝ)*(u.sqrt : ℝ)+(X.card : ℝ)^2 ≤ (r : ℝ) := core_charge
    (n : ℝ) (r : ℝ) (X.card : ℝ) (u.sqrt : ℝ)
    (by exact_mod_cast (show 0 < n by omega)) (Nat.cast_nonneg _)
    (by exact_mod_cast hsmall) (by exact_mod_cast haN) hu
  have hcN : X.card*u.sqrt + X.card^2 ≤ r := by exact_mod_cast hcutN
  change (internal E c).card ≤ r+X.card*u.sqrt+X.card^2 at hc'
  exact ⟨c,by omega⟩

theorem low_residual_band (hn : 100 ≤ Fintype.card V) :
    TuzaSplit.LargeCliqueBands.ResidualBand (fun n r => 1000000*r ≤ n^2) V := by
  intro E hE Q hQ hm hd hr
  by_cases hs : 16*Q.card ≤ Fintype.card V
  · obtain ⟨c,hc⟩ := TuzaSplit.TriangleFreeBipartite.linear_residual_band hE hQ hm
      (by omega) hs hd
    exact ⟨c,by omega⟩
  · exact core_residual_band hE hQ hm hn (by omega) hr hd

/-- The remaining hypothesis for the large-clique theorem is the high band. -/
theorem sufficiently_large_of_high_band
    (high : ∃ H : ℕ, ∀ (K : Type u) [DecidableEq K] [Fintype K], H ≤ Fintype.card K →
      TuzaSplit.LargeCliqueBands.ResidualBand (fun n r => n^2 ≤ 1000000*r) K) :
    ∃ n₀ : ℕ, ∀ (K : Type u) (I : Type v) [DecidableEq K] [DecidableEq I]
      [Fintype K] [Fintype I], n₀ ≤ Fintype.card K → ∀ N : I → Finset K,
        ∃ P C, Packing N P ∧ Covers N C ∧ C.card ≤ 2*P.card := by
  apply TuzaSplit.LargeCliqueBands.sufficiently_large_of_bands 1000000 ?_ high
  exact ⟨100,fun _ _ _ hn => low_residual_band hn⟩

#print axioms low_residual_band
#print axioms sufficiently_large_of_high_band

end TuzaSplit.CoreBand
