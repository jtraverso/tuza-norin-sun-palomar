module

public import ExplicitBoundBlockCuts
public import ExplicitBoundCyclic
public import ExplicitBoundExtension
public import ExplicitBoundTransfer
public import ExplicitBoundWindow
public import HalfCut
public import Mathlib.Data.Nat.Choose.Cast

public section

namespace TuzaSplit.ExplicitBound

open Finset SplitResidual ResidualGraph
open scoped Sym2

/-- The packing density of a residual graph at the order of its vertex type. -/
noncomputable def packingDensity {K : Type} [Fintype K]
    (Q : Finset (Finset (Sym2 K))) : ℝ :=
  (Q.card : ℝ) / (Fintype.card K : ℝ)^2

/-- The edge excess over the reference density used in the final window. -/
noncomputable def finalExcess {K : Type} [Fintype K]
    (E : Finset (Sym2 K)) (Q : Finset (Finset (Sym2 K))) : ℝ :=
  ((E.card : ℝ) - Q.card) / (Fintype.card K : ℝ)^2 - 1655/6624

/-- The cut contribution in (4). Once the path and matching blocks
exhibit `F`, their crossing edges enter the density budget one for one. -/
theorem residual_failure_edges_with_blocks {K B : Type}
    [DecidableEq K] [Fintype K] [DecidableEq B] [Fintype B]
    {E F : Finset (Sym2 K)} {Q : Finset (Finset (Sym2 K))}
    (failure : ResidualFailure E Q) (hF : F ⊆ E) (block : K → B) (colour : K → Bool)
    (forced : ∀ a b, s(a,b) ∈ F → block a = block b ∧ colour a ≠ colour b)
    (cross : ∀ a b, s(a,b) ∈ E → s(a,b) ∉ F → block a ≠ block b) :
    4 * Q.card + 2 + F.card ≤ E.card := by
  obtain ⟨cut, hcut⟩ := TuzaSplit.HalfCut.half_cut_with_blocks E F hF block colour forced cross
  have hbad := failure.2.2.2.2 cut
  omega

/-- The failure inequalities and the independent extension give the parameter
domain (3) directly on the physical residual graph. -/
theorem residual_failure_final_domain {K : Type} [DecidableEq K] [Fintype K]
    {E : Finset (Sym2 K)} {Q : Finset (Finset (Sym2 K))}
    (hn : 1656 ≤ Fintype.card K) (failure : ResidualFailure E Q)
    (next : ResidualCut (Option K)) :
    E.card ≥ 4 * Q.card + 2 ∧
      max 0 (3 * packingDensity Q - 1655/6624) ≤ finalExcess E Q ∧
      finalExcess E Q ≤ 1/3312 ∧
      2 * (E.card : ℝ) / (Fintype.card K : ℝ)^2 =
        2 * (1655/6624 + packingDensity Q + finalExcess E Q) := by
  classical
  obtain ⟨cut, hcut⟩ := TuzaSplit.HalfCut.half_cut E failure.1
  have hbad := failure.2.2.2.2 cut
  have he : 4 * Q.card + 2 ≤ E.card := by omega
  have hl := failure.2.2.2.1
  rw [ResidualGraph.card_cliqueEdges] at hl
  have hu := independent_extension_excess (A := ∅) failure (by simp) next
  simp only [card_empty, add_zero] at hu
  let n : ℝ := Fintype.card K
  let r : ℝ := Q.card
  let e : ℝ := E.card
  have hn' : (1656 : ℝ) ≤ n := by dsimp [n]; exact_mod_cast hn
  have hpos : 0 < n := by linarith
  have hden : 0 < n^2 := pow_pos hpos 2
  have hed : 4*r + 2 ≤ e := by dsimp [r, e]; exact_mod_cast he
  have hlo : (n*(n-1))/2 + 2*r + 1 ≤ 2*e := by
    have h : ((Fintype.card K).choose 2 : ℝ) + 2*r + 1 ≤ 2*e := by
      dsimp [r, e]
      exact_mod_cast hl
    simpa only [Nat.cast_choose_two, n] using h
  have hhi : 2*e ≤ (n+1)*n/2 + 2*r := by
    have h : 2*e ≤ ((Fintype.card K + 1).choose 2 : ℝ) + 2*r := by
      dsimp [r, e]
      exact_mod_cast hu
    rw [Nat.cast_choose_two, Nat.cast_add, Nat.cast_one, add_sub_cancel_right] at h
    exact h
  have hnrec : 1/(4*n) ≤ (1/6624 : ℝ) := by
    apply div_le_div_of_nonneg_left (by norm_num) (by positivity : (0 : ℝ) < 6624)
    linarith
  have hleftEq : (1/4-1/(4*n))*n^2 = n*(n-1)/4 := by field_simp
  have hrightEq : (1/4+1/(4*n))*n^2 = (n+1)*n/4 := by field_simp
  have hleft : 1/4-1/(4*n) ≤ (e-r)/n^2 := by
    apply (le_div_iff₀ hden).2
    rw [hleftEq]
    linarith only [hlo]
  have hright : (e-r)/n^2 ≤ 1/4+1/(4*n) := by
    apply (div_le_iff₀ hden).2
    rw [hrightEq]
    linarith only [hhi]
  refine ⟨he, ?_, ?_, ?_⟩
  · change max 0 (3*(r/n^2)-1655/6624) ≤ (e-r)/n^2-1655/6624
    apply max_le
    · linarith only [hleft, hnrec]
    · have hratio : (3*r)/n^2 ≤ (e-r)/n^2 :=
        div_le_div_of_nonneg_right (by linarith only [hed]) hden.le
      rw [mul_div_assoc] at hratio
      exact sub_le_sub_right hratio _
  · change (e-r)/n^2-1655/6624 ≤ 1/3312
    linarith only [hright, hnrec]
  · change 2*e/n^2 = 2*(1655/6624 + r/n^2 + ((e-r)/n^2-1655/6624))
    ring

/-- Close the upper-density frontier for every residual failure in the final
window, using only the next-order residual theorem. -/
theorem residual_failure_packing_frontier {K : Type} [DecidableEq K] [Fintype K]
    {E : Finset (Sym2 K)} {Q : Finset (Finset (Sym2 K))}
    (hl : 1656 ≤ Fintype.card K) (hu : Fintype.card K ≤ 1663)
    (failure : ResidualFailure E Q) (next : ResidualCut (Option K)) :
    packingDensity Q ≤ 114743/1377800 := by
  classical
  have hcopy := failure
  obtain ⟨hE,_,hmax,hcount,hbad⟩ := hcopy
  obtain ⟨P,hpaths,hP,_,hfree⟩ := induced_path_remainder (graph E)
  let R : Finset K := univ \ P.biUnion id
  obtain ⟨C,hR,hdis,hcomplete,hclasses,hCS,hrest,A,hAC,hA⟩ :=
    remainder_cyclic_clique_system R hfree hmax
  obtain ⟨M,hMC,hM,hmembers⟩ := pairs_in_clique_family C hdis hcomplete
  have hsep S (hS : S ∈ P) T (hT : T ∈ M) : Disjoint S T := by
    apply Finset.disjoint_left.mpr
    intro v hs ht
    have hv := (hmembers T hT).1 ht
    rw [hR] at hv
    exact (mem_sdiff.mp hv).2 (mem_biUnion.mpr ⟨S,hS,hs⟩)
  obtain ⟨cut,hcut⟩ := cut_of_paths_and_pairs hE P M hP hM hsep hpaths
    (fun S hS => (hmembers S hS).2)
  have hcutBudget : 4*Q.card + 2 + 2*P.card + M.card ≤ E.card := by
    have h := hbad cut
    omega
  let indep (S : Finset K) := ∀ a ∈ S, ∀ b ∈ S, s(a,b) ∉ E
  have hIndA : indep A := by
    intro a ha b hb he
    exact hA a ha b hb ⟨he,Sym2.mk_isDiag_iff.not.mp ((mem_filter.mp (hE he)).2)⟩
  obtain ⟨v⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card K by omega)
  have hsingle : indep {v} := by
    intro a ha b hb he
    have hab := (mem_singleton.mp ha).trans (mem_singleton.mp hb).symm
    exact (Sym2.mk_isDiag_iff.not.mp ((mem_filter.mp (hE he)).2)) hab
  obtain ⟨I,hI,hImax⟩ := exists_max_image (univ.filter indep) card
    ⟨{v},mem_filter.mpr ⟨mem_univ _,hsingle⟩⟩
  have hIpos : 1 ≤ I.card := by simpa using hImax {v} (mem_filter.mpr ⟨mem_univ _,hsingle⟩)
  have hIC : C.card ≤ I.card := hAC ▸ hImax A (mem_filter.mpr ⟨mem_univ _,hIndA⟩)
  have hcliques : R.card + C.card ≤ 2*(I.card + M.card) := by
    rw [hMC, ← hR, card_biUnion hdis]
    exact clique_pair_budget C I.card hIC
  have hex := independent_extension_excess failure (mem_filter.mp hI).2 next
  rw [Nat.choose_two_right,Nat.add_sub_cancel,Nat.mul_comm (Fintype.card K+1)] at hex
  rw [card_cliqueEdges] at hcount
  have hr := density_frontier_of_induced_paths hE hl hu hpaths hP hcutBudget
    (by omega) (by omega) (by omega) hclasses hcliques hCS hrest
  have hcast : 1377800 * (Q.card : ℝ) ≤ 114743 * (Fintype.card K : ℝ) * Fintype.card K := by
    exact_mod_cast hr
  have hn : 0 < (Fintype.card K : ℝ) := by exact_mod_cast (show 0 < Fintype.card K by omega)
  apply (div_le_iff₀ (pow_pos hn 2)).2
  linarith only [hcast, show (114743/1377800 : ℝ)*(Fintype.card K : ℝ)^2 =
    114743*(Fintype.card K : ℝ)*Fintype.card K/1377800 by ring]

/-- One descending step in the final window. The separately stated premises
are the inherited low band, the packing-density frontier, and the five
certificate exclusions. -/
theorem residual_step_of_final_bands (n : ℕ) (hl : 1656 ≤ n) (hu : n < 1664)
    (next : residualAtOrder (n+1))
    (low : ∀ (K : Type) [DecidableEq K] [Fintype K]
      {E : Finset (Sym2 K)} {Q : Finset (Finset (Sym2 K))},
      Fintype.card K = n → ResidualFailure E Q → packingDensity Q ≤ 17/250 → False)
    (frontier : ∀ (K : Type) [DecidableEq K] [Fintype K]
      {E : Finset (Sym2 K)} {Q : Finset (Finset (Sym2 K))},
      Fintype.card K = n → ResidualFailure E Q → ResidualCut (Option K) →
      packingDensity Q ≤ 114743/1377800)
    (bands : ∀ (K : Type) [DecidableEq K] [Fintype K]
      {E : Finset (Sym2 K)} {Q : Finset (Finset (Sym2 K))} (i : Fin 5),
      Fintype.card K = n → ResidualFailure E Q →
      (finalBandEndpoint i.castSucc : ℝ) ≤ packingDensity Q →
      packingDensity Q ≤ (finalBandEndpoint i.succ : ℝ) →
      0 ≤ finalExcess E Q → finalExcess E Q ≤ 1/3312 → False) : residualAtOrder n := by
  unfold residualAtOrder ResidualCut
  intro K _ _ hK E hE Q hQ hmax hcount
  by_contra! bad
  have failure : ResidualFailure E Q := ⟨hE, hQ, hmax, hcount, bad⟩
  have nextCut := next (Option K) (by simpa using hK)
  by_cases hlow : packingDensity Q ≤ 17/250
  · exact low K hK failure hlow
  · obtain ⟨i, hi, hj⟩ := final_band_coverage _ (le_of_not_ge hlow) (frontier K hK failure nextCut)
    obtain ⟨_, hexcess, htop, _⟩ := residual_failure_final_domain (by omega) failure nextCut
    exact bands K i hK failure hi hj ((le_max_left 0 _).trans hexcess) htop

/-- With the frontier proved, the descending step needs only the inherited
low-density theorem and the five certificate implications. -/
theorem residual_step_of_final_certificates (n : ℕ) (hl : 1656 ≤ n) (hu : n < 1664)
    (next : residualAtOrder (n+1))
    (low : ∀ (K : Type) [DecidableEq K] [Fintype K]
      {E : Finset (Sym2 K)} {Q : Finset (Finset (Sym2 K))},
      Fintype.card K = n → ResidualFailure E Q → packingDensity Q ≤ 17/250 → False)
    (bands : ∀ (K : Type) [DecidableEq K] [Fintype K]
      {E : Finset (Sym2 K)} {Q : Finset (Finset (Sym2 K))} (i : Fin 5),
      Fintype.card K = n → ResidualFailure E Q →
      (finalBandEndpoint i.castSucc : ℝ) ≤ packingDensity Q →
      packingDensity Q ≤ (finalBandEndpoint i.succ : ℝ) →
      0 ≤ finalExcess E Q → finalExcess E Q ≤ 1/3312 → False) : residualAtOrder n := by
  apply residual_step_of_final_bands n hl hu next low ?_ bands
  intro K _ _ E Q hK failure nextCut
  exact residual_failure_packing_frontier (by omega) (by omega) failure nextCut

#print axioms residual_failure_final_domain
#print axioms residual_failure_edges_with_blocks
#print axioms residual_failure_packing_frontier
#print axioms residual_step_of_final_bands
#print axioms residual_step_of_final_certificates

end TuzaSplit.ExplicitBound
