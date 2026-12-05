module

public import ExplicitBoundExtension
public import ExplicitBoundTransfer
public import ExplicitBoundWindow
public import HalfCut
public import Mathlib.Data.Nat.Choose.Cast

public section

namespace TuzaSplit.ExplicitBound

open Finset SplitResidual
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

#print axioms residual_failure_final_domain
#print axioms residual_failure_edges_with_blocks
#print axioms residual_step_of_final_bands

end TuzaSplit.ExplicitBound
