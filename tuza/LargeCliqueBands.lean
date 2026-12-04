module

public import Mathlib.Tactic
public import SplitResidual

@[expose] public section


namespace TuzaSplit.LargeCliqueBands

open TuzaSplit.SplitResidual

/-- Arithmetic of the adaptive core for the qualitative theorem. Here w is
the square root of the number of holes still in the core. -/
theorem adaptive_core_charge (n r a w : ℝ)
    (hn : 32 ≤ n) (hra : 1000000*r ≤ n^2)
    (ha : 0 ≤ a) (han : a ≤ n)
    (hbudget : w^2 + a*(n/4-1)-a^2/8 ≤ 12*r) :
    a*w + a^2 ≤ r := by
  have h0 : (3/32)*n*a ≤ a*(n/4-1)-a^2/8 := by
    nlinarith [mul_nonneg ha (show 0 ≤ n/32-1 by linarith),
      mul_nonneg ha (sub_nonneg.mpr han)]
  have ha' : n*a ≤ 128*r := by nlinarith [sq_nonneg w]
  have hw' : w ≤ n/250 := by
    by_contra h
    have hh : 0 < (w-n/250)*(w+n/250) :=
      mul_pos (by linarith) (by linarith)
    nlinarith
  have ha'' : a ≤ n/5000 := by
    by_contra h
    have hh : 0 < n*(a-n/5000) := mul_pos (by linarith) (by linarith)
    nlinarith
  nlinarith [mul_nonneg ha (sub_nonneg.mpr hw'), mul_nonneg ha (sub_nonneg.mpr ha'')]

universe u v

def ResidualBand (region : ℕ → ℕ → Prop) (K : Type u) [DecidableEq K] [Fintype K] : Prop :=
  ∀ E ⊆ (cliqueEdges : Finset (Sym2 K)), ∀ Q, PurePacking E Q →
    (∀ Z, PurePacking E Z → Z.card ≤ Q.card) →
    (cliqueEdges : Finset (Sym2 K)).card + 2*Q.card + 1 ≤ 2*E.card →
    region (Fintype.card K) Q.card →
    ∃ cut, (internal E cut).card ≤ 2*Q.card

/-- End of the asymptotic argument once both residual bands are established. -/
theorem sufficiently_large_of_bands (d : ℕ)
    (low : ∃ L : ℕ, ∀ (K : Type u) [DecidableEq K] [Fintype K], L ≤ Fintype.card K →
      ResidualBand (fun n r => d*r ≤ n^2) K)
    (high : ∃ H : ℕ, ∀ (K : Type u) [DecidableEq K] [Fintype K], H ≤ Fintype.card K →
      ResidualBand (fun n r => n^2 ≤ d*r) K) :
    ∃ n₀ : ℕ, ∀ (K : Type u) (I : Type v) [DecidableEq K] [DecidableEq I]
      [Fintype K] [Fintype I], n₀ ≤ Fintype.card K → ∀ N : I → Finset K,
        ∃ P C, Packing N P ∧ Covers N C ∧ C.card ≤ 2*P.card := by
  obtain ⟨L,hL⟩ := low
  obtain ⟨H,hH⟩ := high
  refine ⟨max L H, ?_⟩
  intro K I _ _ _ _ hn N
  apply split_of_residual N
  intro E hE Q hQ hq hden
  rcases le_total (d*Q.card) ((Fintype.card K)^2) with h | h
  · exact hL K ((le_max_left _ _).trans hn) E hE Q hQ hq hden h
  · exact hH K ((le_max_right _ _).trans hn) E hE Q hQ hq hden h

#print axioms adaptive_core_charge
#print axioms sufficiently_large_of_bands

end TuzaSplit.LargeCliqueBands
