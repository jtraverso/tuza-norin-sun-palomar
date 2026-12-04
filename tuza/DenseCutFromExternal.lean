module

public import TuzaSplitEffectiveBand
public import AdaptiveLowBand

@[expose] public section


namespace TuzaSplit

open SplitResidual

/-- Theorem 1a, using Haxell–Rödl on the residual itself with the exact
tolerance of Proposition 9 and Norin–Sun on the cut side of the proof. -/
theorem dense_cut_from_external_inputs :
    ∃ n₀ : ℕ, ∀ (V : Type) [DecidableEq V] [Fintype V],
      n₀ ≤ Fintype.card V → ResidualCut V := by
  obtain ⟨H, price⟩ := PalomarGap.residual_fractional_gap (1 / 5900000000) (by norm_num)
  refine ⟨max H 1500000000000, ?_⟩
  intro V _ _ hn E hE Q hQ hm hd
  have large : 1500000000000 ≤ Fintype.card V := (le_max_right _ _).trans hn
  rcases le_total (340 * Q.card) ((Fintype.card V)^2) with lo | hi
  · exact AdaptiveHolePeel.low_residual_band_340 (norinSun_finite V) (by omega) E hE Q hQ hm hd lo
  · obtain ⟨z, hz, hc, total⟩ := price V ((le_max_left _ _).trans hn) E hE Q hm
    apply effective_residual_cut hE hQ large (by omega) z (fun e _ => hz e) hc
    exact Or.inl ⟨hi, by linarith only [total]⟩

/-- The host set is chosen only after the uniform residual threshold. -/
theorem split_large_from_external_inputs :
    ∃ n₀ : ℕ, ∀ (K : Type) (I : Type*) [DecidableEq K] [DecidableEq I]
      [Fintype K] [Fintype I], n₀ ≤ Fintype.card K → ∀ N : I → Finset K,
      ∃ P C, Packing N P ∧ Covers N C ∧ C.card ≤ 2 * P.card := by
  obtain ⟨n₀, cut⟩ := dense_cut_from_external_inputs
  exact ⟨n₀, fun K _ _ _ _ _ hn N => split_of_residual N (cut K hn)⟩

#print axioms TuzaSplit.dense_cut_from_external_inputs
#print axioms TuzaSplit.split_large_from_external_inputs

end TuzaSplit
