module

public import HighBand
public import PalomarGap

@[expose] public section


namespace TuzaSplit.LargeSplit

open TuzaSplit.SplitResidual TuzaSplit.ResidualPrices

universe v

/-- Apply the Palomar packing–cover gap at the fixed tolerance of the
high band and then lift the paid residual cut to the split graph. -/
theorem sufficiently_large
    (ns : ∀ (U : Type) [DecidableEq U] [Fintype U], NorinSun U) :
    ∃ n₀ : ℕ, ∀ (K : Type) (I : Type v) [DecidableEq K] [DecidableEq I]
      [Fintype K] [Fintype I], n₀ ≤ Fintype.card K → ∀ N : I → Finset K,
        ∃ P C, Packing N P ∧ Covers N C ∧ C.card ≤ 2*P.card := by
  obtain ⟨H,hH⟩ := PalomarGap.residual_fractional_gap (1/(2*10^22)) (by norm_num)
  apply CoreBand.sufficiently_large_of_high_band
  refine ⟨max H (10^21),?_⟩
  intro K _ _ hk E hE Q hQ hm hden hsize
  obtain ⟨z,hz,hcover,hcost⟩ := hH K ((le_max_left _ _).trans hk) E hE Q hm
  apply HighBand.cut_of_fractional_cover ns hE hQ ((le_max_right _ _).trans hk) hsize (by omega)
    z (fun e _ => hz e) hcover
  linarith only [hcost]

#print axioms sufficiently_large

end TuzaSplit.LargeSplit
