module

public import LargeSplit
public import NorinSunAdapter
public import NorinSun

@[expose] public section


namespace TuzaSplit

open SplitResidual

universe v

theorem norinSun_finite (U : Type) [DecidableEq U] [Fintype U] : ResidualPrices.NorinSun U := by
  exact NorinSunAdapter.norinSun_of_graph_inequality (fun G _ => MarkedCut.norin_sun G)

/-- Tuza's conjecture for split graphs with a sufficiently large clique part. -/
theorem tuza_split_large :
    ∃ n₀ : ℕ, ∀ (K : Type) (I : Type v) [DecidableEq K] [DecidableEq I]
      [Fintype K] [Fintype I], n₀ ≤ Fintype.card K → ∀ N : I → Finset K,
        ∃ P C, Packing N P ∧ Covers N C ∧ C.card ≤ 2*P.card :=
  LargeSplit.sufficiently_large norinSun_finite

#print axioms tuza_split_large

end TuzaSplit
