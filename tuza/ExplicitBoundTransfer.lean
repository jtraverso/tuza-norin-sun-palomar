module

public import SplitResidual

public section

namespace TuzaSplit.ExplicitBound
open TuzaSplit.SplitResidual

universe u

/-- Transfer the residual cut at clique order 1656 and above to a split cover. -/
theorem split_at_1656_of_residual
    (K : Type) (I : Type u) [DecidableEq K] [DecidableEq I] [Fintype K] [Fintype I]
    (residual : 1656 ≤ Fintype.card K → ResidualCut K)
    (hn : 1656 ≤ Fintype.card K) (N : I → Finset K) :
    ∃ P C, Packing N P ∧ Covers N C ∧ C.card ≤ 2 * P.card :=
  split_of_residual N (residual hn)

end TuzaSplit.ExplicitBound

#print axioms TuzaSplit.ExplicitBound.split_at_1656_of_residual
