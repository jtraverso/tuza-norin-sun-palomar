module

public import SplitResidual
public import Entropy58Budget

public section
namespace TuzaSplitMilestone
open TuzaSplit.SplitResidual
universe u

theorem eventual_split :
    ∃ n₀ : ℕ, ∀ (K : Type) (I : Type u) [DecidableEq K] [DecidableEq I]
      [Fintype K] [Fintype I], n₀ ≤ Fintype.card K → ∀ N : I → Finset K,
        ∃ P C, Packing N P ∧ Covers N C ∧ C.card ≤ 2 * P.card :=
  by sorry

theorem eventual_residual_cut :
    ∃ n₀ : ℕ, ∀ (V : Type) [DecidableEq V] [Fintype V],
      n₀ ≤ Fintype.card V → ResidualCut V :=
  by sorry

theorem split_at_reference_cutoff {K : Type} {I : Type u} [DecidableEq K] [DecidableEq I]
    [Fintype K] [Fintype I] (hn : TuzaSplit.Entropy58Budget.cliqueCutoff ≤ Fintype.card K)
    (N : I → Finset K) :
    ∃ P C, Packing N P ∧ Covers N C ∧ C.card ≤ 2 * P.card :=
  by sorry

theorem split_at_tower58 {K : Type} {I : Type u} [DecidableEq K] [DecidableEq I]
    [Fintype K] [Fintype I] (hn : TuzaSplit.Entropy93.twr 58 ≤ Fintype.card K)
    (N : I → Finset K) :
    ∃ P C, Packing N P ∧ Covers N C ∧ C.card ≤ 2 * P.card :=
  by sorry


end TuzaSplitMilestone
