module

public import DenseCutFromExternal
public import TuzaSplit59

public section
namespace TuzaSplitMilestone
open TuzaSplit.SplitResidual
universe u

theorem eventual_split :
    ∃ n₀ : ℕ, ∀ (K : Type) (I : Type u) [DecidableEq K] [DecidableEq I]
      [Fintype K] [Fintype I], n₀ ≤ Fintype.card K → ∀ N : I → Finset K,
        ∃ P C, Packing N P ∧ Covers N C ∧ C.card ≤ 2 * P.card :=
  TuzaSplit.split_large_from_external_inputs

theorem eventual_residual_cut :
    ∃ n₀ : ℕ, ∀ (V : Type) [DecidableEq V] [Fintype V],
      n₀ ≤ Fintype.card V → ResidualCut V :=
  TuzaSplit.dense_cut_from_external_inputs

theorem split_at_reference_cutoff {K : Type} {I : Type u} [DecidableEq K] [DecidableEq I]
    [Fintype K] [Fintype I] (hn : TuzaSplit.Entropy58Budget.cliqueCutoff ≤ Fintype.card K)
    (N : I → Finset K) :
    ∃ P C, Packing N P ∧ Covers N C ∧ C.card ≤ 2 * P.card :=
  TuzaSplit.tuza_split_at_cutoff hn N

theorem split_at_tower58 {K : Type} {I : Type u} [DecidableEq K] [DecidableEq I]
    [Fintype K] [Fintype I] (hn : TuzaSplit.Entropy93.twr 58 ≤ Fintype.card K)
    (N : I → Finset K) :
    ∃ P C, Packing N P ∧ Covers N C ∧ C.card ≤ 2 * P.card :=
  TuzaSplit.tuza_split_58 hn N

#print axioms eventual_split
#print axioms eventual_residual_cut
#print axioms split_at_reference_cutoff
#print axioms split_at_tower58

end TuzaSplitMilestone
