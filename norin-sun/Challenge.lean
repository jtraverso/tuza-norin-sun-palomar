module

public import CutInfra
public import Equality
public section

namespace NorinSunMilestone

open Finset SimpleGraph

universe u

theorem cut_bound {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    4 * (MarkedCut.alphaOne G + MarkedCut.bipCost G) ≤ (Fintype.card V)^2 :=
  by sorry

theorem balanced_join_attains {U K : Type*} [Fintype U] [DecidableEq U] [DecidableEq K]
    (block : U → K) :
    4 * (MarkedCut.alphaOne (MarkedCut.balancedJoin block) +
      MarkedCut.bipCost (MarkedCut.balancedJoin block)) = (Fintype.card (U × Bool))^2 :=
  by sorry

theorem marked_components_induced {V : Type u} [Fintype V] [DecidableEq V]
    (G S : SimpleGraph V) [DecidableRel G.Adj] [DecidableRel S.Adj]
    (h : MarkedCut.IndependentMarks G S)
    (he : 4 * (S.edgeFinset.card + MarkedCut.bipCost G) = (Fintype.card V)^2)
    {a d : V} (p : S.Walk a d) (had : G.Adj a d) : S.Adj a d :=
  by sorry


end NorinSunMilestone
