module

public import NorinSun
public section

namespace NorinSunMilestone

open Finset SimpleGraph

universe u

theorem cut_bound {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    4 * (MarkedCut.alphaOne G + MarkedCut.bipCost G) ≤ (Fintype.card V)^2 :=
  MarkedCut.norin_sun G

theorem balanced_join_attains {U K : Type*} [Fintype U] [DecidableEq U] [DecidableEq K]
    (block : U → K) :
    4 * (MarkedCut.alphaOne (MarkedCut.balancedJoin block) +
      MarkedCut.bipCost (MarkedCut.balancedJoin block)) = (Fintype.card (U × Bool))^2 :=
  MarkedCut.norin_sun_balanced_join block

theorem marked_components_induced {V : Type u} [Fintype V] [DecidableEq V]
    (G S : SimpleGraph V) [DecidableRel G.Adj] [DecidableRel S.Adj]
    (h : MarkedCut.IndependentMarks G S)
    (he : 4 * (S.edgeFinset.card + MarkedCut.bipCost G) = (Fintype.card V)^2)
    {a d : V} (p : S.Walk a d) (had : G.Adj a d) : S.Adj a d :=
  MarkedCut.marked_of_walk_of_extremal G S h he p had

#print axioms cut_bound
#print axioms balanced_join_attains
#print axioms marked_components_induced

end NorinSunMilestone
