module

public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Combinatorics.SimpleGraph.DeleteEdges
public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Tactic

@[expose] public section
namespace MarkedCut

open Finset SimpleGraph
open scoped Sym2

variable {V : Type*}

@[expose] def IndependentMarks (G S : SimpleGraph V) : Prop :=
  S ≤ G ∧ ∀ ⦃u x y⦄, S.Adj u x → S.Adj u y → ¬ G.Adj x y

variable [DecidableEq V] [Fintype V]

@[expose] def graphIndependent (G : SimpleGraph V) [DecidableRel G.Adj] (T : Finset (Sym2 V)) : Prop :=
  T ⊆ G.edgeFinset ∧
  ∀ u v w : V, G.Adj u v → G.Adj v w → G.Adj u w →
    ({s(u,v), s(v,w), s(u,w)} ∩ T).card ≤ 1

@[expose] noncomputable def alphaOne (G : SimpleGraph V) [DecidableRel G.Adj] : ℕ := by
  classical
  exact (G.edgeFinset.powerset.filter (graphIndependent G)).sup Finset.card

@[expose] noncomputable def bipCost (G : SimpleGraph V) [DecidableRel G.Adj] : ℕ :=
  sInf (Finset.card '' {F : Finset (Sym2 V) | F ⊆ G.edgeFinset ∧
      (G.deleteEdges (F : Set (Sym2 V))).IsBipartite})

@[expose] def balancedJoin {U K : Type*} (block : U → K) : SimpleGraph (U × Bool) where
  Adj x y := block x.1 ≠ block y.1 ∨ x.2 ≠ y.2
  symm := ⟨fun _ _ h => h.elim (fun he => Or.inl he.symm) (fun he => Or.inr he.symm)⟩
  loopless := ⟨fun _ h => h.elim (fun h' => h' rfl) (fun h' => h' rfl)⟩

instance {U K : Type*} [DecidableEq K] (block : U → K) :
    DecidableRel (balancedJoin block).Adj := fun x y =>
  inferInstanceAs (Decidable (block x.1 ≠ block y.1 ∨ x.2 ≠ y.2))

end MarkedCut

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
