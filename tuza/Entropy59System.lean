module

public import Entropy59Frames
public import Entropy59JointTests
public import Entropy59ReferenceCharge

@[expose] public section


namespace TuzaSplit.Entropy59Successor

open Finset WeakCutPartition Entropy59Frames Entropy59JointTests Entropy59Exceptions

variable {V Ω T : Type} [Fintype V] [DecidableEq V] [Fintype Ω] [DecidableEq Ω] [Fintype T]

/-- Finite physical data of one tripartite auxiliary and its reference packing.
The orientation map identifies its three increasing pairs with the three cyclic
rows of the local test. -/
structure System (V Ω T : Type) [Fintype V] [DecidableEq V] [Fintype Ω] [DecidableEq Ω] [Fintype T] where
  side : V → Fin 3
  sites : Ω ≃ Forward side
  tri : T → Fin 3 ↪ V
  part : ∀ t j, side (tri t j) = j
  weight : T → ℝ
  nonneg : ∀ t, 0 ≤ weight t
  edges : T → Fin 3 → Ω
  perm : Fin 3 ≃ Fin 3
  endpoints : ∀ t j, (sites (edges t (perm j))).val = ordered j (tri t j) (tri t (j+1))
  load_eq : ∀ v, referenceLoad edges weight v = edgeLoad tri weight (sites v).val
  capacity : ∀ q, edgeLoad tri weight q ≤ 1
  G : SimpleGraph V
  dec : DecidableRel G.Adj
  supported : ∀ x y, 0 < edgeLoad tri weight (x,y) → G.Adj x y
  count : letI := dec; (G.cliqueFinset 3).card ≤ 2^600 * (Fintype.card V)^2

structure State (side : V → Fin 3) where
  k : ℕ
  color : V → Fin k
  sideOf : Fin k → Fin 3
  side_eq : ∀ v, sideOf (color v) = side v
  m : ℕ
  X : Finset V
  balanced : Balanced k color m X

variable (D : System V Ω T)

def keyOf (s : State D.side) := pairKey (fun q => (D.sites q).val) s.color

noncomputable def energy (s : State D.side) :=
  potential (referenceLoad D.edges D.weight) (keyOf D s)

end TuzaSplit.Entropy59Successor
