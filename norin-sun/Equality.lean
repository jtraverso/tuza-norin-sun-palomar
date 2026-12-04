module

public import CutInfra
public import Mathlib.Combinatorics.SimpleGraph.DegreeSum

public section
namespace MarkedCut

open Finset SimpleGraph
open scoped Sym2

variable {V : Type*} [Fintype V]

private theorem bipartiteDeletion_attains (G : SimpleGraph V) [DecidableRel G.Adj] :
    ∃ F : Finset (Sym2 V), F ⊆ G.edgeFinset ∧
      (G.deleteEdges (F : Set (Sym2 V))).IsBipartite ∧ F.card = bipCost G := by
  classical
  let costs := Finset.card '' {F : Finset (Sym2 V) | F ⊆ G.edgeFinset ∧
    (G.deleteEdges (F : Set (Sym2 V))).IsBipartite}
  have hne : costs.Nonempty := by
    refine ⟨G.edgeFinset.card, G.edgeFinset, ⟨Subset.rfl, ?_⟩, rfl⟩
    simpa using (show (⊥ : SimpleGraph V).IsBipartite from
      ⟨Coloring.mk (fun _ => (0 : Fin 2)) (by simp)⟩)
  obtain ⟨F, ⟨hsub, hcut⟩, hc⟩ := Nat.sInf_mem hne
  exact ⟨F, hsub, hcut, hc⟩

variable [DecidableEq V]

/-- Inequality (7) in the paper, expressed without division. -/
theorem edge_count_le_bipCost (G : SimpleGraph V) [DecidableRel G.Adj] :
    4 * G.edgeFinset.card ≤ (Fintype.card V)^2 + 4 * bipCost G := by
  classical
  obtain ⟨F, hF, hcut, hc⟩ := bipartiteDeletion_attains G
  have h := hcut.four_mul_encard_edgeSet_le
  rw [← coe_edgeFinset] at h
  simp only [Set.encard_coe_eq_coe_finsetCard, ENat.card_eq_coe_fintype_card] at h
  norm_cast at h
  rw [edgeFinset_deleteEdges, card_sdiff_of_subset hF, hc] at h
  have hle := card_le_card hF
  omega

/-- The numerical sufficiency argument for equality in Theorem 4.
The supplied marking accounts for the edges of the balanced bipartite pieces. -/
theorem equality_of_edge_and_mark_count (G : SimpleGraph V) [DecidableRel G.Adj]
    (T : Finset (Sym2 V)) (hT : graphIndependent G T)
    (hcount : 2 * (G.edgeFinset.card + T.card) = (Fintype.card V)^2)
    (hupper : 4 * (alphaOne G + bipCost G) ≤ (Fintype.card V)^2) :
    4 * (alphaOne G + bipCost G) = (Fintype.card V)^2 := by
  classical
  have hmark : T.card ≤ alphaOne G := by
    exact le_sup (f := Finset.card) (mem_filter.mpr ⟨mem_powerset.mpr hT.1, hT⟩)
  have h := edge_count_le_bipCost G
  omega

#print axioms edge_count_le_bipCost
#print axioms equality_of_edge_and_mark_count


/-- The ambient graph of the join of the balanced bipartite blocks indexed
by the fibers of `block`. The two copies of a fiber are its bipartition. -/
@[expose] def balancedJoin {U K : Type*} (block : U → K) : SimpleGraph (U × Bool) where
  Adj x y := block x.1 ≠ block y.1 ∨ x.2 ≠ y.2
  symm := ⟨fun _ _ h => h.elim (fun he => Or.inl he.symm) (fun he => Or.inr he.symm)⟩
  loopless := ⟨fun _ h => h.elim (fun h' => h' rfl) (fun h' => h' rfl)⟩

/-- Edges of the individual bipartite blocks, before adding the join edges. -/
@[expose] def balancedMarks {U K : Type*} (block : U → K) : SimpleGraph (U × Bool) where
  Adj x y := block x.1 = block y.1 ∧ x.2 ≠ y.2
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.2 rfl⟩

instance {U K : Type*} [DecidableEq K] (block : U → K) :
    DecidableRel (balancedJoin block).Adj := fun x y =>
  inferInstanceAs (Decidable (block x.1 ≠ block y.1 ∨ x.2 ≠ y.2))

instance {U K : Type*} [DecidableEq K] (block : U → K) :
    DecidableRel (balancedMarks block).Adj := fun x y =>
  inferInstanceAs (Decidable (block x.1 = block y.1 ∧ x.2 ≠ y.2))

private theorem balanced_independent {U K : Type*}
    (block : U → K) :
    IndependentMarks (balancedJoin block) (balancedMarks block) := by
  refine ⟨fun _ _ h => Or.inr h.2, ?_⟩
  intro u v w hv hw he
  rcases he with hd | hd
  · exact hd (hv.1.symm.trans hw.1)
  · have hneV := hv.2
    have hneW := hw.2
    rcases u with ⟨u, a⟩
    rcases v with ⟨v, b⟩
    rcases w with ⟨w, c⟩
    cases a <;> cases b <;> cases c <;> simp_all

private theorem graphIndependent_of_marked {W : Type*} [Fintype W] [DecidableEq W]
    (G S : SimpleGraph W) [DecidableRel G.Adj] [DecidableRel S.Adj]
    (h : IndependentMarks G S) : graphIndependent G S.edgeFinset := by
  classical
  refine ⟨fun e he => ?_, ?_⟩
  · induction e using Sym2.inductionOn with
    | _ x y => exact mem_edgeFinset.mpr (h.1 (mem_edgeFinset.mp he))
  intro u v w huv hvw huw
  have h₁ : ¬ (S.Adj u v ∧ S.Adj v w) := fun hx => h.2 hx.1.symm hx.2 huw
  have h₂ : ¬ (S.Adj u v ∧ S.Adj u w) := fun hx => h.2 hx.1 hx.2 hvw
  have h₃ : ¬ (S.Adj v w ∧ S.Adj u w) := fun hx => h.2 hx.1.symm hx.2.symm huv.symm
  apply card_le_one.mpr
  intro e he f hf
  obtain ⟨he, heS⟩ := mem_inter.mp he
  obtain ⟨hf, hfS⟩ := mem_inter.mp hf
  simp only [mem_insert, mem_singleton] at he hf
  rcases he with rfl | rfl | rfl <;> rcases hf with rfl | rfl | rfl <;>
    simp only [mem_edgeFinset, mem_edgeSet] at heS hfS <;> tauto

private theorem balanced_pair_count {U K : Type*} [DecidableEq K]
    (block : U → K) (u v : U) :
    (∑ a : Bool, ∑ b : Bool,
      ((if (balancedJoin block).Adj (u, a) (v, b) then (1 : ℕ) else 0) +
      (if (balancedMarks block).Adj (u, a) (v, b) then 1 else 0))) = 4 := by
  by_cases h : block u = block v <;> simp [balancedJoin, balancedMarks, h]

/-- The edge plus marked-edge count for every join of balanced bipartite blocks. -/
theorem balanced_join_edge_count {U K : Type*} [Fintype U] [DecidableEq U]
    [DecidableEq K] (block : U → K) :
    let G := balancedJoin block
    let S := balancedMarks block
    2 * (G.edgeFinset.card + S.edgeFinset.card) = (Fintype.card (U × Bool))^2 := by
  dsimp only
  have count (H : SimpleGraph (U × Bool)) [DecidableRel H.Adj] :
      2 * H.edgeFinset.card =
        ∑ p : (U × Bool) × (U × Bool), if H.Adj p.1 p.2 then (1 : ℕ) else 0 := by
    rw [H.two_mul_card_edgeFinset]
    exact (sum_boole (R := ℕ) (fun (x, y) => H.Adj x y) univ).symm
  rw [Nat.mul_add, count, count]
  simp only [Fintype.sum_prod_type, ← sum_add_distrib]
  calc
    _ = ∑ u : U, ∑ v : U, (4 : ℕ) := by
      apply sum_congr rfl
      intro u _
      rw [sum_comm]
      exact sum_congr rfl fun v _ => balanced_pair_count block u v
    _ = _ := by simp [Fintype.card_prod, pow_two]; ring

/-- Every join of complete balanced bipartite graphs attains the upper bound
of Theorem 4, provided the general upper bound is available. -/
theorem balanced_join_attains {U K : Type*} [Fintype U] [DecidableEq U]
    [DecidableEq K] (block : U → K) :
    let G := balancedJoin block
    4 * (alphaOne G + bipCost G) ≤ (Fintype.card (U × Bool))^2 →
    4 * (alphaOne G + bipCost G) = (Fintype.card (U × Bool))^2 := by
  intro G hupper
  exact equality_of_edge_and_mark_count G (balancedMarks block).edgeFinset
    (graphIndependent_of_marked _ _ (balanced_independent block))
    (balanced_join_edge_count block) hupper

#print axioms balanced_join_edge_count
#print axioms balanced_join_attains

end MarkedCut
