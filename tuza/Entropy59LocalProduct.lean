module

public import Entropy59SparseProduct
public import Entropy59BinaryMasks
public import Entropy59HighCells

@[expose] public section


namespace TuzaSplit.Entropy59Pruning.WeightedTriple

open Finset TuzaSplit.WeakCutPartition

theorem triangle_free_product (G : WeightedTriple) (h : G.Free) : G.productD ≤ 1/4 :=
  binary_suffices G h TuzaSplit.TripartiteTwoPoints.triangle_free_binary

/-- Quantitative tripartite density bound for arbitrary finite weights. -/
theorem sparse_product (G : WeightedTriple) (ht : G.triangles ≤ 1/2^124) :
    G.productD ≤ 2501/10000 :=
  sparse_product_of_free G triangle_free_product ht

noncomputable def highGraph {A : Type} [Fintype A] [Nonempty A]
    (W : Sites A → ℝ) (α : ℝ) : WeightedTriple := by
  let u : A → ℝ := fun _ => (Fintype.card A : ℝ)⁻¹
  have hu (x : A) : 0 ≤ u x := inv_nonneg.mpr (Nat.cast_nonneg _)
  have hu1 : ∑ x, u x = 1 := by
    simp [u,nsmul_eq_mul, Fintype.card_ne_zero]
  exact ⟨A,A,A,u,u,u,hu,hu,hu,hu1,hu1,hu1,(fun x y => decide (α < W (0,x,y))),
    (fun y z => decide (α < W (1,y,z))), (fun z x => decide (α < W (2,z,x)))⟩

private theorem highGraph_count {A : Type} [Fintype A] [Nonempty A]
    (W : Sites A → ℝ) (α : ℝ) :
    (highGraph W α).triangles = highTriangles W α / (Fintype.card A : ℝ)^3 := by
  classical
  let u := (Fintype.card A : ℝ)⁻¹
  calc
    _ = highTriangles W α * (u*u*u) := by
      unfold triangles triDensity highTriangles
      dsimp only [highGraph]
      rw [sum_comm_cycle]
      simp only [u,sum_mul,ite_mul,zero_mul,one_mul,Bool.and_eq_true,decide_eq_true_eq,and_assoc]
      apply sum_congr rfl
      intro z _
      apply sum_congr rfl
      intro x _
      apply sum_congr rfl
      intro y _
      by_cases h : α < W (0,x,y) ∧ α < W (1,y,z) ∧ α < W (2,z,x) <;> simp [h]
    _ = _ := by rw [div_eq_mul_inv,← inv_pow]; dsimp [u]; ring

/-- All three high-cell densities are measured in the one vertex partition
constructed by weak regularity. -/
theorem local_density_partition {A : Type} [Fintype A] [Nonempty A]
    (W : Sites A → ℝ) (α : ℝ) (ha : 0 < α)
    (hw0 : ∀ e, 0 ≤ W e) (hw1 : ∀ e, W e ≤ 1)
    (rounds : ℕ) (hr : 3 ≤ (rounds : ℝ)*(α^3/2^126)^2)
    (hsmall : cyclicMass W ≤ (α^3/2^126)*(Fintype.card A : ℝ)^3) :
    ∃ t ≤ rounds, ∃ l : Fin 3 × A → Label t,
      (highGraph (blockValue W l) α).productD ≤ 2501/10000 := by
  obtain ⟨t,ht,l,hl⟩ := high_support_partition W α ha hw0 hw1 rounds hr hsmall
  refine ⟨t,ht,l,sparse_product _ ?_⟩
  rw [highGraph_count, div_le_iff₀ (by positivity)]
  linarith only [hl]

#print axioms sparse_product
#print axioms local_density_partition

end TuzaSplit.Entropy59Pruning.WeightedTriple
