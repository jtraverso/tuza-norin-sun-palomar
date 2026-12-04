module

public import Entropy59BinaryReduction

@[expose] public section


namespace TuzaSplit.Entropy59Pruning.WeightedTriple

/-- Cutting all edges at very light vertices changes no weights. -/
noncomputable def dropLight (G : WeightedTriple) (δ : ℝ) : WeightedTriple :=
  {G with ab := keep G.p G.q G.ab δ, bc := keep G.q G.r G.bc δ, ca := keep G.r G.p G.ca δ}

theorem drop_free (G : WeightedTriple) {δ : ℝ} (hd : 0 ≤ δ)
    (ht : G.triangles < δ^3) : (G.dropLight δ).Free := by
  rintro a b c ⟨hab,hbc,hca⟩
  apply prune_triangle_free G.p G.q G.r G.ab G.bc (fun a c => G.ca c a) δ G.p0 G.q0 G.r0 hd ht a b c
  refine ⟨hab,hbc,?_⟩
  change keep G.r G.p G.ca δ c a = true at hca
  simpa only [keep,Bool.and_eq_true,decide_eq_true_eq,and_assoc,and_left_comm,and_comm] using hca

private theorem small_loss (G : WeightedTriple) {δ : ℝ} (hd : 0 ≤ δ)
    (ha : Fintype.card G.A ≤ 4) (hb : Fintype.card G.B ≤ 4) (hc : Fintype.card G.C ≤ 4) :
    G.productD ≤ (G.dropLight δ).productD + 24*δ := by
  let H := G.dropLight δ
  have four {n : ℕ} (h : n ≤ 4) : (n : ℝ) ≤ 4 := by exact_mod_cast h
  have loss {A B : Type} [Fintype A] [Fintype B] (p : A → ℝ) (q : B → ℝ) (E : A → B → Bool)
      (p0 : ∀ x, 0 ≤ p x) (q0 : ∀ y, 0 ≤ q y) (p1 : ∑ x, p x = 1) (q1 : ∑ y, q y = 1)
      (a4 : Fintype.card A ≤ 4) (b4 : Fintype.card B ≤ 4) :
      edgeDensity p q E - edgeDensity p q (keep p q E δ) ≤ 8*δ :=
    (prune_edge p q E δ p0 q0 hd p1 q1).trans (mul_le_mul_of_nonneg_right (by
      linarith only [four a4, four b4]) hd)
  have vb := edge_unit _ _ G.bc G.q0 G.r0 G.q1 G.r1
  have vc := edge_unit _ _ G.ca G.r0 G.p0 G.r1 G.p1
  have va' := edge_unit _ _ H.ab H.p0 H.q0 H.p1 H.q1
  have vb' := edge_unit _ _ H.bc H.q0 H.r0 H.q1 H.r1
  have v := product_loss vb.1 vb.2 vc.1 vc.2 va'.1 va'.2 vb'.1 vb'.2
    (mul_nonneg (by norm_num : (0:ℝ) ≤ 8) hd)
    (loss _ _ G.ab G.p0 G.q0 G.p1 G.q1 ha hb)
    (loss _ _ G.bc G.q0 G.r0 G.q1 G.r1 hb hc)
    (loss _ _ G.ca G.r0 G.p0 G.r1 G.p1 hc ha)
  change G.productD ≤ H.productD + 3*(8*δ) at v
  linarith only [v]

theorem sparse_product_of_free (G : WeightedTriple)
    (hf : ∀ H : WeightedTriple, H.Free → H.productD ≤ 1/4)
    (ht : G.triangles ≤ 1/2^124) : G.productD ≤ 2501/10000 := by
  obtain ⟨H,ha,hb,hc,hp,hm⟩ := compress_to_four G
  let δ : ℝ := 1/2^40
  have hd : 0 ≤ δ := by norm_num [δ]
  have htri : H.triangles < δ^3 := hm ▸ ht.trans_lt (by norm_num [δ])
  have lo := small_loss H hd ha hb hc
  have upper := hf (H.dropLight δ) (drop_free H hd htri)
  rw [← hp]
  dsimp [δ] at lo
  linarith only [upper,lo]

#print axioms sparse_product_of_free

end TuzaSplit.Entropy59Pruning.WeightedTriple
