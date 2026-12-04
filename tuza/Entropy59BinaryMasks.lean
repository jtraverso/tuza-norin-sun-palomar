module

public import TripartiteTwoPoints
public import Entropy59Pruning
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Algebra.BigOperators.Fin

@[expose] public section


namespace TuzaSplit.TripartiteTwoPoints

open Finset Entropy59Pruning

/-- Four-bit mask in row-major order for the two representatives on each side. -/
private def encode (U : Fin 2 → Fin 2 → Bool) : Fin 16 :=
  ⟨(U 0 0).toNat + 2*(U 0 1).toNat + 4*(U 1 0).toNat + 8*(U 1 1).toNat, by
    cases U 0 0 <;> cases U 0 1 <;> cases U 1 0 <;> cases U 1 1 <;> decide⟩

private theorem bits_encode (U : Fin 2 → Fin 2 → Bool) (i j : Fin 2) :
    (encode U).val.testBit (2*i.val + j.val) = U i j := by
  have table : ∀ a b c d : Bool, let m := a.toNat+2*b.toNat+4*c.toNat+8*d.toNat
      m.testBit 0 = a ∧ m.testBit 1 = b ∧ m.testBit 2 = c ∧ m.testBit 3 = d := by decide
  have h := table (U 0 0) (U 0 1) (U 1 0) (U 1 1)
  fin_cases i <;> fin_cases j
  · exact h.1
  · exact h.2.1
  · exact h.2.2.1
  · exact h.2.2.2

private theorem encoded_density (U : Fin 2 → Fin 2 → Bool) (x y : ℝ) :
    pairDensity (encode U).val x y = edgeDensity ![x,1-x] ![y,1-y] U := by
  have hh (i j : Fin 2) := bits_encode U i j
  unfold pairDensity
  rw [show (encode U).val.testBit 0 = U 0 0 from hh 0 0,
    show (encode U).val.testBit 1 = U 0 1 from hh 0 1,
    show (encode U).val.testBit 2 = U 1 0 from hh 1 0,
    show (encode U).val.testBit 3 = U 1 1 from hh 1 1]
  simp [edgeDensity,Fin.sum_univ_two,add_assoc]

/-- The two-point bound in the cyclic AB, BC, CA convention of the compression. -/
theorem triangle_free_binary (x y z : ℝ) (hx : 0 ≤ x) (hx' : x ≤ 1)
    (hy : 0 ≤ y) (hy' : y ≤ 1) (hz : 0 ≤ z) (hz' : z ≤ 1)
    (U V W : Fin 2 → Fin 2 → Bool)
    (hf : ∀ i j k, ¬(U i j = true ∧ V j k = true ∧ W k i = true)) :
    edgeDensity ![x,1-x] ![y,1-y] U * edgeDensity ![y,1-y] ![z,1-z] V *
      edgeDensity ![z,1-z] ![x,1-x] W ≤ 1/4 := by
  let W' (i k : Fin 2) := W k i
  have hF : IsTriangleFree ((encode U).val,(encode W').val,(encode V).val) := by
    intro i j k
    simp only [bits_encode,W']
    exact fun ⟨a,b,c⟩ => hf i j k ⟨a,c,b⟩
  have h := density_product_le_quarter (encode U) (encode W') (encode V) hF x y z
    ⟨hx,hx'⟩ ⟨hy,hy'⟩ ⟨hz,hz'⟩
  unfold densityProduct at h
  rw [encoded_density,encoded_density,encoded_density] at h
  have htrans : edgeDensity ![x,1-x] ![z,1-z] W' = edgeDensity ![z,1-z] ![x,1-x] W := by
    unfold edgeDensity
    rw [sum_comm]
    simp only [W',mul_comm]
  rwa [htrans,mul_right_comm] at h

#print axioms triangle_free_binary

end TuzaSplit.TripartiteTwoPoints
