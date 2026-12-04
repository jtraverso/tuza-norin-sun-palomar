module

public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Order.Interval.Set.Defs
public import Mathlib.Basic.Real.Basic

@[expose] public section


namespace TuzaSplit.TripartiteTwoPoints

open Set

abbrev Mask := ℕ × ℕ × ℕ

/-- The bit at 2i+j records the edge between positions i and j. -/
def IsTriangleFree (m : Mask) : Prop :=
  ∀ i j k : Fin 2, ¬(m.1.testBit (2*i.val+j.val) = true ∧
    m.2.1.testBit (2*i.val+k.val) = true ∧ m.2.2.testBit (2*j.val+k.val) = true)

instance (m : Mask) : Decidable (IsTriangleFree m) := by unfold IsTriangleFree; infer_instance

def below (s t : Mask) : Bool :=
  (s.1 &&& t.1 == s.1) && (s.2.1 &&& t.2.1 == s.2.1) && (s.2.2 &&& t.2.2 == s.2.2)

private def maximal : List Mask := [(15,15,0), (14,11,1), (11,14,1), (14,7,2), (11,13,2), (14,3,3), (11,12,3), (10,15,3), (13,11,4), (7,14,4), (15,10,5), (12,11,5), (3,14,5), (6,6,6), (9,9,6), (14,2,7), (11,8,7), (10,10,7), (8,11,7), (2,14,7), (13,7,8), (7,13,8), (9,6,9), (6,9,9), (15,5,10), (12,7,10), (3,13,10), (14,1,11), (11,4,11), (10,5,11), (8,7,11), (2,13,11), (13,3,12), (7,12,12), (5,15,12), (13,2,13), (7,8,13), (5,10,13), (4,11,13), (1,14,13), (13,1,14), (7,4,14), (5,5,14), (4,7,14), (1,13,14), (15,0,15), (12,3,15), (3,12,15), (0,15,15)]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 7000000 in
private theorem covered (a b c : Fin 16) :
    IsTriangleFree (a.val,b.val,c.val) → maximal.any (below (a.val,b.val,c.val)) = true := by
  revert b c
  fin_cases a <;> decide

noncomputable def pairDensity (m : ℕ) (x y : ℝ) : ℝ :=
  (if m.testBit 0 then x*y else 0) + (if m.testBit 1 then x*(1-y) else 0) +
  (if m.testBit 2 then (1-x)*y else 0) + (if m.testBit 3 then (1-x)*(1-y) else 0)

noncomputable def densityProduct (m : Mask) (x y z : ℝ) : ℝ :=
  pairDensity m.1 x y * pairDensity m.2.1 x z * pairDensity m.2.2 y z

private theorem pair_nonneg (m : ℕ) (x y : ℝ) (hx : x ∈ Icc 0 1) (hy : y ∈ Icc 0 1) :
    0 ≤ pairDensity m x y := by
  have hx' := sub_nonneg.mpr hx.2
  have hy' := sub_nonneg.mpr hy.2
  have hx0 := hx.1
  have hy0 := hy.1
  unfold pairDensity
  positivity

private theorem pair_mono (m n : ℕ) (h : m &&& n = m) (x y : ℝ)
    (hx : x ∈ Icc 0 1) (hy : y ∈ Icc 0 1) : pairDensity m x y ≤ pairDensity n x y := by
  have hbit (i : ℕ) (hmi : m.testBit i = true) : n.testBit i = true := by
    have h' := congrArg (fun t : ℕ => t.testBit i) h
    simpa [Nat.testBit_and, hmi] using h'
  have hw (i : ℕ) (u : ℝ) (hu : 0 ≤ u) :
      (if m.testBit i then u else 0) ≤ (if n.testBit i then u else 0) := by
    by_cases hm : m.testBit i = true
    · simp [hm,hbit i hm]
    · by_cases hn : n.testBit i = true <;> simp [hm,hn,hu]
  exact add_le_add (add_le_add (add_le_add (hw _ _ (mul_nonneg hx.1 hy.1))
    (hw _ _ (mul_nonneg hx.1 (sub_nonneg.mpr hy.2))))
    (hw _ _ (mul_nonneg (sub_nonneg.mpr hx.2) hy.1)))
    (hw _ _ (mul_nonneg (sub_nonneg.mpr hx.2) (sub_nonneg.mpr hy.2)))

private theorem flip (x : ℝ) (h : x ∈ Icc 0 1) : 1-x ∈ Icc 0 1 :=
  ⟨by linarith only [h.2], by linarith only [h.1]⟩

private theorem line (y : ℝ) (_ : y ∈ Icc 0 1) : y*(1-y) ≤ 1/4 := by
  nlinarith only [sq_nonneg (y-1/2)]

private theorem path (x y : ℝ) (_ : x ∈ Icc 0 1) (_ : y ∈ Icc 0 1) :
    x*y*(1-x*y) ≤ 1/4 := by nlinarith only [sq_nonneg (x*y-1/2)]

private theorem mixed_half (x y z : ℝ) (hx : x ∈ Icc 0 (1/2)) (hy : y ∈ Icc 0 1)
    (hz : z ∈ Icc 0 1) : (1-x*y)*(1-(1-x)*z)*(y*z) ≤ 1/4 := by
  have hxy := mul_le_mul_of_nonneg_left (show 1+y ≤ 2 by linarith only [hy.2]) hx.1
  have hfirst : y*(1-x*y) ≤ 1-x := by
    have := mul_nonneg (sub_nonneg.mpr hy.2) (show 0 ≤ 1-x*(1+y) by linarith only [hxy,hx.2])
    nlinarith only [this]
  have hz1 := mul_le_mul_of_nonneg_right (show 1-x ≤ 1 by linarith only [hx.1]) hz.1
  have hfactor : 0 ≤ z*(1-(1-x)*z) :=
    mul_nonneg hz.1 (by linarith only [hz1,hz.2])
  have hprod := mul_le_mul_of_nonneg_right hfirst hfactor
  nlinarith only [hprod,sq_nonneg ((1-x)*z-1/2)]

set_option linter.unnecessarySeqFocus false in
private theorem mixed (x y z : ℝ) (hx : x ∈ Icc 0 1) (hy : y ∈ Icc 0 1)
    (hz : z ∈ Icc 0 1) : (1-x*y)*(1-(1-x)*z)*(y*z) ≤ 1/4 := by
  by_cases hh : x ≤ 1/2
  · exact mixed_half x y z ⟨hx.1,hh⟩ hy hz
  · have h := mixed_half (1-x) z y ⟨sub_nonneg.mpr hx.2,by linarith only [hh]⟩ hz hy
    convert h using 1 <;> ring

private theorem same_sign (u v w : ℝ) (hu : u ∈ Icc (-1) 1) (hv : v ∈ Icc (-1) 1)
    (hw : w ∈ Icc (-1) 1) (sv : 0 ≤ v) (sw : 0 ≤ w) :
    (1-u*v)*(1-u*w)*(1-v*w) ≤ 2 := by
  have b (x : ℝ) (hx : x ∈ Icc (-1) 1) (sx : 0 ≤ x) :
      0 ≤ 1-u*x ∧ 1-u*x ≤ 1+x := by
    have h1 := mul_le_mul_of_nonneg_right hu.2 sx
    have h2 := mul_le_mul_of_nonneg_right hu.1 sx
    constructor <;> linarith only [h1,h2,hx.2]
  have hsep := mul_nonneg (sub_nonneg.mpr hv.2) (sub_nonneg.mpr hw.2)
  have h1 : (1-u*v)*(1-u*w) ≤ (1+v)*(1+w) := mul_le_mul (b v hv sv).2 (b w hw sw).2
    (b w hw sw).1 (by linarith)
  have h2 : 0 ≤ 1-v*w := by
    have hh := mul_le_mul_of_nonneg_left hw.2 sv
    linarith only [hh,hv.2]
  have h3 : (1+v)*(1+w) ≤ 2*(1+v*w) := by nlinarith only [hsep]
  have hh := mul_le_mul_of_nonneg_right (h1.trans h3) h2
  nlinarith only [hh,sq_nonneg (v*w)]

set_option linter.unnecessarySeqFocus false in
private theorem signed (u v w : ℝ) (hu : u ∈ Icc (-1) 1) (hv : v ∈ Icc (-1) 1)
    (hw : w ∈ Icc (-1) 1) : (1-u*v)*(1-u*w)*(1-v*w) ≤ 2 := by
  have hf (a : ℝ) (h : a ∈ Icc (-1) 1) : -a ∈ Icc (-1) 1 :=
    ⟨by linarith only [h.2], by linarith only [h.1]⟩
  have hu' := hf u hu
  have hv' := hf v hv
  have hw' := hf w hw
  by_cases su : 0 ≤ u <;> by_cases sv : 0 ≤ v <;> by_cases sw : 0 ≤ w
  · have h := same_sign w u v hw hu hv su sv
    convert h using 1 <;> ring
  · have h := same_sign w u v hw hu hv su sv
    convert h using 1 <;> ring
  · have h := same_sign v u w hv hu hw su sw
    convert h using 1 <;> ring
  · have h := same_sign (-u) (-v) (-w) hu' hv' hw' (by linarith only [sv]) (by linarith only [sw])
    convert h using 1 <;> ring
  · exact same_sign u v w hu hv hw sv sw
  · have h := same_sign (-v) (-u) (-w) hv' hu' hw' (by linarith only [su]) (by linarith only [sw])
    convert h using 1 <;> ring
  · have h := same_sign (-w) (-u) (-v) hw' hu' hv' (by linarith only [su]) (by linarith only [sv])
    convert h using 1 <;> ring
  · have h := same_sign (-w) (-u) (-v) hw' hu' hv' (by linarith only [su]) (by linarith only [sv])
    convert h using 1 <;> ring

private theorem xor_case (x y z : ℝ) (hx : x ∈ Icc 0 1) (hy : y ∈ Icc 0 1) (hz : z ∈ Icc 0 1) :
    (x+y-2*x*y)*(x+z-2*x*z)*(y+z-2*y*z) ≤ 1/4 := by
  have hr (a : ℝ) (h : a ∈ Icc 0 1) : 2*a-1 ∈ Icc (-1) 1 :=
    ⟨by linarith only [h.1], by linarith only [h.2]⟩
  nlinarith only [signed (2*x-1) (2*y-1) (2*z-1) (hr x hx) (hr y hy) (hr z hz)]

set_option linter.unnecessarySeqFocus false in
set_option maxHeartbeats 4000000 in
private theorem maximal_bound (m : Mask) (hm : m ∈ maximal) (x y z : ℝ)
    (hx : x ∈ Icc 0 1) (hy : y ∈ Icc 0 1) (hz : z ∈ Icc 0 1) :
    densityProduct m x y z ≤ 1/4 := by
  have hx' := flip x hx
  have hy' := flip y hy
  have hz' := flip z hz
  simp only [maximal,List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · norm_num [densityProduct, pairDensity, Nat.testBit]
  · have h := mixed x y z hx hy hz
    convert h using 1 <;> norm_num [densityProduct, pairDensity, Nat.testBit] <;> ring_nf <;> simp
  · have h := mixed (1-x) y z hx' hy hz
    convert h using 1 <;> norm_num [densityProduct, pairDensity, Nat.testBit] <;> ring_nf <;> simp
  · have h := mixed x y (1-z) hx hy hz'
    convert h using 1 <;> norm_num [densityProduct, pairDensity, Nat.testBit] <;> ring_nf <;> simp
  · have h := mixed (1-x) y (1-z) hx' hy hz'
    convert h using 1 <;> norm_num [densityProduct, pairDensity, Nat.testBit] <;> ring_nf <;> simp
  · have h := path x y hx hy
    convert h using 1 <;> norm_num [densityProduct, pairDensity, Nat.testBit] <;> ring
  · have h := path (1-x) y hx' hy
    convert h using 1 <;> norm_num [densityProduct, pairDensity, Nat.testBit] <;> ring
  · have h := line y hy
    convert h using 1 <;> norm_num [densityProduct, pairDensity, Nat.testBit] <;> ring
  · have h := mixed x (1-y) z hx hy' hz
    convert h using 1 <;> norm_num [densityProduct, pairDensity, Nat.testBit] <;> ring_nf <;> simp
  · have h := mixed (1-x) (1-y) z hx' hy' hz
    convert h using 1 <;> norm_num [densityProduct, pairDensity, Nat.testBit] <;> ring_nf <;> simp
  · have h := line z hz
    convert h using 1 <;> norm_num [densityProduct, pairDensity, Nat.testBit] <;> ring
  · have h := path (1-x) z hx' hz
    convert h using 1 <;> norm_num [densityProduct, pairDensity, Nat.testBit] <;> ring
  · have h := path x z hx hz
    convert h using 1 <;> norm_num [densityProduct, pairDensity, Nat.testBit] <;> ring
  · have h := xor_case x y z hx hy hz
    convert h using 1 <;> norm_num [densityProduct, pairDensity, Nat.testBit] <;> ring
  · have h := xor_case (1-x) y z hx' hy hz
    convert h using 1 <;> norm_num [densityProduct, pairDensity, Nat.testBit] <;> ring
  · have h := mixed y x (1-z) hy hx hz'
    convert h using 1 <;> norm_num [densityProduct, pairDensity, Nat.testBit] <;> ring
  · have h := mixed y (1-x) (1-z) hy hx' hz'
    convert h using 1 <;> norm_num [densityProduct, pairDensity, Nat.testBit] <;> ring
  · have h := path (1-y) (1-z) hy' hz'
    convert h using 1 <;> norm_num [densityProduct, pairDensity, Nat.testBit] <;> ring
  · have h := mixed z (1-x) (1-y) hz hx' hy'
    convert h using 1 <;> norm_num [densityProduct, pairDensity, Nat.testBit] <;> ring
  · have h := mixed z x (1-y) hz hx hy'
    convert h using 1 <;> norm_num [densityProduct, pairDensity, Nat.testBit] <;> ring
  · have h := mixed x (1-y) (1-z) hx hy' hz'
    convert h using 1 <;> norm_num [densityProduct, pairDensity, Nat.testBit] <;> ring_nf <;> simp
  · have h := mixed (1-x) (1-y) (1-z) hx' hy' hz'
    convert h using 1 <;> norm_num [densityProduct, pairDensity, Nat.testBit] <;> ring_nf <;> simp
  · have h := xor_case x (1-y) z hx hy' hz
    convert h using 1 <;> norm_num [densityProduct, pairDensity, Nat.testBit] <;> ring
  · have h := xor_case (1-x) (1-y) z hx' hy' hz
    convert h using 1 <;> norm_num [densityProduct, pairDensity, Nat.testBit] <;> ring
  · have h := line (1-z) hz'
    convert h using 1 <;> norm_num [densityProduct, pairDensity, Nat.testBit] <;> ring
  · have h := path (1-x) (1-z) hx' hz'
    convert h using 1 <;> norm_num [densityProduct, pairDensity, Nat.testBit] <;> ring
  · have h := path x (1-z) hx hz'
    convert h using 1 <;> norm_num [densityProduct, pairDensity, Nat.testBit] <;> ring
  · have h := mixed y x z hy hx hz
    convert h using 1 <;> norm_num [densityProduct, pairDensity, Nat.testBit] <;> ring
  · have h := mixed y (1-x) z hy hx' hz
    convert h using 1 <;> norm_num [densityProduct, pairDensity, Nat.testBit] <;> ring
  · have h := path (1-y) z hy' hz
    convert h using 1 <;> norm_num [densityProduct, pairDensity, Nat.testBit] <;> ring
  · have h := mixed (1-z) (1-x) (1-y) hz' hx' hy'
    convert h using 1 <;> norm_num [densityProduct, pairDensity, Nat.testBit] <;> ring
  · have h := mixed (1-z) x (1-y) hz' hx hy'
    convert h using 1 <;> norm_num [densityProduct, pairDensity, Nat.testBit] <;> ring
  · have h := path x (1-y) hx hy'
    convert h using 1 <;> norm_num [densityProduct, pairDensity, Nat.testBit] <;> ring
  · have h := path (1-x) (1-y) hx' hy'
    convert h using 1 <;> norm_num [densityProduct, pairDensity, Nat.testBit] <;> ring
  · have h := line (1-y) hy'
    convert h using 1 <;> norm_num [densityProduct, pairDensity, Nat.testBit] <;> ring
  · have h := mixed (1-y) x (1-z) hy' hx hz'
    convert h using 1 <;> norm_num [densityProduct, pairDensity, Nat.testBit] <;> ring
  · have h := mixed (1-y) (1-x) (1-z) hy' hx' hz'
    convert h using 1 <;> norm_num [densityProduct, pairDensity, Nat.testBit] <;> ring
  · have h := path y (1-z) hy hz'
    convert h using 1 <;> norm_num [densityProduct, pairDensity, Nat.testBit] <;> ring
  · have h := mixed z (1-x) y hz hx' hy
    convert h using 1 <;> norm_num [densityProduct, pairDensity, Nat.testBit] <;> ring
  · have h := mixed z x y hz hx hy
    convert h using 1 <;> norm_num [densityProduct, pairDensity, Nat.testBit] <;> ring
  · have h := mixed (1-y) x z hy' hx hz
    convert h using 1 <;> norm_num [densityProduct, pairDensity, Nat.testBit] <;> ring
  · have h := mixed (1-y) (1-x) z hy' hx' hz
    convert h using 1 <;> norm_num [densityProduct, pairDensity, Nat.testBit] <;> ring
  · have h := path y z hy hz
    convert h using 1 <;> norm_num [densityProduct, pairDensity, Nat.testBit] <;> ring
  · have h := mixed (1-z) (1-x) y hz' hx' hy
    convert h using 1 <;> norm_num [densityProduct, pairDensity, Nat.testBit] <;> ring
  · have h := mixed (1-z) x y hz' hx hy
    convert h using 1 <;> norm_num [densityProduct, pairDensity, Nat.testBit] <;> ring
  · norm_num [densityProduct, pairDensity, Nat.testBit]
  · have h := line x hx
    convert h using 1 <;> norm_num [densityProduct, pairDensity, Nat.testBit] <;> ring
  · have h := line (1-x) hx'
    convert h using 1 <;> norm_num [densityProduct, pairDensity, Nat.testBit] <;> ring
  · norm_num [densityProduct, pairDensity, Nat.testBit]

/-- Every triangle-free weighted graph on two points per part has pair-density
product at most one quarter. The three weights are arbitrary real numbers. -/
theorem density_product_le_quarter (a b c : Fin 16) (hf : IsTriangleFree (a.val,b.val,c.val))
    (x y z : ℝ) (hx : x ∈ Icc 0 1) (hy : y ∈ Icc 0 1) (hz : z ∈ Icc 0 1) :
    densityProduct (a.val,b.val,c.val) x y z ≤ 1/4 := by
  obtain ⟨m,hm,hsub⟩ := List.any_eq_true.mp (covered a b c hf)
  simp only [below,Bool.and_eq_true,beq_iff_eq] at hsub
  apply le_trans _ (maximal_bound m hm x y z hx hy hz)
  unfold densityProduct
  exact mul_le_mul (mul_le_mul (pair_mono _ _ hsub.1.1 _ _ hx hy)
    (pair_mono _ _ hsub.1.2 _ _ hx hz) (pair_nonneg _ _ _ hx hz) (pair_nonneg _ _ _ hx hy))
    (pair_mono _ _ hsub.2 _ _ hy hz) (pair_nonneg _ _ _ hy hz)
    (mul_nonneg (pair_nonneg _ _ _ hx hy) (pair_nonneg _ _ _ hx hz))

#print axioms density_product_le_quarter

end TuzaSplit.TripartiteTwoPoints
