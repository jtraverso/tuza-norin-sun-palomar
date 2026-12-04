module

public import CappedPackingDual
public import Entropy59Selection

@[expose] public section


namespace TuzaSplit.Entropy59PackingLayer

open Finset TuzaSplit.Entropy93 TuzaSplit.CappedPackingDual

variable {T E : Type*} [Fintype T] [Fintype E] [DecidableEq E]

/-- The rows can be the actual triangles of a graph and the columns its edges. -/
def incidence (row : T → Finset E) (t : T) (e : E) : ℝ := if e ∈ row t then 1 else 0

omit [Fintype T] [Fintype E] in
private theorem binary (row : T → Finset E) (t : T) (e : E) :
    incidence row t e = 0 ∨ incidence row t e = 1 := by
  by_cases he : e ∈ row t <;> simp [incidence, he]

omit [Fintype T] in
private theorem physical_price (row : T → Finset E) (z : E → ℝ) (t : T) :
    price (incidence row) z t = ∑ e ∈ row t, z e := by
  classical
  simp [price, incidence, mul_ite]

omit [Fintype E] in
private theorem physical_load (row : T → Finset E) (w : T → ℝ) (e : E) :
    load (incidence row) w e = ∑ t ∈ univ.filter (fun t => e ∈ row t), w t := by
  classical
  simp [load, incidence, mul_ite, Finset.sum_filter]

private theorem mass_bound (row : T → Finset E) (hthree : ∀ t, (row t).card = 3)
    (u : T → ℝ) (hu : ∀ e, load (incidence row) u e ≤ 1) :
    3 * (∑ t, u t) ≤ (Fintype.card E : ℝ) := by
  classical
  have ht : (∑ e, load (incidence row) u e) = 3 * ∑ t, u t := by
    unfold load
    rw [sum_comm, Finset.mul_sum]
    apply sum_congr rfl
    intro t _
    rw [← Finset.mul_sum]
    simp [incidence, hthree, mul_comm]
  rw [← ht]
  simpa using sum_le_sum (s := (univ : Finset E)) (fun e _ => hu e)

/-- An actual capped packing and price vector can be fixed first. For any
unrestricted feasible packing whose mass exceeds this optimum by the stated
amount, restricting that very packing to a single price level supplies the
mass required by the 59-level construction. The restriction keeps unit loads. -/
theorem physical_heavy_layer (row : T → Finset E) (hthree : ∀ t, (row t).card = 3)
    (n b : ℝ) (hn : 0 < n) (hb : 0 ≤ b) (hE : (Fintype.card E : ℝ) ≤ n^2/2) :
    ∃ (w : T → ℝ) (z : E → ℝ), w ∈ Set.Icc 0 (fun _ => b) ∧
      z ∈ Set.Icc 0 (fun _ => 1) ∧ (∀ e, (∑ t ∈ univ.filter (fun t => e ∈ row t), w t) ≤ 1) ∧
      (∑ t, w t) = (∑ e, z e) + ∑ t, b * max 0 (1 - ∑ e ∈ row t, z e) ∧
      ∀ u : T → ℝ, 0 ≤ u → (∀ e, (∑ t ∈ univ.filter (fun t => e ∈ row t), u t) ≤ 1) →
      99/(100*(scale : ℝ))*n^2 ≤ (∑ t, u t) - ∑ t, w t →
        ∃ s ∈ Set.Ioc (0 : ℝ) 1, let M := ⌈3/s⌉₊
          let v := fun t => if s ≤ max 0 (1 - ∑ e ∈ row t, z e) then u t else 0
          (3*((M : ℝ)*tagFactor M)/(198*(scale : ℝ)))*n^2 < ∑ t, v t ∧
          ∀ e, (∑ t ∈ univ.filter (fun t => e ∈ row t), v t) ≤ 1 := by
  classical
  obtain ⟨w,z,hw,hz,hL,he,hgap⟩ :=
    deficit_bridge (incidence row) (binary row) (fun _ => b) (fun _ => hb)
  simp only [physical_load] at hL hgap
  simp only [physical_price] at he hgap
  refine ⟨w,z,hw,hz,hL,he,?_⟩
  intro u hu hload hcost
  let d := fun t => max 0 (1 - ∑ e ∈ row t, z e)
  let unorm := fun t => u t / n^2
  have hpos : 0 < n^2 := sq_pos_of_pos hn
  have hsum : (∑ t, unorm t) ≤ 1/6 := by
    have hm := mass_bound row hthree u (fun e => (physical_load row u e).le.trans (hload e))
    unfold unorm
    rw [← sum_div, div_le_iff₀ hpos]
    linarith
  have hsumd : ∑ t, unorm t * d t = (∑ t, u t*d t)/n^2 := by
    rw [sum_div]
    apply sum_congr rfl
    intro t _
    unfold unorm
    ring
  have hd (t : T) (_ : t ∈ univ) : d t ∈ Set.Icc (0 : ℝ) 1 := by
    refine ⟨le_max_left _ _, max_le (by norm_num) ?_⟩
    have : 0 ≤ ∑ e ∈ row t, z e := sum_nonneg (fun e _ => hz.1 e)
    linarith
  have hr : 99/(100*(scale : ℝ)) ≤ ∑ t, unorm t * d t := by
    rw [hsumd, le_div_iff₀ hpos]
    exact hcost.trans (hgap u hu hload)
  obtain ⟨s,hs,hm⟩ := exists_entropy59_layer univ unorm d
    (fun t _ => div_nonneg (hu t) hpos.le) hd hsum hr
  refine ⟨s,hs,?_,?_⟩
  · let v := fun t => if s ≤ d t then u t else 0
    have hmass : layerMass univ unorm d s = (∑ t, v t)/n^2 := by
      rw [layerMass, sum_div]
      apply sum_congr rfl
      intro t _
      by_cases h : s ≤ d t <;> simp [Set.indicator, h, v, unorm]
    rw [hmass] at hm
    exact (lt_div_iff₀ hpos).mp hm
  · intro e
    refine le_trans (sum_le_sum (fun t _ => ?_)) (hload e)
    split_ifs
    · exact le_rfl
    · exact hu t

#print axioms physical_heavy_layer

end TuzaSplit.Entropy59PackingLayer
