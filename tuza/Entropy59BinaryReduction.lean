module

public import Entropy59CompressedGraph
public import FiniteTwoPoint
public import Mathlib.Tactic.FinCases

@[expose] public section


namespace TuzaSplit.Entropy59Pruning.WeightedTriple

open Finset

def Free (G : WeightedTriple) : Prop :=
  ∀ a b c, ¬(G.ab a b = true ∧ G.bc b c = true ∧ G.ca c a = true)

private theorem rotate_free {G : WeightedTriple} (h : G.Free) : G.rot.Free := by
  rintro b c a ⟨hb,hc,ha⟩
  exact h a b c ⟨ha,hb,hc⟩

def binaryA (G : WeightedTriple) (f : Fin 2 → G.A) (x : ℝ) (hx : 0 ≤ x) (hx' : x ≤ 1) :
    WeightedTriple :=
  G.repA f ![x,1-x] (by intro i; fin_cases i <;> simp <;> linarith)
    (by simp [Fin.sum_univ_two])

private theorem binary_first (G : WeightedTriple) (h : G.Free) :
    ∃ (f : Fin 2 → G.A) (x : ℝ) (hx : 0 ≤ x) (hx' : x ≤ 1),
      (G.binaryA f x hx hx').Free ∧ G.productD ≤ (G.binaryA f x hx hx').productD := by
  classical
  obtain ⟨i,_,j,_,_,_,x,hx,hx',hl,hr⟩ := FiniteTwoPoint.two_point univ G.p
    G.leftRow G.rightRow (fun v _ => G.p0 v) G.p1 G.left_sum.symm G.right_sum.symm
  let f : Fin 2 → G.A := ![i,j]
  let H := G.binaryA f x hx hx'
  have leftP : H.leftD = G.leftD := by
    rw [left_sum]
    change (∑ a : Fin 2, ![x,1-x] a * G.leftRow (f a)) = G.leftD
    simpa [Fin.sum_univ_two,f] using hl
  have rightP : G.rightD ≤ H.rightD := by
    rw [right_sum H]
    change G.rightD ≤ ∑ a : Fin 2, ![x,1-x] a * G.rightRow (f a)
    simpa [Fin.sum_univ_two,f] using hr
  have lm : 0 ≤ G.leftD := (edge_unit _ _ _ G.p0 G.q0 G.p1 G.q1).1
  have mm : 0 ≤ G.middleD := (edge_unit _ _ _ G.q0 G.r0 G.q1 G.r1).1
  refine ⟨f,x,hx,hx',fun a b c => h (f a) b c,?_⟩
  change G.productD ≤ H.productD
  unfold productD
  rw [leftP]
  exact mul_le_mul_of_nonneg_left rightP (mul_nonneg lm mm)

/-- Suffices to test triangle-free graphs on two positions per part.
The compression can duplicate a representative and assign it zero weight. -/
theorem binary_suffices (G : WeightedTriple) (h : G.Free)
    (cube : ∀ (x y z : ℝ), 0 ≤ x → x ≤ 1 → 0 ≤ y → y ≤ 1 → 0 ≤ z → z ≤ 1 →
      ∀ (U V W : Fin 2 → Fin 2 → Bool),
        (∀ a b c, ¬(U a b = true ∧ V b c = true ∧ W c a = true)) →
        edgeDensity ![x,1-x] ![y,1-y] U * edgeDensity ![y,1-y] ![z,1-z] V *
        edgeDensity ![z,1-z] ![x,1-x] W ≤ 1/4) : G.productD ≤ 1/4 := by
  obtain ⟨f,x,hx,hx',h1,d1⟩ := binary_first G h
  let H := G.binaryA f x hx hx'
  obtain ⟨g,y,hy,hy',h2,d2⟩ := binary_first H.rot (rotate_free h1)
  let J := H.rot.binaryA g y hy hy'
  obtain ⟨k,z,hz,hz',h3,d3⟩ := binary_first J.rot (rotate_free h2)
  let K := J.rot.binaryA k z hz hz'
  have hh : H.productD ≤ J.productD := H.rot_product ▸ d2
  have hj : J.productD ≤ K.productD := J.rot_product ▸ d3
  exact d1.trans (hh.trans (hj.trans (cube z x y hz hz' hx hx' hy hy' K.ab K.bc K.ca h3)))

#print axioms binary_suffices

end TuzaSplit.Entropy59Pruning.WeightedTriple
