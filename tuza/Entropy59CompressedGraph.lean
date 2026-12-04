module

public import Entropy59Pruning
public import ThreeMomentCompression
public import Mathlib.LinearAlgebra.Matrix.Notation

@[expose] public section


namespace TuzaSplit.Entropy59Pruning

open Finset

/-- A probability on each of the three finite vertex classes, with cyclically
oriented incidence matrices. Vertex weights may be zero. -/
structure WeightedTriple where
  A : Type
  B : Type
  C : Type
  [fa : Fintype A]
  [fb : Fintype B]
  [fc : Fintype C]
  p : A → ℝ
  q : B → ℝ
  r : C → ℝ
  p0 : ∀ i, 0 ≤ p i
  q0 : ∀ i, 0 ≤ q i
  r0 : ∀ i, 0 ≤ r i
  p1 : ∑ i, p i = 1
  q1 : ∑ i, q i = 1
  r1 : ∑ i, r i = 1
  ab : A → B → Bool
  bc : B → C → Bool
  ca : C → A → Bool

attribute [instance] WeightedTriple.fa WeightedTriple.fb WeightedTriple.fc

namespace WeightedTriple

def rot (G : WeightedTriple) : WeightedTriple :=
  ⟨G.B,G.C,G.A,G.q,G.r,G.p,G.q0,G.r0,G.p0,G.q1,G.r1,G.p1,G.bc,G.ca,G.ab⟩

def leftD (G : WeightedTriple) := edgeDensity G.p G.q G.ab
def middleD (G : WeightedTriple) := edgeDensity G.q G.r G.bc
def rightD (G : WeightedTriple) := edgeDensity G.r G.p G.ca
def productD (G : WeightedTriple) := G.leftD*G.middleD*G.rightD
def triangles (G : WeightedTriple) := triDensity G.p G.q G.r G.ab G.bc (fun a c => G.ca c a)

theorem rot_triangles (G : WeightedTriple) : G.rot.triangles = G.triangles := by
  unfold triangles triDensity
  dsimp only [rot]
  rw [sum_comm_cycle]
  apply sum_congr rfl
  intro a _
  apply sum_congr rfl
  intro b _
  apply sum_congr rfl
  intro c _
  simp [Bool.and_comm,Bool.and_assoc,mul_comm,mul_assoc]

theorem rot_product (G : WeightedTriple) : G.rot.productD = G.productD := by
  change G.middleD*G.rightD*G.leftD = G.leftD*G.middleD*G.rightD
  ring

def repA (G : WeightedTriple) {I : Type} [Fintype I] (f : I → G.A) (w : I → ℝ)
    (hw : ∀ i, 0 ≤ w i) (h1 : ∑ i, w i = 1) : WeightedTriple :=
  ⟨I,G.B,G.C,w,G.q,G.r,hw,G.q0,G.r0,h1,G.q1,G.r1,
    (fun i b => G.ab (f i) b),G.bc,(fun c i => G.ca c (f i))⟩

def leftRow (G : WeightedTriple) (a : G.A) := ∑ b, if G.ab a b then G.q b else 0
def rightRow (G : WeightedTriple) (a : G.A) := ∑ c, if G.ca c a then G.r c else 0
def triRow (G : WeightedTriple) (a : G.A) :=
  ∑ b, ∑ c, if G.ab a b && G.bc b c && G.ca c a then G.q b*G.r c else 0

theorem left_sum (G : WeightedTriple) : G.leftD = ∑ a, G.p a*G.leftRow a := by
  simp [leftD,edgeDensity,leftRow,mul_sum,mul_ite]
theorem right_sum (G : WeightedTriple) : G.rightD = ∑ a, G.p a*G.rightRow a := by
  unfold rightD edgeDensity
  rw [sum_comm]
  simp [rightRow,mul_sum,mul_ite,mul_comm]
theorem tri_sum (G : WeightedTriple) : G.triangles = ∑ a, G.p a*G.triRow a := by
  simp [triangles,triDensity,triRow,mul_sum,mul_ite,mul_assoc]

private theorem four_first (G : WeightedTriple) :
    ∃ H : WeightedTriple, Fintype.card H.A ≤ 4 ∧
      Fintype.card H.B = Fintype.card G.B ∧ Fintype.card H.C = Fintype.card G.C ∧
      H.productD = G.productD ∧ H.triangles = G.triangles := by
  classical
  let mom (a : G.A) : Fin 3 → ℝ := ![G.leftRow a,G.rightRow a,G.triRow a]
  obtain ⟨I,inst,hcard,f,w,hw,h1,he⟩ :=
    ThreeMomentCompression.compress G.p mom G.p0 G.p1
  let _ := inst
  let H := G.repA f w (fun i => (hw i).le) h1
  have hl : H.leftD = G.leftD := by
    rw [left_sum,left_sum]
    exact he 0
  have hr : H.rightD = G.rightD := by
    rw [right_sum,right_sum]
    exact he 1
  have ht : H.triangles = G.triangles := by
    rw [tri_sum,tri_sum]
    exact he 2
  exact ⟨H,hcard,rfl,rfl,by unfold productD; rw [hl,hr]; rfl,ht⟩

/-- A single weighted graph with at most four representatives in each part
preserves both the product of pair densities and the triangle density. -/
theorem compress_to_four (G : WeightedTriple) :
    ∃ H : WeightedTriple,
      Fintype.card H.A ≤ 4 ∧ Fintype.card H.B ≤ 4 ∧ Fintype.card H.C ≤ 4 ∧
      H.productD = G.productD ∧ H.triangles = G.triangles := by
  obtain ⟨G₁,a1,_,_,d1,t1⟩ := four_first G
  obtain ⟨G₂,a2,_,c2,d2,t2⟩ := four_first G₁.rot
  obtain ⟨G₃,a3,b3,c3,d3,t3⟩ := four_first G₂.rot
  change Fintype.card G₂.C = Fintype.card G₁.A at c2
  change Fintype.card G₃.B = Fintype.card G₂.C at b3
  change Fintype.card G₃.C = Fintype.card G₂.A at c3
  refine ⟨G₃,a3,by omega,by omega,?_,?_⟩
  · rwa [d3,rot_product,d2,rot_product]
  · rwa [t3,rot_triangles,t2,rot_triangles]

#print axioms compress_to_four

end WeightedTriple

end TuzaSplit.Entropy59Pruning
