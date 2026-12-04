module

public import ResidualGraph
public import PackingLeave

@[expose] public section


namespace TuzaSplit.EntropyResidualRows

open Finset SimpleGraph ResidualGraph SplitResidual

variable {V : Type*} [Fintype V] [DecidableEq V]

abbrev Obj (E : Finset (Sym2 V)) := ↥((graph E).cliqueFinset 3)

/-- The resource columns are actual edges of the residual. -/
def row (E : Finset (Sym2 V)) (t : Obj E) : Finset E :=
  (triangleEdges t.val).subtype (· ∈ E)

theorem three (E : Finset (Sym2 V)) (t : Obj E) : (row E t).card = 3 := by
  rw [row,card_subtype,filter_eq_self.mpr (triangle_of_clique E t.property).1]
  exact PackingLeave.triangle_card (triangle_of_clique E t.property)

private theorem ends {E : Finset (Sym2 V)} (e : E) (t : Obj E) (h : e ∈ row E t) :
    e.val.toFinset ⊆ t.val := by
  have he : e.val ∈ triangleEdges t.val := mem_subtype.mp h
  intro x hx
  exact (Finset.mem_sym2_iff.mp (mem_filter.mp he).1) x (Sym2.mem_toFinset.mp hx)

/-- Two distinct physical edges determine at most one triangle. -/
theorem linear (E : Finset (Sym2 V)) (e f : E) (hef : e ≠ f) :
    (univ.filter (fun t : Obj E => e ∈ row E t ∧ f ∈ row E t)).card ≤ 1 := by
  classical
  apply card_le_one.mpr
  intro t ht u hu
  obtain ⟨het,hft⟩ := (mem_filter.mp ht).2
  obtain ⟨heu,hfu⟩ := (mem_filter.mp hu).2
  let A := e.val.toFinset ∪ f.val.toFinset
  have he' : e.val ∈ triangleEdges t.val := mem_subtype.mp het
  have hf' : f.val ∈ triangleEdges t.val := mem_subtype.mp hft
  have he2 := Sym2.card_toFinset_of_not_isDiag e.val (mem_filter.mp he').2
  have hf2 := Sym2.card_toFinset_of_not_isDiag f.val (mem_filter.mp hf').2
  have hA : 3 ≤ A.card := by
    by_contra! h
    have ee : e.val.toFinset = A := eq_of_subset_of_card_le subset_union_left (by omega)
    have ff : f.val.toFinset = A := eq_of_subset_of_card_le subset_union_right (by omega)
    apply hef
    apply Subtype.ext
    apply Sym2.ext
    intro x
    rw [← Sym2.mem_toFinset, ← Sym2.mem_toFinset, ee,ff]
  have hAt : A = t.val := eq_of_subset_of_card_le (union_subset (ends e t het) (ends f t hft))
    ((mem_cliqueFinset_iff.mp t.property).2.le.trans hA)
  have hAu : A = u.val := eq_of_subset_of_card_le (union_subset (ends e u heu) (ends f u hfu))
    ((mem_cliqueFinset_iff.mp u.property).2.le.trans hA)
  exact Subtype.ext (hAt.symm.trans hAu)

theorem resources (E : Finset (Sym2 V)) (hE : E ⊆ cliqueEdges) :
    (Fintype.card E : ℝ) ≤ (Fintype.card V : ℝ)^2/2 := by
  have he := (card_le_card hE).trans_eq (card_cliqueEdges (V := V))
  rw [Nat.choose_two_right] at he
  have hl := Nat.mul_le_mul_left (Fintype.card V) (Nat.sub_le (Fintype.card V) 1)
  rw [←pow_two] at hl
  have hnat : 2*E.card ≤ (Fintype.card V)^2 := by omega
  have hr : 2*(E.card : ℝ) ≤ (Fintype.card V : ℝ)^2 := by exact_mod_cast hnat
  simp only [Fintype.card_coe]
  linarith

/-- A matching in the incidence becomes the project's existing physical packing,
with exactly the same number of pieces in the same residual. -/
theorem packing (E : Finset (Sym2 V)) (P : Finset (Obj E))
    (hP : (P : Set (Obj E)).Pairwise (fun i k => Disjoint (row E i) (row E k))) :
    ∃ Q, PurePacking E Q ∧ Q.card = P.card := by
  classical
  let g := fun t : Obj E => triangleEdges t.val
  have inj : Function.Injective g := by
    intro t u h
    apply Subtype.ext
    rw [← clique_vertices E t.property, ← clique_vertices E u.property]
    exact congrArg (fun a : Finset (Sym2 V) => a.biUnion Sym2.toFinset) h
  refine ⟨P.image g,⟨?_,?_⟩,card_image_of_injective _ inj⟩
  · intro t ht
    obtain ⟨i,_,rfl⟩ := mem_image.mp ht
    exact triangle_of_clique E i.property
  · intro t ht u hu hne
    obtain ⟨i,hi,rfl⟩ := mem_image.mp ht
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hu
    apply Finset.disjoint_left.mpr
    intro e he hf
    have heE := (triangle_of_clique E i.property).1 he
    exact Finset.disjoint_left.mp (hP hi hj (fun h => hne (congrArg g h)))
      (mem_subtype.mpr he : (⟨e,heE⟩ : E) ∈ row E i) (mem_subtype.mpr hf)

#print axioms linear
#print axioms packing
end TuzaSplit.EntropyResidualRows
