module

public import Entropy59GlobalPotential

@[expose] public section


namespace TuzaSplit.WeakCutPartition

open Finset

variable {A Ω I J : Type*} [Fintype Ω] [Fintype A]

/-- If a parent rectangle is enumerated by the local coordinates, each
fine cell that meets it has the same counting measure in either chart. -/
private theorem mapped_fiber (a : A ↪ Ω) (l : Ω → J) (f : J → I) (i : I)
    (ha : univ.map a = fiber (f ∘ l) i) (v : A) :
    (fiber (l ∘ a) (l (a v))).map a = fiber l (l (a v)) := by
  classical
  have inParent (w : A) : f (l (a w)) = i :=
    (mem_filter.mp (ha ▸ mem_map.mpr ⟨w,mem_univ _,rfl⟩ :
      a w ∈ fiber (f ∘ l) i)).2
  ext x
  constructor
  · intro hx
    obtain ⟨w,hw,rfl⟩ := mem_map.mp hx
    exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hw).2⟩
  · intro hx
    have hx' : l x = l (a v) := (mem_filter.mp hx).2
    have hp : x ∈ fiber (f ∘ l) i := mem_filter.mpr
      ⟨mem_univ _, (congrArg f hx').trans (inParent v)⟩
    rw [←ha] at hp
    obtain ⟨w,_,rfl⟩ := mem_map.mp hp
    exact mem_map.mpr ⟨w,mem_filter.mpr ⟨mem_univ _, hx'⟩,rfl⟩

theorem parent_mean (a : A ↪ Ω) (W : Ω → ℝ) (l : Ω → J) (f : J → I) (i : I)
    (ha : univ.map a = fiber (f ∘ l) i) (v : A) :
    mean W l (l (a v)) = mean (W ∘ a) (l ∘ a) (l (a v)) := by
  unfold mean
  rw [←mapped_fiber a l f i ha v, sum_map, card_map]
  rfl

/-- The numerator and the denominator of the charge on a physical
parent pair are computed from precisely its local pairs, even if the
fine partition has empty labels or unequal cells. -/
theorem parent_charge (a : A ↪ Ω) (W : Ω → ℝ) (l : Ω → J) (f : J → I) (i : I)
    (ha : univ.map a = fiber (f ∘ l) i) :
    let W' := W ∘ a
    let c := (∑ v, W' v) / Fintype.card A
    increment W l f i / cellMass W (f ∘ l) i =
      (∑ v : A, (let d := mean W' (l ∘ a) (l (a v)); d * Real.log d - c * Real.log c)) /
        (∑ v, W' v) := by
  classical
  intro W' c
  have coarse : mean W (f ∘ l) i = c := by
    unfold mean
    rw [←ha,sum_map,card_map,card_univ]
    rfl
  unfold increment cellMass
  rw [coarse,←ha,sum_map,sum_map]
  apply congrArg₂ (· / ·) _ rfl
  apply sum_congr rfl
  intro v _
  rw [parent_mean a W l f i ha v]

#print axioms parent_charge

end TuzaSplit.WeakCutPartition
