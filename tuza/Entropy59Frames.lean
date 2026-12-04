module


public import Entropy59LocalCount
public import Entropy59PhysicalGain
public import Entropy59Exceptions

@[expose] public section


namespace TuzaSplit.Entropy59Frames

open Finset WeakCutPartition

variable {V : Type} [Fintype V] {k m : ℕ}

abbrev Forward (side : V → Fin 3) := {q : V × V // side q.1 < side q.2}

def pairKey {Ω I : Type} (ep : Ω → V × V) (c : V → I) (s : Ω) :=
  (c (ep s).1, c (ep s).2)

def ordered {B : Type} (j : Fin 3) (a b : B) := if j = 2 then (b,a) else (a,b)

def sides (j : Fin 3) := ordered j j (j+1)
theorem increasing (j : Fin 3) : (sides j).1 < (sides j).2 := by fin_cases j <;> decide

abbrev Cell (c : V → Fin k) (i : Fin k) := {v // c v = i}

noncomputable def enumCell (c : V → Fin k) (i : Fin k) (h : Fintype.card (Cell c i) = m) :
    Cell c i ≃ Fin m := (Fintype.equivFin _).trans (finCongr h)

noncomputable def position [NeZero m] (c : V → Fin k) (v : V) : Fin m :=
  if h : Fintype.card (Cell c (c v)) = m then enumCell c (c v) h ⟨v,rfl⟩ else 0

structure Frame (c : V → Fin k) (side : V → Fin 3) (m : ℕ) (labels : Fin 3 → Fin k) where
  e : ∀ j, Fin m ≃ Cell c (labels j)
  side_eq : ∀ j (x : Cell c (labels j)), side x.val = j

noncomputable def makeFrame (c : V → Fin k) (side : V → Fin 3) (labels : Fin 3 → Fin k)
    (h : ∀ j, Fintype.card (Cell c (labels j)) = m)
    (hs : ∀ j (x : Cell c (labels j)), side x.val = j) : Frame c side m labels :=
  ⟨fun j => (enumCell c _ (h j)).symm,hs⟩

variable {c : V → Fin k} {side : V → Fin 3} {labels : Fin 3 → Fin k}

def vertex (F : Frame c side m labels) (j : Fin 3) (x : Fin m) : V := (F.e j x).val
omit [Fintype V] in
theorem vertex_class (F : Frame c side m labels) (j x) : c (vertex F j x) = labels j := (F.e j x).property
omit [Fintype V] in
theorem vertex_side (F : Frame c side m labels) (j x) : side (vertex F j x) = j := F.side_eq _ _

theorem position_vertex [NeZero m] (h : ∀ j, Fintype.card (Cell c (labels j)) = m)
    (hs : ∀ j (x : Cell c (labels j)), side x.val = j) (j x) :
    position c (vertex (makeFrame c side labels h hs) j x) = x := by
  classical
  let y := vertex (makeFrame c side labels h hs) j x
  have hy : c y = labels j := vertex_class _ _ _
  have same : ∀ (i : Fin k) (w : Cell c i) (hi : Fintype.card (Cell c i) = m),
      position c w.val = enumCell c i hi w := by
    intro i w hi
    obtain ⟨v,rfl⟩ := w
    simp [position,hi]
  exact (same _ _ (h j)).trans ((enumCell c _ (h j)).apply_symm_apply x)

def embed (F : Frame c side m labels) : (Fin 3 × Fin m) ↪ V where
  toFun z := vertex F z.1 z.2
  inj' := by
    rintro ⟨i,x⟩ ⟨j,y⟩ h
    obtain rfl : i=j := (vertex_side F i x).symm.trans ((congrArg side h).trans (vertex_side F j y))
    exact Prod.ext rfl ((F.e i).injective (Subtype.ext h))

def pointPair (F : Frame c side m labels) (j : Fin 3) (v : Fin m × Fin m) : Forward side :=
  ⟨ordered j (vertex F j v.1) (vertex F (j+1) v.2), by
    fin_cases j <;> simp [ordered,vertex_side]⟩

def parentPair (labels : Fin 3 → Fin k) (j : Fin 3) := ordered j (labels j) (labels (j+1))

omit [Fintype V] in
theorem chart_key (F : Frame c side m labels) (j x) :
    pairKey Subtype.val c (pointPair F j x) = parentPair labels j := by
  by_cases hj : j=2 <;> simp [pointPair,pairKey,parentPair,ordered,hj,vertex_class]

def chart {Ω : Type} (sites : Ω ≃ Forward side) (F : Frame c side m labels) (j : Fin 3) :
    (Fin m × Fin m) ↪ Ω where
  toFun x := sites.symm (pointPair F j x)
  inj' := by
    intro x y hh
    have h := congrArg Subtype.val (sites.symm.injective hh)
    have recov (i : Fin 3) {a b : Fin m} (he : vertex F i a = vertex F i b) : a = b :=
      (F.e i).injective (Subtype.ext he)
    by_cases hj : j = 2
    · change ordered j _ _ = ordered j _ _ at h
      simp only [ordered,hj,ite_true,Prod.mk.injEq] at h
      exact Prod.ext (recov _ h.2) (recov _ h.1)
    · change ordered j _ _ = ordered j _ _ at h
      simp only [ordered,hj,ite_false,Prod.mk.injEq] at h
      exact Prod.ext (recov _ h.1) (recov _ h.2)

private theorem mem_cell {U I : Type*} [Fintype U] (l : U → I) (i : I) (v : U) :
    v ∈ fiber l i ↔ l v = i := by
  classical
  exact ⟨fun h => (mem_filter.mp h).2,fun h => mem_filter.mpr ⟨mem_univ _,h⟩⟩

omit [Fintype V] in
/-- The chart covers every physical site in the parent and only those sites. -/
theorem chart_fiber {Ω : Type} [Fintype Ω] (sites : Ω ≃ Forward side)
    (F : Frame c side m labels) (j : Fin 3) :
    univ.map (chart sites F j) = fiber (pairKey (fun x => (sites x).val) c) (parentPair labels j) := by
  classical
  ext x
  constructor
  · intro h
    obtain ⟨v,_,rfl⟩ := mem_map.mp h
    apply (mem_cell _ _ _).mpr
    change pairKey Subtype.val c (sites (sites.symm (pointPair F j v))) = _
    rw [sites.apply_symm_apply]
    exact chart_key F j v
  · intro h
    have hk := (mem_cell _ _ _).mp h
    let q := (sites x).val
    change (c q.1,c q.2) = parentPair labels j at hk
    have back (i : Fin 3) (v : V) (hh : c v = labels i) :
        vertex F i ((F.e i).symm ⟨v,hh⟩) = v := congrArg Subtype.val ((F.e i).apply_symm_apply ⟨v,hh⟩)
    by_cases hj : j=2
    · simp only [parentPair,ordered,ite_eq_left hj,Prod.mk.injEq] at hk
      refine mem_map.mpr ⟨((F.e j).symm ⟨q.2,hk.2⟩,(F.e (j+1)).symm ⟨q.1,hk.1⟩),mem_univ _,?_⟩
      apply sites.injective
      change sites (sites.symm _) = _
      rw [sites.apply_symm_apply]
      apply Subtype.ext
      change ordered j _ _ = q
      simp only [ordered,ite_eq_left hj,back,Prod.mk.eta]
    · simp only [parentPair,ordered,ite_eq_right hj,Prod.mk.injEq] at hk
      refine mem_map.mpr ⟨((F.e j).symm ⟨q.1,hk.1⟩,(F.e (j+1)).symm ⟨q.2,hk.2⟩),mem_univ _,?_⟩
      apply sites.injective
      change sites (sites.symm _) = _
      rw [sites.apply_symm_apply]
      apply Subtype.ext
      change ordered j _ _ = q
      simp only [ordered,ite_eq_right hj,back,Prod.mk.eta]

#print axioms chart_fiber
end TuzaSplit.Entropy59Frames
