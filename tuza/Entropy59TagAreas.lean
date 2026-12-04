module

public import Entropy59ReferenceLift
public import Entropy59Selection
public import Entropy59ReferenceCharge

@[expose] public section


namespace TuzaSplit.Entropy59TagAreas

open Finset Entropy59Exceptions Entropy59ReferenceLift Entropy93
open scoped Sym2

def ends (i : Fin 3) : Fin 3 × Fin 3 := ![(1,2),(0,2),(0,1)] i

def tag {V : Type*} (a : Fin 3 ↪ V) (p : Sym2 V → ℕ) (i : Fin 3) : ℕ :=
  p s(a (ends i).1,a (ends i).2)

def step (q : ℕ) (i : Fin 3) (d : ℕ) := if i = 1 then q-d else d

private theorem perm_ends {V : Type*} (a : Fin 3 ↪ V) (σ : Equiv.Perm (Fin 3))
    (i : Fin 3) : s(a (σ (ends i).1),a (σ (ends i).2)) =
      s(a (ends (σ i)).1,a (ends (σ i)).2) := by
  have H : ∀ (σ : Equiv.Perm (Fin 3)) (i : Fin 3),
      s(σ (ends i).1,σ (ends i).2) = s((ends (σ i)).1,(ends (σ i)).2) := by decide
  exact congrArg (Sym2.map a) (H σ i)

private theorem perm_sum (i : Fin 3) (f : Fin 3 → ℝ) :
    (∑ σ : Equiv.Perm (Fin 3), f (σ i)) = 2*∑ k, f k := by
  classical
  have count : ∀ i k : Fin 3, (univ.filter (fun σ : Equiv.Perm (Fin 3) => σ i = k)).card = 2 :=
    by decide
  calc
    _ = ∑ k : Fin 3, ∑ σ : Equiv.Perm (Fin 3), if σ i = k then f k else 0 := by
      rw [sum_comm]
      simp
    _ = _ := by
      rw [mul_sum]
      apply sum_congr rfl
      intro k _
      rw [←sum_filter]
      simp [count]

private theorem phase {V : Type*} {L : ℕ}
    (a : Fin 3 ↪ V) (p : Sym2 V → ℕ) (σ : Equiv.Perm (Fin 3)) (q : ℕ)
    (h : p s(a (σ 0),a (σ 1)) + p s(a (σ 1),a (σ 2)) + p s(a (σ 0),a (σ 2)) = q)
    (i : Fin 3) (b : ZMod L) :
    let off : ZMod L := if i = 0 then p s(a (σ 0),a (σ 1)) else 0
    ((point a p (σ,b)) (ends i).1).2.2 = b+off ∧
    ((point a p (σ,b)) (ends i).2).2.2 = b+off+step q i (tag a p (σ i)) := by
  intro off
  have ht : tag a p (σ i) = p s(a (σ (ends i).1),a (σ (ends i).2)) := by
    rw [perm_ends]; rfl
  have sub : q-p s(a (σ 0),a (σ 2)) = p s(a (σ 0),a (σ 1)) + p s(a (σ 1),a (σ 2)) := by omega
  rw [ht]
  fin_cases i <;> simp [point,ends,off,step,sub,add_assoc]

private theorem sum_translate {L : ℕ} [NeZero L] (o d u v : ZMod L) (w : ℝ) :
    (∑ t, if t+o = u ∧ t+o+d = v then w else 0) = if u+d=v then w else 0 := by
  classical
  by_cases h : u+d=v
  · rw [ite_eq_left h]
    have hi t : (t+o=u ∧ t+o+d=v) ↔ t=u-o := by
      constructor
      · exact fun hh => eq_sub_iff_add_eq.mpr hh.1
      · rintro rfl; simp [h]
    simp [hi]
  · rw [ite_eq_right h]
    apply sum_eq_zero
    intro t _
    apply ite_eq_right
    rintro ⟨ht,hd⟩
    exact h (ht ▸ hd)

/-- Mass of one actual cell in a forward pair of parts. There is one
position per original vertex at each end of the cell. -/
noncomputable def cell {V : Type*} [Fintype V] (L : ℕ)
    (W : (Fin 3 × V × ZMod L) × (Fin 3 × V × ZMod L) → ℝ)
    (r : Fin 3) (u v : ZMod L) : ℝ :=
  ∑ x : V, ∑ y : V, W (((ends r).1,x,u),((ends r).2,y,v))

open scoped Classical in
private theorem cell_one {B T D : Type*} [Fintype B] [DecidableEq B] [DecidableEq D]
    (a : T → Fin 3 ↪ (Fin 3 × B × D)) (hpart : ∀ t i, (a t i).1 = i)
    (t : T) (w : ℝ) (i j : Fin 3) (hij : i ≠ j) (u v : D) :
    (∑ x : B, ∑ y : B, if Uses a t ((i,x,u),(j,y,v)) then w else 0) =
      if (a t i).2.2 = u ∧ (a t j).2.2 = v then w else 0 := by
  classical
  have hi (x y : B) : Uses a t ((i,x,u),(j,y,v)) ↔
      (a t i).2.1 = x ∧ (a t j).2.1 = y ∧ (a t i).2.2=u ∧ (a t j).2.2=v := by
    constructor
    · rintro ⟨i',j',_,h,h'⟩
      have hx : i'=i := (hpart t i').symm.trans (congrArg Prod.fst h)
      have hy : j'=j := (hpart t j').symm.trans (congrArg Prod.fst h')
      subst i'; subst j'
      exact ⟨congrArg (fun z => z.2.1) h,congrArg (fun z => z.2.1) h',
        congrArg (fun z => z.2.2) h,congrArg (fun z => z.2.2) h'⟩
    · rintro ⟨rfl,rfl,rfl,rfl⟩
      exact ⟨i,j,hij,Prod.ext (hpart t i) rfl,Prod.ext (hpart t j) rfl⟩
  simp only [hi]
  by_cases h : (a t i).2.2=u ∧ (a t j).2.2=v
  · simp [h,ite_and]
  · simp [h]

/-- The adjusted-tag histogram of the original triangles computes every
individual cell of the actual cyclic reference packing. -/
theorem reference_cell {V : Type*} [Fintype V] [DecidableEq V] {L : ℕ} [NeZero L]
    (F : Finset (Finset (Sym2 V))) (a : Finset (Sym2 V) → Fin 3 ↪ V)
    (p : Finset (Sym2 V) → Sym2 V → ℕ) (w : Finset (Sym2 V) → ℝ) (q : ℕ)
    (hs : ∀ T ∈ F, ∀ σ : Equiv.Perm (Fin 3),
      p T s(a T (σ 0),a T (σ 1)) + p T s(a T (σ 1),a T (σ 2)) +
      p T s(a T (σ 0),a T (σ 2)) = q)
    (i : Fin 3) (u v : ZMod L) :
    cell L (edgeLoad (reference F a p) (weight F w)) i u v =
      2 * ∑ T ∈ F, ∑ k : Fin 3, if u + step q i (tag (a T) (p T) k) = v then w T else 0 := by
  classical
  let A := reference (L:=L) F a p
  have hpart (t : Index F L) (i) : (A t i).1=i := rfl
  have hij : (ends i).1 ≠ (ends i).2 := (by decide : ∀ r : Fin 3, (ends r).1 ≠ (ends r).2) i
  unfold cell edgeLoad
  rw [sum_comm_cycle (f := fun (x y : V) (t : Index F L) =>
    if Uses A t (((ends i).1,x,u),((ends i).2,y,v)) then weight F w t else 0)]
  have he (t : Index F L) := cell_one A hpart t (weight F w t) _ _ hij u v
  simp_rw [he]
  rw [Fintype.sum_prod_type]
  rw [mul_sum]
  rw [←sum_coe_sort F (fun T =>
    2 * ∑ k : Fin 3, if u + step q i (tag (a T) (p T) k) = v then w T else 0)]
  apply sum_congr rfl
  intro T _
  rw [Fintype.sum_prod_type,←perm_sum i]
  apply sum_congr rfl
  intro σ _
  have ph := phase (a T) (p T) σ q (hs T T.property σ) i (L:=L)
  change (∑ b : ZMod L, if ((point (a T) (p T) (σ,b)) (ends i).1).2.2=u ∧
    ((point (a T) (p T) (σ,b)) (ends i).2).2.2=v then w T else 0) = _
  simp_rw [(fun b => (ph b).1),(fun b => (ph b).2)]
  exact sum_translate _ _ _ _ _

#print axioms reference_cell

private theorem step_inj {L q d j : ℕ} {r : Fin 3} (hL : q<L) (hd : d ≤ q)
    (hj : j ≤ q) (u : ZMod L) :
    u+(step q r d : ℕ) = u+(step q r j : ℕ) ↔ d=j := by
  constructor
  · intro h
    have he : (step q r d : ZMod L) = (step q r j : ZMod L) := add_left_cancel h
    have lt1 : step q r d < L := by unfold step; split <;> omega
    have lt2 : step q r j < L := by unfold step; split <;> omega
    have m := congrArg ZMod.val he
    rw [ZMod.val_natCast_of_lt lt1,ZMod.val_natCast_of_lt lt2] at m
    unfold step at m
    split at m <;> omega
  · rintro rfl; rfl

theorem reference_tag_cell {V : Type*} [Fintype V] [DecidableEq V] {L : ℕ} [NeZero L]
    (F : Finset (Finset (Sym2 V))) (a : Finset (Sym2 V) → Fin 3 ↪ V)
    (p : Finset (Sym2 V) → Sym2 V → ℕ) (w : Finset (Sym2 V) → ℝ) (q : ℕ)
    (hs : ∀ T ∈ F, ∀ σ : Equiv.Perm (Fin 3),
      p T s(a T (σ 0),a T (σ 1)) + p T s(a T (σ 1),a T (σ 2)) +
      p T s(a T (σ 0),a T (σ 2)) = q)
    (hL : q < L) (H : ℝ) (hH : H ≠ 0) (r : Fin 3) (u : ZMod L) (d : ℕ) (hd : d ≤ q) :
    cell L (edgeLoad (reference F a p) (weight F w)) r u (u + (step q r d : ℕ)) =
    (6*H)*tagHistogram F (fun T => w T/H) (fun T => tag (a T) (p T)) d := by
  rw [reference_cell F a p w q hs]
  simp only [tagHistogram,mul_sum]
  apply sum_congr rfl
  intro T hT
  apply sum_congr rfl
  intro k _
  have hh := hs T hT (Equiv.refl _)
  simp only [Equiv.refl_apply] at hh
  have hb : tag (a T) (p T) k ≤ q := by
    fin_cases k <;> simp [tag,ends] <;> omega
  simp only [step_inj hL hb hd]
  split
  · field_simp
    ring
  · simp

#print axioms reference_tag_cell

/-- Sum any statistic vanishing at zero over an entire row of the real
partition, including all label differences outside the support. -/
theorem reference_row {V : Type*} [Fintype V] [DecidableEq V] {L : ℕ} [NeZero L]
    (F : Finset (Finset (Sym2 V))) (a : Finset (Sym2 V) → Fin 3 ↪ V)
    (p : Finset (Sym2 V) → Sym2 V → ℕ) (w : Finset (Sym2 V) → ℝ) (q : ℕ)
    (hs : ∀ T ∈ F, ∀ σ : Equiv.Perm (Fin 3),
      p T s(a T (σ 0),a T (σ 1)) + p T s(a T (σ 1),a T (σ 2)) +
      p T s(a T (σ 0),a T (σ 2)) = q)
    (hL : q < L) (H : ℝ) (hH : H ≠ 0) (r : Fin 3) (u : ZMod L)
    (f : ℝ → ℝ) (hf : f 0 = 0) :
    (∑ v : ZMod L, f (cell L (edgeLoad (reference F a p) (weight F w)) r u v)) =
    ∑ d ∈ range (q+1), f ((6*H)*tagHistogram F (fun T => w T/H) (fun T => tag (a T) (p T)) d) := by
  classical
  let M := cell L (edgeLoad (reference F a p) (weight F w)) r u
  let g (d : ℕ) : ZMod L := u + (step q r d : ℕ)
  change (∑ v, f (M v)) = _
  calc
    _ = ∑ v ∈ (range (q+1)).image g, f (M v) := by
      symm
      refine sum_subset (subset_univ _) ?_
      intro v _ hv
      suffices hz : M v=0 by simp [hz,hf]
      dsimp only [M]
      rw [reference_cell F a p w q hs]
      suffices hzero : (∑ T ∈ F, ∑ k : Fin 3,
          if u + step q r (tag (a T) (p T) k) = v then w T else 0)=0 by rw [hzero,mul_zero]
      apply sum_eq_zero
      intro T hT
      apply sum_eq_zero
      intro k _
      apply ite_eq_right
      intro he
      apply hv
      apply mem_image.mpr
      refine ⟨tag (a T) (p T) k,mem_range.mpr ?_,he⟩
      have hh := hs T hT (Equiv.refl _)
      simp only [Equiv.refl_apply] at hh
      fin_cases k <;> simp [tag,ends] <;> omega
    _ = ∑ d ∈ range (q+1), f (M (g d)) := by
      apply sum_image
      intro x hx y hy h
      exact (step_inj hL (Nat.le_of_lt_succ (mem_range.mp hx))
        (Nat.le_of_lt_succ (mem_range.mp hy)) u).mp h
    _ = _ := by
      apply sum_congr rfl
      intro d hd
      exact congrArg f (reference_tag_cell F a p w q hs hL H hH r u d
        (Nat.le_of_lt_succ (mem_range.mp hd)))

#print axioms reference_row

/-- Entropy of the physical initial partition, counted on forward part
pairs once, with one vertex of each original type per cyclic label. -/
noncomputable def initialPotential {V : Type*} [Fintype V] (L : ℕ) [NeZero L]
    (W : (Fin 3 × V × ZMod L) × (Fin 3 × V × ZMod L) → ℝ) : ℝ :=
  (∑ r : Fin 3, ∑ u : ZMod L, ∑ v : ZMod L,
    cell L W r u v * Real.log (cell L W r u v / (Fintype.card V : ℝ)^2)) /
    (Fintype.card (Fin 3 × V × ZMod L) : ℝ)^2

theorem reference_potential {V : Type*} [Fintype V] [DecidableEq V] {L : ℕ} [NeZero L]
    (F : Finset (Finset (Sym2 V))) (a : Finset (Sym2 V) → Fin 3 ↪ V)
    (p : Finset (Sym2 V) → Sym2 V → ℕ) (w : Finset (Sym2 V) → ℝ) (q : ℕ)
    (hs : ∀ T ∈ F, ∀ σ : Equiv.Perm (Fin 3),
      p T s(a T (σ 0),a T (σ 1)) + p T s(a T (σ 1),a T (σ 2)) +
      p T s(a T (σ 0),a T (σ 2)) = q)
    (hL : L = 2*(q+1)) (hn : 0 < Fintype.card V) (H : ℝ) (hH : H ≠ 0) :
    let P := tagHistogram F (fun T => w T/H) (fun T => tag (a T) (p T))
    let ρ := (6*(L:ℝ)*H)/(Fintype.card (Fin 3 × V × ZMod L) : ℝ)^2
    initialPotential L (edgeLoad (reference F a p) (weight F w)) =
      3*ρ*(∑ d ∈ range (q+1), P d * Real.log (18*((q+1:ℕ):ℝ)*ρ*P d)) := by
  intro P ρ
  have hn' : (Fintype.card V : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have hl : (L:ℝ) ≠ 0 := by exact_mod_cast NeZero.ne L
  have N : (Fintype.card (Fin 3 × V × ZMod L) : ℝ) = 3*((Fintype.card V : ℝ)*(L:ℝ)) := by
    simp [Fintype.card_prod,ZMod.card]
  have ml : (L:ℝ)=2*((q+1 : ℕ):ℝ) := by exact_mod_cast hL
  have scalar : 6*H/(Fintype.card V : ℝ)^2 = 18*((q+1:ℕ):ℝ)*ρ := by
    dsimp only [ρ]
    rw [N]
    field_simp
    rw [ml]
    ring
  let f (z : ℝ) := z * Real.log (z / (Fintype.card V : ℝ)^2)
  have row (r : Fin 3) (u : ZMod L) := reference_row F a p w q hs (by omega : q<L) H hH r u f (by simp [f])
  let S := ∑ d ∈ range (q+1), P d * Real.log (18*((q+1:ℕ):ℝ)*ρ*P d)
  have rhs : (∑ d ∈ range (q+1), f ((6*H)*P d)) = 6*H*S := by
    rw [show 6*H*S = ∑ d ∈ range (q+1), 6*H*(P d * Real.log (18*((q+1:ℕ):ℝ)*ρ*P d)) from mul_sum ..]
    apply sum_congr rfl
    intro d _
    have e : (6*H*P d)/(Fintype.card V : ℝ)^2 = 18*((q+1:ℕ):ℝ)*ρ*P d := by rw [←scalar]; ring
    simp only [f,e]
    ring
  change ((∑ r : Fin 3, ∑ u : ZMod L, ∑ v : ZMod L, f (cell L _ r u v)) / _) = 3*ρ*S
  have combinedRow (r : Fin 3) (u : ZMod L) :
      (∑ v : ZMod L, f (cell L (edgeLoad (reference F a p) (weight F w)) r u v)) = 6*H*S :=
    (row r u).trans rhs
  simp_rw [combinedRow]
  simp only [sum_const,card_univ,Fintype.card_fin,ZMod.card,nsmul_eq_mul,Nat.cast_ofNat]
  dsimp only [ρ]
  ring

#print axioms reference_potential

private theorem moment {X : Type*} (F : Finset X) (w : X → ℝ) (z : X → Fin 3 → ℕ)
    (q : ℕ) (h : ∀ T ∈ F, ∀ k, z T k ≤ q) (g : ℕ → ℝ) :
    (∑ d ∈ range (q+1), tagHistogram F w z d*g d) =
      ∑ T ∈ F, ∑ k, w T/3*g (z T k) := by
  simp only [tagHistogram,sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro T hT
  rw [sum_comm]
  apply sum_congr rfl
  intro k _
  simp only [ite_mul,zero_mul]
  exact sum_ite_eq_of_mem _ _ _ (mem_range.mpr (Nat.lt_succ_of_le (h T hT k)))

/-- The lower initial entropy follows for the actual lift directly from
the adjusted sum of the three tags and its selected packing mass. -/
theorem reference_initial_bound {V : Type*} [Fintype V] [DecidableEq V] {L : ℕ} [NeZero L]
    (F : Finset (Finset (Sym2 V))) (a : Finset (Sym2 V) → Fin 3 ↪ V)
    (p : Finset (Sym2 V) → Sym2 V → ℕ) (w : Finset (Sym2 V) → ℝ) (q : ℕ)
    (hq : 0 < q) (hw : ∀ T ∈ F, 0 ≤ w T) (hH : 0 < ∑ T ∈ F, w T)
    (hs : ∀ T ∈ F, ∀ σ : Equiv.Perm (Fin 3),
      p T s(a T (σ 0),a T (σ 1)) + p T s(a T (σ 1),a T (σ 2)) +
      p T s(a T (σ 0),a T (σ 2)) = q)
    (hL : L = 2*(q+1)) (hn : 0 < Fintype.card V)
    (hm : tagFactor (q+1)/(198*(scale:ℝ)) <
      (6*(L:ℝ)*(∑ T ∈ F, w T))/(Fintype.card (Fin 3 × V × ZMod L) : ℝ)^2) :
    let ρ := (6*(L:ℝ)*(∑ T ∈ F, w T))/(Fintype.card (Fin 3 × V × ZMod L) : ℝ)^2;
    -(3*ρ)*(249/10) < initialPotential L (edgeLoad (reference F a p) (weight F w)) := by
  intro ρ
  let H := ∑ T ∈ F, w T
  let z := fun T => tag (a T) (p T)
  let g := fun T => w T/H
  let P := tagHistogram F g z
  have norm : (∑ T ∈ F, g T) = 1 := by dsimp only [g]; rw [←sum_div]; exact div_self hH.ne'
  have sumtag (T) (hT : T ∈ F) : (∑ k, z T k)=q := by
    have h' := hs T hT (Equiv.refl _)
    simp only [Equiv.refl_apply] at h'
    simp [z,tag,ends,Fin.sum_univ_three]
    omega
  have hb (T) (hT : T ∈ F) (k) : z T k ≤ q := by
    rw [←sumtag T hT]
    exact single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ k)
  apply entropy59_from_tag_areas q hq P
  · intro d _
    exact sum_nonneg fun T hT => sum_nonneg fun _ _ =>
      ite_nonneg (div_nonneg (div_nonneg (hw T hT) hH.le) (by norm_num)) le_rfl
  · have h := moment F g z q hb (fun _ => 1)
    have cx (s : ℝ) : 3*(s/3)=s := by ring
    simpa [P,cx,norm] using h
  · have h := moment F g z q hb (fun d => (d : ℝ))
    change (∑ d ∈ range (q+1), tagHistogram F g z d * (d:ℝ)) = _
    rw [h]
    calc
      _ = ∑ T ∈ F, g T/3 * (q:ℝ) := by
        apply sum_congr rfl
        intro T hT
        have hr : (∑ k, (z T k : ℝ)) = (q:ℝ) := by exact_mod_cast sumtag T hT
        rw [←mul_sum,hr]
      _ = _ := by rw [←sum_mul,←sum_div,norm]; ring
  · exact hm
  · simpa only [Nat.cast_add,Nat.cast_one] using
      (reference_potential F a p w q hs hL hn H hH.ne').symm.le

#print axioms reference_initial_bound

/-- Forward pairs of physical positions, with their common initial classes
as first coordinate and their two original vertices as second coordinate. -/
abbrev Sites (V : Type*) (L : ℕ) := (Fin 3 × ZMod L × ZMod L) × (V × V)

def endpoints {V : Type*} {L : ℕ} (t : Sites V L) :
    (Fin 3 × V × ZMod L) × (Fin 3 × V × ZMod L) :=
  (((ends t.1.1).1,t.2.1,t.1.2.1), ((ends t.1.1).2,t.2.2,t.1.2.2))

private def role (i j : Fin 3) : Fin 3 := if i=1 then 0 else if j=2 then 1 else 2

/-- Every forward pair of actual vertices occurs at exactly one site. -/
def siteEquiv (V : Type*) (L : ℕ) : Sites V L ≃
    {q : (Fin 3 × V × ZMod L) × (Fin 3 × V × ZMod L) // q.1.1 < q.2.1} where
  toFun t := ⟨endpoints t,(by decide : ∀ r : Fin 3, (ends r).1 < (ends r).2) t.1.1⟩
  invFun q := ((role q.1.1.1 q.1.2.1,q.1.1.2.2,q.1.2.2.2),q.1.1.2.1,q.1.2.2.1)
  left_inv := by
    rintro ⟨⟨r,u,v⟩,x,y⟩
    simp only [endpoints,(by decide : ∀ r : Fin 3, role (ends r).1 (ends r).2=r)]
  right_inv := by
    rintro ⟨⟨⟨i,x,u⟩,⟨j,y,v⟩⟩,h⟩
    apply Subtype.ext
    have e := (by decide : ∀ i j : Fin 3, i<j → ends (role i j)=(i,j)) i j h
    simp only [endpoints,e]

private theorem proj_potential {I A : Type*} [Fintype I] [DecidableEq I] [Fintype A]
    (hA : 0 < Fintype.card A) (W : I × A → ℝ) :
    WeakCutPartition.potential W Prod.fst =
      ∑ i, (∑ b, W (i,b))*Real.log ((∑ b, W (i,b))/(Fintype.card A : ℝ)) := by
  classical
  have fibers (i : I) : WeakCutPartition.fiber (Prod.fst : I × A → I) i =
      ({i} : Finset I) ×ˢ (univ : Finset A) := by
    ext ⟨a,b⟩
    simp [WeakCutPartition.fiber,eq_comm]
  have means (i : I) : WeakCutPartition.mean W Prod.fst i =
      (∑ b, W (i,b))/(Fintype.card A : ℝ) := by
    simp [WeakCutPartition.mean,fibers]
  rw [WeakCutPartition.potential,Fintype.sum_prod_type]
  apply sum_congr rfl
  intro i _
  simp only [means,sum_const,card_univ,nsmul_eq_mul]
  have hn : (Fintype.card A : ℝ) ≠ 0 := by exact_mod_cast hA.ne'
  field_simp

/-- The initial entropy is the normalized value of the same additive
potential used during common refinement, evaluated on the forward pairs. -/
theorem actual_initial_potential {V : Type*} [Fintype V] {L : ℕ} [NeZero L]
    (W : (Fin 3 × V × ZMod L) × (Fin 3 × V × ZMod L) → ℝ)
    (hn : 0 < Fintype.card V) :
    WeakCutPartition.potential (fun t : Sites V L => W (endpoints t)) Prod.fst /
      (Fintype.card (Fin 3 × V × ZMod L) : ℝ)^2 = initialPotential L W := by
  rw [proj_potential (by simpa only [Fintype.card_prod] using Nat.mul_pos hn hn)]
  simp only [initialPotential,Fintype.sum_prod_type,cell,Fintype.card_prod,Nat.cast_mul,
    ends,endpoints,sq]

#print axioms actual_initial_potential

/-- The three oriented edges of a triangle as positions of the entropy
potential. The index specifies the missing one of the three parts. -/
def triangleSite {V T : Type*} {L : ℕ} (a : T → Fin 3 ↪ (Fin 3 × V × ZMod L))
    (t : T) (r : Fin 3) : Sites V L :=
  ((r,(a t (ends r).1).2.2,(a t (ends r).2).2.2),
    (a t (ends r).1).2.1,(a t (ends r).2).2.1)

theorem load_on_sites {V T : Type*} {L : ℕ} [Fintype T] [DecidableEq V]
    (a : T → Fin 3 ↪ (Fin 3 × V × ZMod L)) (w : T → ℝ)
    (hpart : ∀ t i, (a t i).1 = i) (s : Sites V L) :
    WeakCutPartition.referenceLoad (triangleSite a) w s = edgeLoad a w (endpoints s) := by
  classical
  have endpoint (t : T) (r : Fin 3) : endpoints (triangleSite a t r) =
      (a t (ends r).1, a t (ends r).2) := by
    apply Prod.ext
    · exact Prod.ext (hpart t _).symm rfl
    · exact Prod.ext (hpart t _).symm rfl
  have same (t : T) : Uses a t (endpoints s) ↔ triangleSite a t s.1.1 = s := by
    constructor
    · rintro ⟨i,j,_,hi,hj⟩
      have hi' : i = (ends s.1.1).1 := (hpart t _).symm.trans (congrArg Prod.fst hi)
      have hj' : j = (ends s.1.1).2 := (hpart t _).symm.trans (congrArg Prod.fst hj)
      subst i; subst j
      apply (siteEquiv V L).injective
      exact Subtype.ext ((endpoint t _).trans (Prod.ext hi hj))
    · intro h
      have he := congrArg endpoints h
      rw [endpoint] at he
      have hij := (by decide : ∀ i : Fin 3, (ends i).1 ≠ (ends i).2) s.1.1
      exact ⟨_,_,hij,congrArg Prod.fst he,congrArg Prod.snd he⟩
  unfold WeakCutPartition.referenceLoad edgeLoad
  apply sum_congr rfl
  intro t _
  rw [Finset.sum_eq_single s.1.1]
  · simp only [same]
  · intro j _ hne
    apply ite_eq_right
    exact fun h => hne (congrArg (fun y : Sites V L => y.1.1) h)
  · simp

#print axioms load_on_sites

/-- Initial bound for the very load and additive potential subsequently
used by `gain_on_survivors`. -/
theorem charged_initial_bound {V : Type*} [Fintype V] [DecidableEq V] {L : ℕ} [NeZero L]
    (F : Finset (Finset (Sym2 V))) (a : Finset (Sym2 V) → Fin 3 ↪ V)
    (p : Finset (Sym2 V) → Sym2 V → ℕ) (w : Finset (Sym2 V) → ℝ) (q : ℕ)
    (hq : 0 < q) (hw : ∀ T ∈ F, 0 ≤ w T) (hH : 0 < ∑ T ∈ F, w T)
    (hs : ∀ T ∈ F, ∀ σ : Equiv.Perm (Fin 3),
      p T s(a T (σ 0),a T (σ 1)) + p T s(a T (σ 1),a T (σ 2)) +
      p T s(a T (σ 0),a T (σ 2)) = q)
    (hL : L = 2*(q+1)) (hn : 0 < Fintype.card V)
    (hm : tagFactor (q+1)/(198*(scale:ℝ)) <
      (6*(L:ℝ)*(∑ T ∈ F, w T))/(Fintype.card (Fin 3 × V × ZMod L) : ℝ)^2) :
    let ρ := (6*(L:ℝ)*(∑ T ∈ F, w T))/(Fintype.card (Fin 3 × V × ZMod L) : ℝ)^2;
    -(3*ρ)*(249/10) <
      WeakCutPartition.potential
        (WeakCutPartition.referenceLoad (triangleSite (reference (L:=L) F a p)) (weight F w))
        Prod.fst / (Fintype.card (Fin 3 × V × ZMod L) : ℝ)^2 := by
  intro ρ
  let A := reference (L:=L) F a p
  have loads : WeakCutPartition.referenceLoad (triangleSite A) (weight F w) =
      (fun t : Sites V L => edgeLoad A (weight F w) (endpoints t)) :=
    funext fun t => load_on_sites A (weight F w) (fun _ _ => rfl) t
  rw [loads,actual_initial_potential _ hn]
  exact reference_initial_bound F a p w q hq hw hH hs hL hn hm

#print axioms charged_initial_bound

/-- Every later partition of the same sites has nonpositive potential. -/
theorem charged_potential_nonpos {V J : Type*} [Fintype V] [DecidableEq V] [Fintype J]
    {L : ℕ} [NeZero L] (F : Finset (Finset (Sym2 V))) (a : Finset (Sym2 V) → Fin 3 ↪ V)
    (p : Finset (Sym2 V) → Sym2 V → ℕ) (w : Finset (Sym2 V) → ℝ)
    (hw : ∀ T ∈ F, 0 ≤ w T) (hu : ∀ e : Sym2 V, (∑ T ∈ F with e ∈ T, w T) ≤ 1)
    (hp : ∀ T ∈ F, ∀ i j : Fin 3, i ≠ j → s(a T i,a T j) ∈ T) (c : Sites V L → J) :
    WeakCutPartition.potential
        (WeakCutPartition.referenceLoad (triangleSite (reference F a p)) (weight F w)) c ≤ 0 := by
  classical
  let A := reference (L:=L) F a p
  let W := WeakCutPartition.referenceLoad (triangleSite A) (weight F w)
  have lo (s : Sites V L) : 0 ≤ W s :=
    sum_nonneg fun t _ => sum_nonneg fun _ _ => ite_nonneg (hw _ t.1.property) le_rfl
  have hi (s : Sites V L) : W s ≤ 1 := by
    rw [show W s = edgeLoad A (weight F w) (endpoints s) from
      load_on_sites A (weight F w) (fun _ _ => rfl) s]
    exact reference_load F w a p hw hu hp _
  apply sum_nonpos
  intro s _
  have h := WeakCutPartition.mean_mem_unit W c (c s) lo hi
  exact mul_nonpos_of_nonneg_of_nonpos h.1 (Real.log_nonpos h.1 h.2)

#print axioms charged_potential_nonpos

end TuzaSplit.Entropy59TagAreas
