module

public import Entropy59Charging
public import FoxEqualChunks
public import Mathlib.Data.Fintype.BigOperators

@[expose] public section


namespace TuzaSplit.Entropy59Exceptions

open Finset

/-- Physical triangles may be repeated in this index type, for instance when
they occur as translates. Each occurrence contributes its own weight. -/
def Uses {V T : Type*} (v : T → Fin 3 ↪ V) (t : T) (q : V × V) : Prop :=
  ∃ i j : Fin 3, i ≠ j ∧ v t i = q.1 ∧ v t j = q.2

noncomputable def edgeLoad {V T : Type*} [Fintype T] (v : T → Fin 3 ↪ V)
    (w : T → ℝ) (q : V × V) : ℝ := by
  classical
  exact ∑ t, if Uses v t q then w t else 0

noncomputable def fiber {X J : Type*} [Fintype X] [DecidableEq J] (key : X → J)
    (f : X → ℝ) (j : J) : ℝ := ∑ x, if key x = j then f x else 0

private theorem fiber_sum {X J : Type*} [Fintype X] [Fintype J] [DecidableEq J]
    (key : X → J) (f : X → ℝ) : (∑ j, fiber key f j) = ∑ x, f x := by
  simp only [fiber]
  rw [sum_comm]
  simp

private theorem small_fibers {X J : Type*} [Fintype X] [Fintype J] [DecidableEq J]
    (key : X → J) (f : X → ℝ) (δ : ℝ) (hd : 0 ≤ δ) :
    let mass := fiber key f
    let area := fiber key (fun _ => (1 : ℝ))
    (∑ x, if mass (key x) < δ*area (key x) then f x else 0) ≤ δ*(Fintype.card X : ℝ) := by
  classical
  intro mass area
  let small (j : J) := mass j < δ*area j
  have H : (∑ x, if small (key x) then f x else 0) =
      ∑ j, if small j then mass j else 0 := by
    have hi (j : J) : (if small j then mass j else 0) =
        fiber key (fun x => if small (key x) then f x else 0) j := by
      by_cases h : small j
      · rw [ite_eq_left h]
        apply sum_congr rfl
        intro x _
        by_cases k : key x = j <;> simp [k,h]
      · rw [ite_eq_right h]
        symm
        apply sum_eq_zero
        intro x _
        by_cases k : key x = j <;> simp [k,h]
    simp only [hi, fiber_sum]
  change (∑ x, if small (key x) then f x else 0) ≤ _
  rw [H]
  calc
    _ ≤ ∑ j, δ*area j := by
      apply sum_le_sum
      intro j _
      split
      · exact le_of_lt (by assumption)
      · apply mul_nonneg hd
        exact sum_nonneg fun x _ => ite_nonneg (by norm_num) le_rfl
    _ = _ := by rw [←mul_sum,fiber_sum]; simp

private theorem internal_bound {V I : Type*} [Fintype V] [DecidableEq I]
    (color : V → I) (m : ℕ) (w : V × V → ℝ) (hw : ∀ q, w q ≤ 1)
    (hc : ∀ u, (univ.filter fun z => color z = color u).card ≤ m) :
    (∑ q : V × V, if color q.2 = color q.1 then w q else 0) ≤ (Fintype.card V : ℝ)*m := by
  classical
  rw [Fintype.sum_prod_type]
  calc
    _ ≤ ∑ u : V, (m : ℝ) := by
      apply sum_le_sum
      intro u _
      rw [←sum_filter]
      calc
        _ ≤ ∑ _ ∈ univ.filter (fun z => color z = color u), (1 : ℝ) := sum_le_sum (fun z _ => hw (u,z))
        _ ≤ _ := by simpa using (show ((univ.filter (fun z => color z = color u)).card : ℝ) ≤ m by
          exact_mod_cast hc u)
    _ = _ := by simp

private theorem exceptional_bound {V : Type*} [Fintype V] [DecidableEq V]
    (S : Finset V) (f : V × V → ℝ) (hf : ∀ q, f q ≤ 1) :
    (∑ q : V × V, if q.1 ∈ S then f q else 0) ≤ (S.card : ℝ)*(Fintype.card V : ℝ) := by
  classical
  calc
    _ ≤ ∑ q : V × V, if q.1 ∈ S then (1 : ℝ) else 0 := by
      apply sum_le_sum
      intro q _
      split <;> simp_all
    _ = _ := by
      rw [Fintype.sum_prod_type]
      calc
        _ = ∑ u : V, if u ∈ S then (Fintype.card V : ℝ) else 0 := by
          apply sum_congr rfl
          intro u _
          by_cases h : u ∈ S <;> simp [h]
        _ = _ := by rw [←sum_filter]; simp

/-- A cell pair is sparse if its actual load falls below its area times δ.
The area counts ordered physical positions in that pair. -/
def key {V I : Type*} (color : V → I) (q : V × V) := (color q.1,color q.2)

noncomputable def sparse {V I T : Type*} [Fintype V] [Fintype T] [DecidableEq I]
    (v : T → Fin 3 ↪ V) (w : T → ℝ) (color : V → I) (δ : ℝ) (q : V × V) : Prop :=
  fiber (key color) (edgeLoad v w) (key color q) <
    δ * fiber (key color) (fun _ => 1) (key color q)

noncomputable def survives {V I T : Type*} [Fintype V] [Fintype T] [DecidableEq V] [DecidableEq I]
    (v : T → Fin 3 ↪ V) (w : T → ℝ) (color : V → I) (X : Finset V) (δ : ℝ) (t : T) : Prop :=
  ∀ q, Uses v t q → ¬(color q.2 = color q.1 ∨ q.1 ∈ X ∨ sparse v w color δ q)

noncomputable def survivingSet {V I T : Type*} [Fintype V] [Fintype T] [DecidableEq V]
    [DecidableEq I] (v : T → Fin 3 ↪ V) (w : T → ℝ) (color : V → I)
    (X : Finset V) (δ : ℝ) : Finset T := by
  classical
  exact univ.filter (survives v w color X δ)

/-- For one physical packing, all surviving triangles have distinct regular
classes and all their class pairs have load-density at least p/10^6. -/
theorem surviving_mass {V I T : Type*} [Fintype V] [Fintype I] [Fintype T]
    [DecidableEq V] [DecidableEq I] (v : T → Fin 3 ↪ V) (w : T → ℝ)
    (color : V → I) (X : Finset V) (m : ℕ) (p : ℝ) (hp : 0 ≤ p)
    (hw : ∀ t, 0 ≤ w t) (hu : ∀ q, edgeLoad v w q ≤ 1)
    (hcell : ∀ u, (univ.filter fun z => color z = color u).card ≤ m)
    (hregular : (m : ℝ) ≤ (p/10^6)*(Fintype.card V : ℝ))
    (hexceptional : (X.card : ℝ) ≤ (p/10^6)*(Fintype.card V : ℝ))
    (hmass : ∑ t, w t = p*(Fintype.card V : ℝ)^2) :
    (1-3/10^6)*p*(Fintype.card V : ℝ)^2 ≤
      ∑ t ∈ survivingSet v w color X (p/10^6), w t := by
  classical
  let N : ℝ := Fintype.card V
  let δ := p/10^6
  let low := sparse v w color δ
  let bad (q : V × V) := color q.2 = color q.1 ∨ q.1 ∈ X ∨ low q
  let f := edgeLoad v w
  have hf0 (q) : 0 ≤ f q := sum_nonneg fun t _ => ite_nonneg (hw t) le_rfl
  have inc : (∑ t, if survives v w color X δ t then 0 else w t) ≤
      ∑ q, if bad q then f q else 0 := by
    have each (t) : (if survives v w color X δ t then 0 else w t) ≤
        ∑ q, if bad q then (if Uses v t q then w t else 0) else 0 := by
      have h0 q : 0 ≤ (if bad q then (if Uses v t q then w t else 0) else 0) :=
        ite_nonneg (ite_nonneg (hw t) le_rfl) le_rfl
      split
      · exact sum_nonneg fun q _ => h0 q
      · rename_i hb
        unfold survives at hb
        push Not at hb
        obtain ⟨q,hq,hb⟩ := hb
        have hbad : bad q := hb
        simpa only [ite_eq_left hbad,ite_eq_left hq] using
          (single_le_sum (s := univ) (f := fun q =>
            if bad q then (if Uses v t q then w t else 0) else 0)
            (fun q _ => h0 q) (mem_univ q))
    apply (sum_le_sum (s := univ) fun t _ => each t).trans
    rw [sum_comm]
    apply sum_le_sum
    intro q _
    by_cases hq : bad q <;> simp [hq,f,edgeLoad]
  have hb q : (if bad q then f q else 0) ≤
      (if color q.2 = color q.1 then f q else 0) + (if q.1 ∈ X then f q else 0) +
      (if low q then f q else 0) := by
    dsimp only [bad]
    split_ifs <;> simp_all
  have sparseCost : (∑ q, if low q then f q else 0) ≤ δ*N^2 := by
    have z := small_fibers (key color) f δ (div_nonneg hp (by norm_num))
    simpa only [f,low,sparse,Fintype.card_prod,Nat.cast_mul,N,sq] using z
  have intCost := internal_bound color m f hu hcell
  have excCost := exceptional_bound X f hu
  have addCost := (sum_le_sum (s := univ) fun q _ => hb q)
  rw [sum_add_distrib,sum_add_distrib] at addCost
  have int' := mul_le_mul_of_nonneg_right hregular (Nat.cast_nonneg (α:=ℝ) (Fintype.card V))
  have exc' := mul_le_mul_of_nonneg_right hexceptional (Nat.cast_nonneg (α:=ℝ) (Fintype.card V))
  have total : (∑ t, if survives v w color X δ t then 0 else w t) +
      (∑ t, if survives v w color X δ t then w t else 0) = ∑ t, w t := by
    rw [←sum_add_distrib]
    apply sum_congr rfl
    intro t _
    by_cases ht : survives v w color X δ t <;> simp [ht]
  simp only [survivingSet,sum_filter]
  rw [hmass] at total
  dsimp only [δ,N] at sparseCost int' exc' total inc ⊢
  linarith only [total,inc,addCost,intCost,excCost,sparseCost,int',exc']

#print axioms surviving_mass

open FoxEqualChunks

/-- The exceptional vertices of the actual partition are exactly the images
of its remainder positions in the physical vertex set. -/
noncomputable def exceptionSet {V I : Type*} [Fintype V] [Fintype I] [DecidableEq I]
    (old : V → I) (m : ℕ) : Finset V :=
  univ.map (⟨fun e : Exceptions old m => vertices old m (.inr e),
    fun _ _ h => Sum.inr.inj ((vertices old m).injective h)⟩ : Exceptions old m ↪ V)

/-- The fifty-nine-level balancing choice supplies the size and exception
budgets for this very packing and this very refinement. -/
theorem rebalanced_surviving_mass {V I T : Type*} [Fintype V] [Fintype I] [Fintype T]
    [DecidableEq V] [DecidableEq I] (v : T → Fin 3 ↪ V) (w : T → ℝ)
    (old : V → I) (p : ℝ) (hp : 1/(2:ℝ)^41 ≤ p)
    (hN : 10^6*2^41 ≤ Fintype.card V) (hk : 0 < Fintype.card I)
    (hw : ∀ t, 0 ≤ w t) (hu : ∀ q, edgeLoad v w q ≤ 1)
    (hmass : ∑ t, w t = p*(Fintype.card V : ℝ)^2) :
    ∃ m : ℕ, 0 < m ∧ Fintype.card (Blocks old m) + Fintype.card I < 2^63*Fintype.card I ∧
      (1-3/10^6)*p*(Fintype.card V : ℝ)^2 ≤
        ∑ t ∈ survivingSet v w (label old m) (exceptionSet old m) (p/10^6), w t := by
  classical
  obtain ⟨m,hm,hm',he,hb⟩ := rebalance59 old hN hk
  have translate (a : ℕ) (ha : (10^6*2^41)*a ≤ Fintype.card V) :
      (a : ℝ) ≤ (p/10^6)*(Fintype.card V : ℝ) := by
    have h : ((10:ℝ)^6*2^41)*a ≤ (Fintype.card V : ℝ) := by exact_mod_cast ha
    have h' := mul_le_mul_of_nonneg_right hp (Nat.cast_nonneg (α := ℝ) (Fintype.card V))
    linarith only [h,h']
  refine ⟨m,hm,hb,surviving_mass v w (label old m) (exceptionSet old m) m p
    (le_trans (by norm_num) hp) hw hu ?_ (translate m hm') ?_ hmass⟩
  · intro u
    rw [←Fintype.card_subtype]
    cases h : label old m u with
    | inl B => exact (regular_fiber_size old m B).le
    | inr i => exact (remainder_fiber_size old m i).trans_le (Nat.mod_lt _ hm).le
  · simpa [exceptionSet] using translate _ he

#print axioms rebalanced_surviving_mass

end TuzaSplit.Entropy59Exceptions
