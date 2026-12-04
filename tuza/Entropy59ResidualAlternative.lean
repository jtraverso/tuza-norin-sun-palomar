module

public import Entropy59PackingAlternative
public import EntropyResidualRows

@[expose] public section


namespace TuzaSplit.Entropy59ResidualAlternative

open Finset SimpleGraph ResidualGraph SplitResidual EntropyResidualRows
open EntropyCappedRounding Entropy93 Entropy59PackingAlternative

variable {V : Type*} [Fintype V] [DecidableEq V]

private theorem load_cast (E : Finset (Sym2 V)) (e : E) (u : Finset V → ℝ) :
    (∑ i ∈ univ.filter (fun i : Obj E => e ∈ row E i), u i.val) =
      ∑ t ∈ (graph E).cliqueFinset 3, if e.val ∈ triangleEdges t then u t else 0 := by
  classical
  simp only [sum_filter,row,mem_subtype]
  exact sum_coe_sort ((graph E).cliqueFinset 3) (fun t => if e.val ∈ triangleEdges t then u t else 0)

noncomputable def cap : ℝ := 1/((2:ℝ)^141*(16*T*R)^2)

/-- Physical graph version, including the dual repair cost required by
auxiliary_capped_count and the mass and load of the same price layer. -/
theorem residual_alternative (E : Finset (Sym2 V)) (hE : E ⊆ cliqueEdges)
    (hn : 0 < Fintype.card V) (u : Finset V → ℝ) (hu : ∀ t ∈ (graph E).cliqueFinset 3, 0 ≤ u t)
    (hload : ∀ e ∈ E, (∑ t ∈ (graph E).cliqueFinset 3, if e ∈ triangleEdges t then u t else 0) ≤ 1) :
    (∃ Q, PurePacking E Q ∧
      (∑ t ∈ (graph E).cliqueFinset 3, u t)-(Fintype.card V : ℝ)^2/scale ≤ Q.card) ∨
    (∃ (z : Sym2 V → ℝ) (s : ℝ), (∀ e, z e ∈ Set.Icc (0 : ℝ) 1) ∧ s ∈ Set.Ioc (0:ℝ) 1 ∧
      cap*(∑ t ∈ (graph E).cliqueFinset 3, max (1-∑ e ∈ triangleEdges t, z e) 0) ≤ (Fintype.card V : ℝ)^2/6 ∧
      let M := ⌈3/s⌉₊
      let v := fun t => if s ≤ max (1-∑ e ∈ triangleEdges t, z e) 0 then u t else 0
      (3*((M:ℝ)*tagFactor M)/(198*(scale:ℝ)))*(Fintype.card V : ℝ)^2 < ∑ t ∈ (graph E).cliqueFinset 3, v t ∧
        ∀ e ∈ E, (∑ t ∈ (graph E).cliqueFinset 3, if e ∈ triangleEdges t then v t else 0) ≤ 1) := by
  classical
  let H := (graph E).cliqueFinset 3
  let n : ℝ := Fintype.card V
  have hn' : 0 < n := by unfold n; exact_mod_cast hn
  have loads (e : E) := (load_cast E e u).le.trans (hload e.val e.property)
  rcases matching_or_heavy_layer (row E) (three E) (linear E) n hn' (resources E hE)
    (fun i => u i.val) (fun i => hu i.val i.property) loads with h|h
  · obtain ⟨P,hP,hb⟩ := h
    obtain ⟨Q,hQ,hq⟩ := packing E P hP
    exact Or.inl ⟨Q,hQ,by rw [hq,← sum_coe_sort H u]; exact hb⟩
  · obtain ⟨w,z,s,_,hwL,heq,hz,hs,hgain,hfeas⟩ := h
    let Z (e : Sym2 V) : ℝ := if h : e ∈ E then z ⟨e,h⟩ else 0
    have hz0 (e : Sym2 V) : Z e ∈ Set.Icc (0:ℝ) 1 := by
      by_cases he : e ∈ E
      · simpa [Z,he] using (show z ⟨e,he⟩ ∈ Set.Icc (0:ℝ) 1 from ⟨hz.1 _,hz.2 _⟩)
      · simp [Z,he]
    have price (t : Obj E) : (∑ e ∈ row E t, z e) = ∑ e ∈ triangleEdges t.val, Z e := by
      calc _ = ∑ e ∈ row E t, Z e.val := sum_congr rfl fun e _ => by simp [Z,e.property]
           _ = _ := sum_subtype_of_mem Z (triangle_of_clique E t.property).1
    let defc (t : Finset V) := max (1-∑ e ∈ triangleEdges t, Z e) 0
    let wt (t : Finset V) := if s ≤ defc t then u t else 0
    have price' (t : Obj E) : max 0 (1 - ∑ e ∈ row E t, z e) = defc t.val := by
      rw [price t, max_comm]
    have hmass : 3*(∑ t, w t) ≤ (Fintype.card E : ℝ) := by
      have hi : (∑ e : E, ∑ i ∈ univ.filter (fun i => e ∈ row E i), w i) = 3*∑ i, w i := by
        simp only [sum_filter]
        rw [sum_comm,mul_sum]
        apply sum_congr rfl
        intro i _
        have hi : (univ.filter fun j : E => j ∈ row E i) = row E i := by ext; simp
        calc (∑ j : E, if j ∈ row E i then w i else 0) =
            ∑ _ ∈ univ.filter (fun j : E => j ∈ row E i), w i := by rw [sum_filter]
             _ = _ := by rw [hi,sum_const,three]; simp
      have hh := sum_le_sum (s := (univ : Finset E)) (fun e _ => hwL e)
      simpa only [hi,sum_const,card_univ,nsmul_eq_mul,mul_one] using hh
    have hcost : cap*(∑ t ∈ H, defc t) ≤ n^2/6 := by
      change (∑ t, w t) = (∑ e, z e)+∑ t, cap*max 0 (1-∑ e ∈ row E t, z e) at heq
      simp only [price',← mul_sum] at heq
      rw [← sum_coe_sort H defc]
      have hr := resources E hE
      change _ ≤ n^2/2 at hr
      linarith only [heq,hmass,hr,sum_nonneg (s := (univ : Finset E)) (fun e _ => hz.1 e)]
    refine Or.inr ⟨Z,s,hz0,hs,hcost,?_,?_⟩
    · change _ < ∑ t ∈ H, wt t
      rw [← sum_coe_sort H wt]
      simpa only [wt,price'] using hgain
    · intro e he
      change (∑ t ∈ (graph E).cliqueFinset 3, if e ∈ triangleEdges t then wt t else 0) ≤ 1
      rw [← load_cast E ⟨e,he⟩ wt]
      simpa only [wt,price'] using hfeas ⟨e,he⟩

/-- Ordinary (uncapped) physical packing/cover LP duality. Both witnesses
are functions on the graph's original triangles and unordered vertex pairs. -/
theorem optimal_pair (E : Finset (Sym2 V)) :
    ∃ (u : Finset V → ℝ) (z : Sym2 V → ℝ), (∀ t, 0 ≤ u t) ∧
      (∀ e, z e ∈ Set.Icc (0:ℝ) 1) ∧
      (∀ e ∈ E, (∑ t ∈ (graph E).cliqueFinset 3, if e ∈ triangleEdges t then u t else 0) ≤ 1) ∧
      (∀ t ∈ (graph E).cliqueFinset 3, 1 ≤ ∑ e ∈ triangleEdges t, z e) ∧
      (∑ t ∈ (graph E).cliqueFinset 3, u t) = ∑ e ∈ E, z e := by
  classical
  let H := (graph E).cliqueFinset 3
  let A (i : Obj E) (j : E) : ℝ := if j ∈ row E i then 1 else 0
  have hbin (i : Obj E) (j : E) : A i j = 0 ∨ A i j = 1 := by
    by_cases h : j ∈ row E i <;> simp [A,h]
  have hne (i : Obj E) : ∃ j, A i j=1 := by
    obtain ⟨j,h⟩ : (row E i).Nonempty := card_pos.mp (by rw [three]; decide)
    exact ⟨j,by simp [A,h]⟩
  obtain ⟨w,Z,hw,hZ,hL,hc,heq⟩ := CappedPackingDual.demand_duality A hbin hne
    (fun _ => 1) (fun _ => le_rfl)
  let u (t : Finset V) : ℝ := if ht : t ∈ H then w ⟨t,ht⟩ else 0
  let z (e : Sym2 V) : ℝ := if he : e ∈ E then Z ⟨e,he⟩ else 0
  have wu (i : Obj E) : u i.val = w i := dite_eq_left i.property
  have zZ (j : E) : z j.val = Z j := dite_eq_left j.property
  refine ⟨u,z,?_,?_,?_,?_,?_⟩
  · intro t
    unfold u
    split_ifs with ht
    · exact hw _
    · exact le_rfl
  · intro e
    by_cases he : e ∈ E
    · simpa [z,he] using (show Z ⟨e,he⟩ ∈ Set.Icc (0:ℝ) 1 from ⟨hZ.1 _,hZ.2 _⟩)
    · simp [z,he]
  · intro e he
    rw [← load_cast E ⟨e,he⟩ u]
    simpa only [wu, CappedPackingDual.load,A,mul_ite,mul_one,mul_zero,sum_filter] using hL ⟨e,he⟩
  · intro t ht
    let i : Obj E := ⟨t,ht⟩
    have hsum : (∑ j ∈ row E i, z j.val) = ∑ e ∈ triangleEdges t, z e :=
      sum_subtype_of_mem z (triangle_of_clique E ht).1
    rw [← hsum]
    have pr := hc i
    simp only [CappedPackingDual.price,A,mul_ite,mul_one,mul_zero] at pr
    have hi : (univ.filter fun j : E => j ∈ row E i) = row E i := by ext; simp
    have castsum : (∑ j : E, if j ∈ row E i then Z j else 0) = ∑ j ∈ row E i, Z j := by
      calc _ = ∑ j ∈ univ.filter (fun j : E => j ∈ row E i), Z j := by rw [sum_filter]
           _ = _ := by rw [hi]
    rw [castsum] at pr
    simpa only [zZ] using pr
  · rw [← sum_coe_sort H u, ← sum_coe_sort E z]
    simpa only [wu,zZ,mul_one] using heq

/-- The actual price-versus-layer alternative on an arbitrary residual:
no fractional packing or dual optimality witness is required as input. -/
theorem price_or_layer (E : Finset (Sym2 V)) (hE : E ⊆ cliqueEdges) (hn : 0 < Fintype.card V) :
    (∃ (Q : Finset (Finset (Sym2 V))) (z : Sym2 V → ℝ), PurePacking E Q ∧ (∀ e, z e ∈ Set.Icc (0:ℝ) 1) ∧
      (∀ t ∈ (graph E).cliqueFinset 3, 1 ≤ ∑ e ∈ triangleEdges t, z e) ∧
      (∑ e ∈ E, z e) ≤ Q.card+(Fintype.card V : ℝ)^2/scale) ∨
    (∃ (z : Sym2 V → ℝ) (s : ℝ) (v : Finset V → ℝ),
      (∀ e, z e ∈ Set.Icc (0:ℝ) 1) ∧ s ∈ Set.Ioc (0:ℝ) 1 ∧
      cap*(∑ t ∈ (graph E).cliqueFinset 3, max (1-∑ e ∈ triangleEdges t, z e) 0) ≤ (Fintype.card V : ℝ)^2/6 ∧
      (∀ t, 0 ≤ v t) ∧ (∀ t, 0 < v t → s + (∑ e ∈ triangleEdges t, z e) ≤ 1) ∧
      (∀ e ∈ E, (∑ t ∈ (graph E).cliqueFinset 3, if e ∈ triangleEdges t then v t else 0) ≤ 1) ∧
      let M := ⌈3/s⌉₊
      (3*((M:ℝ)*tagFactor M)/(198*(scale:ℝ)))*(Fintype.card V : ℝ)^2 < ∑ t ∈ (graph E).cliqueFinset 3, v t) := by
  classical
  obtain ⟨u,c,hu,hc,hl,hcover,heq⟩ := optimal_pair E
  rcases residual_alternative E hE hn u (fun t _ => hu t) hl with h|h
  · obtain ⟨Q,hQ,hsize⟩ := h
    refine Or.inl ⟨Q,c,hQ,hc,hcover,?_⟩
    linarith only [hsize,heq]
  · obtain ⟨z,s,hz,hs,hcost,hmass,hload⟩ := h
    let v (t : Finset V) := if s ≤ max (1-∑ e ∈ triangleEdges t, z e) 0 then u t else 0
    refine Or.inr ⟨z,s,v,hz,hs,hcost,?_,?_,hload,hmass⟩
    · intro t
      unfold v
      split_ifs <;> first | exact hu t | exact le_rfl
    · intro t ht
      by_cases hv : s ≤ max (1-∑ e ∈ triangleEdges t, z e) 0
      · rcases le_max_iff.mp hv with h|h
        · linarith only [h]
        · linarith only [h,hs.1]
      · have hh : (0:ℝ) < 0 := by simpa only [v,ite_eq_right hv] using ht
        exact (lt_irrefl _ hh).elim

#print axioms price_or_layer
#print axioms optimal_pair
#print axioms residual_alternative
end TuzaSplit.Entropy59ResidualAlternative
