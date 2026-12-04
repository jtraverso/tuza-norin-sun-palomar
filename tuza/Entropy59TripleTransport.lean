module

public import Entropy59ParentCell
public import Entropy59PhysicalGain

@[expose] public section


namespace TuzaSplit.Entropy59TripleTransport

open Finset WeakCutPartition Entropy59PhysicalGain

variable {A : Type} [Fintype A] [Nonempty A]

def matrix {Ω : Type*} (W : Ω → ℝ) (chart : Fin 3 → (A × A ↪ Ω)) (e : Sites A) : ℝ :=
  W (chart e.1 e.2)

private def rowEmbed (j : Fin 3) : A × A ↪ Sites A :=
  ⟨Prod.mk j,fun _ _ h => congrArg Prod.snd h⟩

private theorem mem_cell {U I : Type*} [Fintype U] (l : U → I) (i : I) (v : U) :
    v ∈ fiber l i ↔ l v = i := by
  classical
  exact ⟨fun h => (mem_filter.mp h).2,fun h => mem_filter.mpr ⟨mem_univ _,h⟩⟩

omit [Nonempty A] in
private theorem chart_block (U : Sites A → ℝ) {t : ℕ} (l : Fin 3 × A → Label t)
    (j : Fin 3) (v : A × A) :
    let b := fun a : A × A => (j,l (j,a.1),l (j+1,a.2))
    blockValue U l (j,v) = mean (fun a => U (j,a)) b (b v) := by
  intro b
  let k := key (Prod.fst : Sites A → Fin 3) first second l
  have ha : univ.map (rowEmbed (A := A) j) = fiber (Prod.fst ∘ k) j := by
    ext ⟨u,z⟩
    rw [mem_cell,mem_map]
    constructor
    · rintro ⟨_,_,eq⟩
      exact (congrArg Prod.fst eq).symm
    · intro eq
      change u = j at eq
      exact ⟨z,mem_univ _,by rw [eq]; rfl⟩
  exact parent_mean (rowEmbed j) U k Prod.fst j ha v

omit [Nonempty A] in
private theorem area_value (a : A × A) : area a = 1/(Fintype.card (A × A) : ℝ) := by
  simp [area,Fintype.card_prod,one_div]

private theorem normalized (U d : A × A → ℝ) :
    let w := ∑ a, area a * U a
    let c := (∑ a, U a) / (Fintype.card (A × A) : ℝ)
    ((∑ a, area a * d a * Real.log (d a))-w*Real.log w)/w =
      (∑ a, (d a*Real.log (d a)-c*Real.log c))/(∑ a, U a) := by
  intro w c
  have h : w = c := by
    dsimp [w,c]
    simp_rw [area_value]
    rw [←mul_sum]
    ring
  rw [h]
  simp_rw [area_value,mul_assoc]
  rw [←mul_sum,sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul]
  have n : (Fintype.card (A × A) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  by_cases mass : ∑ a, U a = 0
  · simp [c,mass]
  · dsimp [c]
    field_simp [n,mass]

/-- A global fine label can distinguish more than the local test. On each
of the three parent rectangles Jensen then dominates its local normalized
gain. The chart may reverse either coordinate ordering. -/
theorem transport {Ω I K : Type*} [Fintype Ω] [Fintype K]
    (W : Ω → ℝ) (hw : ∀ e, 0 ≤ W e)
    (tag : Ω → K) (parent : K → I) (i : Fin 3 → I)
    (chart : Fin 3 → (A × A ↪ Ω)) (ha : ∀ j, univ.map (chart j) = fiber (parent ∘ tag) (i j))
    {t : ℕ} (l : Fin 3 × A → Label t) (recover : Fin 3 → K → Label t × Label t)
    (hr : ∀ j a, recover j (tag (chart j a)) = (l (j,a.1),l (j+1,a.2))) :
    let U := matrix W chart
    (∑ j, (((∑ a : A × A, area a * blockValue U l (j,a) * Real.log (blockValue U l (j,a)))
      - density U j * Real.log (density U j))/density U j)) ≤
      ∑ j, increment W tag parent (i j) / cellMass W (parent ∘ tag) (i j) := by
  classical
  intro U
  apply sum_le_sum
  intro j _
  let Uj := fun a : A × A => U (j,a)
  let loc := fun a : A × A => (j,l (j,a.1),l (j+1,a.2))
  let fine := tag ∘ chart j
  let project := fun k : K => (j,recover j k)
  have ref : project ∘ fine = loc := funext fun a => congrArg (Prod.mk j) (hr j a)
  have ent := potential_add Uj fine project
  have inc := sum_nonneg (s := univ) (fun k _ => increment_nonneg Uj
    (fun a => hw (chart j a)) fine project k)
  rw [ent] at inc
  have mono : potential Uj loc ≤ potential Uj fine := by rwa [ref,sub_nonneg] at inc
  have block (a : A × A) : blockValue U l (j,a) = mean Uj loc (loc a) := chart_block U l j a
  rw [show density U j = ∑ a : A × A, area a * Uj a from rfl,
    normalized Uj (fun a => blockValue U l (j,a)), parent_charge (chart j) W tag parent (i j) (ha j)]
  apply div_le_div_of_nonneg_right _ (sum_nonneg fun v _ => hw (chart j v))
  simp_rw [block]
  rw [sum_sub_distrib,sum_sub_distrib]
  exact sub_le_sub_right mono _

#print axioms transport

end TuzaSplit.Entropy59TripleTransport
