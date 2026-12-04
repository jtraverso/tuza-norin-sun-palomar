module

public import Entropy59System
public import Entropy59Start
public import Entropy59ResidualAlternative

@[expose] public section


namespace TuzaSplit.Entropy59LiftSystem

open Finset SimpleGraph Entropy93 Entropy59Frames Entropy59Successor
open Entropy59TagAreas Entropy59ReferenceLift Entropy59Exceptions CyclicPriceProjection
open WeakCutPartition
open scoped Sym2

variable {V : Type} [DecidableEq V] [Fintype V] {L : ℕ} [NeZero L]

/-- Cyclic pair number 0,1,2 has omitted part number 2,0,1. -/
def cyclicRole : Fin 3 ≃ Fin 3 where
  toFun j := j+2
  invFun j := j+1
  left_inv := by decide
  right_inv := by decide

/-- The system used by the successor on the actual lifted vertices. Its
graph is the cyclic auxiliary of the unadjusted prices. Its reference
triangles use adjusted prices, retaining the original three loads. -/
noncomputable def of_layer (E : Finset (Sym2 V)) (price : Sym2 V → ℕ) (q : ℕ)
    (F : Finset (Finset (Sym2 V))) (a : Finset (Sym2 V) → Fin 3 ↪ V)
    (adj : Finset (Sym2 V) → Sym2 V → ℕ) (w : Finset (Sym2 V) → ℝ)
    (hw : ∀ T ∈ F, 0 ≤ w T)
    (hload : ∀ e : Sym2 V, (∑ T ∈ F with e ∈ T, w T) ≤ 1)
    (hpoints : ∀ T ∈ F, ∀ i j : Fin 3, i ≠ j → s(a T i,a T j) ∈ T)
    (hsub : ∀ T ∈ F, T ⊆ E)
    (hmono : ∀ T ∈ F, ∀ e ∈ E, price e ≤ adj T e)
    (hs : ∀ T ∈ F, ∀ σ : Equiv.Perm (Fin 3),
      adj T s(a T (σ 0),a T (σ 1)) + adj T s(a T (σ 1),a T (σ 2)) +
        adj T s(a T (σ 0),a T (σ 2)) = q)
    (hL : 2*q < L)
    (hc : ((auxiliary (L := L) E price q).cliqueFinset 3).card ≤
      2^600 * (Fintype.card (Fin 3 × V × ZMod L))^2) :
    System (Fin 3 × V × ZMod L) (Entropy59TagAreas.Sites V L) (Index F L) where
  side := Prod.fst
  sites := siteEquiv V L
  tri := reference F a adj
  part := fun _ _ => rfl
  weight := Entropy59ReferenceLift.weight F w
  nonneg := fun t => hw _ t.1.property
  edges := triangleSite (reference F a adj)
  perm := cyclicRole
  endpoints := by
    intro t j
    fin_cases j <;> rfl
  load_eq := load_on_sites _ _ (fun _ _ => rfl)
  capacity := reference_load F w a adj hw hload hpoints
  G := auxiliary E price q
  dec := inferInstance
  supported := by
    classical
    intro x y h
    by_contra hno
    have zero : edgeLoad (reference F a adj) (Entropy59ReferenceLift.weight F w) (x,y) = 0 :=
      sum_eq_zero fun t _ => ite_eq_right fun hu => hno
        (reference_support F a price adj E q hL (fun T hT i j hij => hsub T hT (hpoints T hT i j hij))
          hmono (fun T hT σ => (hs T hT σ).le) t x y hu)
    exact (lt_irrefl 0) (h.trans_le zero.le)
  count := hc

set_option exponentiation.threshold 1024 in
omit [DecidableEq V] in
/-- Re-express the actual cyclic auxiliary's counting bound in the units
required by the partition step.  M and 2M are both bounded independently
of the original order. -/
theorem system_count (M : ℕ) (hM : M < 14*scale) (hL : L = 2*M)
    {C : ℕ} (hc : (C : ℝ) ≤ M*(L : ℝ)^3*(Fintype.card V : ℝ)^2/Entropy59ResidualAlternative.cap) :
    C ≤ 2^600 * (Fintype.card (Fin 3 × V × ZMod L))^2 := by
  have hm : (M : ℝ) ≤ 14*(scale : ℝ) := by exact_mod_cast hM.le
  have hl : (L : ℝ) ≤ 28*(scale : ℝ) := by
    exact_mod_cast (show L ≤ 28*scale by omega)
  have coeff : (M : ℝ)*L^3/Entropy59ResidualAlternative.cap ≤ 2^600 := by
    have h := mul_le_mul hm (pow_le_pow_left₀ (Nat.cast_nonneg L) hl 3)
      (by positivity : 0 ≤ (L:ℝ)^3) (by positivity : 0 ≤ 14*(scale:ℝ))
    calc
      _ ≤ (14*(scale:ℝ))*(28*(scale:ℝ))^3/Entropy59ResidualAlternative.cap := by
        apply div_le_div_of_nonneg_right h
        unfold Entropy59ResidualAlternative.cap EntropyCappedRounding.T EntropyCappedRounding.R scale
        positivity
      _ ≤ _ := by norm_num [Entropy59ResidualAlternative.cap,EntropyCappedRounding.T,EntropyCappedRounding.R,scale]
  have hc' : (C:ℝ) ≤ 2^600*(Fintype.card V : ℝ)^2 := by
    apply hc.trans
    calc
      _ = ((M:ℝ)*L^3/Entropy59ResidualAlternative.cap)*(Fintype.card V : ℝ)^2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right coeff (sq_nonneg _)
  have hn : Fintype.card V ≤ Fintype.card (Fin 3 × V × ZMod L) := by
    rw [Fintype.card_prod,Fintype.card_prod,Fintype.card_fin,ZMod.card]
    calc
      _ ≤ Fintype.card V * L := Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero (NeZero.ne L))
      _ ≤ _ := Nat.le_mul_of_pos_left _ (by decide)
  exact (show C ≤ 2^600*(Fintype.card V)^2 by exact_mod_cast hc').trans
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hn 2))

#print axioms of_layer
#print axioms system_count

end TuzaSplit.Entropy59LiftSystem
