module

public import Entropy59ResidualAlternative

@[expose] public section


namespace TuzaSplit.Entropy59SeedBounds

open Entropy93 Entropy59ResidualAlternative

set_option exponentiation.threshold 1024

/-- All the size budgets of the cyclic auxiliary use the mass of a single
physical price layer and its actual order N=3Ln. -/
theorem setup_bounds (n : ℕ) (hn : 0 < n) (s H : ℝ) (hs : s ∈ Set.Ioc (0:ℝ) 1)
    (hcap : H ≤ (n:ℝ)^2/6)
    (hbig : (3*((⌈3/s⌉₊ : ℝ)*tagFactor ⌈3/s⌉₊)/(198*(scale:ℝ)))*(n:ℝ)^2 < H) :
    let M := ⌈3/s⌉₊
    let L := 2*M
    let N := 3*n*L
    let ρ := 6*(L:ℝ)*H/(N:ℝ)^2
    3 ≤ M ∧ M < 14*scale ∧ 3*L < 2^39 ∧
      tagFactor M/(198*(scale:ℝ)) < ρ ∧ 1/(2:ℝ)^41 < ρ ∧
      0 < H ∧ (M:ℝ)*L^3*(n:ℝ)^2/cap ≤ (2:ℝ)^600*(N:ℝ)^2 := by
  intro M L N ρ
  have np : (0:ℝ) < n := Nat.cast_pos.mpr hn
  have n2 : (0:ℝ) < (n:ℝ)^2 := sq_pos_of_pos np
  let mass := H/(n:ℝ)^2
  have he := entropy59_level_bounds s mass hs.1 hs.2
    ((div_le_iff₀ n2).mpr (by linarith only [hcap])) ((lt_div_iff₀ n2).mpr hbig)
  rcases he with ⟨hm,hm',ht,hρ⟩
  change 3 ≤ M at hm
  change M < 14*scale at hm'
  have mpos : (0:ℝ) < M := Nat.cast_pos.mpr (by omega)
  have hnorm : ρ = mass/(3*M) := by
    dsimp [ρ,N,L,mass]
    push_cast
    field_simp [np.ne',mpos.ne']
    ring
  rw [hnorm]
  have lbound : L ≤ 2*(14*scale) := Nat.mul_le_mul_left 2 hm'.le
  have hL : 3*L < 2^39 := by
    norm_num [scale] at lbound ⊢
    omega
  refine ⟨hm,hm',hL,ht,hρ,?_,?_⟩
  · have hpos : 0 < mass / (3*M) := lt_trans (by positivity : (0:ℝ) < 1/2^41) hρ
    exact (div_pos_iff_of_pos_right n2).mp ((div_pos_iff_of_pos_right (by positivity)).mp hpos)
  · have coef := mul_le_mul (show (M:ℝ) ≤ ((14*scale:ℕ):ℝ) by exact_mod_cast hm'.le)
      (pow_le_pow_left₀ (Nat.cast_nonneg L : (0:ℝ) ≤ L)
        (show (L:ℝ) ≤ ((2*(14*scale):ℕ):ℝ) by exact_mod_cast lbound) 3)
      (by positivity) (by positivity)
    have rhs : (((14*scale:ℕ):ℝ))*(((2*(14*scale):ℕ):ℝ))^3/cap ≤ (2:ℝ)^600 := by
      norm_num [cap,EntropyCappedRounding.T,EntropyCappedRounding.R,scale]
    have bpos : 0 ≤ cap := by
      unfold cap EntropyCappedRounding.T EntropyCappedRounding.R Entropy93.scale
      positivity
    have le := (div_le_div_of_nonneg_right coef bpos).trans rhs
    have nN : n ≤ N := by
      change n ≤ 3*n*(2*M)
      calc n ≤ 3*n := by omega
           _ ≤ _ := Nat.le_mul_of_pos_right _ (by omega)
    have nN' : (n:ℝ) ≤ (N:ℝ) := by exact_mod_cast nN
    calc (M:ℝ)*L^3*(n:ℝ)^2/cap = ((M:ℝ)*L^3/cap)*(n:ℝ)^2 := by ring
         _ ≤ (2:ℝ)^600*(N:ℝ)^2 := mul_le_mul le
           (pow_le_pow_left₀ np.le nN' 2) (sq_nonneg _) (by positivity)

#print axioms setup_bounds

end TuzaSplit.Entropy59SeedBounds
