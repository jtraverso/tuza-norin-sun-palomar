module


public import Entropy58Budget
public import Entropy59LiftSystem
public import Entropy59Start
public import Entropy59LayerFamily
public import Entropy59SeedBounds
public import Entropy59UnpaidResidual

@[expose] public section


namespace TuzaSplit.Entropy93

open Finset SplitResidual ResidualGraph CyclicPriceProjection Entropy59LayerFamily
open Entropy59Successor Entropy59ReferenceLift Entropy59LiftSystem Entropy59TagAreas Entropy59Start

set_option exponentiation.threshold 1200
set_option maxHeartbeats 1600000

/-- The quantitative tower suffices to pay every dense residual in the high band. -/
theorem high_residual_band_at_cutoff {K : Type} [DecidableEq K] [Fintype K]
    (hn : Entropy58Budget.cliqueCutoff ≤ Fintype.card K) :
    LargeCliqueBands.ResidualBand (fun n r => n^2 ≤ 340*r) K := by
  classical
  intro E hE Q hQ hm hd hr
  by_contra! unpaid
  have large := Entropy58Budget.guard.trans hn
  obtain ⟨z,s,v,hz,hs,hv,hpos,hl,hbig,hcounts⟩ :=
    layer_of_unpaid hE hQ hm (by omega) hr (by omega) unpaid
  let n := Fintype.card K
  let M := ⌈3/s⌉₊
  let L := 2*M
  let q := M-1
  let H := ∑ t ∈ (graph E).cliqueFinset 3, v t
  let ρ : ℝ := 6*(L:ℝ)*H/((3*n*L:ℕ):ℝ)^2
  have bd := Entropy59SeedBounds.setup_bounds n (by dsimp[n];omega) s H hs (layer_mass_bound E hE v hl) hbig
  obtain ⟨h3,hM,_,hp,hp',hH,_⟩ := bd
  change 3 ≤ M at h3
  have hL : 0 < L := by dsimp [L]; omega
  let : NeZero L := ⟨hL.ne'⟩
  have hq : q+1=M := by dsimp[q];omega
  have hq' : 2*q<L := by dsimp [q,L];omega
  let P := fun e => ⌈(M:ℝ)*z e⌉₊
  obtain ⟨F,a,w,hsum,hw,hsub,hpts,hu,hadj⟩ :=
    layer_family E (by omega) z (fun e => (hz e).1) s hs.1 v hv hpos hl
  let adj := fun T => adjusted T P q
  have count := system_count (V:=K) M hM (show L=2*M from rfl) (hcounts L hq')
  let D := of_layer (L:=L) E P q F a adj w hw hu hpts hsub
    (fun T _ e _ => adjusted_ge T P q e) hadj hq' count
  let U := Fin 3 × K × ZMod L
  have cardU : Fintype.card U = 3*n*L := by simp [U,n,Fintype.card_prod,ZMod.card,Nat.mul_assoc]
  have nle : n ≤ Fintype.card U := by
    calc
      n ≤ n*L := Nat.le_mul_of_pos_right n hL
      _ ≤ 3*(n*L) := Nat.le_mul_of_pos_left _ (by decide)
      _ = _ := by rw [cardU,Nat.mul_assoc]
  have norm : ρ = (6*(L:ℝ)*(∑ t ∈ F, w t))/(Fintype.card U:ℝ)^2 := by
    simp only [ρ,hsum,cardU,H]
  have mass : (∑ t, D.weight t) = ρ*(Fintype.card U:ℝ)^2 := by
    change (∑ t : Index F L, weight F w t) = _
    rw [reference_mass, norm]
    exact (div_mul_cancel₀ _ (by exact pow_ne_zero _ (Nat.cast_ne_zero.mpr
      (show 0 < Fintype.card U by omega).ne') )).symm
  let W := WeakCutPartition.referenceLoad D.edges D.weight
  obtain ⟨k,m,X,col,sideOf,bal,kbound,sides,mon⟩ := balanced_start (V:=K) (L:=L) (M:=M)
    rfl hM (large.trans nle) W (fun _ => sum_nonneg fun t _ => sum_nonneg fun _ _ =>
      ite_nonneg (D.nonneg t) le_rfl)
  let start : State D.side := ⟨k,col,sideOf,sides,m,X,bal⟩
  have auxLarge : Entropy58Budget.cutoff ≤ Fintype.card U := by
    change (Entropy58Budget.cutoff+17)/18 ≤ n at hn
    have six : 6 ≤ L := by dsimp [L]; omega
    have bound := Nat.mul_le_mul_left (3*n) six
    rw [cardU]
    omega
  apply Entropy58Budget.exclude_at_cutoff D ρ (show 1/(2:ℝ)^41 < ρ from hp').le mass auxLarge start kbound
  have ini := charged_initial_bound (L:=L) F a adj w q (by dsimp[q];omega) hw
    (by rw [hsum]; exact hH) hadj (by rw [hq]) (by omega) (by rw [←norm,hq]; exact hp)
  change -(3*((6*(L:ℝ)*(∑ t ∈ F,w t))/(Fintype.card U:ℝ)^2))*(249/10) <
    WeakCutPartition.potential W Prod.fst/(Fintype.card U:ℝ)^2 at ini
  rw [←norm] at ini
  have pos : (0:ℝ) < (Fintype.card U:ℝ)^2 := pow_pos (Nat.cast_pos.mpr (by omega)) _
  have hh := (lt_div_iff₀ pos).mp ini
  change _ < WeakCutPartition.potential W (fun u => (col (endpoints u).1,col (endpoints u).2))
  linarith only [hh,mon]

theorem high_residual_band_59 {K : Type} [DecidableEq K] [Fintype K]
    (hn : twr 59 ≤ Fintype.card K) :
    LargeCliqueBands.ResidualBand (fun n r => n^2 ≤ 340*r) K :=
  high_residual_band_at_cutoff (Entropy58Budget.clique_le_aux.trans
    (Entropy58Budget.cutoff_le_tower.trans ((twr_mono (by decide : 58 ≤ 59)).trans hn)))

#print axioms high_residual_band_at_cutoff
#print axioms high_residual_band_59
end TuzaSplit.Entropy93
