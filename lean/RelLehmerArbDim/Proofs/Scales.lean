-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Tactic.LinearCombination

/-! Uniform height and rank estimates in the two depth ranges. -/

public section
namespace RelLehmerArbDim
open Filter Real

/-- An affine function of the second logarithm is eventually smaller than
any fixed positive multiple of the first. -/
theorem affine_log_log (A B : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ R : ℝ in atTop, A * log (log R) + B ≤ ε * log R := by
  have hlim : Tendsto (fun x : ℝ => A * (log x / x) + B / x) atTop (nhds 0) := by
    simpa using ((isLittleO_log_id_atTop.tendsto_div_nhds_zero.const_mul A).add
      (tendsto_id.const_div_atTop B))
  apply tendsto_log_atTop.eventually (p := fun x => A * log x + B ≤ ε * x)
  filter_upwards [hlim.eventually (gt_mem_nhds hε), eventually_gt_atTop (0 : ℝ)] with x hx hx0
  change A * (log x / x) + B / x < ε at hx
  rw [← mul_div_assoc, ← add_div] at hx
  exact ((div_lt_iff₀ hx0).mp hx).le

theorem rounded_scale {p x : ℝ} (hp : 1 < p) (hx : 1 ≤ x) (N : ℕ) :
    (N + 3 : ℝ) * log x ≤ (⌈((N : ℝ) + 3) * logb p x⌉₊ : ℝ) * log p ∧
    (⌈((N : ℝ) + 3) * logb p x⌉₊ : ℝ) * log p ≤ (N + 3 : ℝ) * log x + log p := by
  have hl := log_pos hp
  have hn := mul_nonneg (by positivity : 0 ≤ (N : ℝ) + 3) (logb_nonneg hp hx)
  have hid : ((N : ℝ) + 3) * logb p x * log p = ((N : ℝ) + 3) * log x := by
    rw [logb, mul_assoc, div_mul_cancel₀ _ hl.ne']
  constructor
  · rw [← hid]
    exact mul_le_mul_of_nonneg_right (Nat.le_ceil _) hl.le
  · have hu := mul_le_mul_of_nonneg_right (Nat.ceil_lt_add_one hn).le hl.le
    rwa [add_mul _ 1 (log p), one_mul, hid] at hu

theorem sec92_caseA_rank_ratio_proof (N p : ℕ) (hp : 2 ≤ p) :
    Tendsto (fun R : ℝ =>
      Real.log R ^ (N + 1) / (p : ℝ) ^ ⌈((N : ℝ) + 3) * Real.logb p (Real.log R)⌉₊)
      atTop (nhds 0) := by
  have hp' : 1 < (p : ℝ) := by exact_mod_cast hp
  have hp0 := zero_lt_one.trans hp'
  have hlim : Tendsto (fun R : ℝ => ((log R) ^ 2)⁻¹) atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp ((tendsto_pow_atTop (by decide : 2 ≠ 0)).comp tendsto_log_atTop)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim ?_ ?_
  · filter_upwards [tendsto_log_atTop.eventually (eventually_gt_atTop (0 : ℝ))] with R hr
    exact div_nonneg (pow_nonneg hr.le _) (by positivity)
  filter_upwards [tendsto_log_atTop.eventually (eventually_ge_atTop (1 : ℝ))] with R hr
  have hr0 := zero_lt_one.trans_le hr
  let J := ⌈((N : ℝ) + 3) * logb p (log R)⌉₊
  have hb : log R ^ (N + 3) ≤ (p : ℝ) ^ J := by
    rw [← log_le_log_iff (by positivity) (by positivity), log_pow, log_pow]
    push_cast
    exact (rounded_scale hp' hr N).1
  rw [← one_div, div_le_div_iff₀ (by positivity) (by positivity), one_mul, ← pow_add]
  exact hb

theorem sec92_caseA_height_proof (N p b Cstar l : ℕ) (hp : 2 ≤ p) (η : ℝ) (hη : 0 < η) :
    ∀ᶠ R : ℝ in atTop, ∀ a L : ℕ, (p : ℝ) ^ a ≤ R ^ (η / 100) →
      L ≤ 3 * (a + b * (⌈((N : ℝ) + 3) * Real.logb p (Real.log R)⌉₊ + Cstar)) + l →
      (p : ℝ) ^ (2 * (a + 2 * b * (⌈((N : ℝ) + 3) * Real.logb p (Real.log R)⌉₊ + Cstar) + L))
        ≤ R ^ (η / 2) := by
  have hp' : 1 < (p : ℝ) := by exact_mod_cast hp
  have hp0 := zero_lt_one.trans hp'
  have hl := log_pos hp'
  filter_upwards [eventually_gt_atTop (0 : ℝ),
    tendsto_log_atTop.eventually (eventually_ge_atTop (1 : ℝ)),
    affine_log_log (10 * b * ((N : ℝ) + 3)) ((10 * b * (1 + (Cstar : ℝ)) + 2 * l) * log p)
      (by positivity : 0 < η / 4)] with R hr hr1 hsmall
  intro a L ha hL
  have ha' := log_le_log (by positivity) ha
  rw [log_pow, log_rpow hr] at ha'
  have hj := (rounded_scale hp' hr1 N).2
  have hL' := mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ) |>.mpr hL) hl.le
  rw [← log_le_log_iff (by positivity) (by positivity), log_pow, log_rpow hr]
  push_cast at hL' ⊢
  have hpos := mul_pos hη (zero_lt_one.trans_le hr1)
  linear_combination 2 * hL' + 8 * ha' + 10 * (b : ℝ) * hj + hsmall + 17 / 100 * hpos.le

theorem sec92_caseB_height_proof (p M c₂ : ℕ) (hp : 2 ≤ p) (hM : 2 ≤ M) (η A : ℝ) (hη : 0 < η)
    (_hA : 0 < A) :
    ∀ᶠ R : ℝ in atTop, ∀ a n j₀ t : ℕ, (p : ℝ) ^ a ≤ R ^ (η / 100) →
      (n : ℝ) ≤ A * (1 + Real.log (Real.log R)) →
      ((j₀ + t : ℕ) : ℝ) ≤ η * Real.log R / (100 * Real.log M) →
      (p : ℝ) ^ (2 * (a + n + c₂)) * (M : ℝ) ^ (2 * (j₀ + t)) ≤ R ^ (η / 2) := by
  have hp' : 1 < (p : ℝ) := by exact_mod_cast hp
  have hM' : 1 < (M : ℝ) := by exact_mod_cast hM
  have hp0 := zero_lt_one.trans hp'
  have hM0 := zero_lt_one.trans hM'
  have hl := log_pos hp'
  have hm := log_pos hM'
  filter_upwards [eventually_gt_atTop (1 : ℝ),
    affine_log_log (A * log p) ((A + c₂) * log p) (by positivity : 0 < η / 5)]
    with R hr hsmall
  intro a n j₀ t ha hn hstep
  have hr0 := zero_lt_one.trans hr
  have ha' := log_le_log (by positivity) ha
  rw [log_pow, log_rpow hr0] at ha'
  have hn' := mul_le_mul_of_nonneg_right hn hl.le
  have hstep' := (le_div_iff₀ (by positivity)).mp hstep
  rw [← log_le_log_iff (by positivity) (by positivity), log_mul (by positivity) (by positivity),
    log_pow, log_pow, log_rpow hr0]
  push_cast at hstep' ⊢
  have hpos := mul_pos hη (log_pos hr)
  linear_combination 2 * ha' + 2 * hn' + 2 * hsmall + 1 / 50 * hstep' + 3 / 50 * hpos.le

/-- Every allowed step count eventually dominates each fixed power of
the second logarithm. The threshold is independent of the step count. -/
theorem interval_dominates {c A : ℝ} (hc : 0 < c) (ha : 0 < A) (k : ℕ) :
    ∀ᶠ x : ℝ in atTop, ∀ t : ℝ, c * x / (1 + log x) ≤ t → A * log x ^ k ≤ t := by
  have hlim := (isLittleO_log_rpow_rpow_atTop (↑(k + 1 : ℕ) : ℝ)
    (by norm_num : (0 : ℝ) < 1)).def (by positivity : 0 < c / (2 * A))
  filter_upwards [hlim, eventually_ge_atTop (1 : ℝ),
    tendsto_log_atTop.eventually (eventually_ge_atTop (1 : ℝ))] with x hx hx1 hl
  have hl0 := zero_lt_one.trans_le hl
  have hx0 := zero_lt_one.trans_le hx1
  rw [rpow_one, rpow_natCast, norm_of_nonneg (by positivity), norm_of_nonneg hx0.le,
    div_mul_eq_mul_div] at hx
  intro t ht
  refine le_trans ?_ ht
  apply (le_div_iff₀ (by positivity : 0 < 1 + log x)).mpr
  calc
    _ ≤ A * log x ^ k * (2 * log x) := by gcongr; linarith
    _ = log x ^ (k + 1) * (2 * A) := by ring
    _ ≤ c * x := (le_div_iff₀ (by positivity)).mp hx

/-- Polynomial factors are absorbed by the exponential saving on a long interval. -/
theorem rank_tail {Q : ℝ} (hQ : 1 < Q) (k : ℕ) {d : ℝ} (hd : 0 < d) :
    ∀ᶠ t : ℝ in atTop, t ^ k * Q ^ (-t / d) ≤ 1 := by
  have hq := zero_lt_one.trans hQ
  have hl := log_pos hQ
  have hlim := (isLittleO_pow_exp_pos_mul_atTop k
    (by positivity : 0 < log Q / d)).def (by norm_num : (0 : ℝ) < 1)
  filter_upwards [hlim, eventually_gt_atTop (0 : ℝ)] with t ht ht0
  rw [norm_of_nonneg (by positivity), norm_of_nonneg (exp_pos _).le, one_mul] at ht
  rw [rpow_def_of_pos hq, show log Q * (-t / d) = -(log Q / d * t) by ring,
      exp_neg, ← div_eq_mul_inv]
  exact (div_le_one (exp_pos _)).mpr ht

/-- The rounding error in the precision only costs one unit. -/
theorem precision_bound {x t C c : ℝ} (hx : 1 ≤ x) (hl : 1 ≤ log x) (ht : 0 < t)
    (hc : 0 < c) (hC : 0 < C) (hstep : c * x / (1 + log x) ≤ t) :
    (⌈C * x⌉₊ : ℝ) / t ≤ 2 * (C + 1) / c * log x := by
  have hx0 := zero_lt_one.trans_le hx
  have hl0 := zero_lt_one.trans_le hl
  have hstep' := (div_le_iff₀ (by positivity)).mp hstep
  apply (div_le_iff₀ ht).mpr
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, le_div_iff₀ hc]
  have hround : (⌈C * x⌉₊ : ℝ) ≤ (C + 1) * x := by
    linarith [Nat.ceil_lt_add_one (by positivity : 0 ≤ C * x)]
  calc
    _ ≤ (C + 1) * x * c := by gcongr
    _ = (C + 1) * (c * x) := by ring
    _ ≤ (C + 1) * (t * (1 + log x)) := by gcongr
    _ ≤ (C + 1) * (t * (2 * log x)) := by gcongr; linarith
    _ = _ := by ring

theorem sec92_caseB_rank_ratio_proof (g : ℕ) (Q₀ c₀ C' δ : ℝ) (hQ : 1 < Q₀) (hc₀ : 0 < c₀)
    (hC' : 0 < C') (hδ : 0 < δ) :
    ∀ᶠ R : ℝ in atTop, ∀ t : ℝ, c₀ * Real.log R / (1 + Real.log (Real.log R)) ≤ t →
      (1 + (⌈C' * Real.log R⌉₊ : ℝ) / t) ^ g *
          (1 + t * Q₀ ^ (-t / 8) + t * (⌈C' * Real.log R⌉₊ : ℝ) * Q₀ ^ (-t / 4))
        ≤ δ * t := by
  let A := 2 * (C' + 1) / c₀
  have hA : 0 < A := by unfold A; positivity
  obtain ⟨u, hu⟩ := eventually_atTop.mp ((eventually_gt_atTop (0 : ℝ)).and
    ((rank_tail hQ 1 (by norm_num : (0 : ℝ) < 8)).and
     (rank_tail hQ 3 (by norm_num : (0 : ℝ) < 4))))
  let B := 3 * (1 + A) ^ g / δ
  have hB : 0 < B := by unfold B; positivity
  filter_upwards [tendsto_log_atTop.eventually (eventually_ge_atTop (1 : ℝ)),
    tendsto_log_atTop.eventually (tendsto_log_atTop.eventually (eventually_ge_atTop (1 : ℝ))),
    tendsto_log_atTop.eventually (interval_dominates hc₀
      (lt_of_lt_of_le zero_lt_one (le_max_left (1 : ℝ) u)) 0),
    tendsto_log_atTop.eventually (interval_dominates hc₀ hA 1),
    tendsto_log_atTop.eventually (interval_dominates hc₀ hB g)]
    with R hx hl hlarge hlinear hpower
  intro t ht
  have hu' := hlarge t ht
  rw [pow_zero, mul_one] at hu'
  obtain ⟨ht0, h8, h4⟩ := hu t ((le_max_right 1 u).trans hu')
  rw [pow_one] at h8
  let T := (⌈C' * log R⌉₊ : ℝ)
  have hT : T / t ≤ A * log (log R) := precision_bound hx hl ht0 hc₀ hC' ht
  have hT' : T ≤ t ^ 2 := by
    have hlt := hlinear t ht
    rw [pow_one] at hlt
    rw [sq]
    exact (div_le_iff₀ ht0).mp (hT.trans hlt)
  have hterms : 1 + t * Q₀ ^ (-t / 8) + t * T * Q₀ ^ (-t / 4) ≤ 3 := by
    have hq := zero_lt_one.trans hQ
    have htail : t * T * Q₀ ^ (-t / 4) ≤ 1 := by
      apply le_trans _ h4
      rw [show t ^ 3 = t * t ^ 2 by ring]
      gcongr
    linarith
  have hmain : 1 + T / t ≤ (1 + A) * log (log R) := by linarith
  have hT0 : 0 ≤ T := Nat.cast_nonneg _
  have hl0 := zero_lt_one.trans_le hl
  have hfinal := hpower t ht
  unfold B at hfinal
  rw [div_mul_eq_mul_div, div_le_iff₀ hδ] at hfinal
  calc
    _ ≤ (1 + T / t) ^ g * 3 := mul_le_mul_of_nonneg_left hterms (by positivity)
    _ ≤ ((1 + A) * log (log R)) ^ g * 3 := by gcongr
    _ = 3 * (1 + A) ^ g * log (log R) ^ g := by rw [mul_pow]; ring
    _ ≤ δ * t := by rwa [mul_comm δ]

end RelLehmerArbDim
