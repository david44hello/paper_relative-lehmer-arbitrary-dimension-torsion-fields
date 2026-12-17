-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.LinearCombination

/-! Division by integers chosen separately on the simple factors. -/

public section
namespace RelLehmerArbDim
open Finset

/-- Round the square root upwards. The cost in the square is at most four. -/
theorem division_scale {b x : ℝ} (hb : 0 < b) (hx : b ≤ x) :
    ∃ m : ℕ, 0 < m ∧ x / (m : ℝ) ^ 2 ≤ b ∧ (m : ℝ) ^ 2 * b ≤ 4 * x := by
  have hratio : 1 ≤ x / b := (one_le_div hb).mpr hx
  have hpos : 0 ≤ x / b := zero_le_one.trans hratio
  have hs : 1 ≤ Real.sqrt (x / b) := (Real.le_sqrt zero_le_one hpos).mpr (by simpa)
  let m := ⌈Real.sqrt (x / b)⌉₊
  have hlow : Real.sqrt (x / b) ≤ (m : ℝ) := Nat.le_ceil _
  have hupp : (m : ℝ) ≤ 2 * Real.sqrt (x / b) := by
    have hround : (m : ℝ) < Real.sqrt (x / b) + 1 := Nat.ceil_lt_add_one (Real.sqrt_nonneg _)
    linarith
  have hm : 0 < (m : ℝ) := zero_lt_one.trans_le (hs.trans hlow)
  refine ⟨m, by exact_mod_cast hm, ?_, ?_⟩
  · apply (div_le_iff₀ (sq_pos_of_pos hm)).mpr
    rw [mul_comm b]
    apply (div_le_iff₀ hb).mp
    calc
      x / b = Real.sqrt (x / b) ^ 2 := (Real.sq_sqrt hpos).symm
      _ ≤ (m : ℝ) ^ 2 := by gcongr
  · apply (le_div_iff₀ hb).mp
    calc
      (m : ℝ) ^ 2 ≤ (2 * Real.sqrt (x / b)) ^ 2 := by gcongr
      _ = 4 * x / b := by rw [mul_pow, Real.sq_sqrt hpos]; ring

/-- Simultaneous height and relative degree costs of division, with dimension weights. -/
theorem balanced_scales {ι : Type*} [Fintype ι] (d : ι → ℕ) (x : ι → ℝ)
    {b : ℝ} (hb : 0 < b) (hx : ∀ i, b ≤ x i) :
    ∃ m : ι → ℕ, (∀ i, 0 < m i) ∧
      (∑ i, x i / (m i : ℝ) ^ 2) ≤ (Fintype.card ι : ℝ) * b ∧
      (∏ i, (m i : ℝ) ^ (2 * d i)) * b ^ (∑ i, d i) ≤
        (4 : ℝ) ^ (∑ i, d i) * ∏ i, x i ^ d i := by
  choose m hm hheight hcost using fun i => division_scale hb (hx i)
  refine ⟨m, hm, ?_, ?_⟩
  · simpa using (sum_le_sum (s := univ) (fun i _ => hheight i))
  · rw [← prod_pow_eq_pow_sum univ d b, ← prod_mul_distrib,
        ← prod_pow_eq_pow_sum univ d (4 : ℝ), ← prod_mul_distrib]
    refine prod_le_prod₀ (fun i _ => by positivity) (fun i _ => ?_)
    rw [pow_mul, ← mul_pow, ← mul_pow]
    exact pow_le_pow_left₀ (by positivity) (hcost i) _

open Real

/-- Rearrangement in logarithms. Here E is the degree of the divided tuple,
P the weighted product, b the common height scale and g the total dimension.
Only the displayed uniform constants enter the resulting lower bound. -/
theorem product_from_division {g n D b P E A c C η ε : ℝ}
    (hg : 0 < g) (hn : 0 < n) (hD : 1 ≤ D) (hb : 0 < b) (hP : 0 < P)
    (hE : 0 < E) (hA : 0 < A) (hc : 0 < c) (hC : 0 < C) (hη : 0 < η)
    (he : 2 * g * η ≤ ε) (hmin : c * D ^ (-2 : ℝ) ≤ b)
    (hpoint : A * E ^ (-(1 + η) / g) ≤ n * b)
    (hcost : E * b ^ g ≤ C * D * P) :
    exp (g * (log A - log n + η * log c) / (1 + η) - log C) *
      D ^ (-(1 + ε)) ≤ P := by
  have hd := zero_lt_one.trans_le hD
  have hbase := log_le_log (by positivity) hmin
  have hpt := log_le_log (by positivity) hpoint
  have hdeg := log_le_log (by positivity) hcost
  rw [log_mul hc.ne' (by positivity), log_rpow hd] at hbase
  rw [log_mul hA.ne' (by positivity), log_rpow hE, log_mul hn.ne' hb.ne'] at hpt
  rw [log_mul hE.ne' (by positivity), log_rpow hb, log_mul (by positivity) hP.ne',
      log_mul hC.ne' hd.ne'] at hdeg
  have hscaled : g * (log A - log n - log b) ≤ (1 + η) * log E := by
    have hm := mul_le_mul_of_nonneg_left hpt hg.le
    field_simp at hm
    linarith only [hm]
  have herr : 2 * g * η ≤ (1 + η) * ε := by
    have hε : 0 ≤ ε := le_trans (by positivity) he
    nlinarith only [he, mul_nonneg hη.le hε]
  rw [← log_le_log_iff (by positivity) hP, log_mul (by positivity) (by positivity),
      log_exp, log_rpow hd]
  have hlog := log_nonneg hD
  rw [← le_sub_iff_add_le, sub_le_iff_le_add, div_le_iff₀ (by positivity : 0 < 1 + η)]
  linear_combination hscaled + g * η * hbase + (1 + η) * hdeg + log D * herr

/-- The weighted product estimate from the point estimates at exponent one
on the factors and at a smaller error on divided tuples. The geometric
input for a division is only an upper bound on its relative degree.
Taking the common scale equal to the uniform lower bound on all factors
avoids a separate choice of an index of minimum height. -/
theorem weighted_product_bound {ι : Type*} [Fintype ι] [Nonempty ι]
    (d : ι → ℕ) {g : ℕ} (hdim : (∑ i, d i) = g) (hg : 0 < g)
    {ε c A η : ℝ} (hc : 0 < c) (hA : 0 < A) (hη : 0 < η)
    (he : 2 * g * η ≤ ε) :
    ∃ k : ℝ, 0 < k ∧ ∀ (D : ℝ) (x : ι → ℝ), 1 ≤ D →
      (∀ i, c * D ^ (-2 : ℝ) ≤ x i) →
      (∀ m : ι → ℕ, (∀ i, 0 < m i) → ∃ E : ℝ, 0 < E ∧
        E ≤ D * ∏ i, (m i : ℝ) ^ (2 * d i) ∧
        A * E ^ (-(1 + η) / (g : ℝ)) ≤ ∑ i, x i / (m i : ℝ) ^ 2) →
      k * D ^ (-(1 + ε)) ≤ ∏ i, x i ^ d i := by
  let n : ℝ := Fintype.card ι
  have hn : 0 < n := Nat.cast_pos.mpr (Fintype.card_pos (α := ι))
  have hg' : 0 < (g : ℝ) := by exact_mod_cast hg
  refine ⟨exp (g * (log A - log n + η * log c) / (1 + η) - log (4 ^ g)),
    exp_pos _, ?_⟩
  intro D x hD hmin hdiv
  have hd := zero_lt_one.trans_le hD
  let b := c * D ^ (-2 : ℝ)
  have hb : 0 < b := by unfold b; positivity
  obtain ⟨m, hm, hheight, hcost⟩ := balanced_scales d x hb hmin
  obtain ⟨E, hE, hdeg, hpt⟩ := hdiv m hm
  have hprod : 0 < ∏ i, x i ^ d i :=
    prod_pos (fun i _ => pow_pos (hb.trans_le (hmin i)) _)
  refine product_from_division hg' hn hD hb hprod hE hA hc (by positivity) hη he
    le_rfl (hpt.trans hheight) ?_
  rw [hdim] at hcost
  rw [Real.rpow_natCast]
  calc
    E * b ^ g ≤ (D * ∏ i, (m i : ℝ) ^ (2 * d i)) * b ^ g := by gcongr
    _ = D * ((∏ i, (m i : ℝ) ^ (2 * d i)) * b ^ g) := mul_assoc _ _ _
    _ ≤ D * (4 ^ g * ∏ i, x i ^ d i) := mul_le_mul_of_nonneg_left hcost hd.le
    _ = 4 ^ g * D * ∏ i, x i ^ d i := by ring

/-- Passage from the point bounds on factors and divided tuples to the
product estimate, uniform in both the tuple and its joint degree. -/
theorem sec31_products_proof (n : ℕ) (hn : 1 ≤ n)
    (d : Fin n → ℕ) (hd : ∀ i, 1 ≤ d i)
    (ε η c₁ cη : ℝ) (hη : 0 < η) (he : 2 * (↑(∑ i, d i) : ℝ) * η ≤ ε)
    (hc₁ : 0 < c₁) (hcη : 0 < cη) :
    ∃ c₂ : ℝ, 0 < c₂ ∧ ∀ D : ℝ, 1 ≤ D → ∀ b : Fin n → ℝ,
      (∀ i, c₁ * D ^ (-2 : ℝ) ≤ b i) →
      (∀ m : Fin n → ℕ, (∀ i, 1 ≤ m i) → ∃ DQ : ℝ, 1 ≤ DQ ∧
        DQ ≤ D * ∏ i, (m i : ℝ) ^ (2 * d i) ∧
        cη * DQ ^ (-(1 + η) / (↑(∑ i, d i) : ℝ)) ≤ ∑ i, b i / (m i : ℝ) ^ 2) →
      c₂ * D ^ (-1 - ε) ≤ ∏ i, b i ^ d i := by
  let _ : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hdim : 0 < ∑ i, d i := sum_pos (fun i _ => hd i) univ_nonempty
  obtain ⟨k, hk, hbound⟩ := weighted_product_bound d rfl hdim hc₁ hcη hη he
  refine ⟨k, hk, fun D hD b hmin hdiv => ?_⟩
  rw [show -1 - ε = -(1 + ε) by ring]
  apply hbound D b hD hmin
  intro m hm
  obtain ⟨E, hE, hdegree, hpoint⟩ := hdiv m hm
  exact ⟨E, zero_lt_one.trans_le hE, hdegree, hpoint⟩

end RelLehmerArbDim
