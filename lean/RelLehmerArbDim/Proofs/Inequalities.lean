-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import RelLehmerArbDim.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Proofs of the elementary inequalities

Rows: `sec21_rank_from_eq4`, `eq2_from_eq1`, `eq8_translate`, `sec44_exponent_gap`.
Each `foo_proof` has exactly the signature of `foo` in `RelLehmerArbDim/Paper/Statements.lean`.
-/

@[expose] public section

namespace RelLehmerArbDim

/-! ## §2.1: the rank consequence of (4) -/

/-- With `C' = 2 (C + 1 / log 2) / κ` and `T ≥ C' log(2k)`, `k ≥ 1`, one gets
`κ T ≥ 2 (C log(2k) + 1)`, because `log(2k) / log 2 ≥ 1`. -/
theorem sec21_rank_from_eq4_kappaT (κ C : ℝ) (hκ : 0 < κ) (k : ℕ) (T : ℝ) (hk : 1 ≤ k)
    (hT : 2 * (C + 1 / Real.log 2) / κ * Real.log (2 * k) ≤ T) :
    2 * (C * Real.log (2 * k) + 1) ≤ κ * T := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hkR : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hlog2k : Real.log 2 ≤ Real.log (2 * k) := Real.log_le_log (by norm_num) (by linarith)
  have hratio : 1 ≤ Real.log (2 * k) / Real.log 2 := by
    rw [le_div_iff₀ hlog2]; linarith
  have hexpand : κ * (2 * (C + 1 / Real.log 2) / κ * Real.log (2 * k)) =
      2 * (C * Real.log (2 * k)) + 2 * (Real.log (2 * k) / Real.log 2) := by
    field_simp
  calc 2 * (C * Real.log (2 * k) + 1)
      ≤ 2 * (C * Real.log (2 * k)) + 2 * (Real.log (2 * k) / Real.log 2) := by linarith
    _ = κ * (2 * (C + 1 / Real.log 2) / κ * Real.log (2 * k)) := hexpand.symm
    _ ≤ κ * T := mul_le_mul_of_nonneg_left hT hκ.le

theorem sec21_rank_from_eq4_proof (κ C : ℝ) (hκ : 0 < κ) (hC : 0 ≤ C) :
    ∃ C' : ℝ, ∀ (k : ℕ) (h₀ hY R T : ℝ), 1 ≤ k → 0 ≤ hY →
      C' * Real.log (2 * k) ≤ T → k * h₀ ≤ 1 →
      κ * T * max (hY - R) 0 ≤ hY * (C * Real.log (2 * k) + k * h₀) → hY ≤ 2 * R := by
  refine ⟨2 * (C + 1 / Real.log 2) / κ, ?_⟩
  intro k h₀ hY R T hk hY0 hT hkh h4
  have hκT := sec21_rank_from_eq4_kappaT κ C hκ k T hk hT
  have hkR : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hlog : 0 ≤ Real.log (2 * k) := Real.log_nonneg (by linarith)
  have hA : 0 < C * Real.log (2 * k) + 1 := by
    have := mul_nonneg hC hlog; linarith
  by_cases hcase : R < hY
  · rw [max_eq_left (by linarith)] at h4
    -- `2 A (hY - R) ≤ κ T (hY - R) ≤ hY (C log(2k) + k h₀) ≤ hY A`, with `A = C log(2k) + 1`.
    have e1 : 2 * (C * Real.log (2 * k) + 1) * (hY - R) ≤ κ * T * (hY - R) :=
      mul_le_mul_of_nonneg_right hκT (by linarith)
    have e2 : hY * (C * Real.log (2 * k) + k * h₀) ≤ hY * (C * Real.log (2 * k) + 1) :=
      mul_le_mul_of_nonneg_left (by linarith) hY0
    have e3 : (C * Real.log (2 * k) + 1) * (2 * (hY - R)) ≤
        (C * Real.log (2 * k) + 1) * hY := by
      linarith
    have := le_of_mul_le_mul_left e3 hA
    linarith
  · have hle : hY ≤ R := not_lt.mp hcase
    linarith

/-! ## §1.1: (2) from (1) -/

/-- The proof works for every real `D` (no sign case split): `D^y ≤ |D^y| ≤ |D|^y`, and
`ω ≤ D^(1/g) ≤ |D|^(1/g)` forces `|D| > 0`. -/
theorem eq2_from_eq1_proof (g : ℕ) (hg : 1 ≤ g) (c ε ω μ h D : ℝ) (hc : 0 < c) (hε : 0 < ε)
    (hω : 1 ≤ ω) (hωD : ω ≤ D ^ (1 / (g : ℝ))) (hμ : μ = h)
    (h1 : c * ω ^ (-1 - ε) ≤ μ) :
    c * D ^ (-(1 + ε) / (g : ℝ)) ≤ h := by
  have hg0 : (0 : ℝ) < g := by exact_mod_cast hg
  have hωabs : ω ≤ |D| ^ (1 / (g : ℝ)) :=
    hωD.trans ((le_abs_self _).trans (Real.abs_rpow_le_abs_rpow D _))
  have hDpos : 0 < |D| := by
    rcases (abs_nonneg D).lt_or_eq with hlt | heq
    · exact hlt
    · exfalso
      rw [← heq, Real.zero_rpow (one_div_pos.mpr hg0).ne'] at hωabs
      linarith
  have key : D ^ (-(1 + ε) / (g : ℝ)) ≤ ω ^ (-1 - ε) := by
    calc D ^ (-(1 + ε) / (g : ℝ)) ≤ |D ^ (-(1 + ε) / (g : ℝ))| := le_abs_self _
      _ ≤ |D| ^ (-(1 + ε) / (g : ℝ)) := Real.abs_rpow_le_abs_rpow D _
      _ = (|D| ^ (1 / (g : ℝ))) ^ (-1 - ε) := by
          rw [← Real.rpow_mul hDpos.le]
          congr 1
          ring
      _ ≤ ω ^ (-1 - ε) := Real.rpow_le_rpow_of_nonpos (by linarith) hωabs (by linarith)
  rw [← hμ]
  exact (mul_le_mul_of_nonneg_left key hc.le).trans h1

/-! ## §3.3: inequality (8) -/

/-- `X^c` for the candidate lower bound `X = (c₃/C)^(1/c) (b degH)^(-(1+η)/c)`. -/
theorem eq8_translate_pow (c : ℕ) (hc0 : c ≠ 0) (η c₃ C b degH : ℝ) (hq : 0 ≤ c₃ / C)
    (hb0 : 0 ≤ b) (hd0 : 0 ≤ degH) :
    ((c₃ / C) ^ ((c : ℝ)⁻¹) * (b * degH) ^ (-(1 + η) / (c : ℝ))) ^ c =
      (c₃ / C) * (b ^ (-1 - η) * degH ^ (-1 - η)) := by
  have hcne : (c : ℝ) ≠ 0 := by exact_mod_cast hc0
  rw [mul_pow, Real.rpow_inv_natCast_pow hq hc0, ← Real.rpow_mul_natCast (mul_nonneg hb0 hd0),
    ← Real.mul_rpow hb0 hd0, div_mul_cancel₀ _ hcne]
  ring_nf

theorem eq8_translate_proof (c : ℕ) (hc : 1 ≤ c) (η c₃ C : ℝ) (hη : 0 < η) (hc₃ : 0 < c₃)
    (hC : 0 < C) :
    ∃ c₄ : ℝ, 0 < c₄ ∧ ∀ (b degH hz : ℝ), 1 ≤ b → 1 ≤ degH → 0 ≤ hz →
      c₃ * b ^ (-1 - η) ≤ C * degH * hz ^ c →
      c₄ * (b * degH) ^ (-(1 + η) / (c : ℝ)) ≤ hz := by
  have hc0 : c ≠ 0 := by omega
  have hq : 0 < c₃ / C := div_pos hc₃ hC
  refine ⟨(c₃ / C) ^ ((c : ℝ)⁻¹), Real.rpow_pos_of_pos hq _, ?_⟩
  intro b degH hz hb hd hz0 hyp
  have hb0 : 0 ≤ b := by linarith
  have hd0 : 0 < degH := by linarith
  apply le_of_pow_le_pow_left₀ hc0 hz0
  rw [eq8_translate_pow c hc0 η c₃ C b degH hq.le hb0 hd0.le]
  have hdeg : degH ^ (-1 - η) ≤ degH⁻¹ := by
    rw [← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le hd (by linarith)
  have hbpos : 0 ≤ b ^ (-1 - η) := Real.rpow_nonneg hb0 _
  have h2 : (c₃ / C) * (b ^ (-1 - η) * degH⁻¹) ≤ hz ^ c := by
    rw [show (c₃ / C) * (b ^ (-1 - η) * degH⁻¹) = (c₃ * b ^ (-1 - η)) / (C * degH) by ring,
      div_le_iff₀ (mul_pos hC hd0)]
    exact hyp.trans_eq (by ring)
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hdeg hbpos) hq.le).trans h2

/-! ## §4.4: the exponent gap -/

theorem sec44_exponent_gap_proof (g c c' : ℕ) (hc : c ≤ g) (hc' : c' ≤ g)
    (aminus aplus : ℝ) (ha : 0 < aminus) (hgap : 100 * ((g : ℝ) + 1) * aminus < aplus) :
    (c : ℝ) * aminus + 2 * (c' : ℝ) * (aplus / (20 * ((g : ℝ) + 1))) < aplus / 3 := by
  have hcR : (c : ℝ) ≤ g := by exact_mod_cast hc
  have hc'R : (c' : ℝ) ≤ g := by exact_mod_cast hc'
  have hG : (0 : ℝ) < (g : ℝ) + 1 := by positivity
  have hap : 0 < aplus := lt_trans (mul_pos (by positivity) ha) hgap
  have h1 : (c : ℝ) * aminus < aplus / 100 := by
    have : (c : ℝ) * aminus ≤ ((g : ℝ) + 1) * aminus :=
      mul_le_mul_of_nonneg_right (by linarith) ha.le
    linarith
  have h2 : 2 * (c' : ℝ) * (aplus / (20 * ((g : ℝ) + 1))) ≤ aplus / 10 := by
    rw [show 2 * (c' : ℝ) * (aplus / (20 * ((g : ℝ) + 1))) =
        (c' : ℝ) * aplus / (10 * ((g : ℝ) + 1)) by field_simp; ring,
      div_le_iff₀ (by positivity)]
    have := mul_le_mul_of_nonneg_right hc'R hap.le
    linarith
  linarith

end RelLehmerArbDim
