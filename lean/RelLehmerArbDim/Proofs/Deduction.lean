-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum

/-! A uniform bound from interpolation and exclusion at large scales. -/

public section
namespace RelLehmerArbDim
open Real Filter

/-- The interpolation loss fits in the change of scale, including its constant. -/
theorem absorb_degree {R ω η C : ℝ} {g : ℕ}
    (hr : 1 ≤ R) (hw : 1 ≤ ω) (hwr : ω ≤ R)
    (hc : C ≤ R ^ ((η / 16) * (g : ℝ))) :
    C * (ω * R ^ (η / 16)) ^ g ≤ (R ^ (1 + η / 8)) ^ g := by
  have hr0 := zero_lt_one.trans_le hr
  have hw0 := zero_lt_one.trans_le hw
  rw [rpow_mul_natCast hr0.le] at hc
  calc
    _ ≤ (R ^ (η / 16)) ^ g * (R * R ^ (η / 16)) ^ g := by gcongr
    _ = (R ^ (1 + η / 8)) ^ g := by
      rw [← mul_pow]
      congr 1
      calc
        _ = R ^ (η / 16) * (R ^ (1 : ℝ) * R ^ (η / 16)) := by rw [rpow_one]
        _ = _ := by rw [← rpow_add hr0, ← rpow_add hr0]; congr 1; ring

/-- The same change of scale still leaves a positive height saving. -/
theorem absorb_height {R η : ℝ} (hr : 1 ≤ R) (hη : 0 < η) (hη' : η ≤ 1) :
    R ^ (-1 - η) ≤ (R ^ (1 + η / 8)) ^ (-1 - η / 2) := by
  rw [← rpow_mul (zero_le_one.trans hr)]
  apply rpow_le_rpow_of_exponent_le hr
  nlinarith [mul_le_mul_of_nonneg_left hη' hη.le]

/-- The use of a fixed threshold also covers bounded obstruction index. -/
theorem lower_at_max {ω Θ ε η : ℝ} (hw : 1 ≤ ω) (hΘ : 1 ≤ Θ)
    (hη : 0 < η) (he : η ≤ ε) :
    Θ ^ (-1 - η) * ω ^ (-1 - ε) ≤ (max ω Θ) ^ (-1 - η) := by
  rcases le_total ω Θ with h | h
  · rw [max_eq_right h]
    exact mul_le_of_le_one_right (by positivity)
      (rpow_le_one_of_one_le_of_nonpos hw (by linarith))
  · rw [max_eq_left h]
    apply le_trans (mul_le_of_le_one_left (by positivity)
      (rpow_le_one_of_one_le_of_nonpos hΘ (by linarith : -1 - η ≤ 0)))
    exact rpow_le_rpow_of_exponent_le hw (by linarith)

/-- The final deduction for an arbitrary family of weakly transverse objects.
The two explicit inputs are the interpolation conclusion and the exclusion
of low points at sufficiently large scales. -/
theorem sec93_main_deduction_proof {S : Type*} (μ ω : S → ℝ) (IsPt : S → Prop)
    (deg ht : S → ℝ) (g : ℕ) (hg : 1 ≤ g)
    (hω : ∀ V, 1 ≤ ω V) (hpt : ∀ V, IsPt V → μ V = ht V)
    (h42 : ∀ η : ℝ, 0 < η → ∀ ξ : ℝ, 0 < ξ → ∃ C : ℝ, 0 < C ∧
      ∃ t₀ : ℝ, ∀ t ≥ t₀, ∀ V, ω V ≤ t → μ V ≤ t ^ (-1 - η) →
        IsPt V ∧ deg V ≤ C * (ω V * t ^ ξ) ^ g)
    (h92 : ∀ η : ℝ, 0 < η → η < 1 → ∃ R₀ : ℝ, ∀ R ≥ R₀, ∀ V,
      IsPt V → deg V ≤ R ^ g → ht V ≤ R ^ (-1 - η) → False) :
    ∀ ε : ℝ, 0 < ε → ∃ c : ℝ, 0 < c ∧ ∀ V, c * ω V ^ (-1 - ε) ≤ μ V := by
  intro ε hε
  let η := min ε 1 / 2
  have hη : 0 < η := by unfold η; positivity
  have hη' : η ≤ 1 := by unfold η; linarith [min_le_right ε (1 : ℝ)]
  have he : η ≤ ε := by unfold η; linarith [min_le_left ε (1 : ℝ)]
  obtain ⟨C, _, t₀, hinterp⟩ := h42 η hη (η / 16) (by positivity)
  obtain ⟨R₀, hexcl⟩ := h92 (η / 2) (by positivity) (by linarith)
  have hg' : 0 < (g : ℝ) := Nat.cast_pos.mpr hg
  obtain ⟨Θ, hΘ, ht₀, hR₀, hC⟩ := ((eventually_ge_atTop (1 : ℝ)).and
    ((eventually_ge_atTop t₀).and ((eventually_ge_atTop R₀).and
      ((tendsto_rpow_atTop (by positivity : 0 < η / 16 * (g : ℝ))).eventually
        (eventually_ge_atTop C))))).exists
  refine ⟨Θ ^ (-1 - η), by positivity, fun V => ?_⟩
  let R := max (ω V) Θ
  have hΘR : Θ ≤ R := le_max_right _ _
  have hr := hΘ.trans hΘR
  have hwr : ω V ≤ R := le_max_left _ _
  refine (lower_at_max (hω V) hΘ hη he).trans ?_
  by_contra! hsmall
  obtain ⟨hp, hd⟩ := hinterp R (ht₀.trans hΘR) V hwr hsmall.le
  have hscale : R ≤ R ^ (1 + η / 8) := by
    simpa using rpow_le_rpow_of_exponent_le hr (by linarith : (1 : ℝ) ≤ 1 + η / 8)
  have hc : C ≤ R ^ (η / 16 * (g : ℝ)) :=
    hC.trans (rpow_le_rpow (zero_le_one.trans hΘ) hΘR (by positivity))
  apply hexcl _ ((hR₀.trans hΘR).trans hscale) V hp
    (hd.trans (absorb_degree hr (hω V) hwr hc))
  rw [← hpt V hp]
  exact hsmall.le.trans (absorb_height hr hη hη')

end RelLehmerArbDim
