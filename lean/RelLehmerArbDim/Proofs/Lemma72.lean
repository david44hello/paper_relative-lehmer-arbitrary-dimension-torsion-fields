-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import RelLehmerArbDim.Defs
public import Mathlib.NumberTheory.Padics.PadicVal.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

/-! Lemma 7.2 (§7.2): the arithmetic steps — a small orbit, and the growth of depth. -/

@[expose] public section

namespace RelLehmerArbDim

/-- Lemma 7.2, choice of the origin: if the sum of the powers `p ^ e i` has `p`-adic valuation
at most `B₀`, then some `p ^ e i` is at most `p ^ B₀`. -/
theorem lem72_small_orbit_proof (p B₀ : ℕ) [Fact p.Prime] {ι : Type*} [Fintype ι] [Nonempty ι]
    (e : ι → ℕ) (hval : padicValNat p (∑ i, p ^ e i) ≤ B₀) :
    ∃ i, p ^ e i ≤ p ^ B₀ := by
  by_contra hcon
  push Not at hcon
  have hp : 1 < p := (Fact.out : p.Prime).one_lt
  have hexp : ∀ i, B₀ + 1 ≤ e i := fun i => (pow_lt_pow_iff_right₀ hp).1 (hcon i)
  have hdvd : p ^ (B₀ + 1) ∣ ∑ i, p ^ e i :=
    Finset.dvd_sum fun i _ => Nat.pow_dvd_pow p (hexp i)
  have hpos : 0 < ∑ i, p ^ e i :=
    Finset.sum_pos (fun i _ => pow_pos (by omega) (e i)) Finset.univ_nonempty
  have hle := (padicValNat_dvd_iff_le hpos.ne').1 hdvd
  omega

/-- Lemma 7.2, growth of depth: if each step raises a depth `s` to at least
`min (p s) (s + 1)`, then after `j` steps the depth is at least `min 1 (p^j s₀)`. -/
theorem lem72_depth_growth_proof (p : ℕ) (hp : 2 ≤ p) (dep : ℕ → ℝ)
    (hstep : ∀ j, min ((p : ℝ) * dep j) (dep j + 1) ≤ dep (j + 1)) :
    ∀ j, min 1 ((p : ℝ) ^ j * dep 0) ≤ dep j := by
  have hp' : (2 : ℝ) ≤ p := by exact_mod_cast hp
  intro j
  induction j with
  | zero =>
    simp only [pow_zero, one_mul]
    exact min_le_right _ _
  | succ j ih =>
    refine le_trans ?_ (hstep j)
    set x := (p : ℝ) ^ j * dep 0 with hx
    have hpx : (p : ℝ) ^ (j + 1) * dep 0 = p * x := by rw [hx]; ring
    rw [hpx]
    rcases le_total 1 x with h | h
    · -- the depth has already reached one
      have h1 : 1 ≤ dep j := by rwa [min_eq_left h] at ih
      refine le_min ?_ ?_
      · calc min 1 ((p : ℝ) * x) ≤ 1 := min_le_left _ _
          _ ≤ p * dep j := by nlinarith
      · calc min 1 ((p : ℝ) * x) ≤ 1 := min_le_left _ _
          _ ≤ dep j + 1 := by linarith
    · -- the depth is still below one: it is at least `x = p^j s₀`
      have h1 : x ≤ dep j := by rwa [min_eq_right h] at ih
      refine le_min ?_ ?_
      · calc min 1 ((p : ℝ) * x) ≤ p * x := min_le_right _ _
          _ ≤ p * dep j := mul_le_mul_of_nonneg_left h1 (by positivity)
      · rcases le_total 0 x with h0 | h0
        · calc min 1 ((p : ℝ) * x) ≤ 1 := min_le_left _ _
            _ ≤ dep j + 1 := by linarith
        · calc min 1 ((p : ℝ) * x) ≤ p * x := min_le_right _ _
            _ ≤ dep j + 1 := by nlinarith

end RelLehmerArbDim
