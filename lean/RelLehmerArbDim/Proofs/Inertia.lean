-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Algebra.Group.Hom.End
public import Mathlib.Algebra.Module.Basic
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.Tactic.Abel

/-! Powers of an additive endomorphism on a primary torsion group. -/

public section
namespace RelLehmerArbDim

variable {M : Type*} [AddCommGroup M]

/-- A fixed first difference gives an arithmetic progression along the orbit. -/
theorem orbit_arithmetic (G : AddMonoid.End M) (z : M)
    (hd : G (G z - z) = G z - z) (k : ℕ) :
    (G ^ k) z = z + k • (G z - z) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ']
    change G ((G ^ k) z) = _
    rw [ih, map_add, map_nsmul, hd, succ_nsmul]
    abel

/-- For a point fixed by the p-th power, descend through multiples of its
first difference. Once that difference is killed by p², it is fixed, so
the arithmetic progression formula finishes the descent. -/
theorem fixed_power_difference (G : AddMonoid.End M) (p : ℕ)
    (hfix : ∀ z, p ^ 2 • z = (0 : M) → G z = z) (e : ℕ) (z : M)
    (hkill : p ^ e • (G z - z) = 0) (hperiod : (G ^ p) z = z) :
    p • (G z - z) = 0 := by
  induction e generalizing z with
  | zero =>
    have hz : G z - z = 0 := by simpa using hkill
    rw [hz, smul_zero]
  | succ e ih =>
    have hpz : (G ^ p) (p • z) = p • z := by rw [map_nsmul, hperiod]
    have hstep : p ^ e • (G (p • z) - p • z) = 0 := by
      rw [map_nsmul, ← smul_sub, ← mul_smul, ← pow_succ]
      exact hkill
    have hd := ih (p • z) hstep hpz
    rw [map_nsmul, ← smul_sub, ← mul_smul, ← sq] at hd
    have hh := orbit_arithmetic G z (hfix _ hd) p
    rw [hperiod] at hh
    exact add_left_cancel (hh.symm.trans (add_zero z).symm)

/-- The exponent bound needs no restriction on p. Iterate the order-p
argument, first replacing the action by its p-th power. -/
theorem primary_difference (p : ℕ) (hprimary : ∀ z : M, ∃ e : ℕ, p ^ e • z = 0)
    (h : ℕ) (G : AddMonoid.End M) (hfix : ∀ z : M, p ^ 2 • z = 0 → G z = z)
    (hord : G ^ (p ^ h) = 1) (z : M) : p ^ h • (G z - z) = 0 := by
  induction h generalizing G with
  | zero =>
    have he : G = 1 := by simpa using hord
    simp [he]
  | succ h ih =>
    have hfix' : ∀ x : M, p ^ 2 • x = 0 → (G ^ p) x = x := by
      intro x hx
      have hp : ∀ k : ℕ, (G ^ k) x = x := by
        intro k
        induction k with
        | zero => simp
        | succ k ihk =>
          rw [pow_succ']
          change G ((G ^ k) x) = x
          rw [ihk, hfix x hx]
      exact hp p
    rw [pow_succ', pow_mul] at hord
    have hprev := ih (G ^ p) hfix' hord
    have hx : (G ^ p) (p ^ h • z) = p ^ h • z := by
      rw [map_nsmul, ← sub_eq_zero, ← smul_sub]
      exact hprev
    obtain ⟨e, he⟩ := hprimary (G (p ^ h • z) - p ^ h • z)
    have hstep := fixed_power_difference G p hfix e _ he hx
    rw [map_nsmul, ← smul_sub, ← mul_smul, ← pow_succ'] at hstep
    exact hstep

/-- Algebraic step in the extension of a cocycle. -/
theorem lem62_key_step_proof (p h : ℕ) (X : AddMonoid.End M)
    (hprimary : ∀ x : M, ∃ e : ℕ, p ^ e • x = 0)
    (htrivial : ∀ x : M, p ^ 2 • x = 0 → X x = 0)
    (hord : (1 + X) ^ (p ^ h) = 1) : ∀ x : M, p ^ h • X x = 0 := by
  have hfix : ∀ x : M, p ^ 2 • x = 0 → (1 + X) x = x := by
    intro x hx
    change x + X x = x
    rw [htrivial _ hx, add_zero]
  intro x
  have hh := primary_difference p hprimary h (1 + X) hfix hord x
  change p ^ h • (x + X x - x) = 0 at hh
  simpa using hh

end RelLehmerArbDim
