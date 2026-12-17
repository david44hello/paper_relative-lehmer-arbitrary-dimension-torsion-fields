-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import RelLehmerArbDim.Defs
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Mathlib.Algebra.BigOperators.GroupWithZero.Finset

/-!
# §9.1: interpolating a union (proofs of `sec91_separate` and `sec91_union`)

* `sec91_separate_proof`: if `X` has full rank in degree `k` and `y` is a further projective point,
  some form of degree `k + 1` vanishes on `X` and not at `y`.
  Let `q` be a degree `k` form with `q(y) ≠ 0` (a power of a coordinate) and `δ_x` the degree `k`
  separators of `X` given by full rank. The form `g = q - ∑ q(x) δ_x` vanishes on `X`.
  If `g(y) ≠ 0`, take `X_i g` with `y_i ≠ 0`. Otherwise `q(y) = ∑ q(x) δ_x(y) ≠ 0`, so some
  `δ_{x₀}(y) ≠ 0`; then `m δ_{x₀}` works, with `m` linear, `m(x₀) = 0`, `m(y) ≠ 0`.
* `sec91_union_proof`: for each point `x` of the union and each block `j`, the separation lemma
  applied to `X_j \ {x}` gives a form of degree `k + 1` vanishing on `X_j \ {x}` and not at `x`.
  The product over the `b₁` blocks, normalized at `x`, is a Lagrange form of degree `b₁ (k + 1)`.

Neither the infinitude of `K` nor the disjointness of the blocks is needed for these proofs.
-/

@[expose] public section

namespace RelLehmerArbDim

open MvPolynomial

/-- `ProjDistinct` passes to subsets. -/
theorem sec91_projDistinct_mono {K : Type*} [Field K] {N : ℕ}
    {S T : Finset (Fin (N + 1) → K)} (hT : ProjDistinct T) (hST : S ⊆ T) : ProjDistinct S :=
  ⟨fun x hx => hT.1 x (hST hx), fun x hx y hy a h => hT.2 x (hST hx) y (hST hy) a h⟩

/-- `FullRank` passes to subsets. -/
theorem sec91_fullRank_mono {K : Type*} [Field K] {N : ℕ}
    {S T : Finset (Fin (N + 1) → K)} {k : ℕ} (hT : FullRank T k) (hST : S ⊆ T) :
    FullRank S k := by
  intro φ
  obtain ⟨f, hf, hfe⟩ := hT φ
  exact ⟨f, hf, fun x hx => hfe x (hST hx)⟩

/-- A nonzero vector has a nonzero coordinate. -/
theorem sec91_exists_coord_ne_zero {K : Type*} [Field K] {N : ℕ} {y : Fin (N + 1) → K}
    (hy : y ≠ 0) : ∃ i, y i ≠ 0 := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hy
  exact ⟨i, hi⟩

/-- A linear form vanishing at `x₀` and not at `y`, when `y ≠ 0` and `x₀` is not a multiple
of `y`: `m = x₀ i X j - x₀ j X i` for suitable `i, j`. -/
theorem sec91_separate_linear {K : Type*} [Field K] {N : ℕ} (x₀ y : Fin (N + 1) → K)
    (hy : y ≠ 0) (hprop : ∀ a : K, x₀ ≠ a • y) :
    ∃ m : MvPolynomial (Fin (N + 1)) K, m.IsHomogeneous 1 ∧ eval x₀ m = 0 ∧ eval y m ≠ 0 := by
  obtain ⟨i, hi⟩ := sec91_exists_coord_ne_zero hy
  have hj : ∃ j, x₀ i * y j - x₀ j * y i ≠ 0 := by
    by_contra h
    have h' : ∀ j, x₀ i * y j - x₀ j * y i = 0 := fun j => not_not.1 fun hj => h ⟨j, hj⟩
    apply hprop (x₀ i / y i)
    funext j
    have hj := sub_eq_zero.1 (h' j)
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [div_mul_eq_mul_div, eq_div_iff hi]
    exact hj.symm
  obtain ⟨j, hj⟩ := hj
  refine ⟨C (x₀ i) * X j - C (x₀ j) * X i, ?_, ?_, ?_⟩
  · exact ((isHomogeneous_X (R := K) j).C_mul (x₀ i)).sub ((isHomogeneous_X (R := K) i).C_mul (x₀ j))
  · simp only [map_sub, map_mul, eval_C, eval_X]
    rw [mul_comm, sub_self]
  · simp only [map_sub, map_mul, eval_C, eval_X]
    exact hj

/-- Full rank in degree `k` gives, for each `x`, a degree `k` form equal to the indicator of `x`
on `X`. -/
theorem sec91_separators {K : Type*} [Field K] [DecidableEq K] {N : ℕ}
    (X : Finset (Fin (N + 1) → K)) (k : ℕ) (hfull : FullRank X k) :
    ∃ δ : (Fin (N + 1) → K) → MvPolynomial (Fin (N + 1)) K, (∀ x, (δ x).IsHomogeneous k) ∧
      ∀ x, ∀ z ∈ X, eval z (δ x) = if z = x then 1 else 0 := by
  choose δ hδh hδe using fun x : Fin (N + 1) → K => hfull (fun z => if z = x then 1 else 0)
  exact ⟨δ, hδh, hδe⟩

theorem sec91_separate_proof {K : Type*} [Field K] [Infinite K] [DecidableEq K] {N : ℕ}
    (X : Finset (Fin (N + 1) → K)) (y : Fin (N + 1) → K) (k : ℕ)
    (hX : ProjDistinct (insert y X)) (hyX : y ∉ X) (hfull : FullRank X k) :
    ∃ f : MvPolynomial (Fin (N + 1)) K, f.IsHomogeneous (k + 1) ∧
      (∀ x ∈ X, eval x f = 0) ∧ eval y f ≠ 0 := by
  have hy0 : y ≠ 0 := hX.1 y (Finset.mem_insert_self y X)
  obtain ⟨i, hi⟩ := sec91_exists_coord_ne_zero hy0
  obtain ⟨δ, hδh, hδe⟩ := sec91_separators X k hfull
  -- a degree `k` form not vanishing at `y`
  obtain ⟨q, hqh, hqy⟩ : ∃ q : MvPolynomial (Fin (N + 1)) K, q.IsHomogeneous k ∧ eval y q ≠ 0 :=
    ⟨MvPolynomial.X i ^ k, isHomogeneous_X_pow (R := K) i k, by
      rw [eval_pow, eval_X]; exact pow_ne_zero k hi⟩
  -- `g = q - ∑ q(x) δ_x` vanishes on `X`
  obtain ⟨g, hg⟩ : ∃ g : MvPolynomial (Fin (N + 1)) K,
      g = q - ∑ x ∈ X, C (eval x q) * δ x := ⟨_, rfl⟩
  have hgh : g.IsHomogeneous k := by
    rw [hg]
    exact hqh.sub (IsHomogeneous.sum _ _ _ fun x _ => (hδh x).C_mul _)
  have hgX : ∀ z ∈ X, eval z g = 0 := by
    intro z hz
    rw [hg, map_sub, map_sum, sub_eq_zero, Finset.sum_eq_single z]
    · rw [map_mul, eval_C, hδe z z hz, ite_eq_left rfl, mul_one]
    · intro x _ hxz
      rw [map_mul, hδe x z hz, ite_eq_right (Ne.symm hxz), mul_zero]
    · intro h
      exact absurd hz h
  by_cases hgy : eval y g = 0
  · -- then `q(y) = ∑ q(x) δ_x(y)`, so some `δ_{x₀}(y) ≠ 0`
    have hsum : eval y q = ∑ x ∈ X, eval x q * eval y (δ x) := by
      have h := hgy
      rw [hg, map_sub, map_sum, sub_eq_zero] at h
      rw [h]
      exact Finset.sum_congr rfl fun x _ => by rw [map_mul, eval_C]
    have hne : ∑ x ∈ X, eval x q * eval y (δ x) ≠ 0 := by
      rw [← hsum]
      exact hqy
    obtain ⟨x₀, hx₀, hx₀ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
    have hδy : eval y (δ x₀) ≠ 0 := right_ne_zero_of_mul hx₀ne
    have hprop : ∀ a : K, x₀ ≠ a • y := by
      intro a ha
      have hxy : x₀ = y :=
        hX.2 y (Finset.mem_insert_self y X) x₀ (Finset.mem_insert_of_mem hx₀) a ha
      rw [hxy] at hx₀
      exact hyX hx₀
    obtain ⟨m, hmh, hmx, hmy⟩ := sec91_separate_linear x₀ y hy0 hprop
    refine ⟨m * δ x₀, ?_, ?_, ?_⟩
    · rw [add_comm k 1]
      exact hmh.mul (hδh x₀)
    · intro z hz
      rw [map_mul]
      by_cases hzx : z = x₀
      · rw [hzx, hmx, zero_mul]
      · rw [hδe x₀ z hz, ite_eq_right hzx, mul_zero]
    · rw [map_mul]
      exact mul_ne_zero hmy hδy
  · refine ⟨MvPolynomial.X i * g, ?_, ?_, ?_⟩
    · rw [add_comm k 1]
      exact (isHomogeneous_X (R := K) i).mul hgh
    · intro z hz
      rw [map_mul, hgX z hz, mul_zero]
    · rw [map_mul, eval_X]
      exact mul_ne_zero hi hgy

/-- For `x` in the union and any block `j`, a form of degree `k + 1` vanishing on `X j` away from
`x` and not at `x` (the separation lemma applied to `X j \ {x}`). -/
theorem sec91_union_block_separator {K : Type*} [Field K] [Infinite K] [DecidableEq K] {N : ℕ}
    (b₁ k : ℕ) (X : Fin b₁ → Finset (Fin (N + 1) → K))
    (hX : ProjDistinct (Finset.univ.biUnion X)) (hfull : ∀ i, FullRank (X i) k)
    (x : Fin (N + 1) → K) (hx : x ∈ Finset.univ.biUnion X) (j : Fin b₁) :
    ∃ P : MvPolynomial (Fin (N + 1)) K, P.IsHomogeneous (k + 1) ∧
      (∀ z ∈ (X j).erase x, eval z P = 0) ∧ eval x P ≠ 0 := by
  apply sec91_separate_proof ((X j).erase x) x k
  · apply sec91_projDistinct_mono hX
    intro z hz
    rcases Finset.mem_insert.1 hz with hzx | hz'
    · rw [hzx]
      exact hx
    · exact Finset.mem_biUnion.2 ⟨j, Finset.mem_univ _, Finset.mem_of_mem_erase hz'⟩
  · exact Finset.notMem_erase x (X j)
  · exact sec91_fullRank_mono (hfull j) (Finset.erase_subset x (X j))

/-- For `x` in the union, a Lagrange form of degree `b₁ (k + 1)`: value `1` at `x`, zero at the
other points of the union. -/
theorem sec91_union_lagrange {K : Type*} [Field K] [Infinite K] [DecidableEq K] {N : ℕ}
    (b₁ k : ℕ) (X : Fin b₁ → Finset (Fin (N + 1) → K))
    (hX : ProjDistinct (Finset.univ.biUnion X)) (hfull : ∀ i, FullRank (X i) k)
    (x : Fin (N + 1) → K) (hx : x ∈ Finset.univ.biUnion X) :
    ∃ F : MvPolynomial (Fin (N + 1)) K, F.IsHomogeneous (b₁ * (k + 1)) ∧
      (∀ z ∈ Finset.univ.biUnion X, z ≠ x → eval z F = 0) ∧ eval x F = 1 := by
  choose P hPh hPz hPx using sec91_union_block_separator b₁ k X hX hfull x hx
  have hprod : eval x (∏ j, P j) ≠ 0 := by
    rw [map_prod]
    exact Finset.prod_ne_zero_iff.2 fun j _ => hPx j
  refine ⟨C (eval x (∏ j, P j))⁻¹ * ∏ j, P j, ?_, ?_, ?_⟩
  · apply IsHomogeneous.C_mul
    have h := IsHomogeneous.prod Finset.univ P (fun _ => k + 1) (fun j _ => hPh j)
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at h
    exact h
  · intro z hz hzx
    obtain ⟨j, -, hzj⟩ := Finset.mem_biUnion.1 hz
    have h0 : eval z (∏ j, P j) = 0 := by
      rw [map_prod]
      exact Finset.prod_eq_zero (Finset.mem_univ j) (hPz j z (Finset.mem_erase.2 ⟨hzx, hzj⟩))
    rw [map_mul, h0, mul_zero]
  · rw [map_mul, eval_C]
    exact inv_mul_cancel₀ hprod

theorem sec91_union_proof {K : Type*} [Field K] [Infinite K] [DecidableEq K] {N : ℕ} (b₁ k : ℕ)
    (X : Fin b₁ → Finset (Fin (N + 1) → K)) (hdisj : Pairwise (fun i j => Disjoint (X i) (X j)))
    (hX : ProjDistinct (Finset.univ.biUnion X)) (hfull : ∀ i, FullRank (X i) k) :
    FullRank (Finset.univ.biUnion X) (b₁ * (k + 1)) := by
  choose! F hFh hFz hFx using sec91_union_lagrange b₁ k X hX hfull
  intro φ
  refine ⟨∑ x ∈ Finset.univ.biUnion X, C (φ x) * F x, ?_, ?_⟩
  · exact IsHomogeneous.sum _ _ _ fun x hx => (hFh x hx).C_mul _
  · intro z hz
    rw [map_sum, Finset.sum_eq_single z]
    · rw [map_mul, eval_C, hFx z hz, mul_one]
    · intro x hx hxz
      rw [map_mul, hFz x hx z hz (Ne.symm hxz), mul_zero]
    · intro h
      exact absurd hz h

end RelLehmerArbDim
