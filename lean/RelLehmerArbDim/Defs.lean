-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.RingTheory.MvPolynomial.Homogeneous

/-!
# Definitions for "Relative Lehmer bounds in arbitrary dimension over full torsion fields"

The named objects that the statements use, for the interpolation step of §9.1.

* `ProjDistinct X`: the finite set `X` of vectors in `K^(N+1)` consists of nonzero vectors that
  represent pairwise distinct points of projective space `ℙ^N` (no two are proportional).
* `FullRank X k`: the degree `k` evaluation matrix on `X` has full rank `|X|`, that is, every
  function on `X` is the restriction of a homogeneous polynomial of degree `k` (§2.1, §9.1),
  evaluated at the fixed representatives.
-/

@[expose] public section

namespace RelLehmerArbDim

open MvPolynomial

/-- `X` consists of nonzero vectors, no two of them proportional: fixed representatives of
pairwise distinct points of projective space (§9.1, "sets of distinct points"). -/
def ProjDistinct {K : Type*} [Field K] {N : ℕ} (X : Finset (Fin (N + 1) → K)) : Prop :=
  (∀ x ∈ X, x ≠ 0) ∧ ∀ x ∈ X, ∀ y ∈ X, ∀ a : K, y = a • x → y = x

/-- Full evaluation rank in degree `k` on `X` (§9.1): every function on `X` agrees on `X` with a
homogeneous polynomial of degree `k`. -/
def FullRank {K : Type*} [Field K] {N : ℕ} (X : Finset (Fin (N + 1) → K)) (k : ℕ) : Prop :=
  ∀ φ : (Fin (N + 1) → K) → K, ∃ f : MvPolynomial (Fin (N + 1)) K,
    f.IsHomogeneous k ∧ ∀ x ∈ X, eval x f = φ x

end RelLehmerArbDim
