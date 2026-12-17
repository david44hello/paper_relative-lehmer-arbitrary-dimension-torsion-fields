-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import RelLehmerArbDim.Defs
public import RelLehmerArbDim.Proofs.Extension
public import RelLehmerArbDim.Proofs.Combinatorics
public import RelLehmerArbDim.Proofs.Lemma72
public import RelLehmerArbDim.Proofs.Interpolation
public import RelLehmerArbDim.Proofs.Inequalities
public import RelLehmerArbDim.Proofs.Scales
public import RelLehmerArbDim.Proofs.Inertia
public import RelLehmerArbDim.Proofs.Deduction
public import RelLehmerArbDim.Proofs.Balance
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Data.Fin.Tuple.NatAntidiagonal
public import Mathlib.Data.Nat.Log
public import Mathlib.NumberTheory.Padics.PadicVal.Basic
public import Mathlib.Algebra.Group.Hom.End
public import Mathlib.Topology.Algebra.Group.Quotient
public import Mathlib.Topology.Algebra.MulAction
public import Mathlib.GroupTheory.Index
public import Mathlib.RingTheory.MvPolynomial.Homogeneous

/-!
# Paper statements for "Relative Lehmer bounds in arbitrary dimension over full torsion fields"

One declaration per formalized claim, named by the section or display of the paper and citing it.

The Theorem of §1.1 (displays (1), (2) and (3)) concerns abelian varieties over number fields with
infinitely many places of good supersingular reduction, Néron–Tate heights, essential minima and
obstruction indices of subvarieties, and the Galois action on the full torsion field
`F = K^ab(A_tors)`. Its proof also uses Hilbert functions of projective varieties (Chardin,
Chardin–Philippon), Sen's theory of p-adic Lie extensions and ramification, crystalline
comparison, and the theory of good reduction (Serre–Tate). These objects and results are not
formalized here, and the Theorem is not formalized as stated.

The declarations below are:
* the final deduction of (1) in §9.3 from the interpolation lemma of §4.2 and the proposition of
  §9.2, stated for an abstract family of varieties with those two results as explicit hypotheses,
  and the deduction of (2) from (1) in §1.1;
* the deduction of the product bound (3) from (2) in §3.1, with the point bound for the division
  points as an explicit hypothesis;
* the algebraic step of Lemma 6.2 (an operator dropping the order exponent by two, whose
  `p^h`-th power of `1 + X` is the identity, is killed by `p^h`), and Lemma 6.2 itself for an
  open compact normal subgroup of a topological group acting on a discrete module;
* the rank consequence of (4) in §2.1, the count of omitted monomials behind (5) in §2.2, the
  inequality (8) of §3.3, the repetition and exponent steps of §4.2 and §4.4, the drop count and
  constant interval of §8.1, the interpolation statements of §9.1, and the asymptotic estimates of
  Cases A and B in §9.2.
-/

@[expose] public section

namespace RelLehmerArbDim

open MvPolynomial Filter

/-! ## §1.1 and §9.3: the deductions of (1) and (2) -/

/-- §9.3: the final deduction of (1). `S` is the family of weakly transverse
subvarieties, `μ` the essential minimum, `ω` the obstruction index, `IsPt V` says that `V` is a
point, `deg V` is the degree `D = [F(P):F]` of a point and `ht V` its height. Hypothesis `h42` is the
conclusion of the interpolation lemma of §4.2 (display (11), with `t` the scale and `ξ` its
parameter) and hypothesis `h92` is the conclusion of §9.2 (no sequence of points with (24)). -/
theorem sec93_main_deduction {S : Type*} (μ ω : S → ℝ) (IsPt : S → Prop)
    (deg ht : S → ℝ) (g : ℕ) (hg : 1 ≤ g)
    (hω : ∀ V, 1 ≤ ω V) (hpt : ∀ V, IsPt V → μ V = ht V)
    (h42 : ∀ η : ℝ, 0 < η → ∀ ξ : ℝ, 0 < ξ → ∃ C : ℝ, 0 < C ∧
      ∃ t₀ : ℝ, ∀ t ≥ t₀, ∀ V, ω V ≤ t → μ V ≤ t ^ (-1 - η) →
        IsPt V ∧ deg V ≤ C * (ω V * t ^ ξ) ^ g)
    (h92 : ∀ η : ℝ, 0 < η → η < 1 → ∃ R₀ : ℝ, ∀ R ≥ R₀, ∀ V,
      IsPt V → deg V ≤ R ^ g → ht V ≤ R ^ (-1 - η) → False) :
    ∀ ε : ℝ, 0 < ε → ∃ c : ℝ, 0 < c ∧ ∀ V, c * ω V ^ (-1 - ε) ≤ μ V :=
  sec93_main_deduction_proof μ ω IsPt deg ht g hg hω hpt h42 h92

/-- §1.1: (2) follows from (1), since the `F`-orbit of a point `P` of degree
`D` is a choice for `Z`, so `ω(P) ≤ D^(1/g)`, and the essential minimum of a point is its
height. -/
theorem eq2_from_eq1 (g : ℕ) (hg : 1 ≤ g) (c ε ω μ h D : ℝ) (hc : 0 < c) (hε : 0 < ε)
    (hω : 1 ≤ ω) (hωD : ω ≤ D ^ (1 / (g : ℝ))) (hμ : μ = h)
    (h1 : c * ω ^ (-1 - ε) ≤ μ) :
    c * D ^ (-(1 + ε) / (g : ℝ)) ≤ h :=
  eq2_from_eq1_proof g hg c ε ω μ h D hc hε hω hωD hμ h1

/-! ## §3.1: the product bound (3) from the point bound (2) -/

/-- §3.1: (3) from (2). The point `P = (P_i)` has factor heights `b i`, joint
degree `D`, factor dimensions `d i` and total dimension `c = ∑ d i`. The inputs are numerical:
`b i ≥ c₁ D^(-2)` ((2) with error one on each factor) and, for every multiplier tuple `m`, a real
number `DQ ≥ 1` (the degree of a division point `Q` with `[m i] Q_i = P_i`) with
`DQ ≤ D ∏ m_i^(2 d_i)` and `cη DQ^(-(1+η)/c) ≤ ∑ b_i / m_i^2` (the height of `Q`), which is (2)
with parameter `η` applied to `Q`. -/
theorem sec31_products (n : ℕ) (hn : 1 ≤ n)
    (d : Fin n → ℕ) (hd : ∀ i, 1 ≤ d i)
    (ε η c₁ cη : ℝ) (hη : 0 < η) (he : 2 * (↑(∑ i, d i) : ℝ) * η ≤ ε)
    (hc₁ : 0 < c₁) (hcη : 0 < cη) :
    ∃ c₂ : ℝ, 0 < c₂ ∧ ∀ D : ℝ, 1 ≤ D → ∀ b : Fin n → ℝ,
      (∀ i, c₁ * D ^ (-2 : ℝ) ≤ b i) →
      (∀ m : Fin n → ℕ, (∀ i, 1 ≤ m i) → ∃ DQ : ℝ, 1 ≤ DQ ∧
        DQ ≤ D * ∏ i, (m i : ℝ) ^ (2 * d i) ∧
        cη * DQ ^ (-(1 + η) / (↑(∑ i, d i) : ℝ)) ≤ ∑ i, b i / (m i : ℝ) ^ 2) →
      c₂ * D ^ (-1 - ε) ≤ ∏ i, b i ^ d i :=
  sec31_products_proof n hn d hd ε η c₁ cη hη he hc₁ hcη

/-! ## §6.2: the algebraic step of Lemma 6.2 -/

/-- Lemma 6.2: on a `p`-primary abelian group `M` (the classes of
`H^1(U, T_p)`), let `X = g - 1` kill `M[p^2]` (so `X` drops the order exponent by two) and let
`(1 + X)^(p^h) = 1` (since `g^(p^h)` lies in `U`, whose inner action is trivial). Then
`p^h X = 0`. -/
theorem lem62_key_step {M : Type*} [AddCommGroup M] (p h : ℕ) (X : AddMonoid.End M)
    (hprimary : ∀ x : M, ∃ e : ℕ, p ^ e • x = 0)
    (htrivial : ∀ x : M, p ^ 2 • x = 0 → X x = 0)
    (hord : (1 + X) ^ (p ^ h) = 1) : ∀ x : M, p ^ h • X x = 0 :=
  lem62_key_step_proof p h X hprimary htrivial hord

/-- Lemma 6.2 (extension of a cocycle): `G` is the paper's `V = U_m` and `U = U_n` an open compact
normal subgroup of index `p^h` (`h = b J'`); `M` is the discrete `p`-primary torsion `𝒯_p`, divisible
by `p²`, with `G` acting continuously and trivially on `M[p²]`; commutators `[V, U]` lie in the subgroup
generated by `p²`-th powers of `U`. Then every continuous cocycle `f` on `U` extends to a continuous
cocycle `F` on `G` with `F|_U = p^(2h) f`. -/
theorem lem62_extension {G M : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [AddCommGroup M] [TopologicalSpace M] [DiscreteTopology M] [DistribMulAction G M]
    [ContinuousSMul G M] (U : Subgroup G) [U.Normal] [CompactSpace U] (hu : IsOpen (U : Set G))
    (p h : ℕ) (hp : 0 < p) (hi : U.index = p ^ h)
    (hprimary : ∀ x : M, ∃ e : ℕ, p ^ e • x = 0) (hdiv : ∀ x : M, ∃ y : M, p ^ 2 • y = x)
    (hfix : ∀ (g : G) (x : M), p ^ 2 • x = 0 → g • x = x)
    (hcomm : ∀ (g : G) (u : U), ∃ v ∈ Subgroup.closure (Set.range (fun w : U => w ^ (p ^ 2))),
      g⁻¹ * (u : G) * g = (u : G) * (v : G))
    (f : U → M) (hf : Continuous f) (hc : ∀ u v : U, f (u * v) = f u + (u : G) • f v) :
    ∃ F : G → M, Continuous F ∧ (∀ g k : G, F (g * k) = F g + g • F k) ∧
      ∀ u : U, F (u : G) = p ^ (2 * h) • f u :=
  lem62_extension_proof U hu p h hp hi hprimary hdiv hfix hcomm f hf hc

/-! ## §2.1 and §2.2: rank at high precision -/

/-- §2.1: the consequence of (4). Here `κ` is the factor
`[K_v:ℚ_p]/[K:ℚ] δ log p`, `hY = H_Y(k)` and `R` the rank of the approximation: if `k h₀ ≤ 1`
and `T ≥ C' log(2k)` for a suitable `C'`, then (4) forces `H_Y(k) ≤ 2R`. -/
theorem sec21_rank_from_eq4 (κ C : ℝ) (hκ : 0 < κ) (hC : 0 ≤ C) :
    ∃ C' : ℝ, ∀ (k : ℕ) (h₀ hY R T : ℝ), 1 ≤ k → 0 ≤ hY →
      C' * Real.log (2 * k) ≤ T → k * h₀ ≤ 1 →
      κ * T * max (hY - R) 0 ≤ hY * (C * Real.log (2 * k) + k * h₀) → hY ≤ 2 * R :=
  sec21_rank_from_eq4_proof κ C hκ hC

/-- §2.2: the count behind (5). `S j` is the set of non-pivot exponent
vectors of degree `j` (at most `H` of them for every admissible `j`, i.e. `T j ≤ k`). The number of
exponent vectors `ν` of degree `k` in `N + 1` variables whose quotient `⌊ν/T⌋` is a non-pivot is at
most `(N + 1) T^(N+1) H`. -/
theorem eq5_omitted_count (N T k H : ℕ) (hT : 1 ≤ T) (S : ℕ → Finset (Fin (N + 1) → ℕ))
    (hcard : ∀ j, T * j ≤ k → (S j).card ≤ H) :
    ((Finset.Nat.antidiagonalTuple (N + 1) k).filter
        (fun ν => (fun i => ν i / T) ∈ S (∑ i, ν i / T))).card ≤ (N + 1) * T ^ (N + 1) * H :=
  eq5_omitted_count_proof N T k H hT S hcard

/-! ## §3.3 and §4: translates, repetition of dimensions, exponents -/

/-- §3.3: from `c₃ b^(-1-η) ≤ C (deg H) h(z)^c` and `deg W = b deg H`
follows (8), `h(z) ≥ c₄ (deg W)^(-(1+η)/c)`. -/
theorem eq8_translate (c : ℕ) (hc : 1 ≤ c) (η c₃ C : ℝ) (hη : 0 < η) (hc₃ : 0 < c₃)
    (hC : 0 < C) :
    ∃ c₄ : ℝ, 0 < c₄ ∧ ∀ (b degH hz : ℝ), 1 ≤ b → 1 ≤ degH → 0 ≤ hz →
      c₃ * b ^ (-1 - η) ≤ C * degH * hz ^ c →
      c₄ * (b * degH) ^ (-(1 + η) / (c : ℝ)) ≤ hz :=
  eq8_translate_proof c hc η c₃ C hη hc₃ hC

/-- §4.2 and §4.4: a nonincreasing dimension at `g + 1` consecutive
levels, with values below `g`, repeats at two consecutive levels. -/
theorem sec42_consecutive_repeat (g : ℕ) (f : ℕ → ℕ)
    (hanti : ∀ i, i < g → f (i + 1) ≤ f i) (hlt : ∀ i, i ≤ g → f i < g) :
    ∃ i, i < g ∧ f (i + 1) = f i :=
  sec42_consecutive_repeat_proof g f hanti hlt

/-- §4.4: with `a₊ > 100 (g + 1) a₋` and `κ = a₊ / (20 (g + 1))`, every pair of
codimensions `c, c' ≤ g` has `c a₋ + 2 c' κ < a₊ / 3`. -/
theorem sec44_exponent_gap (g c c' : ℕ) (hc : c ≤ g) (hc' : c' ≤ g)
    (aminus aplus : ℝ) (ha : 0 < aminus) (hgap : 100 * ((g : ℝ) + 1) * aminus < aplus) :
    (c : ℝ) * aminus + 2 * (c' : ℝ) * (aplus / (20 * ((g : ℝ) + 1))) < aplus / 3 :=
  sec44_exponent_gap_proof g c c' hc hc' aminus aplus ha hgap

/-! ## §7.2: the arithmetic steps of Lemma 7.2 -/

/-- Lemma 7.2, choice of the origin: the affine `I^u`-orbits in `𝒵` have sizes `p^(e i)` (powers
of `p` by wild inertia) and their total `|𝒵|` has `p`-adic valuation at most `B₀ = a + b J'`; then
some orbit has size at most `p^B₀`. -/
theorem lem72_small_orbit (p B₀ : ℕ) [Fact p.Prime] {ι : Type*} [Fintype ι] [Nonempty ι]
    (e : ι → ℕ) (hval : padicValNat p (∑ i, p ^ e i) ≤ B₀) :
    ∃ i, p ^ e i ≤ p ^ B₀ :=
  lem72_small_orbit_proof p B₀ e hval

/-- Lemma 7.2, growth of depth (§7.1): if each multiplication by `p` raises a depth `s` to at
least `min (p s) (s + 1)`, then after `j` multiplications the depth is at least
`min 1 (p^j s₀)`; with `s₀ = ρ = p^(-2 B₀)` and `j = 2 B₀` this is depth one. -/
theorem lem72_depth_growth (p : ℕ) (hp : 2 ≤ p) (dep : ℕ → ℝ)
    (hstep : ∀ j, min ((p : ℝ) * dep j) (dep j + 1) ≤ dep (j + 1)) :
    ∀ j, min 1 ((p : ℝ) ^ j * dep 0) ≤ dep j :=
  lem72_depth_growth_proof p hp dep hstep

/-! ## §8.1: drops of cardinality and a constant interval -/

/-- §8.1: the sizes `s j = |W_j|` satisfy `s (j+1) ∣ s j` (equal fibres on
transitive sets) and `d ≤ s j ≤ s 0 ≤ P d`; then there are at most `log₂ P` strict drops. -/
theorem sec81_drops (s : ℕ → ℕ) (P d : ℕ) (hd : 0 < d) (hs : ∀ j, d ≤ s j)
    (h0 : s 0 ≤ P * d) (hdiv : ∀ j, s (j + 1) ∣ s j) (L : ℕ) :
    ((Finset.range L).filter (fun j => s (j + 1) ≠ s j)).card ≤ Nat.log 2 P :=
  sec81_drops_proof s P d hd hs h0 hdiv L

/-- §8.1 and Case B of §9.2: among `W_0, …, W_L` with at most `m` drops
there is an interval of constant size of length `t` with `L + 1 ≤ (m + 1)(t + 1)`. -/
theorem sec81_constant_interval (s : ℕ → ℕ) (L m : ℕ)
    (hdrops : ((Finset.range L).filter (fun j => s (j + 1) ≠ s j)).card ≤ m) :
    ∃ j₀ t : ℕ, j₀ + t ≤ L ∧ L + 1 ≤ (m + 1) * (t + 1) ∧ ∀ i, i ≤ t → s (j₀ + i) = s j₀ :=
  sec81_constant_interval_proof s L m hdrops

/-! ## §9.1: interpolating a union -/

/-- §9.1, first sentence: if `X` has full evaluation rank in degree `k`, then for
any further point `y` there is a form of degree `k + 1` vanishing on `X` and nonzero at `y`. -/
theorem sec91_separate {K : Type*} [Field K] [Infinite K] [DecidableEq K] {N : ℕ}
    (X : Finset (Fin (N + 1) → K)) (y : Fin (N + 1) → K) (k : ℕ)
    (hX : ProjDistinct (insert y X)) (hyX : y ∉ X) (hfull : FullRank X k) :
    ∃ f : MvPolynomial (Fin (N + 1)) K, f.IsHomogeneous (k + 1) ∧
      (∀ x ∈ X, eval x f = 0) ∧ eval y f ≠ 0 :=
  sec91_separate_proof X y k hX hyX hfull

/-- §9.1: a disjoint union of `b₁` sets of distinct points, each of full rank in
degree `k`, has full rank in degree `b₁ (k + 1)`. -/
theorem sec91_union {K : Type*} [Field K] [Infinite K] [DecidableEq K] {N : ℕ} (b₁ k : ℕ)
    (X : Fin b₁ → Finset (Fin (N + 1) → K)) (hdisj : Pairwise (fun i j => Disjoint (X i) (X j)))
    (hX : ProjDistinct (Finset.univ.biUnion X)) (hfull : ∀ i, FullRank (X i) k) :
    FullRank (Finset.univ.biUnion X) (b₁ * (k + 1)) :=
  sec91_union_proof b₁ k X hdisj hX hfull

/-! ## §9.2: Cases A and B -/

/-- §9.2 Case A: with `J = ⌈(N + 3) log_p log R⌉`, the relative rank
`(log R)^(N+1) p^(-J)` tends to zero. -/
theorem sec92_caseA_rank_ratio (N p : ℕ) (hp : 2 ≤ p) :
    Tendsto (fun R : ℝ =>
      Real.log R ^ (N + 1) / (p : ℝ) ^ ⌈((N : ℝ) + 3) * Real.logb p (Real.log R)⌉₊)
      atTop (nhds 0) :=
  sec92_caseA_rank_ratio_proof N p hp

/-- §9.2 Case A: with `p^a ≤ R^(η/100)`, `J' = J + C_*` and
`L ≤ 3 (a + b J') + l`, the height multiplier `p^(2 (a + 2 b J' + L))` is at most `R^(η/2)` for
all large `R`. -/
theorem sec92_caseA_height (N p b Cstar l : ℕ) (hp : 2 ≤ p) (η : ℝ) (hη : 0 < η) :
    ∀ᶠ R : ℝ in atTop, ∀ a L : ℕ, (p : ℝ) ^ a ≤ R ^ (η / 100) →
      L ≤ 3 * (a + b * (⌈((N : ℝ) + 3) * Real.logb p (Real.log R)⌉₊ + Cstar)) + l →
      (p : ℝ) ^ (2 * (a + 2 * b * (⌈((N : ℝ) + 3) * Real.logb p (Real.log R)⌉₊ + Cstar) + L))
        ≤ R ^ (η / 2) :=
  sec92_caseA_height_proof N p b Cstar l hp η hη

/-- §9.2 Case B: with `T = ⌈C' log R⌉` and an interval length
`t ≥ c₀ log R / (1 + log log R)`, the right side of (23) divided by `C_v d'` is eventually at most
`δ t` for any `δ > 0`, uniformly in `t`; so the ratio of (23) to `C_v d' t` (and hence to `|Y|`,
which is at least `t d' / 2`) tends to zero. -/
theorem sec92_caseB_rank_ratio (g : ℕ) (Q₀ c₀ C' δ : ℝ) (hQ : 1 < Q₀) (hc₀ : 0 < c₀)
    (hC' : 0 < C') (hδ : 0 < δ) :
    ∀ᶠ R : ℝ in atTop, ∀ t : ℝ, c₀ * Real.log R / (1 + Real.log (Real.log R)) ≤ t →
      (1 + (⌈C' * Real.log R⌉₊ : ℝ) / t) ^ g *
          (1 + t * Q₀ ^ (-t / 8) + t * (⌈C' * Real.log R⌉₊ : ℝ) * Q₀ ^ (-t / 4))
        ≤ δ * t :=
  sec92_caseB_rank_ratio_proof g Q₀ c₀ C' δ hQ hc₀ hC' hδ

/-- §9.2 Case B: with `p^a ≤ R^(η/100)`, `n ≤ A (1 + log log R)` and
`j₀ + t ≤ η log R / (100 log M)`, the height multiplier `p^(2 (a + n + c₂)) M^(2 (j₀ + t))` is at
most `R^(η/2)` for all large `R`. -/
theorem sec92_caseB_height (p M c₂ : ℕ) (hp : 2 ≤ p) (hM : 2 ≤ M) (η A : ℝ) (hη : 0 < η)
    (hA : 0 < A) :
    ∀ᶠ R : ℝ in atTop, ∀ a n j₀ t : ℕ, (p : ℝ) ^ a ≤ R ^ (η / 100) →
      (n : ℝ) ≤ A * (1 + Real.log (Real.log R)) →
      ((j₀ + t : ℕ) : ℝ) ≤ η * Real.log R / (100 * Real.log M) →
      (p : ℝ) ^ (2 * (a + n + c₂)) * (M : ℝ) ^ (2 * (j₀ + t)) ≤ R ^ (η / 2) :=
  sec92_caseB_height_proof p M c₂ hp hM η A hη hA

end RelLehmerArbDim
