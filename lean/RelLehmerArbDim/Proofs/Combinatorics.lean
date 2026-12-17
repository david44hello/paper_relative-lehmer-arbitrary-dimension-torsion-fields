-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import RelLehmerArbDim.Defs
public import Mathlib.Data.Fin.Tuple.NatAntidiagonal
public import Mathlib.Data.Nat.Log
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Finset.Max
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# Combinatorial rows: display (5) of §2.2, §4.2/§4.4 repetition, §8.1 drops and constant interval

Proofs of the rows `eq5_omitted_count`, `sec42_consecutive_repeat`, `sec81_drops` and
`sec81_constant_interval` of `RelLehmerArbDim/Paper/Statements.lean`.
-/

@[expose] public section

namespace RelLehmerArbDim

/-! ## §2.2, display (5): the count of omitted monomials -/

/-- A tuple is determined by its componentwise quotients and remainders modulo `T`. -/
theorem eq5_div_mod_injective (T : ℕ) {N : ℕ} {ν ν' : Fin (N + 1) → ℕ}
    (hdiv : (fun i => ν i / T) = fun i => ν' i / T)
    (hmod : (fun i => ν i % T) = fun i => ν' i % T) : ν = ν' := by
  funext i
  have h1 : ν i / T = ν' i / T := congrFun hdiv i
  have h2 : ν i % T = ν' i % T := congrFun hmod i
  rw [← Nat.div_add_mod (ν i) T, ← Nat.div_add_mod (ν' i) T, h1, h2]

/-- If `∑ ν = k` then `j = ∑ ν i / T` lies in `[k / T - N, k / T]`. -/
theorem eq5_sum_div_bounds (N T k : ℕ) (hT : 0 < T) (ν : Fin (N + 1) → ℕ)
    (hν : ∑ i, ν i = k) :
    k / T - N ≤ ∑ i, ν i / T ∧ ∑ i, ν i / T ≤ k / T := by
  have hle : (∑ i, ν i / T) * T ≤ k := by
    rw [← hν, Finset.sum_mul]
    exact Finset.sum_le_sum fun i _ => Nat.div_mul_le_self (ν i) T
  have hlt : k < (∑ i, ν i / T + (N + 1)) * T := by
    rw [← hν, add_mul, Finset.sum_mul]
    have hconst : (N + 1) * T = ∑ _i : Fin (N + 1), T := by simp
    rw [hconst, ← Finset.sum_add_distrib]
    exact Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun i _ => Nat.lt_div_mul_add hT
  have h1 : ∑ i, ν i / T ≤ k / T := (Nat.le_div_iff_mul_le hT).mpr hle
  have h2 : k / T < ∑ i, ν i / T + (N + 1) := (Nat.div_lt_iff_lt_mul hT).mpr hlt
  omega

/-- The remainder tuples `Fin (N + 1) → range T` number `T ^ (N + 1)`. -/
theorem eq5_card_remainders (N T : ℕ) :
    (Fintype.piFinset (fun _ : Fin (N + 1) => Finset.range T)).card = T ^ (N + 1) := by
  simp

theorem eq5_omitted_count_proof (N T k H : ℕ) (hT : 1 ≤ T) (S : ℕ → Finset (Fin (N + 1) → ℕ))
    (hcard : ∀ j, T * j ≤ k → (S j).card ≤ H) :
    ((Finset.Nat.antidiagonalTuple (N + 1) k).filter
        (fun ν => (fun i => ν i / T) ∈ S (∑ i, ν i / T))).card ≤ (N + 1) * T ^ (N + 1) * H := by
  classical
  have hTpos : 0 < T := hT
  calc _ ≤ ((Finset.Icc (k / T - N) (k / T)).biUnion (fun j =>
          S j ×ˢ Fintype.piFinset (fun _ : Fin (N + 1) => Finset.range T))).card := by
        apply Finset.card_le_card_of_injOn
          (fun ν : Fin (N + 1) → ℕ => ((fun i => ν i / T), (fun i => ν i % T)))
        · intro ν hν
          rw [Finset.mem_coe, Finset.mem_filter, Finset.Nat.mem_antidiagonalTuple] at hν
          rw [Finset.mem_coe, Finset.mem_biUnion]
          refine ⟨∑ i, ν i / T, ?_, ?_⟩
          · rw [Finset.mem_Icc]
            exact eq5_sum_div_bounds N T k hTpos ν hν.1
          · rw [Finset.mem_product, Fintype.mem_piFinset]
            exact ⟨hν.2, fun i => Finset.mem_range.mpr (Nat.mod_lt _ hTpos)⟩
        · intro ν _ ν' _ h
          simp only [Prod.mk.injEq] at h
          exact eq5_div_mod_injective T h.1 h.2
    _ ≤ ∑ j ∈ Finset.Icc (k / T - N) (k / T),
          (S j ×ˢ Fintype.piFinset (fun _ : Fin (N + 1) => Finset.range T)).card :=
        Finset.card_biUnion_le
    _ ≤ ∑ _j ∈ Finset.Icc (k / T - N) (k / T), H * T ^ (N + 1) := by
        apply Finset.sum_le_sum
        intro j hj
        rw [Finset.card_product, eq5_card_remainders]
        apply Nat.mul_le_mul_right
        apply hcard
        calc T * j ≤ T * (k / T) := Nat.mul_le_mul_left _ (Finset.mem_Icc.mp hj).2
          _ ≤ k := Nat.mul_div_le k T
    _ = (Finset.Icc (k / T - N) (k / T)).card * (H * T ^ (N + 1)) := by
        rw [Finset.sum_const, smul_eq_mul]
    _ ≤ (N + 1) * (H * T ^ (N + 1)) := by
        apply Nat.mul_le_mul_right
        rw [Nat.card_Icc]
        omega
    _ = (N + 1) * T ^ (N + 1) * H := by ring

/-! ## §4.2 and §4.4: repetition of a dimension at two consecutive levels -/

theorem sec42_consecutive_repeat_proof (g : ℕ) (f : ℕ → ℕ)
    (hanti : ∀ i, i < g → f (i + 1) ≤ f i) (hlt : ∀ i, i ≤ g → f i < g) :
    ∃ i, i < g ∧ f (i + 1) = f i := by
  by_contra hne
  have hstrict : ∀ i, i < g → f (i + 1) < f i := fun i hi =>
    lt_of_le_of_ne (hanti i hi) (fun h => hne ⟨i, hi, h⟩)
  have hdesc : ∀ i, i ≤ g → f i + i ≤ f 0 := by
    intro i
    induction i with
    | zero => intro _; simp
    | succ n ih =>
      intro hn
      have h1 := ih (by omega)
      have h2 := hstrict n (by omega)
      omega
  have h3 := hdesc g le_rfl
  have h4 := hlt 0 (Nat.zero_le _)
  omega

/-! ## §8.1: drops of cardinality -/

/-- The drop count up to `L + 1` is the drop count up to `L`, plus one if `L` is a drop. -/
theorem sec81_drops_card_succ (s : ℕ → ℕ) (L : ℕ) :
    ((Finset.range (L + 1)).filter (fun j => s (j + 1) ≠ s j)).card =
      ((Finset.range L).filter (fun j => s (j + 1) ≠ s j)).card +
        if s (L + 1) ≠ s L then 1 else 0 := by
  rw [Finset.card_filter, Finset.card_filter, Finset.sum_range_succ]

/-- Every strict drop at least halves the size: `s L * 2 ^ (#drops below L) ≤ s 0`. -/
theorem sec81_drops_pow (s : ℕ → ℕ) (hpos : ∀ j, 0 < s j) (hdiv : ∀ j, s (j + 1) ∣ s j)
    (L : ℕ) : s L * 2 ^ ((Finset.range L).filter (fun j => s (j + 1) ≠ s j)).card ≤ s 0 := by
  induction L with
  | zero => simp
  | succ L ih =>
    rw [sec81_drops_card_succ s L]
    generalize ((Finset.range L).filter (fun j => s (j + 1) ≠ s j)).card = cnt at ih ⊢
    split_ifs with hL
    · obtain ⟨c, hc⟩ := hdiv L
      have hc0 : c ≠ 0 := by
        rintro rfl
        have := hpos L
        rw [hc, mul_zero] at this
        exact lt_irrefl 0 this
      have hc1 : c ≠ 1 := by
        rintro rfl
        exact hL (by rw [hc, mul_one])
      have h2 : s (L + 1) * 2 ≤ s L := by
        rw [hc]
        exact Nat.mul_le_mul_left _ (by omega)
      calc s (L + 1) * 2 ^ (cnt + 1) = (s (L + 1) * 2) * 2 ^ cnt := by ring
        _ ≤ s L * 2 ^ cnt := Nat.mul_le_mul_right _ h2
        _ ≤ s 0 := ih
    · rw [add_zero, not_not.mp hL]
      exact ih

theorem sec81_drops_proof (s : ℕ → ℕ) (P d : ℕ) (hd : 0 < d) (hs : ∀ j, d ≤ s j)
    (h0 : s 0 ≤ P * d) (hdiv : ∀ j, s (j + 1) ∣ s j) (L : ℕ) :
    ((Finset.range L).filter (fun j => s (j + 1) ≠ s j)).card ≤ Nat.log 2 P := by
  have hpos : ∀ j, 0 < s j := fun j => lt_of_lt_of_le hd (hs j)
  have hkey := sec81_drops_pow s hpos hdiv L
  generalize ((Finset.range L).filter (fun j => s (j + 1) ≠ s j)).card = cnt at hkey ⊢
  apply Nat.le_log_of_pow_le (by norm_num)
  have h1 : d * 2 ^ cnt ≤ d * P := by
    calc d * 2 ^ cnt ≤ s L * 2 ^ cnt := Nat.mul_le_mul_right _ (hs L)
      _ ≤ s 0 := hkey
      _ ≤ P * d := h0
      _ = d * P := Nat.mul_comm P d
  exact Nat.le_of_mul_le_mul_left h1 hd

/-! ## §8.1 and §9.2 Case B: an interval of constant size -/

/-- With no drop at any `j ∈ [a, a + n)`, `s` is constant on `[a, a + n]`. -/
theorem sec81_const_of_no_drop (s : ℕ → ℕ) (a n : ℕ)
    (h : ∀ j, a ≤ j → j < a + n → s (j + 1) = s j) : ∀ i, i ≤ n → s (a + i) = s a := by
  intro i
  induction i with
  | zero => intro _; rfl
  | succ i ih =>
    intro hi
    rw [← Nat.add_assoc, h (a + i) (by omega) (by omega), ih (by omega)]

theorem sec81_constant_interval_proof (s : ℕ → ℕ) (L m : ℕ)
    (hdrops : ((Finset.range L).filter (fun j => s (j + 1) ≠ s j)).card ≤ m) :
    ∃ j₀ t : ℕ, j₀ + t ≤ L ∧ L + 1 ≤ (m + 1) * (t + 1) ∧ ∀ i, i ≤ t → s (j₀ + i) = s j₀ := by
  induction m generalizing L with
  | zero =>
    have hempty : (Finset.range L).filter (fun j => s (j + 1) ≠ s j) = ∅ :=
      Finset.card_eq_zero.mp (Nat.le_zero.mp hdrops)
    refine ⟨0, L, by omega, by omega, ?_⟩
    apply sec81_const_of_no_drop
    intro j _ hj
    by_contra hjne
    have hmem : j ∈ (Finset.range L).filter (fun j => s (j + 1) ≠ s j) := by
      rw [Finset.mem_filter, Finset.mem_range]
      exact ⟨by omega, hjne⟩
    rw [hempty] at hmem
    exact Finset.notMem_empty j hmem
  | succ m ih =>
    by_cases hle : ((Finset.range L).filter (fun j => s (j + 1) ≠ s j)).card ≤ m
    · obtain ⟨j₀, t, h1, h2, h3⟩ := ih L hle
      have hmono : (m + 1) * (t + 1) ≤ (m + 1 + 1) * (t + 1) := Nat.mul_le_mul_right _ (by omega)
      exact ⟨j₀, t, h1, h2.trans hmono, h3⟩
    · have hne : ((Finset.range L).filter (fun j => s (j + 1) ≠ s j)).Nonempty := by
        rw [← Finset.card_pos]
        omega
      -- `j₁` is the last drop below `L`.
      have hj₁D := Finset.max'_mem _ hne
      have hmax : ∀ j ∈ (Finset.range L).filter (fun j => s (j + 1) ≠ s j),
          j ≤ ((Finset.range L).filter (fun j => s (j + 1) ≠ s j)).max' hne :=
        fun j hj => Finset.le_max' _ j hj
      generalize ((Finset.range L).filter (fun j => s (j + 1) ≠ s j)).max' hne = j₁
        at hj₁D hmax
      have hj₁L : j₁ < L := by
        rw [Finset.mem_filter, Finset.mem_range] at hj₁D
        exact hj₁D.1
      -- At most `m` drops below `j₁`.
      have hsub : (Finset.range j₁).filter (fun j => s (j + 1) ≠ s j) ⊆
          ((Finset.range L).filter (fun j => s (j + 1) ≠ s j)).erase j₁ := by
        intro j hj
        rw [Finset.mem_filter, Finset.mem_range] at hj
        rw [Finset.mem_erase, Finset.mem_filter, Finset.mem_range]
        exact ⟨by omega, by omega, hj.2⟩
      have hD' : ((Finset.range j₁).filter (fun j => s (j + 1) ≠ s j)).card ≤ m := by
        have hc := Finset.card_le_card hsub
        rw [Finset.card_erase_of_mem hj₁D] at hc
        omega
      obtain ⟨j₀, t, h1, h2, h3⟩ := ih j₁ hD'
      -- The tail `[j₁ + 1, L]` is a constant run of length `u + 1`.
      obtain ⟨u, hu⟩ : ∃ u, L = j₁ + u + 1 := ⟨L - j₁ - 1, by omega⟩
      have htail : ∀ i, i ≤ u → s (j₁ + 1 + i) = s (j₁ + 1) := by
        apply sec81_const_of_no_drop
        intro j hj1 hj2
        by_contra hjne
        have hjD : j ∈ (Finset.range L).filter (fun j => s (j + 1) ≠ s j) := by
          rw [Finset.mem_filter, Finset.mem_range]
          exact ⟨by omega, hjne⟩
        have := hmax j hjD
        omega
      by_cases htu : u ≤ t
      · refine ⟨j₀, t, by omega, ?_, h3⟩
        nlinarith
      · refine ⟨j₁ + 1, u, by omega, ?_, htail⟩
        have hmono : (m + 1) * (t + 1) ≤ (m + 1) * (u + 1) := Nat.mul_le_mul_left _ (by omega)
        nlinarith

end RelLehmerArbDim
