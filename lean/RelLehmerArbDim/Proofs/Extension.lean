-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import RelLehmerArbDim.Proofs.Inertia
public import Mathlib.Topology.Algebra.Group.Quotient
public import Mathlib.Topology.Algebra.MulAction
public import Mathlib.Topology.Algebra.Group.Pointwise
public import Mathlib.Algebra.BigOperators.GroupWithZero.Action
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.GroupTheory.Index
public import Mathlib.Tactic.Group
public import Mathlib.Tactic.FunProp

/-! A continuous cocycle extends after multiplication by the square of
the index. We use an explicit finite sum over cosets, including the
correction needed for equality on cocycles. -/

@[expose] public noncomputable section
namespace RelLehmerArbDim.Extension

variable {G : Type*} [Group G] [TopologicalSpace G]
variable (U : Subgroup G) (M : Type*) [AddCommGroup M] [TopologicalSpace M]
  [DiscreteTopology M] [DistribMulAction G M]

/-- Continuous crossed homomorphisms on the subgroup. -/
def cycles : AddSubgroup (U → M) where
  carrier := {f | Continuous f ∧ ∀ u v : U, f (u * v) = f u + (u : G) • f v}
  zero_mem' := ⟨continuous_const, by simp⟩
  add_mem' := by
    rintro f k ⟨hf, hf'⟩ ⟨hk, hk'⟩
    refine ⟨hf.add hk, fun u v => ?_⟩
    simp only [Pi.add_apply, hf', hk', smul_add]
    abel
  neg_mem' := by
    rintro f ⟨hf, hf'⟩
    refine ⟨hf.neg, fun u v => ?_⟩
    simp only [Pi.neg_apply, hf', smul_neg]
    abel

variable [ContinuousSMul G M]

/-- Principal crossed homomorphisms. -/
def delta : M →+ cycles U M where
  toFun x := ⟨fun u => (u : G) • x - x, by
    refine ⟨(continuous_subtype_val.smul continuous_const).sub continuous_const, fun u v => ?_⟩
    simp only [Subgroup.coe_mul, smul_sub, smul_smul]
    abel⟩
  map_zero' := by ext; simp
  map_add' x y := by
    apply Subtype.ext
    funext u
    change (u : G) • (x + y) - (x + y) = ((u : G) • x - x) + ((u : G) • y - y)
    rw [smul_add]
    abel

abbrev Classes := (cycles U M) ⧸ (delta U M).range

variable {U M}
variable [U.Normal] [IsTopologicalGroup G]

/-- Conjugation used for the change of variables on the domain. -/
def twist (g : G) (u : U) : U :=
  ⟨g⁻¹ * u.val * g, Subgroup.Normal.conj_mem' inferInstance _ u.property g⟩

omit [TopologicalSpace G] [IsTopologicalGroup G] in
theorem twist_mul (g : G) (u v : U) : twist g (u * v) = twist g u * twist g v := by
  apply Subtype.ext
  simp [twist, mul_assoc]

omit [TopologicalSpace G] [IsTopologicalGroup G] [TopologicalSpace M]
    [DiscreteTopology M] [ContinuousSMul G M] in
theorem twist_smul (g : G) (u : U) (x : M) :
    g • ((twist g u : U) : G) • x = (u : G) • g • x := by
  simp [twist, smul_smul, mul_assoc]

variable (U M)

/-- Action on representatives. -/
def act (g : G) : AddMonoid.End (cycles U M) where
  toFun f := ⟨fun u => g • f.val (twist g u), by
    have ht : Continuous (twist g : U → U) :=
      ((continuous_const.mul continuous_subtype_val).mul continuous_const).subtype_mk _
    refine ⟨continuous_const.smul (f.property.1.comp ht), fun u v => ?_⟩
    simp only [twist_mul, f.property.2, smul_add, twist_smul]⟩
  map_zero' := by ext; simp
  map_add' f k := by
    apply Subtype.ext
    funext u
    exact smul_add g (f.val (twist g u)) (k.val (twist g u))

theorem act_delta (g : G) (x : M) : act U M g (delta U M x) = delta U M (g • x) := by
  apply Subtype.ext
  funext u
  change g • (((twist g u : U) : G) • x - x) = (u : G) • g • x - g • x
  rw [smul_sub, twist_smul]

def onClasses (g : G) : AddMonoid.End (Classes U M) :=
  QuotientAddGroup.map _ _ (act U M g) (by
    rintro _ ⟨x, rfl⟩
    exact ⟨g • x, (act_delta U M g x).symm⟩)

abbrev project := QuotientAddGroup.mk' (delta U M).range

variable {U M}

theorem act_comp (g k : G) (f : cycles U M) :
    act U M g (act U M k f) = act U M (g * k) f := by
  apply Subtype.ext
  funext u
  change g • k • f.val (twist k (twist g u)) = (g * k) • f.val (twist (g * k) u)
  have ht : twist k (twist g u) = twist (g * k) u := by
    apply Subtype.ext
    simp [twist, mul_assoc]
  rw [ht, smul_smul]

theorem onClasses_iterate (g : G) (n : ℕ) (f : cycles U M) :
    (onClasses U M g ^ n) (project U M f) = project U M (act U M (g ^ n) f) := by
  induction n with
  | zero =>
    have hid : act U M 1 f = f := by
      apply Subtype.ext
      funext u
      change (1 : G) • f.val (twist 1 u) = f.val u
      simp [twist]
    rw [pow_zero, pow_zero, AddMonoid.End.one_apply, hid]
  | succ n ih =>
    rw [pow_succ', pow_succ' g]
    change onClasses U M g ((onClasses U M g ^ n) (project U M f)) = _
    rw [ih, ← act_comp]
    rfl

theorem inner_action (g : U) (f : cycles U M) :
    act U M (g : G) f - f = delta U M (f.val g) := by
  apply Subtype.ext
  funext u
  have hconj : g * twist (g : G) u = u * g := by
    apply Subtype.ext
    simp [twist, mul_assoc]
  have he := congrArg f.val hconj
  rw [f.property.2, f.property.2] at he
  change (g : G) • f.val (twist (g : G) u) - f.val u = (u : G) • f.val g - f.val g
  rw [eq_sub_iff_add_eq'.mpr he]
  abel

omit [U.Normal] [IsTopologicalGroup G] in
theorem principal_zero (x : M) : project U M (delta U M x) = 0 :=
  (QuotientAddGroup.eq_zero_iff _).mpr ⟨x, rfl⟩

theorem action_order (g : G) (n : ℕ) (hn : g ^ n ∈ U) :
    onClasses U M g ^ n = 1 := by
  apply AddMonoidHom.ext
  intro x
  obtain ⟨f, rfl⟩ := QuotientAddGroup.mk'_surjective (delta U M).range x
  change (onClasses U M g ^ n) (project U M f) = project U M f
  rw [onClasses_iterate, ← sub_eq_zero, ← map_sub]
  rw [show act U M (g ^ n) f - f = _ from inner_action ⟨g ^ n, hn⟩ f]
  exact principal_zero _

omit [U.Normal] [IsTopologicalGroup G] in
theorem classes_primary [CompactSpace U] (p : ℕ)
    (hprimary : ∀ x : M, ∃ e : ℕ, p ^ e • x = 0) (x : Classes U M) :
    ∃ e : ℕ, p ^ e • x = 0 := by
  choose e he using hprimary
  obtain ⟨f, rfl⟩ := QuotientAddGroup.mk'_surjective (delta U M).range x
  obtain ⟨k, hk⟩ := ((isCompact_range f.property.1).finite_of_discrete.image e).bddAbove
  have hkf : p ^ k • f = 0 := by
    apply Subtype.ext
    funext u
    change p ^ k • f.val u = 0
    have hku : e (f.val u) ≤ k := hk ⟨f.val u, ⟨u, rfl⟩, rfl⟩
    rw [← Nat.sub_add_cancel hku, pow_add, mul_smul, he, smul_zero]
  exact ⟨k, by rw [← map_nsmul, hkf, map_zero]⟩

omit [U.Normal] [IsTopologicalGroup G] [ContinuousSMul G M] in
theorem zero_on_powers (f : cycles U M)
    (hadd : ∀ u v : U, f.val (u * v) = f.val u + f.val v)
    (n : ℕ) (hn : ∀ u : U, n • f.val u = 0)
    (v : U) (hv : v ∈ Subgroup.closure (Set.range (fun w : U => w ^ n))) :
    f.val v = 0 := by
  have h1 : f.val 1 = 0 := by simpa using (hadd 1 1).symm
  induction hv using Subgroup.closure_induction with
  | mem y hy =>
    obtain ⟨w, rfl⟩ := hy
    have hp : ∀ k : ℕ, f.val (w ^ k) = k • f.val w := by
      intro k
      induction k with
      | zero => simp [h1]
      | succ k ih => rw [pow_succ, hadd, ih, succ_nsmul]
    exact (hp n).trans (hn w)
  | one => exact h1
  | mul a b _ _ ha hb => rw [hadd, ha, hb, add_zero]
  | inv a _ ha => simpa [ha, h1] using (hadd a a⁻¹).symm

variable {p : ℕ}

theorem fixed_representative (g : G) (f : cycles U M) (hf : p ^ 2 • f = 0)
    (hfix : ∀ (k : G) (x : M), p ^ 2 • x = 0 → k • x = x)
    (hcomm : ∀ u : U, ∃ v ∈ Subgroup.closure (Set.range (fun w : U => w ^ (p ^ 2))),
      g⁻¹ * (u : G) * g = (u : G) * (v : G)) :
    act U M g f = f := by
  have hf' : ∀ u, p ^ 2 • f.val u = 0 :=
    fun u => congrArg (fun z : cycles U M => z.val u) hf
  have hadd : ∀ u v, f.val (u * v) = f.val u + f.val v := by
    intro u v
    rw [f.property.2, hfix _ _ (hf' v)]
  apply Subtype.ext
  funext u
  obtain ⟨v, hv, hv'⟩ := hcomm u
  have ht : twist g u = u * v := Subtype.ext hv'
  change g • f.val (twist g u) = f.val u
  rw [hfix _ _ (hf' _), ht, hadd, zero_on_powers f hadd _ hf' v hv, add_zero]

/-- Division in the coefficients lets us lift a torsion class to a
representative of the same exponent. -/
theorem action_fixed (g : G) (hdiv : ∀ x : M, ∃ y : M, p ^ 2 • y = x)
    (hfix : ∀ (k : G) (x : M), p ^ 2 • x = 0 → k • x = x)
    (hcomm : ∀ u : U, ∃ v ∈ Subgroup.closure (Set.range (fun w : U => w ^ (p ^ 2))),
      g⁻¹ * (u : G) * g = (u : G) * (v : G))
    (x : Classes U M) (hx : p ^ 2 • x = 0) : onClasses U M g x = x := by
  obtain ⟨f, rfl⟩ := QuotientAddGroup.mk'_surjective (delta U M).range x
  rw [← map_nsmul] at hx
  obtain ⟨z, hz⟩ : ∃ z, delta U M z = p ^ 2 • f :=
    (QuotientAddGroup.eq_zero_iff _).mp hx
  obtain ⟨y, hy⟩ := hdiv z
  have he : p ^ 2 • (f - delta U M y) = 0 := by
    rw [smul_sub, ← map_nsmul, hy, hz, sub_self]
  have heq : project U M (f - delta U M y) = project U M f := by
    rw [map_sub, principal_zero, sub_zero]
  change onClasses U M g (project U M f) = project U M f
  rw [← heq]
  change project U M (act U M g (f - delta U M y)) = _
  rw [fixed_representative g _ he hfix hcomm]

/-- The exponent estimate on classes makes each conjugate differ by a
principal cocycle after scaling by the index. -/
theorem conjugate_correction [CompactSpace U] (g : G) (h : ℕ) (hi : U.index = p ^ h)
    (hprimary : ∀ x : M, ∃ e : ℕ, p ^ e • x = 0) (hdiv : ∀ x : M, ∃ y : M, p ^ 2 • y = x)
    (hfix : ∀ (k : G) (x : M), p ^ 2 • x = 0 → k • x = x)
    (hcomm : ∀ u : U, ∃ v ∈ Subgroup.closure (Set.range (fun w : U => w ^ (p ^ 2))),
      g⁻¹ * (u : G) * g = (u : G) * (v : G))
    (f : cycles U M) :
    ∃ x : M, delta U M x = p ^ h • (act U M g f - f) := by
  have hmem : g ^ (p ^ h) ∈ U := hi ▸ U.pow_index_mem g
  have he := primary_difference p (classes_primary p hprimary) h (onClasses U M g)
    (action_fixed g hdiv hfix hcomm) (action_order g _ hmem) (project U M f)
  have hz : project U M (p ^ h • (act U M g f - f)) = 0 := by
    rw [map_nsmul, map_sub]
    exact he
  exact (QuotientAddGroup.eq_zero_iff _).mp hz

/-- The factor in U when multiplying a coset representative on the left. -/
def factor (g : G) (q : G ⧸ U) : U :=
  ⟨(Quotient.out ((g : G ⧸ U) * q))⁻¹ * g * q.out, by
    rw [← QuotientGroup.eq_one_iff]
    simp only [QuotientGroup.mk_mul, QuotientGroup.mk_inv, QuotientGroup.out_eq']
    group⟩

omit [TopologicalSpace G] [IsTopologicalGroup G] in
theorem factor_mul (g k : G) (q : G ⧸ U) :
    factor (g * k) q = factor g ((k : G ⧸ U) * q) * factor k q := by
  apply Subtype.ext
  simp only [factor, Subgroup.coe_mul, QuotientGroup.mk_mul, mul_assoc]
  group

def term (f : cycles U M) (g : G) (q : G ⧸ U) : M :=
  (Quotient.out ((g : G ⧸ U) * q)) • f.val (factor g q)

omit [IsTopologicalGroup G] [ContinuousSMul G M] in
theorem term_mul (f : cycles U M) (g k : G) (q : G ⧸ U) :
    term f (g * k) q = term f g ((k : G ⧸ U) * q) + g • term f k q := by
  unfold term
  rw [factor_mul, f.property.2, QuotientGroup.mk_mul, mul_assoc, smul_add, smul_smul, smul_smul]
  simp [factor, mul_assoc]

theorem term_restrict (f : cycles U M) (u : U) (q : G ⧸ U) :
    term f (u : G) q = (act U M q.out f).val u := by
  have hue : ((u : G) : G ⧸ U) = 1 := (QuotientGroup.eq_one_iff _).mpr u.property
  have he : factor (u : G) q = twist q.out u := by
    apply Subtype.ext
    simp [factor, hue, twist]
  unfold term
  rw [hue, one_mul, he]
  rfl

theorem term_continuous (hu : IsOpen (U : Set G)) (f : cycles U M) (q : G ⧸ U) :
    Continuous (fun g : G => term f g q) := by
  let _ : DiscreteTopology (G ⧸ U) := QuotientGroup.discreteTopology hu
  have ho : Continuous (Quotient.out : G ⧸ U → G) := continuous_of_discreteTopology
  have hm : Continuous (fun g : G => (g : G ⧸ U)) := QuotientGroup.continuous_mk
  have hq : Continuous (fun _ : G => q) := continuous_const
  have hs : Continuous (fun g : G => Quotient.out ((g : G ⧸ U) * q)) :=
    ho.comp (hm.mul hq)
  have hf : Continuous (fun g : G => factor g q) :=
    ((hs.inv.mul continuous_id).mul continuous_const).subtype_mk _
  exact hs.smul (f.property.1.comp hf)

variable [Fintype (G ⧸ U)]

/-- The sum over the cosets, before multiplication and correction. -/
def transfer (f : cycles U M) (g : G) : M := ∑ q : G ⧸ U, term f g q

omit [ContinuousSMul G M] [IsTopologicalGroup G] in
theorem transfer_mul (f : cycles U M) (g k : G) :
    transfer f (g * k) = transfer f g + g • transfer f k := by
  unfold transfer
  simp_rw [term_mul]
  rw [Finset.sum_add_distrib, ← Finset.smul_sum]
  exact congrArg (· + g • ∑ q : G ⧸ U, term f k q)
    (Equiv.sum_comp (Equiv.mulLeft (k : G ⧸ U)) (term f g))

theorem transfer_continuous (hu : IsOpen (U : Set G)) (f : cycles U M) :
    Continuous (transfer f) :=
  continuous_finsetSum _ fun q _ => term_continuous hu f q

/-- Summing the corrections gives equality for each input, not just for its class. -/
theorem transfer_restrict (h : ℕ) (hi : U.index = p ^ h) (f : cycles U M)
    (hcorr : ∀ g : G, ∃ x : M, delta U M x = p ^ h • (act U M g f - f)) :
    ∃ z : M, ∀ u : U, p ^ h • transfer f (u : G) - ((u : G) • z - z) =
      p ^ (2 * h) • f.val u := by
  choose x hx using hcorr
  refine ⟨∑ q : G ⧸ U, x q.out, fun u => ?_⟩
  have hi' : Fintype.card (G ⧸ U) = p ^ h := by
    rwa [Subgroup.index_eq_card, Nat.card_eq_fintype_card] at hi
  have hterm : ∀ q : G ⧸ U, p ^ h • term f (u : G) q -
      ((u : G) • x q.out - x q.out) = p ^ h • f.val u := by
    intro q
    have he := congrArg (fun k : cycles U M => k.val u) (hx q.out)
    change (u : G) • x q.out - x q.out =
      p ^ h • ((act U M q.out f).val u - f.val u) at he
    rw [term_restrict, he, smul_sub]
    abel
  unfold transfer
  rw [Finset.smul_sum, Finset.smul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  simp_rw [hterm]
  rw [Finset.sum_const, Finset.card_univ, hi', ← mul_smul, ← pow_add, two_mul]

end RelLehmerArbDim.Extension

namespace RelLehmerArbDim
open Extension

/-- Extension across a normal open subgroup of index p^h. The coefficient
group is discrete and divisible by p². The last algebraic assumption puts
the commutators in the subgroup generated by p²-th powers in U. -/
theorem lem62_extension_proof {G M : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [AddCommGroup M] [TopologicalSpace M] [DiscreteTopology M] [DistribMulAction G M]
    [ContinuousSMul G M] (U : Subgroup G) [U.Normal] [CompactSpace U] (hu : IsOpen (U : Set G))
    (p h : ℕ) (hp : 0 < p) (hi : U.index = p ^ h)
    (hprimary : ∀ x : M, ∃ e : ℕ, p ^ e • x = 0) (hdiv : ∀ x : M, ∃ y : M, p ^ 2 • y = x)
    (hfix : ∀ (g : G) (x : M), p ^ 2 • x = 0 → g • x = x)
    (hcomm : ∀ (g : G) (u : U), ∃ v ∈ Subgroup.closure (Set.range (fun w : U => w ^ (p ^ 2))),
      g⁻¹ * (u : G) * g = (u : G) * (v : G))
    (f : U → M) (hf : Continuous f) (hc : ∀ u v : U, f (u * v) = f u + (u : G) • f v) :
    ∃ F : G → M, Continuous F ∧ (∀ g k : G, F (g * k) = F g + g • F k) ∧
      ∀ u : U, F (u : G) = p ^ (2 * h) • f u := by
  have hi0 : U.index ≠ 0 := by rw [hi]; exact pow_ne_zero _ hp.ne'
  let _ : U.FiniteIndex := ⟨hi0⟩
  let _ : Fintype (G ⧸ U) := U.fintypeQuotientOfFiniteIndex
  let F : cycles U M := ⟨f, hf, hc⟩
  have hcorr := fun g : G => conjugate_correction g h hi hprimary hdiv hfix (hcomm g) F
  obtain ⟨z, hz⟩ := transfer_restrict h hi F hcorr
  refine ⟨fun g => p ^ h • transfer F g - (g • z - z), ?_, ?_, hz⟩
  · exact ((transfer_continuous hu F).nsmul _).sub
      ((continuous_id.smul continuous_const).sub continuous_const)
  · intro g k
    simp only [transfer_mul, smul_add, smul_sub, smul_smul]
    rw [smul_comm (p ^ h) g]
    abel

end RelLehmerArbDim
