import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Data.Int.Star
import Mathlib.Data.Real.CompleteField
import Mathlib.Data.Real.StarOrdered
import Mathlib.Geometry.Euclidean.Angle.Unoriented.Basic
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.Order.BourbakiWitt
import Mathlib.RingTheory.Int.Basic
import Mathlib.RingTheory.SimpleRing.Principal

namespace MyRootSystem

open InnerProductSpace
open FiniteDimensional
open Module
open RealInnerProductSpace

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

-- start ldy
def is_reflection_with_fixed_plane (f : V →ₗ[ℝ] V) (W : Subspace ℝ V) : Prop :=
  Function.Bijective f ∧
  finrank ℝ W = finrank ℝ V - 1 ∧
  (∀ x ∈ W, f x = x) ∧
  (∀ y ∈ Wᗮ, f y = -y)

/-- Definition 2.1.1.
Let `E` be a finite dimensional vector space over `ℝ` with positive definite bilinear.
A reflection in subspace `V` is an invertible linear transformation
leaving pointwise fixed some hyperplane and
sending any vector orthogonal to that hyperplane into its negative.
-/
def is_reflection (f : V →ₗ[ℝ] V) : Prop :=
  ∃ W : Subspace ℝ V, is_reflection_with_fixed_plane f W

noncomputable def OrthogonalPlane (α : V) : Subspace ℝ V := (ℝ ∙ α)ᗮ

noncomputable def sigma (α : V) : V →ₗ[ℝ] V :=
  LinearMap.id - (2 / ‖α‖^2) • ((innerSL ℝ α).toLinearMap.smulRight α)

lemma sigma_reflects_orthogonal_plane (α : V) (h0 : α ≠ 0) :
  is_reflection_with_fixed_plane (sigma α) (OrthogonalPlane α) := by
    let f := sigma α
    refine ⟨?bij, ?dim, ?fix, ?neg⟩
    · case bij =>
      have involution : f ∘ₗ f = LinearMap.id := by
        ext x
        simp only [LinearMap.coe_comp, Function.comp_apply, LinearMap.id_coe, id_eq]
        simp only [f, sigma, LinearMap.sub_apply, LinearMap.id_coe,
          id_eq, LinearMap.smul_apply, LinearMap.coe_smulRight, ContinuousLinearMap.coe_coe,
          coe_innerSL_apply, inner_sub_right, inner_smul_right,
          inner_self_eq_norm_sq_to_K, Real.ringHom_apply]
        rw [sub_sub, ←smul_add, ←add_smul]
        simp only [sub_eq_self, isUnit_iff_ne_zero, ne_eq, div_eq_zero_iff, OfNat.ofNat_ne_zero,
          not_false_eq_true, pow_eq_zero_iff, norm_eq_zero, h0, or_self,
          IsUnit.smul_eq_zero, smul_eq_zero, or_false]
        have : ‖α‖ ^ 2 ≠ 0 := by simp_all only [ne_eq,
          OfNat.ofNat_ne_zero, not_false_eq_true, pow_eq_zero_iff,
          norm_eq_zero]
        calc ⟪α, x⟫_ℝ + (⟪α, x⟫_ℝ - 2 / ‖α‖ ^ 2 * (⟪α, x⟫_ℝ * ‖α‖ ^ 2))
          _ = ⟪α, x⟫_ℝ + ⟪α, x⟫_ℝ - ‖α‖ ^ 2 / ‖α‖ ^ 2 * 2 * ⟪α, x⟫_ℝ := by ring
          _ = ⟪α, x⟫_ℝ + ⟪α, x⟫_ℝ - 1 * 2 * ⟪α, x⟫_ℝ := by rw [div_self this]
          _ = 0 := by ring
      have f_square_eq : ∀ z : V, f (f z) = (f ∘ₗ f) z := by simp only [LinearMap.coe_comp,
        Function.comp_apply, implies_true]
      constructor
      · intro x y h
        have : f (f x) = f (f y) := by rw [h]
        rw [f_square_eq, f_square_eq, involution, LinearMap.id_coe, id_eq, id_eq] at this
        exact this
      · intro x
        use f x
        rw [f_square_eq, involution, LinearMap.id_coe, id_eq]
    · case dim =>
      rw [OrthogonalPlane]
      have := Submodule.finrank_add_finrank_orthogonal (ℝ ∙ α)
      rw [finrank_span_singleton h0] at this
      rw [←this]
      omega
    · case fix =>
      intro x h
      rw [OrthogonalPlane] at h
      simp only [sigma, LinearMap.sub_apply, LinearMap.id_coe, id_eq,
        LinearMap.smul_apply, LinearMap.coe_smulRight, ContinuousLinearMap.coe_coe,
        coe_innerSL_apply, sub_eq_self, smul_eq_zero, div_eq_zero_iff,
        OfNat.ofNat_ne_zero, ne_eq, not_false_eq_true, pow_eq_zero_iff, norm_eq_zero,
        false_or]
      right; left
      apply (Submodule.mem_orthogonal (ℝ ∙ α) x).mp at h
      have : α ∈ ℝ ∙ α := by simp only [Submodule.mem_span_singleton_self]
      exact h α this
    · case neg =>
      intro x h
      rw [OrthogonalPlane] at h
      simp only [sigma]
      simp only [LinearMap.sub_apply, LinearMap.id_coe, id_eq,
        LinearMap.smul_apply, LinearMap.coe_smulRight, ContinuousLinearMap.coe_coe,
        coe_innerSL_apply]
      rw [Submodule.orthogonal_orthogonal] at h
      have := Submodule.mem_span_range_iff_exists_fun
        (α := ({0} : Set ℕ)) (M := V) ℝ (v := fun _ ↦ α) (x := x)
      simp only [Set.range_const, Finset.univ_unique, Set.default_coe_singleton,
        Finset.sum_singleton] at this
      apply this.mp at h
      rw [←h.choose_spec, inner_smul_right, ←smul_assoc, ←sub_smul]
      simp only [inner_self_eq_norm_sq_to_K, Real.ringHom_apply, smul_eq_mul]
      have : ‖α‖ ^ 2 ≠ 0 := by simp_all only [ne_eq,
        OfNat.ofNat_ne_zero, not_false_eq_true, pow_eq_zero_iff,
        norm_eq_zero]
      have (y : ℝ) : (y - 2 / ‖α‖ ^ 2 * (y * ‖α‖ ^ 2)) • α = -(y • α) := by
        calc (y - 2 / ‖α‖ ^ 2 * (y * ‖α‖ ^ 2)) • α
          _ = (y - ‖α‖ ^ 2 / ‖α‖ ^ 2 * 2 * y) • α := by ring_nf
          _ = (y - 1 * 2 * y) • α := by rw [div_self this]
          _ = -y • α := by ring_nf
          _ = -(y • α) := by rw [neg_smul]
      exact this _

/-- Lemma 2.1.2.
Any vector `α ∈ V` determines a reflection `σ α` with reflecting its orthogonal hyperplane.
-/
theorem exists_reflection_admit_orthogonal_plane (α : V) (h0 : α ≠ 0) :
    ∃ f : V →ₗ[ℝ] V, is_reflection_with_fixed_plane f (OrthogonalPlane α) := by
  use sigma α
  exact sigma_reflects_orthogonal_plane α h0

/-- Lemma 2.1.3.
The reflection `σ α` above is unique and concides with `sigma α`.
-/
theorem reflection_admit_orthogonal_plane_is_sigma (α : V) (h0 : α ≠ 0) :
    ∀ f : V →ₗ[ℝ] V, is_reflection_with_fixed_plane f (OrthogonalPlane α) → f = sigma α := by
  intro f ⟨_, _, hfx, hfy⟩
  let g := sigma α
  obtain ⟨_, _, hgx, hgy⟩ := sigma_reflects_orthogonal_plane α h0
  rw [OrthogonalPlane] at hfx hfy hgx hgy
  rw [Submodule.orthogonal_orthogonal] at hfy hgy
  have : g = sigma α := by rfl
  rw [←this] at hgx hgy
  rw [←this]
  have compl := Submodule.isCompl_orthogonal_of_hasOrthogonalProjection (K := ℝ ∙ α)
  apply LinearMap.ext
  intro x
  obtain ⟨u, v, eqsum, _⟩ := (Submodule.existsUnique_add_of_isCompl compl x)
  have : f x = f u + f v := by rw [←eqsum, map_add]
  rw [this]
  have : g x = g u + g v := by rw [←eqsum, map_add]
  rw [this, hfx v.val v.prop, hfy u.val u.prop, hgx v.val v.prop, hgy u.val u.prop]

-- end ldy
-- start wzt
open Submodule

lemma det_neg_one_and_twice_eq_id_of_fix_hyperplane_of_send_negative
    {σ : V →ₗ[ℝ] V} {α : V} {P : Submodule ℝ V}
    (hne0 : α ≠ 0)
    (hplane : finrank ℝ P + 1 = finrank ℝ V)
    (hfix : ∀ v ∈ P, σ v = v)
    (hneg : σ α = -α) :
    LinearMap.det σ = -1 ∧ σ ^ 2 = 1 := by
  let n := finrank ℝ V
  have hn : n > 0 := by omega
  have hP_dim' : finrank ℝ P = n - 1 := by omega
  let bP : Basis (Fin (n - 1)) ℝ P := cast (by congr) (finBasis ℝ P)
  have h_indep' : LinearIndependent ℝ (P.subtype ∘ bP) := by
    rw [LinearMap.linearIndependent_iff]
    · exact bP.linearIndependent
    · exact ker_subtype P
  let bV' : Fin (n - 1 + 1) → V := @Fin.cons (n-1) (fun _ => V) α (P.subtype ∘ bP)
  have h_indep : LinearIndependent ℝ bV' := by
    apply LinearIndependent.fin_cons
    · exact h_indep'
    · have hsub : span ℝ (Set.range (P.subtype ∘ bP)) ≤ P := by
        simp only [span_le, ←range_subtype P]
        exact Set.range_comp_subset_range _ _
      intro h
      apply Set.mem_of_subset_of_mem hsub at h
      have := hfix α h
      rw [hneg, neg_eq_iff_add_eq_zero, ←two_smul ℝ, smul_eq_zero] at this
      rcases this with h1 | h2
      · norm_num at h1
      · exact hne0 h2
  let bV : Basis (Fin (n - 1 + 1)) ℝ V :=
    (basisOfLinearIndependentOfCardEqFinrank h_indep (by rw [Fintype.card_fin]; omega))
  have hbvbp (i : Fin (n - 1 + 1)) (k : Fin (n - 1)) (hk : k.succ = i) : bV i = bP k := by
    subst hk
    simp_all only [ne_eq, gt_iff_lt, coe_subtype,
      coe_basisOfLinearIndependentOfCardEqFinrank,
      Fin.cons_succ, Function.comp_apply, n, bP, bV, bV']
  have hbpmemp (k : Fin (n - 1)) : (bP k : V) ∈ P := by
    simp_all only [ne_eq, gt_iff_lt, coe_subtype,
      coe_basisOfLinearIndependentOfCardEqFinrank, SetLike.coe_mem, n, bP, bV, bV']
  let mT := LinearMap.toMatrix bV bV σ
  let D : (i : Fin (n - 1 + 1)) → ℝ
  | ⟨0, _⟩ => -1
  | ⟨k+1, _⟩ => 1
  have hdiag : mT = Matrix.diagonal D := by
    ext i j
    simp only [mT, Matrix.diagonal_apply]
    by_cases hj : j = 0
    · subst hj
      rw [LinearMap.toMatrix_apply]
      have : bV 0 = α := by
        simp_all only [ne_eq, gt_iff_lt, coe_subtype, coe_basisOfLinearIndependentOfCardEqFinrank,
          SetLike.coe_mem, implies_true, Fin.cons_zero, n, bP, bV, bV']
      rw [this, hneg, ←this, ←neg_one_smul ℝ, LinearEquiv.map_smul, neg_one_smul ℝ]
      simp only [Basis.repr_self, Finsupp.coe_neg, Pi.neg_apply]
      simp_all only [ne_eq, gt_iff_lt, coe_subtype, coe_basisOfLinearIndependentOfCardEqFinrank,
      SetLike.coe_mem, implies_true, Fin.cons_zero, n, bP, bV, bV', D]
      split
      next h =>
        subst h
        simp_all only [Finsupp.single_eq_same]
        rfl
      next h => simp_all only [ne_eq, not_false_eq_true, Finsupp.single_eq_of_ne, neg_zero]
    · rcases Fin.exists_succ_eq_of_ne_zero hj with ⟨k, hk⟩
      subst mT
      rw [LinearMap.toMatrix_apply]
      have : bV j = bP k := hbvbp j k hk
      rw [this, hfix (bP k), ←this, Basis.repr_self_apply]
      · subst hk
        simp_all only [ne_eq, gt_iff_lt, coe_subtype, coe_basisOfLinearIndependentOfCardEqFinrank,
          SetLike.coe_mem, implies_true, Fin.succ_ne_zero,
          not_false_eq_true, Fin.succ_inj, n, bP, bV, bV', D]
        split
        · next h =>
          subst h
          simp_all only [↓reduceIte]
          rfl
        · next h =>
          simp_all only [right_eq_ite_iff]
          intro a
          subst a
          simp_all only [not_true_eq_false]
      · exact hbpmemp k
  constructor
  · rw [←LinearMap.det_toMatrix bV σ,
      (by rfl : ((LinearMap.toMatrix bV bV) σ) = mT), hdiag, Matrix.det_diagonal]
    have hprod_eq : ∏ i,
        D i = D 0 * ∏ i ∈ (Finset.univ : Finset (Fin (n - 1 + 1))).erase 0, D i := by
      simp only [Finset.mem_univ, Finset.mul_prod_erase]
    have hprod_rest : ∏ i ∈ (Finset.univ : Finset (Fin (n - 1 + 1))).erase 0, D i = 1 := by
      refine Finset.prod_eq_one fun i hi => ?_
      have hi' : i ≠ 0 := Finset.mem_erase.1 hi |>.left
      have := Fin.exists_succ_eq_of_ne_zero hi'
      rcases this with ⟨y, hy⟩
      simp only [D, ←hy]
      rfl
    rw [hprod_eq, hprod_rest, mul_one]
    rfl
  · rw [(by unfold mT; rw [Matrix.toLin_toMatrix bV bV σ] : σ = Matrix.toLin bV bV mT),
      ←Matrix.toLin_pow bV mT 2, hdiag, Matrix.diagonal_pow]
    have hpowid : D ^ 2 = 1 := by
      ext i
      simp only [Pi.pow_apply, D]
      simp_all only [ne_eq, gt_iff_lt, coe_subtype,
        coe_basisOfLinearIndependentOfCardEqFinrank, SetLike.coe_mem,
      implies_true, Pi.one_apply, sq_eq_one_iff, n, bP, bV, bV', mT, D]
      split
      next x isLt => simp_all only [lt_add_iff_pos_left, add_pos_iff, tsub_pos_iff_lt,
        zero_lt_one, or_true]
      next x k isLt => simp_all only [add_lt_add_iff_right, true_or]
    rw [hpowid, Matrix.diagonal_one', Matrix.toLin_one]
    rfl

lemma reflection_twice_eq_id (α : V) (h0 : α ≠ 0) : (sigma α) ^ 2 = 1 := by
  refine (@det_neg_one_and_twice_eq_id_of_fix_hyperplane_of_send_negative V
    _ _ _ (sigma α) α (OrthogonalPlane α) ?_ ?_ ?_ ?_).right
  · exact h0
  · have := (sigma_reflects_orthogonal_plane α h0).2.1
    have : finrank ℝ V > 0 := Module.finrank_pos_iff_exists_ne_zero.mpr ⟨α, h0⟩
    omega
  · exact (sigma_reflects_orthogonal_plane α h0).2.2.1
  · apply (sigma_reflects_orthogonal_plane α h0).2.2.2
    simp only [OrthogonalPlane, orthogonal_orthogonal, mem_span_singleton_self]

lemma fixed_hyperplane_and_invariant_finite_set_implies_identity
    {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    (hdim : finrank ℝ V > 0) (T : V →ₗ[ℝ] V) (Φ : Set V) (hfin : Φ.Finite)
    (hΦ : span ℝ Φ = ⊤)
    (hP : ∃ (P : Submodule ℝ V), finrank ℝ P = finrank ℝ V - 1 ∧ ∀ x ∈ P, T x = x)
    (hTΦ : ∀ x ∈ Φ, T x ∈ Φ)
    (h_det : LinearMap.det T = 1) : T = 1 := by
  -- 获取维数 n 和超平面 P
  let n := finrank ℝ V
  rcases hP with ⟨P, hP_dim, hP_fixed⟩
  have hn : n > 0 := by exact hdim
  have hP_dim' : finrank ℝ P = n - 1 := hP_dim
  -- 由于 Φ 生成整个空间且 P 是真子空间，存在 v ∈ Φ 但 v ∉ P
  have h_nonempty_Φ : Set.Nonempty Φ := by
    rw [Set.nonempty_iff_ne_empty]
    intro h_empty
    rw [h_empty, span_empty] at hΦ
    have hh := finrank_bot ℝ V
    rw [hΦ, finrank_top] at hh
    omega

  have hΦ_not_sub : ¬ Φ ⊆ P := by
    intro h
    have : span ℝ Φ ≤ P := span_le.mpr h
    rw [hΦ, top_le_iff] at this
    rw [this, finrank_top] at hP_dim
    omega

  obtain ⟨v, hvΦ, hvP⟩ : ∃ v, v ∈ Φ ∧ v ∉ P :=
    Set.not_subset.mp hΦ_not_sub

  let bP : Basis (Fin (n - 1)) ℝ P := cast (by congr) (finBasis ℝ P)
  have h_indep' : LinearIndependent ℝ (P.subtype ∘ bP) := by
    rw [LinearMap.linearIndependent_iff]
    · exact bP.linearIndependent
    · exact ker_subtype P
  let bV' : Fin (n - 1 + 1) → V := @Fin.cons (n-1) (fun _ => V) v (P.subtype ∘ bP)
  have h_indep : LinearIndependent ℝ bV' := by
    apply LinearIndependent.fin_cons
    · exact h_indep'
    · have hsub : span ℝ (Set.range (P.subtype ∘ bP)) ≤ P := by
        simp only [span_le, ←range_subtype P]
        exact Set.range_comp_subset_range _ _
      intro h
      apply Set.mem_of_subset_of_mem hsub at h
      exact hvP h
  let bV : Basis (Fin (n - 1 + 1)) ℝ V := (basisOfLinearIndependentOfCardEqFinrank h_indep (by rw [Fintype.card_fin]; omega))

  have hbvbp (i : Fin (n - 1 + 1)) (k : Fin (n - 1)) (hk : k.succ = i) : bV i = bP k := by -- aesop
    subst hk
    simp_all only [gt_iff_lt, coe_subtype, coe_basisOfLinearIndependentOfCardEqFinrank, Fin.cons_succ,
      Function.comp_apply, n, bP, bV, bV']

  have hbpmemp (k : Fin (n - 1)) : (bP k : V) ∈ P := by -- aesop
    simp_all only [gt_iff_lt, coe_subtype, coe_basisOfLinearIndependentOfCardEqFinrank, SetLike.coe_mem, n, bP, bV, bV']

  let mT := LinearMap.toMatrix bV bV T
  have htriangular : mT.BlockTriangular OrderDual.toDual := by
    intro i j
    intro hji
    rw [OrderDual.toDual_lt_toDual] at hji
    rcases Fin.exists_succ_eq_of_ne_zero (by /- aesop -/ simp_all only [gt_iff_lt, coe_subtype, coe_basisOfLinearIndependentOfCardEqFinrank, SetLike.coe_mem, implies_true, ne_eq, n, bP, bV, bV']; apply Aesop.BuiltinRules.not_intro; intro a; subst a; simp_all only [Fin.not_lt_zero] : j ≠ 0) with ⟨k, hk⟩
    subst mT
    rw [LinearMap.toMatrix_apply]
    have : bV j = bP k := hbvbp j k hk
    rw [this, hP_fixed (bP k), ←this, Basis.repr_self_apply]
    -- begin aesop
    subst hk
    simp_all only [gt_iff_lt, coe_subtype, coe_basisOfLinearIndependentOfCardEqFinrank, SetLike.coe_mem, implies_true,
      Fin.succ_inj, ite_eq_right_iff, one_ne_zero, imp_false, ne_eq, n, bP, bV, bV']
    apply Aesop.BuiltinRules.not_intro
    intro a
    subst a
    simp_all only [lt_self_iff_false]
    -- end aesop
    exact hbpmemp k

  have hid : ∀ i : Fin (n - 1 + 1), i ≠ 0 → mT i i = 1 := by
    intro i hi
    rcases Fin.exists_succ_eq_of_ne_zero hi with ⟨k, hk⟩
    subst mT
    rw [LinearMap.toMatrix_apply]
    have : bV i = bP k := hbvbp i k hk
    rw [this, hP_fixed (bP k), ←this, Basis.repr_self_apply]
    -- begin aesop
    subst hk
    simp_all only [gt_iff_lt, coe_subtype, coe_basisOfLinearIndependentOfCardEqFinrank, SetLike.coe_mem, implies_true,
      ne_eq, Fin.succ_ne_zero, not_false_eq_true, Fin.succ_inj, ↓reduceIte, n, bP, bV, bV']
    -- end aesop
    exact hbpmemp k

  have hmul1 : ∏ i, mT i i = 1 := by
    rw [←Matrix.det_of_lowerTriangular mT htriangular]
    subst mT
    rw [LinearMap.det_toMatrix bV]
    exact h_det

  have h001 : mT 0 0 = 1 := by
    let diag := fun i ↦ mT i i
    have hdiag (i : Fin (n - 1 + 1)) : mT i i = diag i := by rfl
    have hprod_eq : ∏ i, mT i i = mT 0 0 * ∏ i ∈ (Finset.univ : Finset (Fin (n - 1 + 1))).erase 0, mT i i := by
      simp only [hdiag, Finset.mem_univ, Finset.mul_prod_erase]
    -- 计算其余对角元的乘积（每个都是1）
    have hprod_rest : ∏ i ∈ (Finset.univ : Finset (Fin (n - 1 + 1))).erase 0, mT i i = 1 :=  by
      refine Finset.prod_eq_one fun i hi => ?_
      have hi' : i ≠ 0 := Finset.mem_erase.1 hi |>.left
      exact hid i hi'
    -- 代入 hmul1 得出结论
    rw [hprod_eq, hprod_rest, mul_one] at hmul1
    exact hmul1

  have hTv_decomp : ∃ (w : V), w ∈ P ∧ T v = w + v := by
    have : v = bV 0 := by -- aesop
      simp_all only [gt_iff_lt, coe_subtype, coe_basisOfLinearIndependentOfCardEqFinrank, SetLike.coe_mem, implies_true,
      ne_eq, Fin.cons_zero, n, bP, bV, bV', mT]
    repeat rw [this]
    have : Matrix.toLin bV bV mT = T := by
      simp only [mT, Matrix.toLin_toMatrix bV bV]
    rw [←this, Matrix.toLin_self]
    let w := ∑ i ∈ (Finset.univ : Finset (Fin (n - 1 + 1))).erase 0, (mT i 0) • (bV i)
    use w
    constructor
    · apply Submodule.sum_mem P
      intro i hi
      have hi' : i ≠ 0 := Finset.mem_erase.1 hi |>.left
      apply smul_mem
      rcases Fin.exists_succ_eq_of_ne_zero hi' with ⟨k, hk⟩
      have : bV i = bP k := hbvbp i k hk
      rw [this]
      exact hbpmemp k
    · simp only [Finset.mem_univ, Finset.sum_erase_eq_sub, h001, one_smul, sub_add_cancel, w]

  rcases hTv_decomp with ⟨w, hwP, hTv⟩

  have hiter : ∀ (n : ℕ), (n : ℝ) • w + v ∈ Φ := by
    intro n
    rw [Nat.cast_smul_eq_nsmul ℝ n w]
    induction n with
    | zero =>
      rw [zero_nsmul, zero_add]
      exact hvΦ
    | succ n ih =>
      have hT_iter : T (n • w + v) = (n + 1) • w + v := by
        simp only [map_add, LinearMap.map_smul_of_tower, hwP, hP_fixed, hTv]
        rw [add_smul, add_assoc, one_smul]
      have h_in_Φ : T (n • w + v) ∈ Φ := hTΦ (n • w + v) ih
      rw [hT_iter] at h_in_Φ
      exact h_in_Φ

  have := Set.Finite.exists_lt_map_eq_of_forall_mem hiter hfin
  rcases this with ⟨m, n, hmn, heq⟩
  have hmul0 : ((n : ℝ) - (m : ℝ)) • w = 0 := by
    apply add_right_cancel at heq
    rw [sub_smul, heq, sub_self]
  have hw0 : w = 0 := by
    rw [smul_eq_zero] at hmul0
    rcases hmul0 with h1 | h2
    · rw [sub_eq_zero] at h1
      cases ne_of_lt (by rw [Nat.cast_lt]; exact hmn) h1.symm
    · exact h2
  rw [hw0, zero_add] at hTv
  rw [←sub_eq_zero, linearMap_eq_zero_iff_of_span_eq_top _ bV.span_eq]
  intro s
  rw [LinearMap.sub_apply, End.one_apply, sub_eq_zero]
  have hs := Subtype.coe_prop s
  rcases hs with ⟨k, hk⟩
  by_cases h0 : k = 0
  · -- aesop
    rename_i n_1
    subst hw0 h0
    simp_all only [gt_iff_lt, coe_subtype, coe_basisOfLinearIndependentOfCardEqFinrank, SetLike.coe_mem, implies_true,
      ne_eq, zero_mem, smul_zero, zero_add, Fin.cons_zero, n_1, bP, bV, bV', mT]
  · rcases Fin.exists_succ_eq_of_ne_zero h0 with ⟨j, hj⟩
    have : bV k = bP j := hbvbp k j hj
    rw [this] at hk
    have := hbpmemp j
    rw [hk] at this
    exact hP_fixed _ this

/-- Lemma 2.1.4.
`Φ` is a finite set which spans `V`.
Suppose all reflection `sigma α` for `α ∈ Φ` leaves `Φ` invariant.
If `σ ∈ GL(V)` leaves `Φ` invariant, fixes pointwise a hyperplane `P` of `V`,
and sends some nonzero `α ∈ Φ` to its negative, then `σ = sigma α`.
-/
theorem set_invariant_plane_fixed_vector_neg_map_reflection'
    {Φ : Finset V} {σ : V →ₗ[ℝ] V} {α : V} {P : Submodule ℝ V}
    (hspan : Submodule.span ℝ (Φ : Set V) = ⊤)
    (hsys : ∀ β ∈ Φ, β ≠ 0 ∧ sigma β '' Φ ⊆ Φ)
    (hplane : finrank ℝ P + 1 = finrank ℝ V)
    (hinvar : σ '' Φ ⊆ Φ)
    (hfix : ∀ v ∈ P, σ v = v)
    (hmem : α ∈ Φ) (hneg : σ α = -α) :
    σ = sigma α := by
    let Q := OrthogonalPlane α
    let T := σ * sigma α
    let W := (P ⊓ Q) ⊔ (ℝ ∙ α)
    have hne0 : α ≠ 0 := (hsys α hmem).1
    have hTfix1 : ∀ v ∈ P ⊓ Q, T v = v := by
      intro v hv
      simp only [T, End.mul_apply]
      rw [mem_inf] at hv
      rcases hv with ⟨hvP, hvQ⟩
      have := (sigma_reflects_orthogonal_plane α hne0).2.2.1 v hvQ
      rw [this, hfix v hvP]
    have hTfix2 : T α = α := by
      simp only [T, End.mul_apply]
      have := (sigma_reflects_orthogonal_plane α hne0).2.2.2 α (by simp only [OrthogonalPlane, orthogonal_orthogonal]; exact mem_span_singleton_self α)
      rw [this]
      simp only [map_neg, hneg, neg_neg]
    have hTfixW : ∀ v ∈ W, T v = v := by
      intro v hv
      rw [mem_sup] at hv
      rcases hv with ⟨u, huPQ, w, hwα, hv_eq⟩
      simp only [← hv_eq, map_add, huPQ, hTfix1, add_right_inj]
      rw [mem_span_singleton] at hwα
      rcases hwα with ⟨r, hr⟩
      simp only [← hr, map_smul, hTfix2]
    have hTinvarΦ : T '' Φ ⊆ Φ := by
      rintro x' ⟨x, hmem, hTxx'⟩
      rw [←hTxx', End.mul_apply]
      simp only [Finset.mem_coe] at *
      have : (sigma α) x ∈ Φ := by
        apply (hsys α (by assumption)).2
        exact Set.mem_image_of_mem _ hmem
      apply Set.mem_of_subset_of_mem hinvar
      exact Set.mem_image_of_mem _ this
    have hrank : finrank ℝ V - 1 ≤ finrank ℝ W := by
      have hrank' : finrank ℝ V - 2 ≤ finrank ℝ (P ⊓ Q : Submodule ℝ V) := by
        have hdimeq := finrank_sup_add_finrank_inf_eq P Q
        have hdQ : finrank ℝ Q = finrank ℝ V - 1 := by
          simp only [Q, OrthogonalPlane]
          have hspan' := Submodule.finrank_add_finrank_orthogonal (ℝ ∙ α)
          rw [finrank_span_singleton hne0] at hspan'
          rw [←hspan']
          omega
        have := finrank_le (P ⊔ Q)
        omega
      unfold W
      have hdimeq := finrank_sup_add_finrank_inf_eq (P ⊓ Q) (ℝ ∙ α)
      have : Q ⊓ ℝ ∙ α = ⊥ := by
        simp only [Q, OrthogonalPlane, inf_comm, inf_orthogonal_eq_bot]
      rw [inf_assoc, this, inf_bot_eq, finrank_bot, add_zero] at hdimeq
      rw [hdimeq, finrank_span_singleton]
      omega
      exact hne0
    have hdet : LinearMap.det T = 1 := by
      have hdet1 : LinearMap.det σ = -1 := (det_neg_one_and_twice_eq_id_of_fix_hyperplane_of_send_negative hne0 hplane hfix hneg).1
      have := sigma_reflects_orthogonal_plane α hne0
      unfold is_reflection_with_fixed_plane at this
      have hdet2 : LinearMap.det (sigma α) = -1 := (det_neg_one_and_twice_eq_id_of_fix_hyperplane_of_send_negative hne0 (by omega) this.2.2.1 (this.2.2.2 α (by simp only [OrthogonalPlane, orthogonal_orthogonal, mem_span_singleton_self]))).1
      simp only [map_mul, hdet1, hdet2, mul_neg, mul_one, neg_neg, T]
    have hTid : T = 1 := by
      by_cases htop : W = ⊤
      · ext v
        exact hTfixW v (by rw [htop]; exact Submodule.mem_top)
      · have hlt : W < ⊤ := by
          apply lt_of_le_of_ne le_top htop
        have hdimlt : finrank ℝ W < finrank ℝ V := by
          nth_rw 2 [←finrank_top]
          exact finrank_lt_finrank_of_lt hlt
        have hdim : finrank ℝ W = finrank ℝ V - 1 := by omega
        have hfin : (Φ : Set V).Finite := by
          exact Finset.finite_toSet Φ
        apply fixed_hyperplane_and_invariant_finite_set_implies_identity
        · omega
        · exact hfin
        · exact hspan
        · use W
        · intro x hx
          apply Set.mem_of_subset_of_mem hTinvarΦ
          exact Set.mem_image_of_mem T hx
        · exact hdet
    rw [←mul_one σ, ←reflection_twice_eq_id α hne0, pow_two, ←mul_assoc]
    simp only [T, hTid, one_mul]

class RootSystem' (Φ : Finset V) where
  (hsys : ∀ α ∈ Φ, α ≠ 0 ∧ sigma α '' Φ ⊆ Φ)
  (hspan : Submodule.span ℝ (Φ : Set V) = ⊤)
  (hred : ∀ i ∈ Φ, ∀ j ∈ Φ, ¬LinearIndependent ℝ ![i, j] → (i = j ∨ i = -j))
  (hcrystal : ∀ α ∈ Φ, ∀ β ∈ Φ, ∃ n : ℤ, 2 * inner ℝ β α / inner ℝ α α = n)

noncomputable def sigma_gl {Φ : Finset V} [RootSystem' Φ]
    (α : Φ) : LinearMap.GeneralLinearGroup ℝ V := by
  have : (sigma α.1) ∘ₗ (sigma α.1) = LinearMap.id := by
    rw [←End.mul_eq_comp, ←pow_two,
      reflection_twice_eq_id α.1 (RootSystem'.hsys α.1 α.2).1, End.one_eq_id]
  exact LinearMap.GeneralLinearGroup.ofLinearEquiv
    (LinearEquiv.ofLinear (sigma α) (sigma α) this this)

/--
Def 2.1.5.
The Weyl group `W` of a root system `Φ` is the subgroup of `GL(V)`
generated by the reflections `sigma α` for `α ∈ Φ`.
-/
def WeylGroup (Φ : Finset V) [RootSystem' Φ] : Subgroup (LinearMap.GeneralLinearGroup ℝ V) :=
  Subgroup.closure (Set.range (@sigma_gl V _ _ _ Φ _))

variable {Φ : Finset V} [RootSystem' Φ]

lemma root_neg_mem (α : Φ) : -α.1 ∈ Φ := by
  have : -α.1 = sigma α.1 α.1 := by
    simp only [sigma, LinearMap.sub_apply, LinearMap.id_coe, id_eq, LinearMap.smul_apply,
      LinearMap.coe_smulRight, ContinuousLinearMap.coe_coe, coe_innerSL_apply,
      inner_self_eq_norm_sq_to_K, Real.ringHom_apply, smul_smul]
    rw [div_mul_cancel₀]
    · simp only [two_smul, sub_add_cancel_right]
    · rw [pow_ne_zero_iff (by norm_num), norm_ne_zero_iff]
      exact (RootSystem'.hsys α.1 α.2).1
  apply (RootSystem'.hsys α.1 α.2).2
  rw [this]
  apply Set.mem_image_of_mem
  exact α.2


noncomputable def cartan_int (α β : Φ) : ℤ := (RootSystem'.hcrystal α.1 α.2 β.1 β.2).choose

lemma cartan_int_def (α β : Φ) : cartan_int α β = 2 * ⟪β.1, α.1⟫ / ⟪α.1, α.1⟫ := by
  simp only [cartan_int, ←(RootSystem'.hcrystal α.1 α.2 β.1 β.2).choose_spec]

lemma cartan_int_eq_zero_iff_orthogonal (α β : Φ) : cartan_int α β = 0 ↔ ⟪α.1, β.1⟫ = 0 := by
  simp only [cartan_int_def, ←@Int.cast_eq_zero ℝ, div_eq_zero_iff]
  constructor
  · rintro (h1 | h2)
    · rw [real_inner_comm, mul_eq_zero_iff_left (by norm_num)] at h1
      exact h1
    · rw [inner_self_eq_zero] at h2
      cases (RootSystem'.hsys α.1 α.2).1 h2
  · intro h0
    simp only [real_inner_comm, h0]
    norm_num

lemma cartan_int_eq_zero_iff_cartan_int_symm_eq_zero (α β : Φ) : cartan_int α β = 0 ↔ cartan_int β α = 0 := by
  simp only [cartan_int_eq_zero_iff_orthogonal, real_inner_comm]


/--
Lemma 2.1.6. (I)
Let `Φ` be a root system in `V`, with Weyl group `W`. If `σ ∈ GL(V)` leaves `Φ` invariant, then `σ * (sigma α) * σ⁻¹ = sigma (σ α)` for all `α ∈ Φ`.
-/
theorem sigma_conjugation (hrank : finrank ℝ V > 0) (σ : LinearMap.GeneralLinearGroup ℝ V) (hinvar : σ.toLinearEquiv '' Φ ⊆ Φ) (α : Φ) : σ * (sigma_gl α) * σ⁻¹ = (sigma_gl ⟨σ.toLinearEquiv α, (by apply hinvar; apply Set.mem_image_of_mem; apply Subtype.coe_prop : σ.toLinearEquiv α ∈ Φ)⟩) := by
  let lhs := (σ * (sigma_gl α) * σ⁻¹).toLinearEquiv
  have hsrop := (sigma_reflects_orthogonal_plane (α : V) (RootSystem'.hsys α.1 α.2).1)
  have hneg : lhs (σ.toLinearEquiv α.1) = -(σ.toLinearEquiv α.1) := by
    simp only [lhs, LinearMap.GeneralLinearGroup.coe_toLinearEquiv, Units.val_mul, End.mul_apply]
    nth_rw 3 [←End.mul_apply]
    simp only [sigma_gl, Units.inv_mul, End.one_apply, LinearMap.GeneralLinearGroup.coe_ofLinearEquiv,
    LinearEquiv.ofLinear_apply]
    rw [hsrop.2.2.2 α (by simp only [OrthogonalPlane, orthogonal_orthogonal, mem_span_singleton_self])]
    simp only [map_neg]
  let W := map σ.toLinearEquiv.toLinearMap (OrthogonalPlane (α : V))
  have hplane : finrank ℝ W = finrank ℝ V - 1 := by
    have := LinearEquiv.finrank_eq (LinearEquiv.submoduleMap σ.toLinearEquiv (OrthogonalPlane (α : V)))
    simp [W, ←this]
    exact hsrop.2.1
  have hfix : ∀ x ∈ W, lhs x = x := by
    intro x hx
    simp only [mem_map_equiv, W] at hx
    simp only [lhs, sigma_gl, LinearMap.GeneralLinearGroup.coe_toLinearEquiv, Units.val_mul, End.mul_apply,
    LinearMap.GeneralLinearGroup.coe_ofLinearEquiv, LinearEquiv.ofLinear_apply]
    have heq : σ.toLinearEquiv.symm = (↑(σ⁻¹) : V →ₗ[ℝ] V) := by rfl
    rw [←heq]
    simp only [LinearEquiv.coe_coe, hsrop.2.2.1 (σ.toLinearEquiv.symm x) hx]
    rw [←LinearEquiv.coe_coe, heq]
    simp only [← End.mul_apply, Units.mul_inv, End.one_apply]
  have hinvar' : (σ⁻¹).toLinearEquiv '' Φ ⊆ Φ := by
    have h_inj : Set.InjOn σ.toLinearEquiv Φ := by
      intro x hx y hy h
      exact σ.toLinearEquiv.injective h
    have h_mapsTo : Set.MapsTo σ (Φ : Set V) (Φ : Set V) := by
      simp_all only [Set.image_subset_iff, LinearMap.GeneralLinearGroup.coe_toLinearEquiv]
      exact hinvar
    have h_surj : Set.SurjOn σ (Φ : Set V) (Φ : Set V) := by
      intro x hx
      have : Fintype ↥Φ := Φ.fintypeCoeSort
      let f : ↥Φ → ↥Φ := fun x' => ⟨σ.toLinearEquiv x', h_mapsTo x'.2⟩
      have hinj : Function.Injective f := by
        intro a b h
        ext
        exact h_inj a.2 b.2 (Subtype.ext_iff.mp h)
      have hsurj : Function.Surjective f := Finite.injective_iff_surjective.mp hinj
      rcases hsurj ⟨x, hx⟩ with ⟨y, hy⟩
      exact ⟨y, y.2, Subtype.ext_iff.mp hy⟩
    rintro x ⟨y, hy, hyx⟩
    rcases h_surj hy with ⟨z, hz, hzy⟩
    have hzy' : σ⁻¹.toLinearEquiv y = z := by rw [←hzy]; simp only [ContinuousAddMonoidHom.coe_coe, LinearMap.GeneralLinearGroup.coe_toLinearEquiv, ← End.mul_apply,
    Units.inv_mul, End.one_apply]
    rw [hzy'] at hyx
    rw [hyx] at hz
    exact hz
  have hinvar'' : lhs '' Φ ⊆ Φ := by
    rintro x ⟨y, hy, hyx⟩
    rw [←hyx]
    simp only [LinearMap.GeneralLinearGroup.coe_toLinearEquiv, Units.val_mul, End.mul_apply, SetLike.mem_coe, lhs]
    have : σ⁻¹.toLinearEquiv y ∈ Φ := by -- aesop
      subst hyx
      simp_all only [gt_iff_lt, LinearMap.GeneralLinearGroup.coe_toLinearEquiv, Set.image_subset_iff, Units.val_mul,
        End.mul_apply, mem_map_equiv, SetLike.mem_coe, lhs, W]
      obtain ⟨val, property⟩ := α
      simp_all only
      apply hinvar'
      simp_all only [SetLike.mem_coe]
    have : (sigma_gl α).toLinearEquiv (σ⁻¹.toLinearEquiv y) ∈ Φ := by
      simp only [sigma_gl, LinearMap.GeneralLinearGroup.coe_toLinearEquiv, LinearMap.GeneralLinearGroup.coe_ofLinearEquiv,
    LinearEquiv.ofLinear_apply]
      apply (RootSystem'.hsys α.1 α.2).2
      apply Set.mem_image_of_mem
      exact this
    apply hinvar
    apply Set.mem_image_of_mem
    exact this
  have := set_invariant_plane_fixed_vector_neg_map_reflection' (RootSystem'.hspan) RootSystem'.hsys (by omega) hinvar'' hfix (by apply hinvar; apply Set.mem_image_of_mem; exact α.2) hneg
  simp only [LinearMap.GeneralLinearGroup.coe_toLinearEquiv, lhs] at this
  simp only [sigma_gl, LinearMap.GeneralLinearGroup.coe_toLinearEquiv, ← this]
  simp_all only [gt_iff_lt, LinearMap.GeneralLinearGroup.coe_toLinearEquiv, Units.val_mul, End.mul_apply, mem_map_equiv,
      Set.image_subset_iff, lhs, W]
  obtain ⟨val, property⟩ := α
  simp_all only
  rfl

/--
Lemma 2.1.6. (II)
(Same conditions as above)
`2 * ⟪β,α⟫/⟪α,α⟫ = 2 * ⟪σ(β),σ(α)⟫/⟪σ(α),σ(α)⟫`
-/
theorem similar_of_root_system_invariant (hrank : finrank ℝ V > 0) (σ : LinearMap.GeneralLinearGroup ℝ V) (hinvar : σ.toLinearEquiv '' Φ ⊆ Φ) (α β : Φ) : 2 * ⟪β.1, α.1⟫ / ⟪α.1, α.1⟫ = 2 * ⟪σ.1 β.1, σ.1 α⟫ / ⟪σ.1 α.1, σ.1 α.1⟫ := by
  have heq : (σ.toLinearEquiv * sigma α.1) β = ((sigma (σ.toLinearEquiv α.1)) * σ.1) β := by
    have h1 := sigma_conjugation hrank σ hinvar α
    have h2 := congr_arg (fun x ↦ (x * σ).toLinearEquiv) h1
    simp only [LinearMap.GeneralLinearGroup.coe_toLinearEquiv] at h1
    simp only [inv_mul_cancel_right, LinearMap.GeneralLinearGroup.coe_toLinearEquiv] at h2
    have h3 : (σ * sigma_gl α).toLinearEquiv = σ.toLinearEquiv * (sigma (α : V)) := by
      simp only [sigma_gl]
      -- aesop
      simp_all only [gt_iff_lt]
      obtain ⟨val, property⟩ := α
      obtain ⟨val_1, property_1⟩ := β
      simp_all only
      rfl
    simp only [← h3, LinearEquiv.coe_coe]
    rw [h2]
    simp only [sigma_gl, LinearMap.GeneralLinearGroup.coe_toLinearEquiv, Units.val_mul, End.mul_apply,
    LinearMap.GeneralLinearGroup.coe_ofLinearEquiv, LinearEquiv.ofLinear_apply]
  simp only [sigma, End.mul_apply, LinearMap.sub_apply, LinearMap.id_coe, id_eq, LinearMap.smul_apply,
    LinearMap.coe_smulRight, ContinuousLinearMap.coe_coe, coe_innerSL_apply, LinearEquiv.coe_coe,
    LinearMap.GeneralLinearGroup.coe_toLinearEquiv, map_sub, map_smul, sub_right_inj] at heq
  have hσα0 : σ.toLinearEquiv α ≠ 0 := by
    intro h0
    have : σ⁻¹.toLinearEquiv (σ.toLinearEquiv α.1) = 0 := by rw [h0]; apply LinearEquiv.map_zero
    simp only [LinearMap.GeneralLinearGroup.coe_toLinearEquiv, ← End.mul_apply, Units.inv_mul, End.one_apply] at this
    exact (RootSystem'.hsys α.1 α.2).1 this
  simp only [←mul_smul] at heq
  rw [←sub_eq_zero, ←sub_smul, smul_eq_zero_iff_left, sub_eq_zero] at heq
  · simp only [real_inner_comm, inner_self_eq_norm_sq_to_K, Real.ringHom_apply]
    field_simp
    field_simp at heq
    exact heq
  · exact hσα0

/--
Lemma 2.1.7. (I)
Let `α` and `β` be a pair of roots in `Φ`. The cosine of the angle between `α` and `β` is given by `‖α‖ * ‖β‖ * (cos θ) = ⟪α,β⟫`. We thus have `2 * ⟪α,β⟫/⟪β,β⟫ * 2 * ⟪β,α⟫/⟪α,α⟫ = 4 * (cos θ) ^ 2`
-/
theorem cartan_int_mul_eq_four_cos_angle_square (α β : Φ) : (cartan_int β α) * (cartan_int α β) = 4 * (Real.cos (InnerProductGeometry.angle α.1 β.1)) ^ 2 := by
  simp only [cartan_int_def, inner_self_eq_norm_sq_to_K, real_inner_comm, InnerProductGeometry.cos_angle]
  field_simp
  norm_num
  field_simp

def cartan_int_pairs : Finset (ℤ × ℤ) :=
  {(0, 0), (1, 1), (-1, -1), (1, 2), (-1, -2), (1, 3), (-1, -3)}

/--
Lemma 2.1.7. (II)
Let `α` and `β` be a (linear independent) pair of roots in `Φ`.
We only have the following possibilities for `(2 * ⟪α, β⟫ / ⟪β, β⟫, 2 * ⟪β, α⟫ / ⟪α, α⟫)`:
`(0, 0), (1, 1), (-1, -1), (1, 2), (-1, -2), (1, 3), (-1, -3)`
-/
theorem cartan_int_pair_classification (α β : Φ) (hlinindep : LinearIndependent ℝ ![α.1, β.1]) (hlen : ‖α.1‖ ≤ ‖β.1‖) : (cartan_int β α, cartan_int α β) ∈ cartan_int_pairs := by
  set n := (cartan_int β α) * (cartan_int α β) with hnn
  symm at hnn
  have hlen' : |cartan_int β α| ≤ |cartan_int α β| := by
    simp only [←@Int.cast_le ℝ, @Int.cast_abs ℝ, cartan_int_def, abs_div, real_inner_comm]
    apply div_le_div_of_nonneg_left
    · apply abs_nonneg
    · rw [abs_pos, inner_self_ne_zero]
      exact (RootSystem'.hsys α.1 α.2).1
    · simp only [inner_self_eq_norm_sq_to_K, Real.ringHom_apply, abs_pow, abs_norm]
      refine (@sq_le_sq₀ ℝ _ _ _ _ _ _ ?_ ?_).mpr hlen
      · apply norm_nonneg
      · apply norm_nonneg
  have h04 : n ∈ Set.Icc 0 4 := by
    simp only [n, Set.mem_Icc, ←@Int.cast_le ℝ, Int.cast_mul, cartan_int_mul_eq_four_cos_angle_square]
    simp only [Int.cast_zero, Int.cast_ofNat, Nat.ofNat_pos, mul_nonneg_iff_of_pos_left,
    mul_le_iff_le_one_right, sq_le_one_iff_abs_le_one]
    constructor
    · nlinarith
    · apply Real.abs_cos_le_one
  rcases h04
  interval_cases n
  · rw [mul_eq_zero] at hnn
    rcases hnn with h1 | h2
    · rw [h1, (cartan_int_eq_zero_iff_cartan_int_symm_eq_zero β α).mp h1]; decide
    · rw [(cartan_int_eq_zero_iff_cartan_int_symm_eq_zero α β).mp h2, h2]; decide
  · rw [Int.mul_eq_one_iff_eq_one_or_neg_one] at hnn
    rcases hnn with ⟨h1,h2⟩ | ⟨h3,h4⟩
    · rw [h1,h2]; decide
    · rw [h3,h4]; decide
  · rcases prime_mul_iff.mp (by rw [hnn]; exact Int.prime_two) with ⟨h1,h2⟩|⟨h3,h4⟩
    · rw [Int.isUnit_iff_abs_eq] at h2
      rw [h2] at hlen'
      rw [Int.prime_iff_natAbs_prime] at h1
      apply Nat.Prime.two_le at h1
      simp only [← @Nat.cast_le ℤ, Nat.cast_ofNat, Nat.cast_natAbs, Int.cast_abs, Int.cast_eq] at h1
      linarith
    · rcases (Int.isUnit_iff.mp h3) with h31 | h32
      · rw [h31, one_mul] at hnn; rw [h31, hnn]; decide
      · rw [h32, neg_mul, neg_eq_iff_eq_neg, one_mul] at hnn; rw [h32, hnn]; decide
  · rcases prime_mul_iff.mp (by rw [hnn]; exact Int.prime_three) with ⟨h1,h2⟩|⟨h3,h4⟩
    · rw [Int.isUnit_iff_abs_eq] at h2
      rw [h2] at hlen'
      rw [Int.prime_iff_natAbs_prime] at h1
      apply Nat.Prime.two_le at h1
      simp only [← @Nat.cast_le ℤ, Nat.cast_ofNat, Nat.cast_natAbs, Int.cast_abs, Int.cast_eq] at h1
      linarith
    · rcases (Int.isUnit_iff.mp h3) with h31 | h32
      · rw [h31, one_mul] at hnn; rw [h31, hnn]; decide
      · rw [h32, neg_mul, neg_eq_iff_eq_neg, one_mul] at hnn; rw [h32, hnn]; decide
  · exfalso
    simp only [←@Int.cast_inj ℝ, Int.cast_mul, cartan_int_def, real_inner_comm, real_inner_self_eq_norm_sq] at hnn
    have h1 : |⟪α.1, β.1⟫ / (‖α.1‖ * ‖β.1‖)| = 1 := by
      field_simp at hnn
      norm_num at hnn
      rw [←mul_div, mul_right_eq_self₀] at hnn
      norm_num at hnn
      rw [←abs_one, abs_eq_iff_mul_self_eq]
      field_simp
      rw [mul_comm]
      exact hnn
    rw [abs_real_inner_div_norm_mul_norm_eq_one_iff] at h1
    rcases h1 with ⟨_, r, _, h2⟩
    rw [LinearIndependent.pair_iff'] at hlinindep
    · exact hlinindep r h2.symm
    · assumption

lemma root_sub_mem_of_inner_pos' (α β : Φ) (hlinindep : LinearIndependent ℝ ![α.1, β.1]) (hlen : ‖α.1‖ ≤ ‖β.1‖) (hpos : 0 < ⟪α.1, β.1⟫) : α.1 - β.1 ∈ Φ := by
  have hpos' : 0 < 2 * ⟪α.1, β.1⟫ / ⟪β.1, β.1⟫ := by
    refine div_pos (mul_pos ?_ ?_) ?_
    · norm_num
    · exact hpos
    · rw [real_inner_self_pos]
      exact (RootSystem'.hsys β.1 β.2).1
  have horig : (cartan_int β α, cartan_int α β) ∈ cartan_int_pairs := cartan_int_pair_classification α β hlinindep hlen
  have hh (h1 : 2 * ⟪α.1, β.1⟫ / ⟪β.1, β.1⟫ = 1) : α.1 - β.1 ∈ Φ := by
    simp at h1
    have : α.1 - β.1 = sigma β.1 α.1 := by
      simp [sigma, smul_smul]
      have : 2 / ‖β.1‖ ^ 2 * ⟪β.1, α.1⟫ = 1 := by
        field_simp
        rw [real_inner_comm]
        exact h1
      rw [this, one_smul]
    rw [this]
    apply (RootSystem'.hsys β.1 β.2).2
    apply Set.mem_image_of_mem
    exact α.2
  revert horig
  generalize hcip : (cartan_int β α, cartan_int α β) = cip
  intro hnew
  fin_cases hnew
  all_goals simp only [Prod.mk_inj, ←@Int.cast_inj ℝ, cartan_int_def, real_inner_comm, Int.cast_one] at hcip
  · simp at hcip
    exfalso
    rcases hcip.1 with h1 | h2
    · rw [h1] at hpos
      norm_num at hpos
    · rw [h2] at hpos
      aesop
  · exact hh hcip.1
  · linarith
  · exact hh hcip.1
  · linarith
  · exact hh hcip.1
  · linarith

/--
Lemma 2.1.8. (I)
Let `α` and `β` be non-proportional roots. If `⟪α, β⟫ > 0`, then `α - β` is a root.
-/
theorem root_sub_mem_of_inner_pos (α β : Φ) (hlinindep : LinearIndependent ℝ ![α.1, β.1])(hpos : 0 < ⟪α.1, β.1⟫) : α.1 - β.1 ∈ Φ := by
  rcases (le_total ‖α.1‖ ‖β.1‖) with h1 | h2
  · exact root_sub_mem_of_inner_pos' α β hlinindep h1 hpos
  · have : β.1 - α.1 ∈ Φ := by
      refine root_sub_mem_of_inner_pos' β α ?_ h2 ?_
      · exact LinearIndependent.pair_symm_iff.mp hlinindep
      · rw [real_inner_comm]; exact hpos
    have := root_neg_mem ⟨β.1 - α.1, this⟩
    simp_all only [neg_sub]


/--
Lemma 2.1.8. (II)
Let `α` and `β` be non-proportional roots. If `⟪α, β⟫ < 0`, then `α + β` is a root.
-/
theorem root_add_mem_of_inner_neg (α β : Φ) (hlinindep : LinearIndependent ℝ ![α.1, β.1]) (hneg : ⟪α.1, β.1⟫ < 0) : α.1 + β.1 ∈ Φ := by
  have : α.1 - (-β.1) ∈ Φ := by
    apply root_sub_mem_of_inner_pos α ⟨-β.1,root_neg_mem β⟩
    · simpa only [LinearIndependent.pair_neg_right_iff]
    · simpa only [inner_neg_right, Left.neg_pos_iff]
  simp only [sub_neg_eq_add] at this
  exact this

-- end wzt
-- start ldy

def root_strings (α β : Φ) : Set V := {γ : V | ∃ j : ℤ, γ = β.1 + j • α.1 ∧ γ ∈ Φ}

/--
Lemma 2.1.9.
Let the set of roots `β` + j `α`, j ∈ ℤ be called the root string through β.
Then the length of such root strings is less than or equal to 4.
-/
theorem root_strings_le_four (α β : Φ) : (Cardinal.mk (root_strings α β) ≤ 4) := by
  by_cases hlin : LinearIndependent ℝ ![α.1, β.1]
  · have hrefcalc {q : ℝ} : sigma α.1 (β.1 + q • α.1)
        = β.1 - (q + 2 • ⟪β.1, α.1⟫ / ⟪α.1, α.1⟫) • α.1 := by
      rw [sigma]
      simp only [LinearMap.sub_apply, LinearMap.id_coe, id_eq, LinearMap.smul_apply,
        LinearMap.coe_smulRight, ContinuousLinearMap.coe_coe, coe_innerSL_apply, nsmul_eq_mul,
        Nat.cast_ofNat, inner_self_eq_norm_sq_to_K, Real.ringHom_apply]
      rw [inner_add_right, add_smul, smul_add, add_smul,
        ←smul_eq_mul, inner_smul_right, ←smul_eq_mul, inner_self_eq_norm_sq_to_K]
      have : ‖α.1‖^2 ≠ 0 := by simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
        pow_eq_zero_iff, norm_eq_zero, (RootSystem'.hsys α.1 α.2).left]
      calc β.1 + q • α.1 - ((2 / ‖α.1‖ ^ 2) • ⟪α.1, β.1⟫ • α.1
          + (2 / ‖α.1‖ ^ 2) • (q • ‖α.1‖ ^ 2) • α.1)
        _ = β.1 + q • α.1 - (2 / ‖α.1‖ ^ 2) • ⟪α.1, β.1⟫ • α.1
          - (((2 / ‖α.1‖ ^ 2) • q) • ‖α.1‖ ^ 2) • α.1 := by rw [sub_sub, smul_assoc,
            smul_assoc, smul_assoc]
        _ = β.1 + q • α.1 - (2 / ‖α.1‖ ^ 2) • ⟪α.1, β.1⟫ • α.1
          - ((2 / ‖α.1‖ ^ 2) * q * ‖α.1‖ ^ 2) • α.1 := by simp only [smul_eq_mul]
        _ = β.1 + q • α.1 - (2 / ‖α.1‖ ^ 2) • ⟪α.1, β.1⟫ • α.1
          - (‖α.1‖ ^ 2 / ‖α.1‖ ^ 2 * 2 * q) • α.1 := by ring_nf
        _ = β.1 + q • α.1 - (2 / ‖α.1‖ ^ 2) • ⟪α.1, β.1⟫ • α.1
          - (1 * 2 * q) • α.1 := by rw [div_self this]
        _ = β.1 + q • α.1 - (2 / ‖α.1‖ ^ 2) • ⟪α.1, β.1⟫ • α.1
          - (2 * q) • α.1 := by simp only [one_mul]
        _ = β.1 + (q • α.1 - (2 * q) • α.1) - (2 / ‖α.1‖ ^ 2) • ⟪α.1, β.1⟫ • α.1 := by abel
        _ = β.1 + (1 * q - 2 * q) • α.1
          - (2 / ‖α.1‖ ^ 2) • ⟪α.1, β.1⟫ • α.1 := by rw [sub_smul, one_mul]
        _ = β.1 + ((1 - 2) * q) • α.1 - (2 / ‖α.1‖ ^ 2) • ⟪α.1, β.1⟫ • α.1 := by rw [←sub_mul]
        _ = β.1 + (-1 * q) • α.1 - (2 / ‖α.1‖ ^ 2) • ⟪α.1, β.1⟫ • α.1 := by norm_num
        _ = β.1 - q • α.1 - (2 / ‖α.1‖ ^ 2) • ⟪α.1, β.1⟫ • α.1 := by
              rw [neg_mul, one_mul, neg_smul, ←sub_eq_add_neg]
        _ = β.1 - q • α.1 - ((2 / ‖α.1‖ ^ 2) • ⟪α.1, β.1⟫) • α.1 := by rw [smul_assoc]
        _ = β.1 - q • α.1 - ((2 / ‖α.1‖ ^ 2) * ⟪α.1, β.1⟫) • α.1 := by rw [smul_eq_mul]
        _ = β.1 - q • α.1 - (2 • ⟪α.1, β.1⟫ / ‖α.1‖ ^ 2) • α.1 := by ring_nf
        _ = β.1 - (q • α.1 + (2 • ⟪β.1, α.1⟫ / ‖α.1‖ ^ 2) • α.1) := by rw [sub_sub, real_inner_comm]
      simp_all only [nsmul_eq_mul, Nat.cast_ofNat, smul_eq_mul]
    have hfin : Finite {j : ℤ | β.1 + j • α.1 ∈ Φ} := by
      let f := fun (j : ℤ) ↦ β.1 + j • α.1
      change Finite (f ⁻¹' Φ)
      have {Ω : Set ℤ} : Set.InjOn f Ω := by
        intro x1 _ x2 _ hf
        subst f
        simp only [add_right_inj] at hf
        have : (((x1 - x2) : ℤ) : ℝ) • α.1 = 0 := by
          rw [Int.cast_smul_eq_zsmul, sub_smul, hf, sub_self]
        have := (smul_eq_zero_iff_left (RootSystem'.hsys α.1 α.2).left).mp this
        have := Int.cast_eq_zero.mp this
        omega
      apply Set.Finite.preimage this (Finset.finite_toSet Φ)
    let string_coes := Set.Finite.toFinset hfin
    have hnonemp : string_coes.Nonempty := by
      use 0
      subst string_coes
      simp only [Set.Finite.mem_toFinset, Set.mem_setOf_eq, zero_smul, add_zero, SetLike.coe_mem]
    let maxx := Finset.max' string_coes hnonemp
    let minn := Finset.min' string_coes hnonemp
    have : minn = -(maxx + 2 • ⟪β.1, α.1⟫ / ⟪α.1, α.1⟫) := by
      obtain ⟨n, hn⟩ := RootSystem'.hcrystal α.1 α.2 β.1 β.2
      let rhs := -(maxx + n)
      have hrhsz : -(maxx + 2 • ⟪β.1, α.1⟫ / ⟪α.1, α.1⟫) = rhs := by
        subst rhs
        simp only [nsmul_eq_mul, Nat.cast_ofNat,
          neg_add_rev, Int.cast_add, Int.cast_neg, add_left_inj, neg_inj]
        rw [←hn]
      have htrans {m : ℤ} : m ∈ string_coes → -(m + n) ∈ string_coes := by
        intro hm
        have h0 := (RootSystem'.hsys α.1 α.2).right
        have h1 : β.1 + m • α.1 ∈ Φ := by
          have : m ∈ SetLike.coe string_coes := by exact hm
          subst string_coes
          simp only [Set.Finite.coe_toFinset, Set.mem_setOf_eq] at this
          exact this
        have h2 : sigma α.1 (β.1 + m • α.1) ∈ (sigma α.1)'' Φ := by
          simp only [Set.mem_image, SetLike.mem_coe]
          use β.1 + m • α.1
        rw [←Int.cast_smul_eq_zsmul ℝ, hrefcalc (q := m)] at h2
        have h3 := Set.mem_of_subset_of_mem h0 h2
        subst rhs string_coes
        simp only [neg_add_rev, Set.Finite.mem_toFinset, Set.mem_setOf_eq]
        rw [←Int.cast_smul_eq_zsmul ℝ, Int.cast_add, Int.cast_neg, Int.cast_neg, ←hn]
        have := by
          calc β.1 + (-(2 * ⟪β.1, α.1⟫ / ⟪α.1, α.1⟫) + -(m : ℝ)) • α.1
            _ = β.1 + (-(2 * ⟪β.1, α.1⟫ / ⟪α.1, α.1⟫) • α.1 + -(m : ℝ) • α.1) := by rw [add_smul]
            _ = β.1 + (-(2 * ⟪β.1, α.1⟫ / ⟪α.1, α.1⟫) • α.1 + -((m : ℝ) • α.1)) := by
              nth_rw 2 [neg_smul]
            _ = β.1 + (-(2 * ⟪β.1, α.1⟫ / ⟪α.1, α.1⟫) • α.1 - (m : ℝ) • α.1) := by
              rw [sub_eq_add_neg]
            _ = β.1 + (-(2 • ⟪β.1, α.1⟫ / ⟪α.1, α.1⟫) • α.1 - (m : ℝ) • α.1) := by
              simp only [neg_smul, nsmul_eq_mul, Nat.cast_ofNat]
            _ = β.1 - (-(-(2 • ⟪β.1, α.1⟫ / ⟪α.1, α.1⟫) • α.1 - (m : ℝ) • α.1)) :=
              by rw [sub_neg_eq_add]
            _ = β.1 - ((m : ℝ) • α.1 - -(2 • ⟪β.1, α.1⟫ / ⟪α.1, α.1⟫) • α.1) := by rw [neg_sub]
            _ = β.1 - ((m : ℝ) • α.1 - -((2 • ⟪β.1, α.1⟫ / ⟪α.1, α.1⟫) • α.1)) := by
              rw [neg_smul]
            _ = β.1 - ((m : ℝ) • α.1 + (2 • ⟪β.1, α.1⟫ / ⟪α.1, α.1⟫) • α.1) := by
              rw [sub_neg_eq_add]
            _ = β.1 - ((m : ℝ) + 2 • ⟪β.1, α.1⟫ / ⟪α.1, α.1⟫) • α.1 := by rw [add_smul]
        rw [this]
        exact h3
      have hin : rhs ∈ string_coes :=
        htrans (((Finset.max'_eq_iff _ hnonemp maxx).mp (by rfl)).left)
      have hneq : ∀ k ∈ string_coes, rhs ≤ k := by
        intro k hk
        subst rhs
        have := htrans hk
        have : -(k + n) ≤ maxx := by
          exact ((Finset.max'_eq_iff string_coes hnonemp (a := maxx)).mp (by rfl)).right
            (-(k + n)) this
        omega
      have : minn = rhs := by
        subst minn
        rw [(Finset.min'_eq_iff string_coes hnonemp rhs).mpr]
        constructor
        · exact hin
        · exact hneq
      rw [hrhsz]
      simp only [Int.cast_inj]
      exact this
    have hlen' : minn = -(maxx + cartan_int α β) := by
      have : (minn : ℝ) = -((maxx : ℝ) + (cartan_int α β : ℝ)) := by
        rw [cartan_int_def]
        simp only [inner_self_eq_norm_sq_to_K, Real.ringHom_apply, neg_add_rev]
        simp only [nsmul_eq_mul, Nat.cast_ofNat, inner_self_eq_norm_sq_to_K, Real.ringHom_apply,
          neg_add_rev] at this
        exact this
      rw [←Int.cast_add, ←Int.cast_neg, Int.cast_inj] at this
      exact this
    have hcarle3 {α β : Φ} (hlin : LinearIndependent ℝ ![α.1, β.1]) :
        cartan_int α β ≤ 3 ∧ cartan_int α β ≥ -3 := by
      by_cases hlen : ‖α.1‖ ≤ ‖β.1‖
      · have := cartan_int_pair_classification α β hlin hlen
        simp only [cartan_int_pairs, Int.reduceNeg, Finset.mem_insert, Prod.mk.injEq,
          Finset.mem_singleton] at this
        rcases this with h0 | h1 | h2 | h3 | h4 | h5 | h6
        · rw [h0.right]
          constructor
          · linarith
          · linarith
        · rw [h1.right]
          constructor
          · linarith
          · linarith
        · rw [h2.right]
          constructor
          · linarith
          · linarith
        · rw [h3.right]
          constructor
          · linarith
          · linarith
        · rw [h4.right]
          constructor
          · linarith
          · linarith
        · rw [h5.right]
          constructor
          · linarith
          · linarith
        · rw [h6.right]
          constructor
          · linarith
          · linarith
      · have hlen : ‖β.1‖ ≤ ‖α.1‖ := by
          linarith
        have hlin : LinearIndependent ℝ ![β.1, α.1] := by
          rw [Fintype.linearIndependent_iff]
          rw [Fintype.linearIndependent_iff] at hlin
          intro x hx
          simp only [Nat.succ_eq_add_one, Nat.reduceAdd, Fin.sum_univ_two, Fin.isValue,
            Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at hx
          have : ∑ i, ![x 1, x 0] i • ![α.1, β.1] i = 0 := by
            simp only [Nat.succ_eq_add_one, Nat.reduceAdd, Fin.isValue, Fin.sum_univ_two,
              Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
            rw [←hx]
            abel
          have := hlin ![x 1, x 0] this
          simp_all only [Nat.succ_eq_add_one, Nat.reduceAdd, Fin.sum_univ_two, Fin.isValue,
            Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, Fin.forall_fin_two,
            map_add, map_smul, nsmul_eq_mul, Nat.cast_ofNat, inner_self_eq_norm_sq_to_K,
            Real.ringHom_apply, neg_add_rev, Int.cast_add, Int.cast_neg, add_left_inj, neg_inj,
            not_le, zero_smul, Finset.sum_const_zero, add_zero, and_self]
        have := cartan_int_pair_classification β α hlin hlen
        simp only [cartan_int_pairs, Int.reduceNeg, Finset.mem_insert, Prod.mk.injEq,
          Finset.mem_singleton] at this
        rcases this with h0 | h1 | h2 | h3 | h4 | h5 | h6
        · rw [h0.left]
          constructor
          · linarith
          · linarith
        · rw [h1.left]
          constructor
          · linarith
          · linarith
        · rw [h2.left]
          constructor
          · linarith
          · linarith
        · rw [h3.left]
          constructor
          · linarith
          · linarith
        · rw [h4.left]
          constructor
          · linarith
          · linarith
        · rw [h5.left]
          constructor
          · linarith
          · linarith
        · rw [h6.left]
          constructor
          · linarith
          · linarith
    have hlin' {j : ℤ} : LinearIndependent ℝ ![α.1, β.1 + j • α.1] := by
      rw [Fintype.linearIndependent_iff]
      rw [Fintype.linearIndependent_iff] at hlin
      intro x hx
      simp only [Nat.succ_eq_add_one, Nat.reduceAdd, Fin.sum_univ_two, Fin.isValue,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, smul_add] at hx
      have : ∑ i, ![x 0 + x 1 • j, x 1] i • ![α.1, β.1] i = 0 := by
        simp only [Nat.succ_eq_add_one, Nat.reduceAdd, Fin.isValue, smul_eq_mul, Fin.sum_univ_two,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
        rw [←hx, ←smul_eq_mul, add_smul, smul_assoc, Int.cast_smul_eq_zsmul]
        abel_nf
      have := hlin ![x 0 + x 1 • j, x 1] this
      simp only [Nat.succ_eq_add_one, Nat.reduceAdd, Fin.isValue, smul_eq_mul, Fin.forall_fin_two,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at this
      simp only [Nat.succ_eq_add_one, Nat.reduceAdd, Fin.forall_fin_two, Fin.isValue]
      constructor
      · have res := this.left
        rw [this.right] at res
        simp only [Fin.isValue, zero_mul, add_zero] at res
        exact res
      · exact this.right
    have hcar {j : ℤ} (h : β.1 + j • α.1 ∈ Φ) :
        cartan_int α ⟨β.1 + j • α.1, h⟩ = cartan_int α β + 2 * j := by
      have : (cartan_int α ⟨β.1 + j • α.1, h⟩ : ℝ) = (cartan_int α β + 2 * j : ℝ) := by
        rw [cartan_int_def, cartan_int_def]
        simp only
        rw [inner_add_left, ←Int.cast_smul_eq_zsmul ℝ,
          real_inner_smul_left, mul_add, add_div, add_right_inj]
        have : ⟪α.1, α.1⟫ ≠ 0 := by
          simp only [inner_self_eq_norm_sq_to_K, Real.ringHom_apply, ne_eq, OfNat.ofNat_ne_zero,
            not_false_eq_true, pow_eq_zero_iff, norm_eq_zero, (RootSystem'.hsys α.1 α.2).left]
        rw [←mul_div, ←mul_div, div_self this]
        ring_nf
      have tmp : (2 * j : ℝ) = (2 * j : ℤ) := by
        simp only [Int.cast_mul, Int.cast_ofNat]
      rw [tmp, ←Int.cast_add, Int.cast_inj] at this
      exact this
    have : β.1 + maxx • α.1 ∈ Φ := by
      have := ((Finset.max'_eq_iff _ hnonemp maxx).mp (by rfl)).left
      subst string_coes
      simp only [Set.Finite.mem_toFinset, Set.mem_setOf_eq] at this
      exact this
    have hmax := hcarle3 (β := ⟨β.1 + maxx • α.1, this⟩) hlin'
    have := hcar this
    rw [this] at hmax
    let hmax := hmax.left
    have : β.1 + minn • α.1 ∈ Φ := by
      have := ((Finset.min'_eq_iff _ hnonemp minn).mp (by rfl)).left
      subst string_coes
      simp only [Set.Finite.mem_toFinset, Set.mem_setOf_eq] at this
      exact this
    have hmin := hcarle3 (β := ⟨β.1 + minn • α.1, this⟩) hlin'
    have := hcar this
    rw [this] at hmin
    let hmin := hmin.right
    have hlen : maxx - minn ≤ 3 := by linarith
    let f := fun (j : ℤ) ↦ β.1 + j • α.1
    have hmap : root_strings α β = f '' string_coes := by
      rw [root_strings]
      subst string_coes f
      simp only [exists_and_right, Set.Finite.coe_toFinset]
      apply Set.ext_iff.mpr
      intro x
      constructor
      · intro h0
        simp only [Set.mem_setOf_eq] at h0
        obtain ⟨⟨j, hj⟩, hx⟩ := h0
        simp only [Set.mem_image, Set.mem_setOf_eq]
        use j
        constructor
        · rw [hj] at hx
          exact hx
        · exact hj.symm
      · intro h0
        simp only [Set.mem_image, Set.mem_setOf_eq] at h0
        obtain ⟨j, ⟨hj, hx⟩⟩ := h0
        simp only [Set.mem_setOf_eq]
        constructor
        · use j
          exact hx.symm
        · rw [hx] at hj
          exact hj
    have : SetLike.coe string_coes ⊆ Finset.Icc minn maxx := by
      intro x hx
      simp only [Finset.coe_Icc, Set.mem_Icc]
      constructor
      · exact ((Finset.min'_eq_iff _ hnonemp minn).mp (by rfl)).right x hx
      · exact ((Finset.max'_eq_iff _ hnonemp maxx).mp (by rfl)).right x hx
    have res := le_trans (Set.ncard_image_le (f := f) (s := string_coes))
      (Set.ncard_le_ncard this (Finset.finite_toSet (Finset.Icc minn maxx)))
    rw [←hmap] at res
    nth_rw 2 [Set.ncard_eq_toFinset_card'] at res
    simp only [Finset.coe_Icc, Set.toFinset_Icc, Int.card_Icc] at res
    have : maxx ≥ minn := ((Finset.min'_eq_iff _ hnonemp minn).mp (by rfl)).right
      maxx ((Finset.max'_eq_iff _ hnonemp maxx).mp (by rfl)).left
    have : maxx + 1 - minn ≥ 0 := by linarith
    have : (maxx + 1 - minn).toNat = maxx + 1 - minn := by
      simp_all only [Int.ofNat_toNat, sup_of_le_left]
    zify at res
    rw [this] at res
    have res : (root_strings α β).ncard ≤ 4 := by linarith
    have : Finite (root_strings α β) := by
      rw [hmap]
      exact Finite.Set.finite_image string_coes f
    have := Set.cast_ncard this
    rw [←this]
    simp only [Nat.cast_le_ofNat]
    exact res
  · have {j : ℤ} : (β.1 + j • α.1 ∈ Φ) → (β.1 + j • α.1 = α.1 ∨ β.1 + j • α.1 = -α.1) := by
      have : ¬LinearIndependent ℝ ![α.1, β.1 + j • α.1] := by
        rw [Fintype.linearIndependent_iff, not_forall]
        rw [Fintype.linearIndependent_iff, not_forall] at hlin
        obtain ⟨x, hx⟩ := hlin
        use Finsupp.equivFunOnFinite.symm ![x 0 - x 1 • j, x 1]
        rw [Classical.not_imp, not_forall]
        rw [Classical.not_imp, not_forall] at hx
        rw [Finsupp.equivFunOnFinite]
        simp only [Set.Finite.toFinset_setOf,
          Fin.isValue, smul_eq_mul, Equiv.coe_fn_symm_mk, Finsupp.coe_mk, Fin.sum_univ_two,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, smul_add,
          Fin.exists_fin_two]
        constructor
        · case left =>
          have := hx.left
          simp only [Fin.sum_univ_two, Fin.isValue,
            Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at this
          apply add_eq_zero_iff_eq_neg.mp at this
          rw [sub_smul, ←smul_eq_mul, smul_assoc, Int.cast_smul_eq_zsmul, this]
          simp only [Fin.isValue, sub_add_add_cancel, neg_add_cancel]
        · case right =>
          have := hx.right
          simp only [Nat.succ_eq_add_one, Nat.reduceAdd, Fin.exists_fin_two, Fin.isValue] at this
          obtain h0 | h1 := this
          · by_cases h1 : x 1 = 0
            · case pos =>
              simp_all only [Fin.sum_univ_two, Fin.isValue, Matrix.cons_val_zero,
                Matrix.cons_val_one, Matrix.cons_val_fin_one,
                not_false_eq_true, Fin.exists_fin_two, not_true_eq_false,
                zero_mul, sub_zero]
            · case neg =>
              right
              exact h1
          · right
            exact h1
      intro h2
      apply RootSystem'.hred α.1 α.2 (β.1 + j • α.1) h2 at this
      obtain hl | hr := this
      · left
        exact hl.symm
      · right
        nth_rw 2 [hr]
        rw [neg_neg]
    have : root_strings α β ⊆ {α.1, -α.1} := by
      rw [root_strings]
      intro γ hγ
      simp only [exists_and_right, Set.mem_setOf_eq] at hγ
      obtain ⟨⟨x, h0⟩, h1⟩ := hγ
      rw [h0] at h1
      apply this at h1
      rw [←h0] at h1
      simp_all only [Set.mem_insert_iff, Set.mem_singleton_iff]
    calc Cardinal.mk (root_strings α β)
      _ ≤ Cardinal.mk ({α.1, -α.1} : Set V) := Cardinal.mk_le_mk_of_subset this
      _ ≤ Cardinal.mk ({-α.1} : Set V) + 1 := Cardinal.mk_insert_le
      _ = 1 + 1 := by rw [Cardinal.mk_singleton]
      _ ≤ 4 := by norm_num




private lemma sigma_apply_fin2 {a b c d : ℝ} : (sigma !₂[a, b]) !₂[c, d] =
    !₂[c - 2 * a * (a * c + b * d) / (a ^ 2 + b ^ 2), d - 2 * b * (a * c + b * d) / (a ^ 2 + b ^ 2)] := by
  simp only [sigma, LinearMap.sub_apply, LinearMap.id_coe, id_eq, LinearMap.smul_apply,
    LinearMap.coe_smulRight, ContinuousLinearMap.coe_coe, coe_innerSL_apply]
  have h0 : ‖!₂[a, b]‖ ^ 2 = a^2 + b^2 := by
    rw [InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℝ), PiLp.inner_apply]
    simp only [inner_self_eq_norm_sq_to_K, Real.norm_eq_abs, Real.ringHom_apply, sq_abs,
      Fin.sum_univ_two, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, RCLike.re_to_real]
  have h1 : ⟪!₂[a, b], !₂[c, d]⟫ = a * c + b * d := by
    simp only [PiLp.inner_apply, RCLike.inner_apply, Real.ringHom_apply, Fin.sum_univ_two,
      Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    ring
  have h2 {e : ℝ} : e • !₂[a, b] = !₂[e * a, e * b] := by
    ext i
    fin_cases i
    · simp only [Fin.zero_eta, Fin.isValue, PiLp.smul_apply, Matrix.cons_val_zero, smul_eq_mul]
    · simp only [Fin.mk_one, Fin.isValue, PiLp.smul_apply, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, smul_eq_mul]
  have h3 {e f : ℝ} : !₂[c, d] - !₂[e, f] = !₂[c - e, d - f] := by
    ext i
    fin_cases i
    · simp only [Fin.zero_eta, Fin.isValue, PiLp.sub_apply, Matrix.cons_val_zero]
    · simp only [Fin.mk_one, Fin.isValue, PiLp.sub_apply, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]
  calc !₂[c, d] - (2 / ‖!₂[a, b]‖ ^ 2) • ⟪!₂[a, b], !₂[c, d]⟫ • !₂[a, b]
    _ = !₂[c, d] - (2 / (a^2 + b^2)) • (a * c + b * d) • !₂[a, b] := by rw [h0, h1]
    _ = !₂[c, d] - (2 * (a * c + b * d) / (a^2 + b^2)) • !₂[a, b] := by
      rw [←smul_assoc, smul_eq_mul]
      ring_nf
    _ = !₂[c, d] - !₂[2 * a * (a * c + b * d) / (a^2 + b^2),
        2 * b * (a * c + b * d) / (a^2 + b^2)] := by
      rw [h2]
      ring_nf
    _ = !₂[c - 2 * a * (a * c + b * d) / (a^2 + b^2),
        d - 2 * b * (a * c + b * d) / (a^2 + b^2)] := by rw [h3]

private lemma euclidean_add_fin2 {a b c d x y : ℝ} : x • !₂[a, b] + y • !₂[c, d]
    = !₂[x * a + y * c, x * b + y * d] := by
  let f := WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)
  have finv {a b} : f.symm ![a, b] = !₂[a, b] := by
    subst f
    simp only [WithLp.linearEquiv_symm_apply, AddEquiv.toEquiv_eq_coe, Equiv.invFun_as_coe,
      AddEquiv.coe_toEquiv_symm, WithLp.addEquiv_symm_apply]
  have : x • ![a, b] + y • ![c, d] = ![x * a + y * c, x * b + y * d] := by
    simp only [Matrix.smul_cons, smul_eq_mul, Matrix.smul_empty, Matrix.add_cons,
    Matrix.head_cons, Matrix.tail_cons, Matrix.empty_add_empty]
  exact DFunLike.congr_arg f.symm this

private lemma euclidean_neg_fin2 {a b : ℝ} : -!₂[a, b] = !₂[-a, -b] := by
  apply add_eq_zero_iff_neg_eq.mp
  have := @euclidean_add_fin2 a b (-a) (-b) 1 1
  simp only [one_smul, one_mul, mul_neg, add_neg_cancel] at this
  simp only [this, WithLp.toLp_eq_zero, Matrix.cons_eq_zero_iff, Matrix.zero_empty, and_self]

private lemma euclidean_inner_fin2 {a b c d : ℝ} : ⟪!₂[a, b], !₂[c, d]⟫ = a * c + b * d := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, Real.ringHom_apply, Fin.sum_univ_two,
    Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  ring

private lemma linear_indep_eq_fin2 {a b c d : ℝ} : LinearIndependent ℝ ![!₂[a, b], !₂[c, d]] =
    (a * d ≠ b * c) := by
  have : LinearIndependent ℝ ![!₂[a, b], !₂[c, d]] ↔ (a * d ≠ b * c) := by
    let M : Matrix (Fin 2) (Fin 2) ℝ := !![a, b; c, d]
    constructor
    · intro hlin hdet
      simp only [Fintype.linearIndependent_iff, Fin.sum_univ_two,
        Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        Fin.forall_fin_two] at hlin
      have : ![d, -b] 0 • !₂[a, b] + ![d, -b] 1 • !₂[c, d] = 0 := by
        simp only [Fin.isValue, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val_fin_one, neg_smul]
        have := @euclidean_add_fin2 a b c d d (-b)
        simp only [neg_smul, mul_comm, hdet, mul_neg, add_neg_cancel] at this
        rw [this]
        simp only [WithLp.toLp_eq_zero, Matrix.cons_eq_zero_iff, Matrix.zero_empty, and_self]
      have h0 := hlin ![d, -b] this
      simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        neg_eq_zero] at h0
      have : ![c, -a] 0 • !₂[a, b] + ![c, -a] 1 • !₂[c, d] = 0 := by
        simp only [Fin.isValue, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val_fin_one, neg_smul]
        have := @euclidean_add_fin2 a b c d c (-a)
        simp only [neg_smul, mul_comm, hdet, mul_neg, add_neg_cancel] at this
        rw [this]
        simp only [WithLp.toLp_eq_zero, Matrix.cons_eq_zero_iff, Matrix.zero_empty, and_self]
      have h1 := hlin ![c, -a] this
      simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        neg_eq_zero] at h1
      rw [h0.1, h0.2, h1.1, h1.2] at hlin
      have h2 := hlin ![1, 1]
      simp only [Fin.isValue, Matrix.cons_val_zero, one_smul, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, one_ne_zero, and_self, imp_false] at h2
      have : !₂[0, 0] + !₂[0, 0] = (0 : EuclideanSpace ℝ (Fin 2)) := by
        have : !₂[0, 0] = (0 : EuclideanSpace ℝ (Fin 2)) := by simp only [WithLp.toLp_eq_zero,
          Matrix.cons_eq_zero_iff, Matrix.zero_empty, and_self]
        simp only [this, add_zero]
      simp only [this, not_true_eq_false] at h2
    · intro h
      have : M.det ≠ 0 := by
        rw [Matrix.det_fin_two]
        subst M
        simp only [Fin.isValue, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
          Matrix.cons_val_fin_one, Matrix.cons_val_one, ne_eq]
        intro hn
        have : a * d = b * c := by calc a * d
          _ = a * d - b * c + b * c := by ring
          _ = 0 + b * c := by rw [hn]
          _ = b * c := by ring
        simp only [this, ne_eq, not_true_eq_false] at h
      have : LinearIndependent ℝ ![![a, b], ![c, d]] :=
        Matrix.linearIndependent_rows_of_det_ne_zero this
      have := Fintype.linearIndependent_iff.mp this
      apply Fintype.linearIndependent_iff.mpr
      intro x
      have := this x
      simp only [Fin.sum_univ_two, Fin.isValue,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, Fin.forall_fin_two]
      simp only [Fin.sum_univ_two, Fin.isValue,
        Matrix.cons_val_zero, Matrix.smul_cons, smul_eq_mul, Matrix.smul_empty, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, Matrix.add_cons, Matrix.head_cons, Matrix.tail_cons,
        Matrix.empty_add_empty, Matrix.cons_eq_zero_iff, Matrix.zero_empty, and_true,
        Fin.forall_fin_two, and_imp] at this
      intro h
      have h : x 0 * a + x 1 * c = 0 ∧ x 0 * b + x 1 * d = 0 := by
        let f := WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)
        have : f (x 0 • !₂[a, b] + x 1 • !₂[c, d]) = f 0 := by rw [h]
        subst f
        simp only [Fin.isValue, WithLp.linearEquiv_apply,
          AddEquiv.toEquiv_eq_coe, Equiv.toFun_as_coe,
          EquivLike.coe_coe, WithLp.addEquiv_apply, WithLp.ofLp_add, WithLp.ofLp_smul,
          Matrix.smul_cons, smul_eq_mul, Matrix.smul_empty, Matrix.add_cons, Matrix.head_cons,
          Matrix.tail_cons, Matrix.empty_add_empty, WithLp.ofLp_zero, Matrix.cons_eq_zero_iff,
          Matrix.zero_empty, and_true] at this
        exact this
      exact this h.left h.right
  exact iff_iff_eq.mp this

private lemma neg3z : ∃ n : ℤ, (-3 : ℝ) = n := by
  use -3
  simp only [Int.reduceNeg, Int.cast_neg, Int.cast_ofNat]

private lemma neg2z : ∃ n : ℤ, (-2 : ℝ) = n := by
  use -2
  simp only [Int.reduceNeg, Int.cast_neg, Int.cast_ofNat]

private lemma neg1z : ∃ n : ℤ, (-1 : ℝ) = n := by
  use -1
  simp only [Int.reduceNeg, Int.cast_neg, Int.cast_one]

private lemma zeroz : ∃ n : ℤ, (0 : ℝ) = n := by
  use 0
  simp only [Int.cast_zero]

private lemma pos1z : ∃ n : ℤ, (1 : ℝ) = n := by
  use 1
  simp only [Int.cast_one]

private lemma pos2z : ∃ n : ℤ, (2 : ℝ) = n := by
  use 2
  simp only [Int.cast_ofNat]

private lemma pos3z : ∃ n : ℤ, (3 : ℝ) = n := by
  use 3
  simp only [Int.cast_ofNat]

-- end ldy
-- start wzt
open Complex

macro "cmul_simp" : tactic => `(tactic| (
  simp only [mul_add, add_mul]
  simp only [mul_right_comm _ I, mul_assoc, I_mul_I]
  simp only [←mul_assoc, add_assoc]
  simp only [←add_assoc (_*I), ←add_mul]
  rw [add_comm (_*I)]
  simp only [←add_assoc]
  apply Complex.ext
  all_goals try simp
  all_goals try field_simp
  all_goals try simp only [Real.sq_sqrt]
  all_goals try norm_num
))

lemma exp_two_pi_div_four_mul_I : exp (2 * Real.pi / 4 * I) = 0 + 1 * I := by
  rw [one_mul, zero_add]
  rw [(by field_simp; norm_num : 2 * (Real.pi : ℂ) / 4 = Real.pi / 2), Complex.exp_pi_div_two_mul_I]

lemma exp_two_pi_div_four_mul_I_2 : exp (2 * Real.pi / 4 * I) ^ 2 = -1 + 0 * I := by
  rw [pow_two, exp_two_pi_div_four_mul_I]
  cmul_simp

lemma exp_two_pi_div_four_mul_I_3 : exp (2 * Real.pi / 4 * I) ^ 3 = 0 + (-1) * I := by
  rw [pow_succ, exp_two_pi_div_four_mul_I_2, exp_two_pi_div_four_mul_I]
  cmul_simp

lemma exp_two_pi_div_eight_mul_I : exp (2 * Real.pi / 8 * I) = √2/2 + √2/2 * I := by
  rw [(by simp; field_simp; norm_num : 2 * (Real.pi : ℂ) / 8 = ↑(Real.pi / 4)), Complex.exp_mul_I]
  congr
  · rw [←Complex.ofReal_cos, Real.cos_pi_div_four]; simp
  · rw [←Complex.ofReal_sin, Real.sin_pi_div_four]; simp

lemma exp_two_pi_div_eight_mul_I_2 : exp (2 * Real.pi / 8 * I) ^ 2 = 0 + 1 * I := by
  rw [pow_two, exp_two_pi_div_eight_mul_I]
  cmul_simp

lemma exp_two_pi_div_eight_mul_I_3 : exp (2 * Real.pi / 8 * I) ^ 3 = -√2/2 + √2/2 * I := by
  rw [pow_succ, exp_two_pi_div_eight_mul_I_2, exp_two_pi_div_eight_mul_I]
  cmul_simp

lemma exp_two_pi_div_eight_mul_I_4 : exp (2 * Real.pi / 8 * I) ^ 4 = -1 + 0 * I := by
  rw [pow_succ, exp_two_pi_div_eight_mul_I_3, exp_two_pi_div_eight_mul_I]
  cmul_simp

lemma exp_two_pi_div_eight_mul_I_5 : exp (2 * Real.pi / 8 * I) ^ 5 = -√2/2 + (-√2/2) * I := by
  rw [pow_succ, exp_two_pi_div_eight_mul_I_4, exp_two_pi_div_eight_mul_I]
  cmul_simp

lemma exp_two_pi_div_eight_mul_I_6 : exp (2 * Real.pi / 8 * I) ^ 6 = 0 + (-1) * I := by
  rw [pow_succ, exp_two_pi_div_eight_mul_I_5, exp_two_pi_div_eight_mul_I]
  cmul_simp

lemma exp_two_pi_div_eight_mul_I_7 : exp (2 * Real.pi / 8 * I) ^ 7 = √2/2 + (-√2/2) * I := by
  rw [pow_succ, exp_two_pi_div_eight_mul_I_6, exp_two_pi_div_eight_mul_I]
  cmul_simp


lemma exp_two_pi_div_twelve_mul_I : exp (2 * Real.pi / 12 * I) = √3/2 + 1/2 * I := by
  rw [(by simp; field_simp; norm_num : 2 * (Real.pi : ℂ) / 12 = ↑(Real.pi / 6)), Complex.exp_mul_I]
  congr
  · rw [←Complex.ofReal_cos]; simp
  · rw [←Complex.ofReal_sin]; simp


lemma exp_two_pi_div_twelve_mul_I_2 : exp (2 * Real.pi / 12 * I) ^ 2 = 1/2 + √3/2 * I := by
  simp only [pow_two, exp_two_pi_div_twelve_mul_I]
  cmul_simp

lemma exp_two_pi_div_twelve_mul_I_3 : exp (2 * Real.pi / 12 * I) ^ 3 = 0 + 1 * I := by
  rw [pow_succ, exp_two_pi_div_twelve_mul_I_2, exp_two_pi_div_twelve_mul_I]
  cmul_simp

lemma exp_two_pi_div_twelve_mul_I_4 : exp (2 * Real.pi / 12 * I) ^ 4 = -1/2 + √3/2 * I := by
  rw [pow_succ, exp_two_pi_div_twelve_mul_I_3, exp_two_pi_div_twelve_mul_I]
  cmul_simp

lemma exp_two_pi_div_twelve_mul_I_5 : exp (2 * Real.pi / 12 * I) ^ 5 = -√3/2 + 1/2 * I := by
  rw [pow_succ, exp_two_pi_div_twelve_mul_I_4, exp_two_pi_div_twelve_mul_I]
  cmul_simp

lemma exp_two_pi_div_twelve_mul_I_6 : exp (2 * Real.pi / 12 * I) ^ 6 = -1 + 0 * I := by
  rw [pow_succ, exp_two_pi_div_twelve_mul_I_5, exp_two_pi_div_twelve_mul_I]
  cmul_simp

lemma exp_two_pi_div_twelve_mul_I_7 : exp (2 * Real.pi / 12 * I) ^ 7 = -√3/2 + (-1/2) * I := by
  rw [pow_succ, exp_two_pi_div_twelve_mul_I_6, exp_two_pi_div_twelve_mul_I]
  cmul_simp

lemma exp_two_pi_div_twelve_mul_I_8 : exp (2 * Real.pi / 12 * I) ^ 8 = -1/2 + (-√3/2) * I := by
  rw [pow_succ, exp_two_pi_div_twelve_mul_I_7, exp_two_pi_div_twelve_mul_I]
  cmul_simp

lemma exp_two_pi_div_twelve_mul_I_9 : exp (2 * Real.pi / 12 * I) ^ 9 = 0 + (-1) * I := by
  rw [pow_succ, exp_two_pi_div_twelve_mul_I_8, exp_two_pi_div_twelve_mul_I]
  cmul_simp

lemma exp_two_pi_div_twelve_mul_I_10 : exp (2 * Real.pi / 12 * I) ^ 10 = 1/2 + (-√3/2) * I := by
  rw [pow_succ, exp_two_pi_div_twelve_mul_I_9, exp_two_pi_div_twelve_mul_I]
  cmul_simp

lemma exp_two_pi_div_twelve_mul_I_11 : exp (2 * Real.pi / 12 * I) ^ 11 = √3/2 + (-1/2) * I := by
  rw [pow_succ, exp_two_pi_div_twelve_mul_I_10, exp_two_pi_div_twelve_mul_I]
  cmul_simp

lemma exp_two_pi_div_six_mul_I : exp (2 * Real.pi / 6 * I) = 1/2 + √3/2 * I := by
  rw [(by field_simp; norm_num : 2 * (Real.pi : ℂ) / 6 = 2 * Real.pi / 12 * (2 : ℕ)), mul_right_comm, mul_comm, exp_nat_mul, exp_two_pi_div_twelve_mul_I, pow_two]
  cmul_simp

lemma exp_two_pi_div_six_mul_I_2 : exp (2 * Real.pi / 6 * I) ^ 2 = -1/2 + √3/2 * I := by
  rw [pow_two, exp_two_pi_div_six_mul_I]
  cmul_simp

lemma exp_two_pi_div_six_mul_I_3 : exp (2 * Real.pi / 6 * I) ^ 3 = -1 + 0 * I := by
  rw [pow_succ, exp_two_pi_div_six_mul_I_2, exp_two_pi_div_six_mul_I]
  cmul_simp

lemma exp_two_pi_div_six_mul_I_4 : exp (2 * Real.pi / 6 * I) ^ 4 = -1/2 + (-√3/2) * I := by
  rw [pow_succ, exp_two_pi_div_six_mul_I_3, exp_two_pi_div_six_mul_I]
  cmul_simp

lemma exp_two_pi_div_six_mul_I_5 : exp (2 * Real.pi / 6 * I) ^ 5 = 1/2 + (-√3/2) * I := by
  rw [pow_succ, exp_two_pi_div_six_mul_I_4, exp_two_pi_div_six_mul_I]
  cmul_simp

lemma exp_unity_mul {n : ℕ} {k : ℕ} : exp (↑(2 * Real.pi / n * k) * I) = exp (2 * Real.pi / n * I) ^ k := by
  calc
  _ = exp (2 * Real.pi / n * k * I) := by simp only [ofReal_mul, ofReal_div, ofReal_ofNat, ofReal_natCast]
  _ = _ := by rw [mul_right_comm, mul_comm, exp_nat_mul]

-- end wzt
-- start ldy (A1xA1_fin, A2_fin, B2_fin, G2_fin by wzt)

noncomputable def A1xA1 : Finset (EuclideanSpace ℝ (Fin 2)) :=
  {!₂[1, 0], !₂[-1, 0], !₂[0, 1], !₂[0, -1]}

noncomputable def A1xA1_fin : Fin 4 ≃ A1xA1 :=
  let f (i : Fin 4) : A1xA1 :=
    match i with
    | 0 => ⟨!₂[1, 0], by simp [A1xA1]⟩
    | 1 => ⟨!₂[0, 1], by simp [A1xA1]⟩
    | 2 => ⟨!₂[-1, 0], by simp [A1xA1]⟩
    | 3 => ⟨!₂[0, -1], by simp [A1xA1]⟩

  have f_inj : Function.Injective f := by
    intro i j h
    fin_cases i <;> fin_cases j
    all_goals try rfl
    all_goals simp [f] at h
    all_goals exfalso; revert h; norm_num

  have f_surj : Function.Surjective f := by
    rintro ⟨x, h⟩
    simp [A1xA1] at h
    simp [f]
    rcases h with h | h | h | h
    · use 0; simp_all
    · use 2; simp_all
    · use 1; simp_all
    · use 3; simp_all

  Equiv.ofBijective f ⟨f_inj, f_surj⟩

instance : RootSystem' A1xA1 where
  hsys := by
    intro α hα
    simp only [A1xA1, Finset.mem_insert, Finset.mem_singleton] at hα
    rcases hα with rfl | rfl | rfl | rfl
    <;> constructor
    <;> try simp only [ne_eq, WithLp.toLp_eq_zero, Matrix.cons_eq_zero_iff,
      one_ne_zero, neg_eq_zero, Matrix.zero_empty,
      and_self, and_true, and_false, not_false_eq_true]
    all_goals intro β hβ
    all_goals simp only [Set.mem_image, SetLike.mem_coe] at hβ
    all_goals obtain ⟨γ, ⟨hγ, hβ⟩⟩ := hβ
    all_goals simp only [A1xA1, Finset.mem_insert, Finset.mem_singleton] at hγ
    all_goals rcases hγ with rfl | rfl | rfl | rfl
    <;> rw [sigma_apply_fin2] at hβ
    <;> norm_num at hβ
    <;> simp only [A1xA1, Finset.coe_insert, Finset.coe_singleton,
      Set.mem_insert_iff, Set.mem_singleton_iff]
    <;> rw [←hβ]
    <;> simp only [WithLp.toLp.injEq, Matrix.vecCons_inj, and_true,
      neg_eq_zero, one_ne_zero, zero_ne_one, and_self,
      zero_eq_neg, or_self, or_false, or_true, true_or, true_and]
  hspan := by
    ext v
    simp only [A1xA1, Finset.coe_insert, Finset.coe_singleton,
      mem_top, iff_true, Submodule.mem_span_insert]
    use 0
    use v
    simp only [existsAndEq, and_true, zero_smul, zero_add]
    use -v 0
    use v 1
    use 0
    constructor
    · simp only [zero_mem]
    · ext i
      fin_cases i
      <;> simp only [Fin.zero_eta, Fin.isValue, Fin.mk_one, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, PiLp.add_apply, PiLp.neg_apply, PiLp.smul_apply,
        Matrix.cons_val_zero, smul_eq_mul, mul_neg, mul_one, neg_zero, neg_neg,
        mul_zero, add_zero, neg_smul, zero_add]
  hred := by
    simp only [A1xA1, Finset.mem_insert, Finset.mem_singleton, Nat.succ_eq_add_one, Nat.reduceAdd,
      forall_eq_or_imp, forall_eq, true_or, implies_true, WithLp.toLp.injEq, Matrix.vecCons_inj,
      and_true, one_ne_zero, zero_ne_one, and_self, false_or, zero_eq_neg, true_and, neg_eq_zero]
    repeat' constructor
    all_goals rw [linear_indep_eq_fin2]
    all_goals repeat' rw [euclidean_neg_fin2]
    all_goals simp only [mul_zero, mul_neg, mul_one, ne_eq, one_ne_zero, neg_eq_zero, neg_neg,
      not_false_eq_true, not_true_eq_false, neg_zero, or_true, WithLp.toLp.injEq,
      imp_self, Matrix.vecCons_inj, zero_eq_neg, and_true, and_self, zero_ne_one]
  hcrystal := by
    intro α hα β hβ
    simp only [A1xA1, Finset.mem_insert, Finset.mem_singleton] at hα hβ
    rcases hα with rfl | rfl | rfl | rfl
    <;> rcases hβ with rfl | rfl | rfl | rfl
    <;> nth_rw 1 [euclidean_inner_fin2]
    <;> nth_rw 1 [euclidean_inner_fin2]
    <;> simp only [mul_zero, mul_neg, mul_one, neg_zero, add_zero, neg_neg, zero_add, div_one,
      neg2z, zeroz, pos2z]

noncomputable def A2 : Finset (EuclideanSpace ℝ (Fin 2)) :=
  {!₂[1, 0], !₂[-1, 0], !₂[1/2, √3/2], !₂[-1/2, -√3/2], !₂[-1/2, √3/2], !₂[1/2, -√3/2]}

lemma sqrt_three_ne_neg_sqrt_three : √3 ≠ -√3 := by
  intro h
  rw [←add_eq_zero_iff_eq_neg] at h
  norm_num at h

noncomputable def A2_fin : Fin 6 ≃ A2 :=
  let f (i : Fin 6) : A2 :=
    match i with
    | 0 => ⟨!₂[1, 0], by simp [A2]⟩
    | 1 => ⟨!₂[1/2, √3/2], by simp [A2]⟩
    | 2 => ⟨!₂[-1/2, √3/2], by simp [A2]⟩
    | 3 => ⟨!₂[-1, 0], by simp [A2]⟩
    | 4 => ⟨!₂[-1/2, -√3/2], by simp [A2]⟩
    | 5 => ⟨!₂[1/2, -√3/2], by simp [A2]⟩

  have f_inj : Function.Injective f := by
    intro i j h
    fin_cases i <;> fin_cases j
    all_goals try rfl
    all_goals simp [f] at h
    all_goals exfalso; revert h; norm_num;
    all_goals try exact sqrt_three_ne_neg_sqrt_three
    all_goals try exact sqrt_three_ne_neg_sqrt_three.symm

  have f_surj : Function.Surjective f := by
    rintro ⟨x, h⟩
    simp [A2] at h
    simp [f]
    rcases h with h | h | h | h | h | h
    · use 0; simp_all
    · use 3; simp_all
    · use 1; simp_all
    · use 4; simp_all
    · use 2; simp_all
    · use 5; simp_all

  Equiv.ofBijective f ⟨f_inj, f_surj⟩

set_option maxHeartbeats 500000 in
-- comment explaining why this is necessary
-- 太司马了 我玩原神开宵宫鼠标宏 CPU 都没这转的快
instance : RootSystem' A2 where
  hsys := by
    have h0 : (√3 / 2) ^ 2 = 3/4 := by
      rw [div_pow, Real.sq_sqrt]
      · norm_num
      · linarith
    have h1 : (-√3 / 2) ^ 2 = 3/4 := by
      rw [div_pow, neg_sq, Real.sq_sqrt]
      · norm_num
      · linarith
    have h2 : (√3)^2 = 3 := Real.sq_sqrt (by norm_num)
    have h3 : (√3)^3 = 3 * √3 := by
      rw [pow_three', ←pow_two, h2]
    intro α hα
    simp only [A2, Finset.mem_insert, Finset.mem_singleton] at hα
    rcases hα with rfl | rfl | rfl | rfl | rfl | rfl
    <;> constructor
    <;> try simp only [ne_eq, one_div, WithLp.toLp_eq_zero, Matrix.cons_eq_zero_iff,
      inv_eq_zero, OfNat.ofNat_ne_zero, div_eq_zero_iff, neg_eq_zero, one_ne_zero,
      or_self, Nat.ofNat_nonneg, Real.sqrt_eq_zero, Matrix.zero_empty, and_self,
      and_true, not_false_eq_true]
    all_goals intro β hβ
    all_goals simp only [Set.mem_image, SetLike.mem_coe] at hβ
    all_goals obtain ⟨γ, ⟨hγ, hβ⟩⟩ := hβ
    all_goals simp only [A2, Finset.mem_insert, Finset.mem_singleton] at hγ
    all_goals rcases hγ with rfl | rfl | rfl | rfl | rfl | rfl
    <;> rw [sigma_apply_fin2] at hβ
    <;> norm_num at hβ
    <;> simp only [A2, Finset.coe_insert, Finset.coe_singleton,
      Set.mem_insert_iff, Set.mem_singleton_iff]
    <;> rw [←hβ]
    <;> simp only [one_div, WithLp.toLp.injEq, Matrix.vecCons_inj, and_true,
      sub_eq_self, div_eq_zero_iff, neg_eq_zero, inv_eq_zero, true_or, or_true,
      one_eq_inv, OfNat.ofNat_ne_one, false_and, and_false, Nat.ofNat_nonneg, or_false,
      false_or, Real.sqrt_eq_zero, OfNat.ofNat_ne_zero, or_self, mul_eq_zero, true_and,
      div_left_inj', not_false_eq_true, ne_eq, and_self, inv_eq_one, neg_inj]
    <;> norm_num
    all_goals repeat' rw [h0]
    all_goals repeat' rw [h1]
    all_goals norm_num
    all_goals ring_nf
    all_goals try simp only [true_or, or_true]
    all_goals repeat' rw [h2]
    all_goals repeat' rw [h3]
    all_goals norm_num
    all_goals ring_nf
  hspan := by
    ext v
    simp only [A2, Finset.coe_insert, Finset.coe_singleton,
      mem_top, iff_true, Submodule.mem_span_insert]
    use 0
    use v
    constructor
    · use 0
      use v
      constructor
      · use (v 1) / √3 + (v 0)
        use v - ((v 1) / √3 + (v 0)) • !₂[1 / 2, √3 / 2]
        constructor
        · use 0
          use v - ((v 1) / √3 + (v 0)) • !₂[1 / 2, √3 / 2]
          constructor
          · use (v 1) / √3 - (v 0)
            use 0
            constructor
            · simp only [one_div, zero_mem]
            · rw [add_zero, sub_eq_of_eq_add']
              rw [euclidean_add_fin2]
              ext i
              fin_cases i
              <;> ring_nf
              <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, isUnit_iff_ne_zero, ne_eq,
                Nat.ofNat_nonneg, Real.sqrt_eq_zero, OfNat.ofNat_ne_zero, not_false_eq_true,
                IsUnit.mul_inv_cancel_right, Matrix.cons_val_zero,
                Matrix.cons_val_one, Matrix.cons_val_fin_one]
          · simp only [Fin.isValue, one_div, zero_smul, zero_add]
        · simp only [Fin.isValue, one_div, add_sub_cancel]
      · simp only [zero_smul, zero_add]
    · simp only [zero_smul, zero_add]
  hred := by
    have : ((4 : ℝ)⁻¹ ≠ -1 / 4) := by norm_num
    simp only [A2, one_div, Finset.mem_insert, Finset.mem_singleton, Nat.succ_eq_add_one,
      Nat.reduceAdd, forall_eq_or_imp, forall_eq, true_or, implies_true, WithLp.toLp.injEq,
      Matrix.vecCons_inj, and_true, one_eq_inv, OfNat.ofNat_ne_one, false_and, false_or, ne_eq,
      inv_eq_one, div_eq_zero_iff, Nat.ofNat_nonneg, Real.sqrt_eq_zero, OfNat.ofNat_ne_zero,
      or_self, and_self, and_false, true_and, not_false_eq_true, div_left_inj', neg_eq_zero]
    repeat' constructor
    all_goals rw [linear_indep_eq_fin2]
    all_goals repeat' rw [euclidean_neg_fin2]
    all_goals simp only [mul_zero, mul_neg, mul_one, neg_zero, one_mul, zero_mul, ne_eq,
      div_eq_zero_iff, not_true_eq_false, not_false_eq_true, neg_neg, or_true, imp_self,
      Nat.ofNat_nonneg, Real.sqrt_eq_zero, OfNat.ofNat_ne_zero, or_self, WithLp.toLp.injEq,
      Matrix.vecCons_inj, zero_eq_neg, and_true, and_false, neg_eq_zero, or_false,
      IsEmpty.forall_iff, OfNat.ofNat_ne_one, and_self, Decidable.not_not, inv_eq_one,
      imp_false, neg_inj, neg_mul, one_eq_inv]
    all_goals ring_nf
    all_goals simp only [one_div, zero_eq_mul, and_self, or_true, imp_self, Nat.ofNat_nonneg,
      Real.sqrt_eq_zero, OfNat.ofNat_ne_zero, inv_eq_zero, or_self, not_false_eq_true,
      mul_eq_mul_left_iff, this, or_false, true_and, IsEmpty.forall_iff, and_true, this.symm,
      div_eq_zero_iff, neg_eq_zero, one_ne_zero]
  hcrystal := by
    intro α hα β hβ
    simp only [A2, Finset.mem_insert, Finset.mem_singleton] at hα hβ
    rcases hα with rfl | rfl | rfl | rfl | rfl | rfl
    <;> rcases hβ with rfl | rfl | rfl | rfl | rfl | rfl
    <;> nth_rw 1 [euclidean_inner_fin2]
    <;> nth_rw 1 [euclidean_inner_fin2]
    <;> try simp only [mul_one, mul_zero, add_zero, div_one, mul_neg, one_div, ne_eq,
      OfNat.ofNat_ne_zero, not_false_eq_true, mul_inv_cancel₀, neg_neg, one_mul, zero_mul,
      neg_mul, one_ne_zero, div_self]
    all_goals try norm_num
    all_goals try ring_nf
    all_goals try repeat' rw [(Real.sq_sqrt (by norm_num) : (√3)^2 = 3)]
    all_goals try norm_num
    all_goals simp only [neg2z, neg1z, pos1z, pos2z]

noncomputable def B2 : Finset (EuclideanSpace ℝ (Fin 2)) :=
  {!₂[1, 0], !₂[-1, 0], !₂[1, 1], !₂[-1, -1], !₂[0, 1], !₂[0, -1], !₂[-1, 1], !₂[1, -1]}

noncomputable def B2_fin : Fin 8 ≃ B2 :=
  let f (i : Fin 8) : B2 :=
    match i with
    | 0 => ⟨!₂[1, 0], by simp [B2]⟩
    | 1 => ⟨!₂[1, 1], by simp [B2]⟩
    | 2 => ⟨!₂[0, 1], by simp [B2]⟩
    | 3 => ⟨!₂[-1, 1], by simp [B2]⟩
    | 4 => ⟨!₂[-1, 0], by simp [B2]⟩
    | 5 => ⟨!₂[-1, -1], by simp [B2]⟩
    | 6 => ⟨!₂[0, -1], by simp [B2]⟩
    | 7 => ⟨!₂[1, -1], by simp [B2]⟩

  have f_inj : Function.Injective f := by
    intro i j h
    fin_cases i <;> fin_cases j
    all_goals try rfl
    all_goals simp [f] at h
    all_goals exfalso; revert h; norm_num;

  have f_surj : Function.Surjective f := by
    rintro ⟨x, h⟩
    simp [B2] at h
    simp [f]
    rcases h with h | h | h | h | h | h | h | h
    · use 0; simp_all
    · use 4; simp_all
    · use 1; simp_all
    · use 5; simp_all
    · use 2; simp_all
    · use 6; simp_all
    · use 3; simp_all
    · use 7; simp_all

  Equiv.ofBijective f ⟨f_inj, f_surj⟩

instance : RootSystem' B2 where
  hsys := by
    intro α hα
    simp only [B2, Finset.mem_insert, Finset.mem_singleton] at hα
    rcases hα with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    <;> constructor
    <;> try simp only [ne_eq, WithLp.toLp_eq_zero, Matrix.cons_eq_zero_iff,
      one_ne_zero, neg_eq_zero, Matrix.zero_empty,
      and_self, and_true, and_false, not_false_eq_true]
    all_goals intro β hβ
    all_goals simp only [Set.mem_image, SetLike.mem_coe] at hβ
    all_goals obtain ⟨γ, ⟨hγ, hβ⟩⟩ := hβ
    all_goals simp only [B2, Finset.mem_insert, Finset.mem_singleton] at hγ
    all_goals rcases hγ with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    <;> simp only [B2, Finset.coe_insert, Finset.coe_singleton,
      Set.mem_insert_iff, Set.mem_singleton_iff]
    <;> rw [←hβ, sigma_apply_fin2]
    <;> norm_num
  hspan := by
    ext v
    simp only [B2, Finset.coe_insert, Finset.coe_singleton,
      mem_top, iff_true, Submodule.mem_span_insert]
    use v 0
    use !₂[0, v 1]
    constructor
    · use 0
      use !₂[0, v 1]
      constructor
      · use 0
        use !₂[0, v 1]
        constructor
        · use 0
          use !₂[0, v 1]
          constructor
          · use v 1
            use 0
            constructor
            · use 0
              use 0
              constructor
              · use 0
                use 0
                constructor
                · simp only [zero_mem]
                · simp only [zero_smul, add_zero]
              · simp only [zero_smul, add_zero]
            · ext i
              fin_cases i
              <;> norm_num
          · simp only [Fin.isValue, zero_smul, zero_add]
        · simp only [Fin.isValue, zero_smul, zero_add]
      · simp only [Fin.isValue, zero_smul, zero_add]
    · ext i
      fin_cases i
      <;> norm_num
  hred := by
    intro α hα β hβ
    simp only [B2, Finset.mem_insert, Finset.mem_singleton] at hα hβ
    rcases hα with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    <;> rcases hβ with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    <;> rw [linear_indep_eq_fin2]
    <;> rw [euclidean_neg_fin2]
    <;> norm_num
  hcrystal := by
    intro α hα β hβ
    simp only [B2, Finset.mem_insert, Finset.mem_singleton] at hα hβ
    rcases hα with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    <;> rcases hβ with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    <;> nth_rw 1 [euclidean_inner_fin2]
    <;> nth_rw 1 [euclidean_inner_fin2]
    <;> norm_num
    <;> simp only [neg2z, neg1z, zeroz, pos1z, pos2z]

noncomputable def G2 : Finset (EuclideanSpace ℝ (Fin 2)) :=
  {!₂[1, 0], !₂[-1, 0], !₂[3/2, √3/2], !₂[-3/2, -√3/2],
  !₂[1/2, √3/2], !₂[-1/2, -√3/2], !₂[0, √3], !₂[0, -√3],
  !₂[-1/2, √3/2], !₂[1/2, -√3/2], !₂[-3/2, √3/2], !₂[3/2, -√3/2]}

noncomputable def G2_fin : Fin 12 ≃ G2 :=
  let f (i : Fin 12) : G2 :=
    match i with
    | 0 => ⟨!₂[1, 0], by simp only [G2, one_div, Finset.mem_insert, WithLp.toLp.injEq, Matrix.vecCons_inj, div_eq_zero_iff, Nat.ofNat_nonneg,
    Real.sqrt_eq_zero, OfNat.ofNat_ne_zero, or_self, and_true, and_false, ne_eq, not_false_eq_true, div_left_inj',
    false_and, Finset.mem_singleton, true_and, false_or, true_or, or_true]⟩
    | 1 => ⟨!₂[3/2, √3/2], by simp only [G2, one_div, Finset.mem_insert, WithLp.toLp.injEq, Matrix.vecCons_inj, div_eq_zero_iff, Nat.ofNat_nonneg,
    Real.sqrt_eq_zero, OfNat.ofNat_ne_zero, or_self, and_true, and_false, ne_eq, not_false_eq_true, div_left_inj',
    false_and, Finset.mem_singleton, true_and, false_or, true_or, or_true]⟩
    | 2 => ⟨!₂[1/2, √3/2], by simp only [G2, one_div, Finset.mem_insert, WithLp.toLp.injEq, Matrix.vecCons_inj, div_eq_zero_iff, Nat.ofNat_nonneg,
    Real.sqrt_eq_zero, OfNat.ofNat_ne_zero, or_self, and_true, and_false, ne_eq, not_false_eq_true, div_left_inj',
    false_and, Finset.mem_singleton, true_and, false_or, true_or, or_true]⟩
    | 3 => ⟨!₂[0, √3], by simp only [G2, one_div, Finset.mem_insert, WithLp.toLp.injEq, Matrix.vecCons_inj, div_eq_zero_iff, Nat.ofNat_nonneg,
    Real.sqrt_eq_zero, OfNat.ofNat_ne_zero, or_self, and_true, and_false, ne_eq, not_false_eq_true, div_left_inj',
    false_and, Finset.mem_singleton, true_and, false_or, true_or, or_true]⟩
    | 4 => ⟨!₂[-1/2, √3/2], by simp only [G2, one_div, Finset.mem_insert, WithLp.toLp.injEq, Matrix.vecCons_inj, div_eq_zero_iff, Nat.ofNat_nonneg,
    Real.sqrt_eq_zero, OfNat.ofNat_ne_zero, or_self, and_true, and_false, ne_eq, not_false_eq_true, div_left_inj',
    false_and, Finset.mem_singleton, true_and, false_or, true_or, or_true]⟩
    | 5 => ⟨!₂[-3/2, √3/2], by simp only [G2, one_div, Finset.mem_insert, WithLp.toLp.injEq, Matrix.vecCons_inj, div_eq_zero_iff, Nat.ofNat_nonneg,
    Real.sqrt_eq_zero, OfNat.ofNat_ne_zero, or_self, and_true, and_false, ne_eq, not_false_eq_true, div_left_inj',
    false_and, Finset.mem_singleton, true_and, false_or, true_or, or_true]⟩
    | 6 => ⟨!₂[-1, 0], by simp only [G2, one_div, Finset.mem_insert, WithLp.toLp.injEq, Matrix.vecCons_inj, div_eq_zero_iff, Nat.ofNat_nonneg,
    Real.sqrt_eq_zero, OfNat.ofNat_ne_zero, or_self, and_true, and_false, ne_eq, not_false_eq_true, div_left_inj',
    false_and, Finset.mem_singleton, true_and, false_or, true_or, or_true]⟩
    | 7 => ⟨!₂[-3/2, -√3/2], by simp only [G2, one_div, Finset.mem_insert, WithLp.toLp.injEq, Matrix.vecCons_inj, div_eq_zero_iff, Nat.ofNat_nonneg,
    Real.sqrt_eq_zero, OfNat.ofNat_ne_zero, or_self, and_true, and_false, ne_eq, not_false_eq_true, div_left_inj',
    false_and, Finset.mem_singleton, true_and, false_or, true_or, or_true]⟩
    | 8 => ⟨!₂[-1/2, -√3/2], by simp only [G2, one_div, Finset.mem_insert, WithLp.toLp.injEq, Matrix.vecCons_inj, div_eq_zero_iff, Nat.ofNat_nonneg,
    Real.sqrt_eq_zero, OfNat.ofNat_ne_zero, or_self, and_true, and_false, ne_eq, not_false_eq_true, div_left_inj',
    false_and, Finset.mem_singleton, true_and, false_or, true_or, or_true]⟩
    | 9 => ⟨!₂[0, -√3], by simp only [G2, one_div, Finset.mem_insert, WithLp.toLp.injEq, Matrix.vecCons_inj, div_eq_zero_iff, Nat.ofNat_nonneg,
    Real.sqrt_eq_zero, OfNat.ofNat_ne_zero, or_self, and_true, and_false, ne_eq, not_false_eq_true, div_left_inj',
    false_and, Finset.mem_singleton, true_and, false_or, true_or, or_true]⟩
    | 10 => ⟨!₂[1/2, -√3/2], by simp only [G2, one_div, Finset.mem_insert, WithLp.toLp.injEq, Matrix.vecCons_inj, div_eq_zero_iff, Nat.ofNat_nonneg,
    Real.sqrt_eq_zero, OfNat.ofNat_ne_zero, or_self, and_true, and_false, ne_eq, not_false_eq_true, div_left_inj',
    false_and, Finset.mem_singleton, true_and, false_or, true_or, or_true]⟩
    | 11 => ⟨!₂[3/2, -√3/2], by simp only [G2, one_div, Finset.mem_insert, WithLp.toLp.injEq, Matrix.vecCons_inj, div_eq_zero_iff, Nat.ofNat_nonneg,
    Real.sqrt_eq_zero, OfNat.ofNat_ne_zero, or_self, and_true, and_false, ne_eq, not_false_eq_true, div_left_inj',
    false_and, Finset.mem_singleton, true_and, false_or, true_or, or_true]⟩


  have f_inj : Function.Injective f := by
    intro i j h
    fin_cases i <;> fin_cases j
    all_goals try rfl
    all_goals simp [f] at h
    all_goals exfalso; revert h; norm_num;
    all_goals try exact sqrt_three_ne_neg_sqrt_three
    all_goals try exact sqrt_three_ne_neg_sqrt_three.symm

  have f_surj : Function.Surjective f := by
    rintro ⟨x, h⟩
    simp [G2] at h
    simp [f]
    rcases h with h | h | h | h | h | h | h | h | h | h | h | h
    · use 0; simp_all
    · use 6; simp_all
    · use 1; simp_all
    · use 7; simp_all
    · use 2; simp_all
    · use 8; simp_all
    · use 3; simp_all
    · use 9; simp_all
    · use 4; simp_all
    · use 10; simp_all
    · use 5; simp_all
    · use 11; simp_all

  Equiv.ofBijective f ⟨f_inj, f_surj⟩

set_option maxHeartbeats 10000000 in
-- same
instance : RootSystem' G2 where
  hsys := by
    have h0 : (√3 / 2) ^ 2 = 3/4 := by
      rw [div_pow, Real.sq_sqrt]
      · norm_num
      · linarith
    have h1 : (-√3 / 2) ^ 2 = 3/4 := by
      rw [div_pow, neg_sq, Real.sq_sqrt]
      · norm_num
      · linarith
    have h2 : (√3)^2 = 3 := Real.sq_sqrt (by norm_num)
    have h3 : (√3)^3 = 3 * √3 := by
      rw [pow_three', ←pow_two, h2]
    intro α hα
    simp only [G2, Finset.mem_insert, Finset.mem_singleton] at hα
    rcases hα with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    <;> constructor
    <;> try simp only [ne_eq, WithLp.toLp_eq_zero, Matrix.cons_eq_zero_iff, one_div, and_self,
      Matrix.zero_empty, one_ne_zero, and_true, not_false_eq_true, neg_eq_zero, div_eq_zero_iff,
      OfNat.ofNat_ne_zero, or_self, Nat.ofNat_nonneg, Real.sqrt_eq_zero, inv_eq_zero, and_false]
    all_goals intro β hβ
    all_goals simp only [Set.mem_image, SetLike.mem_coe] at hβ
    all_goals obtain ⟨γ, ⟨hγ, hβ⟩⟩ := hβ
    all_goals simp only [G2, Finset.mem_insert, Finset.mem_singleton] at hγ
    all_goals rcases hγ with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    <;> simp only [G2, Finset.coe_insert, Finset.coe_singleton,
      Set.mem_insert_iff, Set.mem_singleton_iff]
    <;> rw [←hβ, sigma_apply_fin2]
    <;> norm_num
    all_goals repeat' rw [h0]
    all_goals repeat' rw [h1]
    all_goals norm_num
    all_goals ring_nf
    all_goals try simp only [true_or, or_true]
    all_goals repeat' rw [h2]
    all_goals repeat' rw [h3]
    all_goals norm_num
    all_goals ring_nf
    all_goals try simp only [true_or, or_true]
  hspan := by
    ext v
    simp only [G2, Finset.coe_insert, Finset.coe_singleton,
      mem_top, iff_true, Submodule.mem_span_insert]
    use v 0
    use !₂[0, v 1]
    constructor
    · use 0
      use !₂[0, v 1]
      constructor
      · use 0
        use !₂[0, v 1]
        constructor
        · use 0
          use !₂[0, v 1]
          constructor
          · use 0
            use !₂[0, v 1]
            constructor
            · use 0
              use !₂[0, v 1]
              constructor
              · use (v 1) / √3
                use 0
                constructor
                · use 0
                  use 0
                  constructor
                  · use 0
                    use 0
                    constructor
                    · use 0
                      use 0
                      constructor
                      · use 0
                        use 0
                        constructor
                        · simp only [zero_mem]
                        · simp only [zero_smul, add_zero]
                      · simp only [zero_smul, add_zero]
                    · simp only [zero_smul, add_zero]
                  · simp only [zero_smul, add_zero]
                · ext i
                  fin_cases i
                  <;> norm_num
              · simp only [Fin.isValue, zero_smul, zero_add]
            · simp only [Fin.isValue, one_div, zero_smul, zero_add]
          · simp only [Fin.isValue, zero_smul, zero_add]
        · simp only [Fin.isValue, zero_smul, zero_add]
      · simp only [Fin.isValue, zero_smul, zero_add]
    · ext i
      fin_cases i
      <;> norm_num
  hred := by
    have : √3 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
    intro α hα β hβ
    simp only [G2, Finset.mem_insert, Finset.mem_singleton] at hα hβ
    rcases hα with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    <;> rcases hβ with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    <;> rw [linear_indep_eq_fin2]
    <;> rw [euclidean_neg_fin2]
    <;> norm_num
    all_goals ring_nf
    all_goals try simp only [one_div, zero_eq_mul, imp_self, Nat.ofNat_nonneg,
      Real.sqrt_eq_zero, OfNat.ofNat_ne_zero, inv_eq_zero, or_self, not_false_eq_true,
      mul_eq_mul_left_iff, or_false, ne_eq, div_left_inj', neg_inj, OfNat.ofNat_ne_one,
      div_eq_zero_iff, neg_eq_zero, one_ne_zero, OfNat.one_ne_ofNat]
    all_goals norm_num
    all_goals exact this.symm
  hcrystal := by
    have : (√3)^2 = 3 := Real.sq_sqrt (by norm_num)
    intro α hα β hβ
    simp only [G2, Finset.mem_insert, Finset.mem_singleton] at hα hβ
    rcases hα with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    <;> rcases hβ with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    <;> nth_rw 1 [euclidean_inner_fin2]
    <;> nth_rw 1 [euclidean_inner_fin2]
    <;> norm_num
    all_goals ring_nf
    all_goals repeat' rw [this]
    all_goals norm_num
    all_goals simp only [neg3z, neg2z, neg1z, zeroz, pos1z, pos2z, pos3z]


noncomputable def rotate (c s : ℝ) :
    (EuclideanSpace ℝ (Fin 2)) →ₗ[ℝ] (EuclideanSpace ℝ (Fin 2)) where
  toFun := fun v => !₂[c * (v 0) + s * (v 1), -s * (v 0) + c * (v 1)]
  map_add' := by
    intro x y
    ext i
    fin_cases i
    <;> norm_num
    <;> ring_nf
  map_smul' := by
    intro x y
    ext i
    fin_cases i
    <;> norm_num
    <;> ring_nf

private lemma rotate_comp (c1 s1 c2 s2 : ℝ) :
    (rotate c1 s1) ∘ₗ (rotate c2 s2) = rotate (c1 * c2 - s1 * s2) (c1 * s2 + c2 * s1) := by
  ext v i
  fin_cases i
  <;> simp only [rotate, Fin.isValue, neg_mul, LinearMap.coe_comp, LinearMap.coe_mk,
    Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    Fin.zero_eta, Fin.mk_one, neg_add_rev, AddHom.coe_mk]
  <;> ring_nf

private lemma rotate_id : rotate 1 0 = LinearMap.id := by
  ext v i
  fin_cases i
  · simp only [rotate, Fin.isValue, one_mul, zero_mul, add_zero, neg_zero, zero_add,
    LinearMap.coe_mk, AddHom.coe_mk, Fin.zero_eta, Matrix.cons_val_zero, LinearMap.id_coe, id_eq]
  · simp only [rotate, Fin.isValue, one_mul, zero_mul, add_zero, neg_zero, zero_add,
    LinearMap.coe_mk, AddHom.coe_mk, Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    LinearMap.id_coe, id_eq]

noncomputable def rotate_gl (c s : ℝ) (h : c ^ 2 + s ^ 2 ≠ 0) :
    LinearMap.GeneralLinearGroup ℝ (EuclideanSpace ℝ (Fin 2)) := by
  let f := rotate c s
  let g := rotate (c / (c^2 + s^2)) (-s / (c^2 + s^2))
  have hfg : f ∘ₗ g = LinearMap.id := by
    rw [rotate_comp]
    ring_nf
    rw [←add_mul, Field.mul_inv_cancel _ h, rotate_id]
  have hgf : g ∘ₗ f = LinearMap.id := by
    rw [rotate_comp]
    ring_nf
    rw [←add_mul, Field.mul_inv_cancel _ h, rotate_id]
  exact LinearMap.GeneralLinearGroup.ofLinearEquiv
    (LinearEquiv.ofLinear f g hfg hgf)

private lemma sigma_comp (a b c d : ℝ) (hab : a ^ 2 + b ^ 2 ≠ 0) (hcd : c ^ 2 + d ^ 2 ≠ 0) :
    sigma !₂[a, b] ∘ₗ sigma !₂[c, d] =
    rotate
    (2 * (a * c + b * d) ^ 2 / (a ^ 2 + b ^ 2) / (c ^ 2 + d ^ 2) - 1)
    (2 * (a * d - b * c) * (a * c + b * d) / (a ^ 2 + b ^ 2) / (c ^ 2 + d ^ 2)) := by
  ext x i
  have : x = !₂[x 0, x 1] := by
    ext i
    fin_cases i
    · simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero]
    · simp only [Fin.mk_one, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  rw [this]
  simp only [Fin.isValue, LinearMap.coe_comp, Function.comp_apply, sigma_apply_fin2, rotate,
    neg_mul, LinearMap.coe_mk, AddHom.coe_mk, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one]
  have h0 : a ^ 2 * (a ^ 2 + b ^ 2)⁻¹ = 1 - b ^ 2 * (a ^ 2 + b ^ 2)⁻¹ := by
    have := div_self hab
    ring_nf at this
    rw [←this]
    ring_nf
  have h1 : c ^ 2 * (c ^ 2 + d ^ 2)⁻¹ = 1 - d ^ 2 * (c ^ 2 + d ^ 2)⁻¹ := by
    have := div_self hcd
    ring_nf at this
    rw [←this]
    ring_nf
  fin_cases i
  · simp only [Fin.isValue, Fin.zero_eta, Matrix.cons_val_zero]
    ring_nf
    repeat' rw [mul_assoc _ (a ^ 2) ((a ^ 2 + b ^ 2)⁻¹)]
    repeat' rw [mul_assoc _ (c ^ 2) ((c ^ 2 + d ^ 2)⁻¹)]
    rw [h0]
    rw [h1]
    ring_nf
    rw [h1]
    ring_nf
  · simp only [Fin.isValue, Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    ring_nf
    have h2 : b ^ 2 + a ^ 2 = a ^ 2 + b ^ 2 := add_comm _ _
    have h3 : d ^ 2 + c ^ 2 = c ^ 2 + d ^ 2 := add_comm _ _
    repeat' rw [h2]
    repeat' rw [h3]
    repeat' rw [mul_assoc _ (a ^ 2) ((a ^ 2 + b ^ 2)⁻¹)]
    repeat' rw [mul_assoc _ (c ^ 2) ((c ^ 2 + d ^ 2)⁻¹)]
    rw [h0]
    rw [h1]
    ring_nf
    repeat' rw [h2]
    repeat' rw [h3]
    rw [h1]
    ring_nf

private lemma sigma_eq (a b c d : ℝ) (hab : a ^ 2 + b ^ 2 ≠ 0) (hcd : c ^ 2 + d ^ 2 ≠ 0) :
    (h : a * d = b * c) → sigma !₂[a, b] = sigma !₂[c, d] := by
  intro h
  have res := sigma_comp a b c d hab hcd
  rw [h] at res
  have : (a * c + b * d) ^ 2 = (a ^ 2 + b ^ 2) * (c ^ 2 + d ^ 2) := by calc (a * c + b * d) ^ 2
    _ = a ^ 2 * c ^ 2 + b ^ 2 * d ^ 2 + (a * d) * (b * c) + (a * d) * (b * c) := by ring_nf
    _ = a ^ 2 * c ^ 2 + b ^ 2 * d ^ 2 + (b * c) * (b * c) + (a * d) * (a * d) := by rw [h]
    _ = (a ^ 2 + b ^ 2) * (c ^ 2 + d ^ 2) := by ring_nf
  rw [this] at res
  simp only [sub_self, mul_zero, zero_mul, zero_div] at res
  have {x y : ℝ} (hx : x ≠ 0) (hy : y ≠ 0) : 2 * (x * y) / x / y - 1 = 1 := by
    calc 2 * (x * y) / x / y - 1
      _ = 2 * (x / x) * (y / y) - 1 := by ring_nf
      _ = 2 * 1 * 1 - 1 := by rw [div_self hx, div_self hy]
      _ = 1 := by norm_num
  simp only [this hab hcd, rotate_id] at res
  have res : sigma !₂[a, b] ∘ₗ sigma !₂[a, b] ∘ₗ sigma !₂[c, d]
    = sigma !₂[a, b] ∘ₗ LinearMap.id := by rw [res]
  have : (sigma !₂[a, b]) ∘ₗ (sigma !₂[a, b]) = LinearMap.id := by
    have : !₂[a, b] ≠ 0 := by
      intro h
      simp only [WithLp.toLp_eq_zero, Matrix.cons_eq_zero_iff, Matrix.zero_empty, and_true] at h
      rw [h.left, h.right] at hab
      norm_num at hab
    rw [←End.mul_eq_comp, ←pow_two, reflection_twice_eq_id !₂[a, b] this, End.one_eq_id]
  rw [←LinearMap.comp_assoc, this] at res
  simp only [LinearMap.id_comp, LinearMap.comp_id] at res
  exact res.symm

private lemma sigma_rotate (a b c s : ℝ)
    (hab : a ^ 2 + b ^ 2 ≠ 0) (hcs : c ^ 2 + s ^ 2 = 1) (hc : c + 1 ≠ 0) :
    (sigma !₂[a, b]) ∘ₗ (rotate c s) = sigma !₂[a * (c + 1) - b * s, a * s + b * (c + 1)] := by
  ext x i
  have : x = !₂[x 0, x 1] := by
    ext i
    fin_cases i
    · simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero]
    · simp only [Fin.mk_one, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  rw [this]
  simp only [rotate, Fin.isValue, neg_mul, LinearMap.coe_comp, LinearMap.coe_mk, AddHom.coe_mk,
    Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    sigma_apply_fin2]
  have h0 : a ^ 2 * (a ^ 2 + b ^ 2)⁻¹ = 1 - b ^ 2 * (a ^ 2 + b ^ 2)⁻¹ := by
    have := div_self hab
    ring_nf at this
    rw [←this]
    ring_nf
  have h1 : c ^ 2 = 1 - s ^ 2 := (sub_eq_iff_eq_add.mpr hcs.symm).symm
  have h2 : b ^ 2 + a ^ 2 = a ^ 2 + b ^ 2 := add_comm _ _
  have h3 : c * b ^ 2 * 2 + c * a ^ 2 * 2 + b ^ 2 * 2 + a ^ 2 * 2
    = 2 * (c + 1) * (a ^ 2 + b ^ 2) := by ring_nf
  have h4 : (c * b ^ 2 * 2 + c * a ^ 2 * 2 + b ^ 2 * 2 + a ^ 2 * 2)⁻¹
      = 1 / 2 * (c + 1)⁻¹ * (a ^ 2 + b ^ 2)⁻¹ := by
    rw [h3, mul_inv, mul_inv, one_div]
  have h5 : (1 + c)⁻¹ = 1 - c * (1 + c)⁻¹ := by
    nth_rw 2 [←div_self hc]
    ring_nf
  have h6 : s ^ 2 * (1 + c)⁻¹ = 1 - c := by
    rw [(by rw [←hcs, add_sub_cancel_left] : s ^ 2 = 1 - c ^ 2)]
    rw [(by ring_nf : 1 - c ^ 2 = (1 - c) * (1 + c))]
    rw [mul_assoc, (by nth_rw 3 [←div_self hc]; ring_nf : (1 + c) * (1 + c)⁻¹ = 1), mul_one]
  have h7 : b ^ 2 * 2 + b ^ 2 * c * 2 + a ^ 2 * 2 + a ^ 2 * c * 2
    = 2 * (c + 1) * (a ^ 2 + b ^ 2) := by ring_nf
  have h8 : (b ^ 2 * 2 + b ^ 2 * c * 2 + a ^ 2 * 2 + a ^ 2 * c * 2)⁻¹
    = 1 / 2 * (c + 1)⁻¹ * (a ^ 2 + b ^ 2)⁻¹ := by
    rw [h7, mul_inv, mul_inv, one_div]
  fin_cases i
  · simp only [Fin.isValue, Fin.zero_eta, Matrix.cons_val_zero]
    ring_nf
    repeat' rw [h1]
    repeat' rw [mul_assoc _ (a ^ 2) ((a ^ 2 + b ^ 2)⁻¹)]
    rw [h0]
    ring_nf
    rw [h4]
    ring_nf
    nth_rw 6 [h5]
    nth_rw 7 [h5]
    nth_rw 8 [h5]
    nth_rw 9 [h5]
    nth_rw 10 [h5]
    nth_rw 11 [h5]
    nth_rw 12 [h5]
    nth_rw 13 [h5]
    ring_nf
    repeat' rw [mul_assoc _ (s ^ 2) ((1 + c)⁻¹)]
    rw [h6]
    ring_nf
    repeat' rw [h1]
    repeat' rw [h2]
    repeat' rw [mul_assoc _ (a ^ 2) ((a ^ 2 + b ^ 2)⁻¹)]
    rw [h0]
    ring_nf
  · simp only [Fin.isValue, Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    ring_nf
    repeat' rw [h1]
    ring_nf
    rw [h8]
    ring_nf
    nth_rw 4 [h5]
    nth_rw 6 [h5]
    nth_rw 7 [h5]
    nth_rw 8 [h5]
    nth_rw 9 [h5]
    nth_rw 11 [h5]
    nth_rw 13 [h5]
    ring_nf
    nth_rw 2 [h5]
    ring_nf
    repeat' rw [mul_assoc _ _ ((1 + c)⁻¹), mul_comm _ ((1 + c)⁻¹), ←mul_assoc _ ((1 + c)⁻¹) _]
    rw [h6]
    repeat' rw [mul_assoc _ _ ((1 + c)⁻¹), mul_comm _ ((1 + c)⁻¹), ←mul_assoc _ ((1 + c)⁻¹) _]
    rw [h6]
    repeat' rw [mul_assoc _ _ ((1 + c)⁻¹), mul_comm _ ((1 + c)⁻¹), ←mul_assoc _ ((1 + c)⁻¹) _]
    rw [h6]
    ring_nf
    repeat' rw [h1]
    repeat' rw [h2]
    repeat' rw [mul_assoc _ (a ^ 2) ((a ^ 2 + b ^ 2)⁻¹)]
    rw [h0]
    ring_nf

private lemma sigma_rotate' (a b : ℝ)
    (hab : a ^ 2 + b ^ 2 ≠ 0) :
    (sigma !₂[a, b]) ∘ₗ (rotate (-1) 0) = sigma !₂[-b, a] := by
  ext x i
  have : x = !₂[x 0, x 1] := by
    ext i
    fin_cases i
    · simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero]
    · simp only [Fin.mk_one, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  rw [this]
  simp only [rotate, Fin.isValue, neg_mul, one_mul, zero_mul, add_zero, neg_zero, zero_add,
    LinearMap.coe_comp, LinearMap.coe_mk, AddHom.coe_mk, Function.comp_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one, sigma_apply_fin2, mul_neg]
  have h0 : a ^ 2 * (a ^ 2 + b ^ 2)⁻¹ = 1 - b ^ 2 * (a ^ 2 + b ^ 2)⁻¹ := by
    have := div_self hab
    ring_nf at this
    rw [←this]
    ring_nf
  fin_cases i
  · simp only [Fin.isValue, Fin.zero_eta, Matrix.cons_val_zero]
    ring_nf
    repeat' rw [mul_assoc _ (a ^ 2) ((a ^ 2 + b ^ 2)⁻¹)]
    rw [h0]
    ring_nf
  · simp only [Fin.isValue, Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_fin_one, even_two,
    Even.neg_pow]
    ring_nf
    repeat' rw [add_comm (b ^ 2) (a ^ 2)]
    repeat' rw [mul_assoc _ (a ^ 2) ((a ^ 2 + b ^ 2)⁻¹)]
    rw [h0]
    ring_nf

private lemma rotate_sigma (c s a b : ℝ)
    (hab : a ^ 2 + b ^ 2 ≠ 0) (hcs : c ^ 2 + s ^ 2 = 1) (hc : c + 1 ≠ 0) :
    (rotate c s) ∘ₗ (sigma !₂[a, b]) = sigma !₂[a * (c + 1) + b * s, - a * s + b * (c + 1)] := by
  ext x i
  have : x = !₂[x 0, x 1] := by
    ext i
    fin_cases i
    · simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero]
    · simp only [Fin.mk_one, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  rw [this]
  simp only [rotate, Fin.isValue, neg_mul, LinearMap.coe_comp, LinearMap.coe_mk, AddHom.coe_mk,
    Function.comp_apply, sigma_apply_fin2, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one]
  have h0 : a ^ 2 * (a ^ 2 + b ^ 2)⁻¹ = 1 - b ^ 2 * (a ^ 2 + b ^ 2)⁻¹ := by
    have := div_self hab
    ring_nf at this
    rw [←this]
    ring_nf
  have h1 : c ^ 2 = 1 - s ^ 2 := (sub_eq_iff_eq_add.mpr hcs.symm).symm
  have h2 : b ^ 2 + a ^ 2 = a ^ 2 + b ^ 2 := add_comm _ _
  have h3 : c * b ^ 2 * 2 + c * a ^ 2 * 2 + b ^ 2 * 2 + a ^ 2 * 2
    = 2 * (c + 1) * (a ^ 2 + b ^ 2) := by ring_nf
  have h4 : (c * b ^ 2 * 2 + c * a ^ 2 * 2 + b ^ 2 * 2 + a ^ 2 * 2)⁻¹
      = 1 / 2 * (c + 1)⁻¹ * (a ^ 2 + b ^ 2)⁻¹ := by
    rw [h3, mul_inv, mul_inv, one_div]
  have h5 : (1 + c)⁻¹ = 1 - c * (1 + c)⁻¹ := by
    nth_rw 2 [←div_self hc]
    ring_nf
  have h6 : s ^ 2 * (1 + c)⁻¹ = 1 - c := by
    rw [(by rw [←hcs, add_sub_cancel_left] : s ^ 2 = 1 - c ^ 2)]
    rw [(by ring_nf : 1 - c ^ 2 = (1 - c) * (1 + c))]
    rw [mul_assoc, (by nth_rw 3 [←div_self hc]; ring_nf : (1 + c) * (1 + c)⁻¹ = 1), mul_one]
  have h7 : a ^ 2 * 2 + a ^ 2 * c * 2 + b ^ 2 * 2 + b ^ 2 * c * 2
    = 2 * (c + 1) * (a ^ 2 + b ^ 2) := by ring_nf
  have h8 : (a ^ 2 * 2 + a ^ 2 * c * 2 + b ^ 2 * 2 + b ^ 2 * c * 2)⁻¹
    = 1 / 2 * (c + 1)⁻¹ * (a ^ 2 + b ^ 2)⁻¹ := by
    rw [h7, mul_inv, mul_inv, one_div]
  fin_cases i
  · simp
    ring_nf
    repeat' rw [h1]
    repeat' rw [mul_assoc _ (a ^ 2) ((a ^ 2 + b ^ 2)⁻¹)]
    rw [h0]
    ring_nf
    rw [h4]
    ring_nf
    nth_rw 6 [h5]
    nth_rw 7 [h5]
    nth_rw 8 [h5]
    nth_rw 9 [h5]
    nth_rw 10 [h5]
    nth_rw 11 [h5]
    nth_rw 12 [h5]
    nth_rw 13 [h5]
    ring_nf
    repeat' rw [mul_assoc _ (s ^ 2) ((1 + c)⁻¹)]
    rw [h6]
    ring_nf
    repeat' rw [h1]
    repeat' rw [h2]
    repeat' rw [mul_assoc _ (a ^ 2) ((a ^ 2 + b ^ 2)⁻¹)]
    rw [h0]
    ring_nf
  · simp only [Fin.isValue, Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    ring_nf
    repeat' rw [h1]
    ring_nf
    rw [h8]
    ring_nf
    nth_rw 4 [h5]
    nth_rw 6 [h5]
    nth_rw 7 [h5]
    nth_rw 8 [h5]
    nth_rw 9 [h5]
    nth_rw 11 [h5]
    nth_rw 13 [h5]
    ring_nf
    nth_rw 2 [h5]
    ring_nf
    repeat' rw [mul_assoc _ _ ((1 + c)⁻¹), mul_comm _ ((1 + c)⁻¹), ←mul_assoc _ ((1 + c)⁻¹) _]
    rw [h6]
    repeat' rw [mul_assoc _ _ ((1 + c)⁻¹), mul_comm _ ((1 + c)⁻¹), ←mul_assoc _ ((1 + c)⁻¹) _]
    rw [h6]
    repeat' rw [mul_assoc _ _ ((1 + c)⁻¹), mul_comm _ ((1 + c)⁻¹), ←mul_assoc _ ((1 + c)⁻¹) _]
    rw [h6]
    ring_nf
    repeat' rw [h1]
    repeat' rw [mul_assoc _ (a ^ 2) ((a ^ 2 + b ^ 2)⁻¹)]
    rw [h0]
    ring_nf

private lemma rotate_sigma' (a b : ℝ)
    (hab : a ^ 2 + b ^ 2 ≠ 0) :
    (rotate (-1) 0) ∘ₗ (sigma !₂[a, b]) = sigma !₂[-b, a] := by
  ext x i
  have : x = !₂[x 0, x 1] := by
    ext i
    fin_cases i
    · simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero]
    · simp only [Fin.mk_one, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  rw [this]
  simp only [rotate, Fin.isValue, neg_mul, one_mul, zero_mul, add_zero, neg_zero, zero_add,
    LinearMap.coe_comp, LinearMap.coe_mk, AddHom.coe_mk, Function.comp_apply, sigma_apply_fin2,
    Matrix.cons_val_zero, neg_sub, Matrix.cons_val_one, Matrix.cons_val_fin_one, mul_neg, even_two,
    Even.neg_pow]
  have h0 : a ^ 2 * (a ^ 2 + b ^ 2)⁻¹ = 1 - b ^ 2 * (a ^ 2 + b ^ 2)⁻¹ := by
    have := div_self hab
    ring_nf at this
    rw [←this]
    ring_nf
  fin_cases i
  · simp only [Fin.isValue, Fin.zero_eta, Matrix.cons_val_zero]
    ring_nf
    rw [mul_comm (a ^ 2) _, mul_assoc _ (a ^ 2) _, h0]
    ring_nf
  · simp only [Fin.isValue, Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    ring_nf
    rw [mul_comm (a ^ 2) _, mul_assoc _ (a ^ 2) _, add_comm (b ^ 2) (a ^ 2), h0]
    ring_nf

private lemma gl_of_equiv_of_linear_mul
    {f : (EuclideanSpace ℝ (Fin 2)) →ₗ[ℝ] (EuclideanSpace ℝ (Fin 2))}
    {finv : (EuclideanSpace ℝ (Fin 2)) →ₗ[ℝ] (EuclideanSpace ℝ (Fin 2))}
    {h1 : f ∘ₗ finv = LinearMap.id} {h2 : finv ∘ₗ f = LinearMap.id}
    {g : (EuclideanSpace ℝ (Fin 2)) →ₗ[ℝ] (EuclideanSpace ℝ (Fin 2))}
    {ginv : (EuclideanSpace ℝ (Fin 2)) →ₗ[ℝ] (EuclideanSpace ℝ (Fin 2))}
    {h3 : g ∘ₗ ginv = LinearMap.id} {h4 : ginv ∘ₗ g = LinearMap.id} :
    LinearMap.GeneralLinearGroup.ofLinearEquiv (LinearEquiv.ofLinear f finv h1 h2) *
    LinearMap.GeneralLinearGroup.ofLinearEquiv (LinearEquiv.ofLinear g ginv h3 h4) =
    LinearMap.GeneralLinearGroup.ofLinearEquiv (LinearEquiv.ofLinear (f ∘ₗ g) (ginv ∘ₗ finv) (by
      rw [LinearMap.comp_assoc]
      nth_rw 2 [←LinearMap.comp_assoc]
      simp only [h3, LinearMap.id_comp, h1]) (by
      rw [LinearMap.comp_assoc]
      nth_rw 2 [←LinearMap.comp_assoc]
      simp only [h4, LinearMap.id_comp, h2]
    )) := by
  simp_all only
  rfl

private lemma gl_of_equiv_of_linear_eq
    {f : (EuclideanSpace ℝ (Fin 2)) →ₗ[ℝ] (EuclideanSpace ℝ (Fin 2))}
    {finv : (EuclideanSpace ℝ (Fin 2)) →ₗ[ℝ] (EuclideanSpace ℝ (Fin 2))}
    {h1 : f ∘ₗ finv = LinearMap.id} {h2 : finv ∘ₗ f = LinearMap.id}
    {g : (EuclideanSpace ℝ (Fin 2)) →ₗ[ℝ] (EuclideanSpace ℝ (Fin 2))}
    {ginv : (EuclideanSpace ℝ (Fin 2)) →ₗ[ℝ] (EuclideanSpace ℝ (Fin 2))}
    {h3 : g ∘ₗ ginv = LinearMap.id} {h4 : ginv ∘ₗ g = LinearMap.id} :
    LinearMap.GeneralLinearGroup.ofLinearEquiv (LinearEquiv.ofLinear f finv h1 h2) =
    LinearMap.GeneralLinearGroup.ofLinearEquiv (LinearEquiv.ofLinear g ginv h3 h4) ↔ f = g := by
  constructor
  · intro h
    ext x
    have : (LinearMap.GeneralLinearGroup.ofLinearEquiv
      (LinearEquiv.ofLinear f finv h1 h2)).toLinearEquiv x =
      (LinearMap.GeneralLinearGroup.ofLinearEquiv
      (LinearEquiv.ofLinear g ginv h3 h4)).toLinearEquiv x := by rw [h]
    simp only [LinearMap.GeneralLinearGroup.coe_toLinearEquiv,
      LinearMap.GeneralLinearGroup.coe_ofLinearEquiv, LinearEquiv.ofLinear_apply] at this
    simp only [this]
  · intro h
    ext x
    simp only [LinearMap.GeneralLinearGroup.coe_ofLinearEquiv, LinearEquiv.ofLinear_apply, h]

private lemma gl_of_equiv_of_linear_id
    {f : (EuclideanSpace ℝ (Fin 2)) →ₗ[ℝ] (EuclideanSpace ℝ (Fin 2))}
    {finv : (EuclideanSpace ℝ (Fin 2)) →ₗ[ℝ] (EuclideanSpace ℝ (Fin 2))}
    {h1 : f ∘ₗ finv = LinearMap.id} {h2 : finv ∘ₗ f = LinearMap.id} :
    LinearMap.GeneralLinearGroup.ofLinearEquiv (LinearEquiv.ofLinear f finv h1 h2) = 1 ↔
    f = LinearMap.id := by
  constructor
  · intro h
    ext x
    have : (LinearMap.GeneralLinearGroup.ofLinearEquiv
      (LinearEquiv.ofLinear f finv h1 h2)).toLinearEquiv x = x := by simp only [h,
        LinearMap.GeneralLinearGroup.coe_toLinearEquiv, Units.val_one, End.one_apply]
    simp only [LinearMap.GeneralLinearGroup.coe_toLinearEquiv,
      LinearMap.GeneralLinearGroup.coe_ofLinearEquiv, LinearEquiv.ofLinear_apply] at this
    simp only [this, LinearMap.id_coe, id_eq]
  · intro h
    ext x
    simp only [h, LinearMap.GeneralLinearGroup.coe_ofLinearEquiv, LinearEquiv.ofLinear_apply,
      LinearMap.id_coe, id_eq, Units.val_one, End.one_apply]

-- end ldy
-- start wzt

noncomputable def sigma_gl₀ (α : V) (h0 : α ≠ 0) : LinearMap.GeneralLinearGroup ℝ V := by
  have : (sigma α) ∘ₗ (sigma α) = LinearMap.id := by
    rw [←End.mul_eq_comp, ←pow_two,
      reflection_twice_eq_id α h0, End.one_eq_id]
  exact LinearMap.GeneralLinearGroup.ofLinearEquiv
    (LinearEquiv.ofLinear (sigma α) (sigma α) this this)

lemma sigma_gl_eq_sigma_gl₀ {Φ : Finset V} [RootSystem' Φ] (α : Φ) : sigma_gl α = sigma_gl₀ α.1 (RootSystem'.hsys α.1 α.2).1 := by
  simp only [sigma_gl, sigma_gl₀]

lemma ne_zero_2d {a b : ℝ} (h : a ^ 2 + b ^ 2 ≠ 0) : !₂[a, b] ≠ 0 := by aesop

lemma sigma_gl₀_eq (a b c d : ℝ) (hab : a ^ 2 + b ^ 2 ≠ 0) (hcd : c ^ 2 + d ^ 2 ≠ 0) :
    (h : a * d = b * c) → sigma_gl₀ !₂[a, b] (ne_zero_2d hab) = sigma_gl₀ !₂[c, d] (ne_zero_2d hcd) := by
  intro h
  simp only [sigma_gl₀, sigma_eq _ _ _ _ hab hcd h]

noncomputable def unity (n : ℕ) (k : Fin n) := !₂[Real.cos (2 * Real.pi / n * k), Real.sin (2 * Real.pi / n * k)]

lemma unity_ne_zero {n : ℕ} {k : Fin n} : unity n k ≠ 0 := by
  simp only [unity, ne_eq, WithLp.toLp_eq_zero, Matrix.cons_eq_zero_iff, Matrix.zero_empty, and_true, not_and, Real.cos_eq_zero_iff_sin_eq]
  rintro (h | h)
  all_goals simp_all

noncomputable def sigma_unity (n : ℕ) (k : Fin n) := sigma_gl₀ (unity n k) unity_ne_zero

/--
Definition of dihedral group of order (size) n (n should be even)
-/
def DihedralGroup (n : ℕ) : Subgroup (LinearMap.GeneralLinearGroup ℝ (EuclideanSpace ℝ (Fin 2))) := Subgroup.closure (Set.range (sigma_unity n))

noncomputable def sigma_unity_d (n : ℕ) (k : Fin n) : DihedralGroup n := by
  refine ⟨sigma_unity n k, ?_⟩
  simp only [DihedralGroup]
  apply Subgroup.mem_closure_of_mem
  use k

lemma wely_group_A1xA1 : WeylGroup A1xA1 = DihedralGroup 4 := by
  simp [WeylGroup, DihedralGroup]
  have : Set.range (@sigma_gl _ _ _ _ A1xA1 _) = Set.range (sigma_unity 4) := by
    rw [←EquivLike.range_comp sigma_gl A1xA1_fin]
    congr
    funext x
    fin_cases x
    all_goals simp only [A1xA1_fin, Fin.zero_eta, Fin.isValue, Function.comp_apply, Equiv.ofBijective_apply, sigma_gl_eq_sigma_gl₀,
    sigma_unity, unity, CharP.cast_eq_zero, mul_zero, ← exp_ofReal_mul_I_re, ofReal_zero, zero_mul,
    exp_zero, one_re, ← exp_ofReal_mul_I_im, one_im]
    all_goals simp only [exp_unity_mul]
    all_goals simp only [Nat.cast_ofNat, pow_one]
    · simp [exp_two_pi_div_four_mul_I]
    · simp [exp_two_pi_div_four_mul_I]
    · simp [exp_two_pi_div_four_mul_I]
  rw [this]

lemma wely_group_A2 : WeylGroup A2 = DihedralGroup 6 := by
  simp [WeylGroup, DihedralGroup]
  have : Set.range (@sigma_gl _ _ _ _ A2 _) = Set.range (sigma_unity 6) := by
    rw [←EquivLike.range_comp sigma_gl A2_fin]
    congr
    funext x
    fin_cases x
    all_goals simp only [A2_fin, Fin.zero_eta, Fin.isValue, Function.comp_apply, Equiv.ofBijective_apply, sigma_gl_eq_sigma_gl₀,
    sigma_unity, unity, CharP.cast_eq_zero, mul_zero, ← exp_ofReal_mul_I_re, ofReal_zero, zero_mul,
    exp_zero, one_re, ← exp_ofReal_mul_I_im, one_im]
    all_goals simp only [exp_unity_mul]
    all_goals simp only [Nat.cast_ofNat, pow_one]
    · simp [exp_two_pi_div_six_mul_I]
    · simp [exp_two_pi_div_six_mul_I_2]
    · simp [exp_two_pi_div_six_mul_I_3]
    · simp [exp_two_pi_div_six_mul_I_4]
    · simp [exp_two_pi_div_six_mul_I_5]
  rw [this]

lemma wely_group_B2 : WeylGroup B2 = DihedralGroup 8 := by
  simp [WeylGroup, DihedralGroup]
  have : Set.range (@sigma_gl _ _ _ _ B2 _) = Set.range (sigma_unity 8) := by
    rw [←EquivLike.range_comp sigma_gl B2_fin]
    congr
    funext x
    fin_cases x
    all_goals simp only [B2_fin, Fin.zero_eta, Fin.isValue, Function.comp_apply, Equiv.ofBijective_apply, sigma_gl_eq_sigma_gl₀,
    sigma_unity, unity, CharP.cast_eq_zero, mul_zero, ← exp_ofReal_mul_I_re, ofReal_zero, zero_mul,
    exp_zero, one_re, ← exp_ofReal_mul_I_im, one_im]
    all_goals simp only [exp_unity_mul]
    all_goals simp only [Nat.cast_ofNat, pow_one]
    · simp [exp_two_pi_div_eight_mul_I]; apply sigma_gl₀_eq; all_goals norm_num
    · simp [exp_two_pi_div_eight_mul_I_2];
    · simp [exp_two_pi_div_eight_mul_I_3]; apply sigma_gl₀_eq; all_goals norm_num
      all_goals field_simp
      norm_num
    · simp [exp_two_pi_div_eight_mul_I_4];
    · simp [exp_two_pi_div_eight_mul_I_5]; apply sigma_gl₀_eq; all_goals norm_num
    · simp [exp_two_pi_div_eight_mul_I_6];
    · simp [exp_two_pi_div_eight_mul_I_7]; apply sigma_gl₀_eq; all_goals norm_num
      all_goals field_simp
      norm_num
  rw [this]

lemma wely_group_G2 : WeylGroup G2 = DihedralGroup 12 := by
  simp [WeylGroup, DihedralGroup]
  have : Set.range (@sigma_gl _ _ _ _ G2 _) = Set.range (sigma_unity 12) := by
    rw [←EquivLike.range_comp sigma_gl G2_fin]
    congr
    funext x
    fin_cases x
    all_goals simp only [G2_fin, Fin.zero_eta, Fin.isValue, Function.comp_apply, Equiv.ofBijective_apply, sigma_gl_eq_sigma_gl₀,
    sigma_unity, unity, CharP.cast_eq_zero, mul_zero, ← exp_ofReal_mul_I_re, ofReal_zero, zero_mul,
    exp_zero, one_re, ← exp_ofReal_mul_I_im, one_im]
    all_goals simp only [exp_unity_mul]
    all_goals simp only [Nat.cast_ofNat, pow_one]
    · simp [exp_two_pi_div_twelve_mul_I]; apply sigma_gl₀_eq; all_goals norm_num; all_goals field_simp; norm_num
    · simp [exp_two_pi_div_twelve_mul_I_2];
    · simp [exp_two_pi_div_twelve_mul_I_3]; apply sigma_gl₀_eq; all_goals norm_num;
    · simp [exp_two_pi_div_twelve_mul_I_4];
    · simp [exp_two_pi_div_twelve_mul_I_5]; apply sigma_gl₀_eq; all_goals norm_num; all_goals field_simp; norm_num
    · simp [exp_two_pi_div_twelve_mul_I_6];
    · simp [exp_two_pi_div_twelve_mul_I_7]; apply sigma_gl₀_eq; all_goals norm_num; all_goals field_simp; norm_num
    · simp [exp_two_pi_div_twelve_mul_I_8];
    · simp [exp_two_pi_div_twelve_mul_I_9]; apply sigma_gl₀_eq; all_goals norm_num;
    · simp [exp_two_pi_div_twelve_mul_I_10];
    · simp [exp_two_pi_div_twelve_mul_I_11]; apply sigma_gl₀_eq; all_goals norm_num; all_goals field_simp; norm_num
  rw [this]

-- end wzt

end MyRootSystem
