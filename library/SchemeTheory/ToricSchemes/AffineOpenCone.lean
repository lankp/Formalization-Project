/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import SchemeTheory.ToricSchemes.AffineNeighbourhood
import SchemeTheory.Schemes.Schemes.ZariskiAndSeparation.Separated
import SchemeTheory.ToricSchemes.StableOpen

/-!
# The cones of the stable affine open subschemes of a toric variety

Let `Z` be a normal toric variety for the torus $\mathrm{Spec}\,k[M]$.  An affine open subscheme `W`
that is stable under the torus and contains it has a cone: the elements of
$ℝ ⊗ \mathrm{Hom}(M, ℤ)$ on which every monomial that is regular on `W` is nonnegative.  It is
rational and determines `W` as a scheme over the torus, and the cone of an intersection is the
intersection of the cones.

## Main definitions

* `DCAG.Toric.regularMonoid`: the monomials that are regular on an open subscheme.
* `DCAG.Toric.coneOf`: the cone of an open subscheme.

## Main results

* `DCAG.Toric.isRationalCone_coneOf`, `DCAG.Toric.dualMonoid_coneOf`,
  `DCAG.Toric.range_restrictTorus_eq`: the cone is rational and gives the ring of functions.
* `DCAG.Toric.coneOf_inf`: the cone of an intersection.
* `DCAG.Toric.exists_isOpenImmersion_spec`: the open subscheme is $\mathrm{Spec}\,k[σ^∨ ∩ M]$.

## References

* [David A. Cox, John B. Little and Henry K. Schenck, *Toric varieties*, 3.1]

## Tags

toric variety, cone, affine open subscheme
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory MonoidalCategory CartesianMonoidalCategory MonObj
open scoped TensorProduct

universe u

namespace DCAG.Toric

variable {k : Type u} [Field k] {M : Type u} [AddCommGroup M] {Z : Over (Spec (.of k))}
  [ModObj (splitTorus k M) Z] (i : splitTorus k M ⟶ Z) [IsToricVariety i]

/-- The submonoid of the elements of `M` whose monomial is regular on the open subscheme `W`. -/
def regularMonoid (W : Z.left.Opens) : AddSubmonoid M where
  carrier := {u | ∀ x ∈ W, (chart i).toFunctionField (.single u 1) ∈ Z.left.regularAt x}
  zero_mem' x _ := by
    rw [← AddMonoidAlgebra.one_def, map_one]
    exact one_mem _
  add_mem' {u v} hu hv x hx := by
    have h : (.single (u + v) 1 : AddMonoidAlgebra k M) = .single u 1 * .single v 1 := by
      rw [AddMonoidAlgebra.single_mul_single, _root_.mul_one]
    rw [h, map_mul]
    exact Subring.mul_mem _ (hu x hx) (hv x hx)

theorem mem_regularMonoid {W : Z.left.Opens} {u : M} : u ∈ regularMonoid i W ↔
    ∀ x ∈ W, (chart i).toFunctionField (.single u 1) ∈ Z.left.regularAt x :=
  .rfl

theorem regularMonoid_anti {W W' : Z.left.Opens} (h : W ≤ W') :
    regularMonoid i W' ≤ regularMonoid i W :=
  fun _ hu x hx ↦ hu x (h hx)

/-- The cone of the open subscheme `W` of a toric variety: the elements of
$ℝ ⊗ \mathrm{Hom}(M, ℤ)$ on which the monomials that are regular on `W` are nonnegative. -/
def coneOf (W : Z.left.Opens) : PointedCone ℝ (ℝ ⊗[ℤ] Module.Dual ℤ M) where
  carrier := {v | ∀ u ∈ regularMonoid i W, 0 ≤ characterPairing ℝ u v}
  zero_mem' := by simp
  add_mem' hv hw u hu := by simpa using add_nonneg (hv u hu) (hw u hu)
  smul_mem' a v hv u hu :=
    (map_smul (characterPairing ℝ u) (a : ℝ) v).ge.trans' (mul_nonneg a.2 (hv u hu))

theorem mem_coneOf {W : Z.left.Opens} {v : ℝ ⊗[ℤ] Module.Dual ℤ M} :
    v ∈ coneOf i W ↔ ∀ u ∈ regularMonoid i W, 0 ≤ characterPairing ℝ u v :=
  .rfl

omit [ModObj (splitTorus k M) Z] [IsToricVariety i] in
/-- An open subscheme that contains the torus is not empty. -/
theorem nonempty_of_top_le_preimage {W : Z.left.Opens} (hT : ⊤ ≤ i.left ⁻¹ᵁ W) : Nonempty W :=
  ⟨⟨_, hT (TopologicalSpace.Opens.mem_top
    (Classical.arbitrary (Spec (.of (AddMonoidAlgebra k M)))))⟩⟩

/-- For an open subscheme that contains the torus, a monomial is regular on it exactly when it is
the restriction of a function. -/
theorem mem_regularMonoid_iff_mem_range {W : Z.left.Opens} (hT : ⊤ ≤ i.left ⁻¹ᵁ W) {u : M} :
    u ∈ regularMonoid i W ↔ .single u 1 ∈ (restrictTorus i W hT).range := by
  have := nonempty_of_top_le_preimage i hT
  constructor
  · intro hu
    obtain ⟨s, hs⟩ := Scheme.exists_germToFunctionField_eq_of_forall_mem_regularAt hu
    refine ⟨s, (chart i).toFunctionField_injective ?_⟩
    exact ((chart i).toFunctionField_appSpec hT s).trans hs
  · rintro ⟨s, hs⟩ x hx
    rw [← hs]
    exact (congrArg (· ∈ Z.left.regularAt x) ((chart i).toFunctionField_appSpec hT s)).mpr
      (Scheme.germToFunctionField_mem_regularAt hx s)

section Affine

variable [Infinite k] [Module.Free ℤ M] [Module.Finite ℤ M] {W : Z.left.Opens}

private theorem coneOf_spec (hW : IsAffineOpen W) (hs : IsStable (splitTorus k M) W)
    (hT : ⊤ ≤ i.left ⁻¹ᵁ W) :
    IsRationalCone (coneOf i W) ∧ dualMonoid (coneOf i W) = regularMonoid i W ∧
      (restrictTorus i W hT).range = (monoidSubalgebra k (regularMonoid i W)).toSubring := by
  obtain ⟨-, σ, ⟨h1, h2⟩, -⟩ := existsUnique_isRationalCone i hW hs hT
  have h3 : dualMonoid σ = regularMonoid i W := by
    ext u
    rw [mem_regularMonoid_iff_mem_range i hT, h2]
    exact single_one_mem_monoidSubalgebra.symm
  have h4 : coneOf i W = σ := by
    ext v
    rw [mem_coneOf, h1.mem_iff, h3]
  rw [h4]
  exact ⟨h1, h3, h3 ▸ h2⟩

/-- The cone of a stable affine open subscheme that contains the torus is rational and contains no
line. -/
theorem isRationalCone_coneOf (hW : IsAffineOpen W) (hs : IsStable (splitTorus k M) W)
    (hT : ⊤ ≤ i.left ⁻¹ᵁ W) : IsRationalCone (coneOf i W) :=
  (coneOf_spec i hW hs hT).1

/-- The elements of `M` that are nonnegative on the cone of `W` are those whose monomial is regular
on `W`. -/
theorem dualMonoid_coneOf (hW : IsAffineOpen W) (hs : IsStable (splitTorus k M) W)
    (hT : ⊤ ≤ i.left ⁻¹ᵁ W) : dualMonoid (coneOf i W) = regularMonoid i W :=
  (coneOf_spec i hW hs hT).2.1

/-- The ring of functions on `W` is $k[σ^∨ ∩ M]$ for the cone `σ` of `W`. -/
theorem range_restrictTorus_eq (hW : IsAffineOpen W) (hs : IsStable (splitTorus k M) W)
    (hT : ⊤ ≤ i.left ⁻¹ᵁ W) :
    (restrictTorus i W hT).range = (monoidSubalgebra k (dualMonoid (coneOf i W))).toSubring :=
  dualMonoid_coneOf i hW hs hT ▸ (coneOf_spec i hW hs hT).2.2

/-- The monomials that are regular on an intersection are the products of monomials that are regular
on the two open subschemes, because `Z` is separated. -/
theorem regularMonoid_inf {W₁ W₂ : Z.left.Opens} (hW₁ : IsAffineOpen W₁)
    (hs₁ : IsStable (splitTorus k M) W₁) (hT₁ : ⊤ ≤ i.left ⁻¹ᵁ W₁) (hW₂ : IsAffineOpen W₂)
    (hs₂ : IsStable (splitTorus k M) W₂) (hT₂ : ⊤ ≤ i.left ⁻¹ᵁ W₂) :
    regularMonoid i (W₁ ⊓ W₂) = regularMonoid i W₁ ⊔ regularMonoid i W₂ := by
  refine le_antisymm (fun u hu ↦ ?_)
    (sup_le (regularMonoid_anti i inf_le_left) (regularMonoid_anti i inf_le_right))
  have : IsSeparated Z.hom := inferInstance
  have hT : ⊤ ≤ i.left ⁻¹ᵁ (W₁ ⊓ W₂) := fun x hx ↦ ⟨hT₁ hx, hT₂ hx⟩
  obtain ⟨s, hs⟩ := (mem_regularMonoid_iff_mem_range i hT).1 hu
  obtain ⟨t, rfl⟩ := sectionTensorMap_surjective_of_isSeparated Z.hom W₁ W₂ hW₁ hW₂ ⊤
    (isAffineOpen_top _) le_top le_top s
  have key (W : Z.left.Opens) (hW : IsAffineOpen W) (hs : IsStable (splitTorus k M) W)
      (hT' : ⊤ ≤ i.left ⁻¹ᵁ W) (h : W₁ ⊓ W₂ ≤ W)
      (h' : regularMonoid i W ≤ regularMonoid i W₁ ⊔ regularMonoid i W₂) (a : Γ(Z.left, W)) :
      restrictTorus i (W₁ ⊓ W₂) hT (Z.left.presheaf.map (homOfLE h).op a) ∈
        monoidSubalgebra k (regularMonoid i W₁ ⊔ regularMonoid i W₂) := by
    have h1 : restrictTorus i (W₁ ⊓ W₂) hT (Z.left.presheaf.map (homOfLE h).op a) =
        restrictTorus i W hT' a := congr($((chart i).map_comp_appSpec hT h) a)
    have h2 : restrictTorus i W hT' a ∈ (restrictTorus i W hT').range := ⟨a, rfl⟩
    rw [(coneOf_spec i hW hs hT').2.2] at h2
    rw [h1, mem_monoidSubalgebra]
    exact ((mem_monoidSubalgebra k).1 h2).trans h'
  have h1 (t) : restrictTorus i (W₁ ⊓ W₂) hT (sectionTensorMap Z.left W₁ W₂ t) ∈
      monoidSubalgebra k (regularMonoid i W₁ ⊔ regularMonoid i W₂) := by
    induction t using TensorProduct.inductionOn with
    | add x y hx hy => rw [map_add, map_add]; exact add_mem hx hy
    | tmul a b =>
      rw [sectionTensorMap, Algebra.TensorProduct.lift_tmul, map_mul]
      exact mul_mem (key W₁ hW₁ hs₁ hT₁ inf_le_left le_sup_left a)
        (key W₂ hW₂ hs₂ hT₂ inf_le_right le_sup_right b)
  exact single_one_mem_monoidSubalgebra.1 (hs ▸ h1 t)

omit [Infinite k] [Module.Free ℤ M] [Module.Finite ℤ M] in
/-- The intersection of two stable open subschemes is stable. -/
theorem IsStable.inf {W₁ W₂ : Z.left.Opens} (hs₁ : IsStable (splitTorus k M) W₁)
    (hs₂ : IsStable (splitTorus k M) W₂) : IsStable (splitTorus k M) (W₁ ⊓ W₂) :=
  congrArg₂ (· ⊓ ·) hs₁ hs₂

/-- The cone of an intersection is the intersection of the cones. -/
theorem coneOf_inf {W₁ W₂ : Z.left.Opens} (hW₁ : IsAffineOpen W₁)
    (hs₁ : IsStable (splitTorus k M) W₁) (hT₁ : ⊤ ≤ i.left ⁻¹ᵁ W₁) (hW₂ : IsAffineOpen W₂)
    (hs₂ : IsStable (splitTorus k M) W₂) (hT₂ : ⊤ ≤ i.left ⁻¹ᵁ W₂) :
    coneOf i (W₁ ⊓ W₂) = coneOf i W₁ ⊓ coneOf i W₂ := by
  ext v
  rw [Submodule.mem_inf, mem_coneOf, mem_coneOf, mem_coneOf,
    regularMonoid_inf i hW₁ hs₁ hT₁ hW₂ hs₂ hT₂]
  refine ⟨fun h ↦ ⟨fun u hu ↦ h u (AddSubmonoid.mem_sup_left hu),
    fun u hu ↦ h u (AddSubmonoid.mem_sup_right hu)⟩, fun ⟨h1, h2⟩ u hu ↦ ?_⟩
  obtain ⟨a, ha, b, hb, rfl⟩ := AddSubmonoid.mem_sup.1 hu
  simpa using add_nonneg (h1 a ha) (h2 b hb)

/-- For a stable affine open subscheme `W` that contains the torus, with cone `σ`, there is an open
immersion of $\mathrm{Spec}\,k[σ^∨ ∩ M]$ with image `W` whose restriction to the torus is the given
one. -/
theorem exists_isOpenImmersion_spec (hW : IsAffineOpen W)
    (hs : IsStable (splitTorus k M) W) (hT : ⊤ ≤ i.left ⁻¹ᵁ W) :
    ∃ j : Spec (.of (monoidSubalgebra k (dualMonoid (coneOf i W)))) ⟶ Z.left,
      ∃ _ : IsOpenImmersion j, j.opensRange = W ∧
      Spec.map (CommRingCat.ofHom (monoidSubalgebra k (dualMonoid (coneOf i W))).val.toRingHom) ≫
        j = i.left := by
  have h1 := range_restrictTorus_eq i hW hs hT
  have hmem (s : Γ(Z.left, W)) :
      restrictTorus i W hT s ∈ monoidSubalgebra k (dualMonoid (coneOf i W)) :=
    h1.le ⟨s, rfl⟩
  let f : Γ(Z.left, W) →+* monoidSubalgebra k (dualMonoid (coneOf i W)) :=
    (restrictTorus i W hT).codRestrict (monoidSubalgebra k (dualMonoid (coneOf i W))) hmem
  have hf : Function.Bijective f := by
    refine ⟨fun a b h ↦ (existsUnique_isRationalCone i hW hs hT).1 congr(($h).1), fun ⟨a, ha⟩ ↦ ?_⟩
    obtain ⟨s, hs⟩ := h1.ge ha
    exact ⟨s, Subtype.ext hs⟩
  have : IsIso (CommRingCat.ofHom f) := (ConcreteCategory.isIso_iff_bijective _).2 hf
  refine ⟨Spec.map (CommRingCat.ofHom f) ≫ hW.fromSpec, inferInstance, ?_, ?_⟩
  · rw [Scheme.Hom.opensRange_comp_of_isIso, hW.opensRange_fromSpec]
  · have h2 : CommRingCat.ofHom f ≫ CommRingCat.ofHom
        (monoidSubalgebra k (dualMonoid (coneOf i W))).val.toRingHom = (chart i).appSpec W hT := rfl
    rw [← Spec.map_comp_assoc, h2]
    exact (chart i).specMap_appSpec_fromSpec hW hT

end Affine

/-- Where a function that restricts to the monomial `u` is invertible, the monomial `-u` is
regular. -/
theorem neg_mem_regularMonoid_basicOpen {W : Z.left.Opens} [Nonempty W] {s : Γ(Z.left, W)} {u : M}
    (hs : Z.left.germToFunctionField W s = (chart i).toFunctionField (.single u 1)) :
    -u ∈ regularMonoid i (Z.left.basicOpen s) := fun x hx ↦ by
  have h1 := ((Scheme.mem_basicOpen_iff_inv_mem_regularAt (Z.left.basicOpen_le s hx) s).1 hx).2
  rwa [hs, inv_toFunctionField_single] at h1

/-- Let `s` be a function on the affine open subscheme `W` that restricts to the monomial `u`.  The
cone of the open subscheme where `s` is invertible consists of the elements of the cone of `W` on
which `u` vanishes. -/
theorem mem_coneOf_basicOpen_iff {W : Z.left.Opens} [Nonempty W] (hW : IsAffineOpen W)
    {s : Γ(Z.left, W)} {u : M}
    (hs : Z.left.germToFunctionField W s = (chart i).toFunctionField (.single u 1))
    {v : ℝ ⊗[ℤ] Module.Dual ℤ M} :
    v ∈ coneOf i (Z.left.basicOpen s) ↔ v ∈ coneOf i W ∧ characterPairing ℝ u v = 0 := by
  have hu : u ∈ regularMonoid i W := fun x hx ↦
    hs ▸ Scheme.germToFunctionField_mem_regularAt hx s
  constructor
  · intro hv
    have hv' : v ∈ coneOf i W := fun x hx ↦ hv x (regularMonoid_anti i (Z.left.basicOpen_le s) hx)
    have h1 := hv _ (neg_mem_regularMonoid_basicOpen i hs)
    rw [map_neg] at h1
    exact ⟨hv', le_antisymm (by simpa using h1) (hv' u hu)⟩
  · rintro ⟨hv, h0⟩ x hx
    suffices ∃ n : ℕ, x + n • u ∈ regularMonoid i W by
      obtain ⟨n, hn⟩ := this
      simpa [h0] using hv _ hn
    obtain h | h := isEmpty_or_nonempty (Z.left.basicOpen s)
    · have h1 : (chart i).toFunctionField (.single u 1) ≠ 0 :=
        left_ne_zero_of_mul_eq_one (toFunctionField_single_mul_neg i u)
      have h2 : s = 0 := by
        rw [← basicOpen_eq_bot_iff]
        exact (TopologicalSpace.Opens.not_nonempty_iff_eq_bot _).1 fun ⟨x, hx⟩ ↦ h.false ⟨x, hx⟩
      exact absurd (by rw [← hs, h2, map_zero]) h1
    obtain ⟨t, ht⟩ := Scheme.exists_germToFunctionField_eq_of_forall_mem_regularAt hx
    have := hW.isLocalization_basicOpen s
    obtain ⟨n, a, ha⟩ := IsLocalization.Away.surj s t
    have hres (b : Γ(Z.left, W)) : Z.left.germToFunctionField (Z.left.basicOpen s)
        (algebraMap Γ(Z.left, W) Γ(Z.left, Z.left.basicOpen s) b) =
        Z.left.germToFunctionField W b :=
      Z.left.presheaf.germ_res_apply (homOfLE (Z.left.basicOpen_le s)) _ _ b
    have h1 := congrArg (Z.left.germToFunctionField (Z.left.basicOpen s)) ha
    rw [map_mul, map_pow, hres, hres, hs, ht, ← map_pow, ← map_mul, AddMonoidAlgebra.single_pow,
      AddMonoidAlgebra.single_mul_single, one_pow, _root_.mul_one] at h1
    exact ⟨n, fun y hy ↦ h1 ▸ Scheme.germToFunctionField_mem_regularAt hy a⟩

section AlgClosed

variable [IsAlgClosed k] [Module.Free ℤ M] [Module.Finite ℤ M]

omit [Module.Free ℤ M] in
/-- Let `s` be a function on the stable open subscheme `W` that restricts to a monomial.  The open
subscheme where `s` is invertible is stable and contains the torus. -/
theorem isStable_basicOpen {W : Z.left.Opens} [Nonempty W] (hs : IsStable (splitTorus k M) W)
    (hT : ⊤ ≤ i.left ⁻¹ᵁ W) {s : Γ(Z.left, W)} {u : M}
    (h : Z.left.germToFunctionField W s = (chart i).toFunctionField (.single u 1)) :
    IsStable (splitTorus k M) (Z.left.basicOpen s) ∧ ⊤ ≤ i.left ⁻¹ᵁ Z.left.basicOpen s := by
  refine ⟨isStable_of_forall_translate_preimage
    (translateLeft_preimage_basicOpen i hs.translate_preimage h), ?_⟩
  have h1 : (chart i).appSpec W hT s = .single u 1 :=
    (chart i).toFunctionField_injective (((chart i).toFunctionField_appSpec hT s).trans h)
  refine ((chart i).preimage_basicOpen_eq hT s).ge.trans' ?_
  rw [h1]
  have h2 : IsUnit (AddMonoidAlgebra.single u 1 : AddMonoidAlgebra k M) :=
    .of_mul_eq_one (.single (-u) 1) (by
      rw [AddMonoidAlgebra.single_mul_single, add_neg_cancel, _root_.mul_one,
        AddMonoidAlgebra.one_def])
  exact fun x _ hx ↦ x.2.ne_top (Ideal.eq_top_of_isUnit_mem _ hx h2)

end AlgClosed

end DCAG.Toric
