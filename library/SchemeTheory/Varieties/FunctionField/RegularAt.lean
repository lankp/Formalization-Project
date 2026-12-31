/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.Separated
public import Mathlib.AlgebraicGeometry.Noetherian
public import SchemeTheory.MorphismsOfSchemes.DimensionFormula.FunctionField
public import SchemeTheory.PropertiesOfSchemes.Normal
import Mathlib.Tactic.FieldSimp
import Preliminaries.CommutativeAlgebra.NormalExtension.Basic
import SchemeTheory.Divisors.PuncturedSpectrumAffineCriterion

/-!
# Rational functions that are regular at a point

For a point `x` of an integral scheme `X`, the local ring at `x` is a subring of the function field.

## Main definitions

* `AlgebraicGeometry.Scheme.regularAt`: the subring of the rational functions regular at `x`.

## Main results

* `AlgebraicGeometry.Scheme.exists_germToFunctionField_eq_of_forall_mem_regularAt`: a rational
  function that is regular at all points of `V` is a function on `V`.
* `AlgebraicGeometry.Scheme.mem_regularAt_of_forall_coheight_eq_one`: on a normal scheme it is
  enough to look at the points of codimension one.
* `AlgebraicGeometry.Scheme.functionFieldMap_div_mem_regularAt`: an automorphism that fixes a point
  `x` of codimension one of a normal scheme changes a rational function by a unit at `x`.
* `AlgebraicGeometry.Scheme.exists_specializes_of_notMem_isAffineOpen`: a point outside an affine
  open subscheme is a specialization of a point of codimension one outside it.

## References

* [Stacks Project, Tag 031T](https://stacks.math.columbia.edu/tag/031T)
* [Stacks Project, Tag 0BCU](https://stacks.math.columbia.edu/tag/0BCU)

## Tags

rational function, local ring, codimension one
-/

@[expose] public section

open CategoryTheory TopologicalSpace Order

universe u

namespace AlgebraicGeometry.Scheme

variable (X : Scheme.{u}) [IsIntegral X]

/-- The rational functions on an integral scheme `X` that are regular at the point `x`: the image
of the local ring at `x` in the function field. -/
noncomputable def regularAt (x : X) : Subring X.functionField :=
  (algebraMap (X.presheaf.stalk x) X.functionField).range

variable {X}

theorem mem_regularAt {x : X} {g : X.functionField} :
    g ∈ X.regularAt x ↔ ∃ a, algebraMap (X.presheaf.stalk x) X.functionField a = g :=
  Iff.rfl

/-- A function on an open subscheme `V` is regular at the points of `V`. -/
theorem germToFunctionField_mem_regularAt {V : X.Opens} [Nonempty V] {x : X} (hx : x ∈ V)
    (s : Γ(X, V)) : X.germToFunctionField V s ∈ X.regularAt x :=
  ⟨X.presheaf.germ V x hx s, X.algebraMap_germ_eq_germToFunctionField hx s⟩

/-- A rational function that is regular at `x` is regular at every generization of `x`. -/
theorem regularAt_mono {x y : X} (h : y ⤳ x) : X.regularAt x ≤ X.regularAt y := by
  rintro _ ⟨a, rfl⟩
  obtain ⟨V, hx, s, rfl⟩ := X.presheaf.exists_germ_eq a
  have : Nonempty V := ⟨⟨x, hx⟩⟩
  rw [X.algebraMap_germ_eq_germToFunctionField hx]
  exact germToFunctionField_mem_regularAt (h.mem_open V.isOpen hx) s

/-- A rational function that is regular at all points of `V` is a function on `V`. -/
theorem exists_germToFunctionField_eq_of_forall_mem_regularAt {V : X.Opens} [Nonempty V]
    {g : X.functionField} (hg : ∀ x ∈ V, g ∈ X.regularAt x) :
    ∃ s : Γ(X, V), X.germToFunctionField V s = g :=
  exists_germToFunctionField_eq_of_forall_mem_range X V g fun x ↦ hg x x.2

/-- A function `s` on `V` is invertible at the point `x` of `V` exactly when it is not zero and its
inverse is regular at `x`. -/
theorem mem_basicOpen_iff_inv_mem_regularAt {V : X.Opens} [Nonempty V] {x : X} (hx : x ∈ V)
    (s : Γ(X, V)) : x ∈ X.basicOpen s ↔
      X.germToFunctionField V s ≠ 0 ∧ (X.germToFunctionField V s)⁻¹ ∈ X.regularAt x := by
  have hinj := FaithfulSMul.algebraMap_injective (X.presheaf.stalk x) X.functionField
  rw [Scheme.mem_basicOpen _ _ _ hx, ← X.algebraMap_germ_eq_germToFunctionField hx]
  constructor
  · rintro ⟨a, ha⟩
    rw [← ha]
    exact ⟨(a.isUnit.map _).ne_zero, ↑a⁻¹, by simp⟩
  · rintro ⟨h0, a, ha⟩
    refine IsUnit.of_mul_eq_one a (hinj ?_)
    rw [map_mul, ha, mul_inv_cancel₀ h0, map_one]

/-- If a sum of rational functions regular at `x` is 1, then the inverse of one of them is regular
at `x`. -/
theorem exists_inv_mem_regularAt_of_sum_eq_one {ι : Type*} {s : Finset ι} {x : X}
    {g : ι → X.functionField} (hg : ∀ u ∈ s, g u ∈ X.regularAt x) (h : ∑ u ∈ s, g u = 1) :
    ∃ u ∈ s, g u ≠ 0 ∧ (g u)⁻¹ ∈ X.regularAt x := by
  classical
  choose! a ha using hg
  have hinj := FaithfulSMul.algebraMap_injective (X.presheaf.stalk x) X.functionField
  have h1 : ∑ u ∈ s, a u = 1 := hinj (by rw [map_sum, map_one, ← h, Finset.sum_congr rfl ha])
  obtain ⟨u, hu, h2⟩ := IsLocalRing.exists_of_isUnit_sum (h1 ▸ isUnit_one)
  obtain ⟨b, hb⟩ := h2
  refine ⟨u, hu, ?_, ↑b⁻¹, ?_⟩
  · rw [← ha u hu, ← hb]
    exact (b.isUnit.map _).ne_zero
  · rw [← ha u hu, ← hb]
    simp

/-- The homomorphism of local rings of a dominant morphism is compatible with the homomorphism of
function fields. -/
theorem algebraMap_stalkMap {Y : Scheme.{u}} [IsIntegral Y] (f : X ⟶ Y) [IsDominant f] (x : X)
    (a : Y.presheaf.stalk (f x)) :
    algebraMap (X.presheaf.stalk x) X.functionField (f.stalkMap x a) =
      f.functionFieldMap (algebraMap (Y.presheaf.stalk (f x)) Y.functionField a) := by
  obtain ⟨V, hx, s, rfl⟩ := Y.presheaf.exists_germ_eq a
  have : Nonempty V := ⟨⟨_, hx⟩⟩
  have : Nonempty (f ⁻¹ᵁ V) := ⟨⟨x, hx⟩⟩
  rw [Y.algebraMap_germ_eq_germToFunctionField hx,
    f.functionFieldMap_germToFunctionField (V := f ⁻¹ᵁ V) le_rfl, f.germ_stalkMap_apply,
    X.algebraMap_germ_eq_germToFunctionField (U := f ⁻¹ᵁ V) hx, f.app_eq_appLE]

/-- The pullback along `f` of a rational function regular at `f x` is regular at `x`. -/
theorem functionFieldMap_mem_regularAt {Y : Scheme.{u}} [IsIntegral Y] (f : X ⟶ Y) [IsDominant f]
    {x : X} {g : Y.functionField} (hg : g ∈ Y.regularAt (f x)) :
    f.functionFieldMap g ∈ X.regularAt x := by
  obtain ⟨a, rfl⟩ := hg
  exact ⟨_, algebraMap_stalkMap f x a⟩

section Normal

variable [IsNormal X]

private theorem isIntegrallyClosed_affineOpens (U : X.affineOpens) :
    IsIntegrallyClosed Γ(X, U.1) := by
  obtain h | h := isEmpty_or_nonempty U.1
  · have : Subsingleton Γ(X, U.1) := by
      rw [show U.1 = ⊥ from (Opens.not_nonempty_iff_eq_bot _).1 fun ⟨y, hy⟩ ↦ h.elim ⟨y, hy⟩]
      infer_instance
    infer_instance
  · exact (isNormal_iff_forall_affineOpen_normal X).1 inferInstance U h

variable [IsLocallyNoetherian X]

/-- On a normal scheme, a rational function that is regular at the points of codimension one of `V`
is regular at all points of `V`. -/
theorem mem_regularAt_of_forall_coheight_eq_one {V : X.Opens} {g : X.functionField}
    (h : ∀ y ∈ V, coheight y = 1 → g ∈ X.regularAt y) {x : X} (hx : x ∈ V) :
    g ∈ X.regularAt x := by
  obtain ⟨U, hU, hxU, hUV⟩ := exists_isAffineOpen_mem_and_subset hx
  have : Nonempty U := ⟨⟨x, hxU⟩⟩
  obtain ⟨s, rfl⟩ := hU.exists_germ_eq_of_forall_coheight_eq_one
    (((genericPoint_spec X).mem_open_set_iff U.isOpen).2 (by simpa using this))
    (isIntegrallyClosed_affineOpens ⟨U, hU⟩) g fun z hz h1 ↦ h z (hUV hz) h1
  exact germToFunctionField_mem_regularAt hxU s

/-- An automorphism of a discrete valuation ring maps every element to an associated one. -/
private theorem associated_of_ringEquiv {R : Type*} [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] (φ : R ≃+* R) (r : R) : Associated (φ r) r := by
  obtain rfl | hr := eq_or_ne r 0
  · simp
  obtain ⟨p, hp⟩ := IsDiscreteValuationRing.exists_irreducible R
  obtain ⟨n, hn⟩ := IsDiscreteValuationRing.associated_pow_irreducible hr hp
  have h1 : Associated (φ p) p :=
    IsDiscreteValuationRing.associated_of_irreducible R ((MulEquiv.irreducible_iff φ).2 hp) hp
  have h2 : Associated (φ r) (φ p ^ n) := by simpa using hn.map φ
  exact h2.trans ((h1.pow_pow).trans hn.symm)

/-- An automorphism of a normal scheme that fixes a point `x` of codimension one changes a rational
function by a factor that is regular at `x`. -/
theorem functionFieldMap_div_mem_regularAt {x : X} (hx : coheight x = 1) (τ : X ≅ X)
    (hτ : τ.hom x = x) (g : X.functionField) :
    τ.hom.functionFieldMap g / g ∈ X.regularAt x := by
  have := isDiscreteValuationRing_stalk (isIntegrallyClosed_affineOpens (X := X)) hx
  let e : X.presheaf.stalk x ≅ X.presheaf.stalk x :=
    X.presheaf.stalkCongr (.of_eq hτ.symm) ≪≫ asIso (τ.hom.stalkMap x)
  let φ : X.presheaf.stalk x ≃+* X.presheaf.stalk x := e.commRingCatIsoToRingEquiv
  have hφ (a : X.presheaf.stalk x) : algebraMap _ X.functionField (φ a) =
      τ.hom.functionFieldMap (algebraMap (X.presheaf.stalk x) X.functionField a) := by
    refine (algebraMap_stalkMap τ.hom x _).trans (congrArg _ ?_)
    exact congr($(X.presheaf.stalkSpecializes_comp ((genericPoint_spec X).specializes trivial)
      (specializes_of_eq hτ)) a)
  obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := X.presheaf.stalk x) g
  obtain ⟨v, hv⟩ := (associated_of_ringEquiv φ a).symm
  obtain ⟨w, hw⟩ := (associated_of_ringEquiv φ b)
  obtain rfl | ha := eq_or_ne a 0
  · simp
  refine ⟨v * w, ?_⟩
  have ha' : algebraMap (X.presheaf.stalk x) X.functionField a ≠ 0 := by simpa using ha
  have hb' : algebraMap (X.presheaf.stalk x) X.functionField b ≠ 0 := by
    simpa using nonZeroDivisors.ne_zero hb
  have hb2 : algebraMap (X.presheaf.stalk x) X.functionField (φ b) ≠ 0 := by
    simpa using nonZeroDivisors.ne_zero hb
  rw [map_div₀, ← hφ, ← hφ, ← hv, map_mul, map_mul]
  have hw' := congrArg (algebraMap (X.presheaf.stalk x) X.functionField) hw
  rw [map_mul] at hw'
  field_simp
  rw [← hw']
  ring

end Normal

/-- A point outside a nonempty affine open subscheme `U` of a separated Noetherian integral scheme
is a specialization of a point of codimension one outside `U`. -/
theorem exists_specializes_of_notMem_isAffineOpen [IsLocallyNoetherian X] [X.IsSeparated]
    {U : X.Opens} (hU : IsAffineOpen U) (hne : (U : Set X).Nonempty) {x : X} (hx : x ∉ U) :
    ∃ y : X, y ∉ U ∧ coheight y = 1 ∧ y ⤳ x := by
  have : IsAffine U := hU
  have : IsAffineHom U.ι := .of_comp U.ι (Limits.terminal.from X)
  let C : Set X := (U : Set X)ᶜ
  have hC : IsClosed C := U.isOpen.isClosed_compl
  have : QuasiSober C := hC.isClosedEmbedding_subtypeVal.quasiSober
  let D := irreducibleComponent (⟨x, hx⟩ : C)
  obtain ⟨y, hy⟩ := QuasiSober.sober (isIrreducible_irreducibleComponent (x := (⟨x, hx⟩ : C)))
    isClosed_irreducibleComponent
  have h1 := DCAG.Divisors.ringKrullDim_stalk_at_genericPoint_compl_affineOpenImmersion_eq_one
    X U (irreducibleComponent_mem_irreducibleComponents _) hy (.inl (U.isOpen.dense hne))
  refine ⟨y, y.2, ?_, ?_⟩
  · rw [ringKrullDim_stalk_eq_coheight] at h1
    exact_mod_cast h1
  · exact (hy.specializes mem_irreducibleComponent).map continuous_subtype_val

end AlgebraicGeometry.Scheme
