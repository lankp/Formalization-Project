/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.DerivedPullbackFlat
public import SchemeTheory.Schemes.Modules.GenericSheafCosection
public import SchemeTheory.ToricSchemes.PseudoRational
public import SchemeTheory.Varieties.Curve.Defs
public import SchemeTheory.Varieties.Curve.Degree

import SchemeTheory.LimitsOfSchemes.DerivedPullbackTopDegree
import SchemeTheory.ToricSchemes.DualConeRing
import SchemeTheory.ToricSchemes.MonoidSubalgebra
import SchemeTheory.Varieties.AmpleCurve.Basic
import SchemeTheory.Varieties.CosectionDegree

/-!
# The degree of the canonical sheaf of a toric variety on curves

Let `Z` be a proper normal toric variety over an algebraically closed field, with torus `T`.  The
canonical forms are multiples of the form `β` of the torus, and the coefficients are functions that
vanish outside `T`.  This gives a map from the canonical forms to the structure sheaf, which is
surjective exactly at the points of `T`.  Hence the canonical forms have negative degree on every
curve that meets `T`.

## Main results

* `DCAG.Toric.exists_cosection_canonicalForms`: the map to the structure sheaf.
* `DCAG.Toric.invertibleCurveDegree_canonicalForms_neg`: the degree is negative.
* `DCAG.Toric.invertibleCurveDegree_neg_of_derivedPullbackModules_iso`: the same for the
  derived pullback.

## Tags

toric variety, canonical sheaf, curve, degree
-/

@[expose] public section

open Module AlgebraicGeometry CategoryTheory TopologicalSpace Opposite
open scoped TensorProduct KaehlerDifferential

universe u

namespace DCAG.Toric

section Chart

variable {k : Type u} [Field k] {M : Type u} [AddCommGroup M]
  {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
  {σ : PointedCone F (F ⊗[ℤ] Dual ℤ M)}

/-- For `u` in the interior of the dual cone, the points of $\mathrm{Spec}\,k[σ^∨ ∩ M]$ at which
$χ^u$ does not vanish are the points of the torus. -/
theorem mem_range_of_mem_basicOpen_character (hσ : IsRationalCone σ) {u : M}
    (hu : u ∈ positiveCharacters σ) (x : PrimeSpectrum (monoidSubalgebra k (dualMonoid σ)))
    (hx : (⟨.single u 1, single_one_mem_monoidSubalgebra.2
      (positiveCharacters_subset_dualMonoid hσ hu)⟩ : monoidSubalgebra k (dualMonoid σ)) ∉
        x.asIdeal) :
    x ∈ Set.range (PrimeSpectrum.comap (monoidSubalgebra k (dualMonoid σ)).val.toRingHom) := by
  let e := (monoidSubalgebraEquiv k (dualMonoid σ)).toRingEquiv
  let v : dualMonoid σ := ⟨u, positiveCharacters_subset_dualMonoid hσ hu⟩
  let : Algebra (AddMonoidAlgebra k (dualMonoid σ)) (AddMonoidAlgebra k M) :=
    (AddMonoidAlgebra.mapDomainRingHom k (dualMonoid σ).subtype).toAlgebra
  have : IsLocalization.Away (.single v 1 : AddMonoidAlgebra k (dualMonoid σ))
      (AddMonoidAlgebra k M) := isLocalizationAway_of_mem_positiveCharacters hσ hu
  have h1 := PrimeSpectrum.localization_away_comap_range (AddMonoidAlgebra k M)
    (.single v 1 : AddMonoidAlgebra k (dualMonoid σ))
  have hv : e (.single v 1) = ⟨.single u 1, single_one_mem_monoidSubalgebra.2 v.2⟩ :=
    Subtype.ext (by simp [e, v])
  have h2 : PrimeSpectrum.comap e.toRingHom x ∈
      Set.range (PrimeSpectrum.comap (algebraMap (AddMonoidAlgebra k (dualMonoid σ))
        (AddMonoidAlgebra k M))) := by
    rw [h1]
    exact fun h ↦ hx (hv ▸ h)
  obtain ⟨y, hy⟩ := h2
  refine ⟨y, (PrimeSpectrum.comap_injective_of_surjective e.toRingHom e.surjective) ?_⟩
  rw [← hy]
  rfl

variable {Z : Scheme.{u}} [IsIntegral Z] (f : Z ⟶ Spec (.of k))
  {i : Spec (.of (AddMonoidAlgebra k M)) ⟶ Z} [IsOpenImmersion i] (hσ : IsRationalCone σ)
  (j : Spec (.of (monoidSubalgebra k (dualMonoid σ))) ⟶ Z) [IsOpenImmersion j]
  (hj : Spec.map (CommRingCat.ofHom (monoidSubalgebra k (dualMonoid σ)).val.toRingHom) ≫ j = i)

include hj

include hσ

/-- For `u` in the interior of the dual cone, $χ^u$ is not invertible at the points of $U_σ$ outside
the torus. -/
theorem inv_character_notMem_regularAt {u : M} (hu : u ∈ positiveCharacters σ) {z : Z}
    (hz : z ∈ j.opensRange) (hzi : z ∉ i.opensRange) :
    letI : Algebra (AddMonoidAlgebra k M) Z.functionField := i.toFunctionField.toAlgebra
    (character k Z.functionField u : Z.functionField)⁻¹ ∉ Z.regularAt z := by
  let : Algebra (AddMonoidAlgebra k M) Z.functionField := i.toFunctionField.toAlgebra
  let a : monoidSubalgebra k (dualMonoid σ) :=
    ⟨.single u 1, single_one_mem_monoidSubalgebra.2 (positiveCharacters_subset_dualMonoid hσ hu)⟩
  have ha : (character k Z.functionField u : Z.functionField) = j.toFunctionField a :=
    (coe_character ..).trans (j.toFunctionField_comp i hj a)
  have ha0 : a ≠ 0 := fun h ↦ (character k Z.functionField u).ne_zero (by rw [ha, h, map_zero])
  obtain ⟨x, rfl⟩ := hz
  intro h
  change (character k Z.functionField u : Z.functionField)⁻¹ ∈ _ at h
  rw [ha, j.inv_toFunctionField_mem_regularAt_iff ha0] at h
  obtain ⟨y, rfl⟩ := mem_range_of_mem_basicOpen_character hσ hu x h
  exact hzi ⟨y, by rw [← hj]; rfl⟩

variable {d : ℕ} (b : Basis (Fin d) ℤ M)

/-- Let `z` be a point of $U_σ$.  An element of the module generated over the local ring at `z` by
the $χ^u β$ with `u` in the interior of the dual cone is $r β$ for some `r` in the local ring, and
`r` is not invertible if `z` lies outside the torus. -/
theorem exists_smul_torusForm_of_mem_span {z : Z} (hz : z ∈ j.opensRange) :
    letI : Algebra k Z.functionField := Scheme.algebraStalkOfField k f (genericPoint Z)
    letI : Algebra (AddMonoidAlgebra k M) Z.functionField := i.toFunctionField.toAlgebra
    ∀ ω ∈ Submodule.span (Z.presheaf.stalk z)
        ((fun u ↦ (character k Z.functionField u : Z.functionField) •
          torusForm k Z.functionField b) '' positiveCharacters σ),
      ∃ r : Z.presheaf.stalk z, r • torusForm k Z.functionField b = ω ∧
        (z ∉ i.opensRange → r ∈ IsLocalRing.maximalIdeal (Z.presheaf.stalk z)) := by
  let : Algebra k Z.functionField := Scheme.algebraStalkOfField k f (genericPoint Z)
  let : Algebra (AddMonoidAlgebra k M) Z.functionField := i.toFunctionField.toAlgebra
  intro ω hω
  induction hω using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨u, hu, rfl⟩ := h
    obtain ⟨r, hr⟩ := character_mem_regularAt j hj (positiveCharacters_subset_dualMonoid hσ hu) hz
    refine ⟨r, by rw [← algebraMap_smul Z.functionField r, hr], fun hzi hr' ↦ ?_⟩
    refine inv_character_notMem_regularAt hσ j hj hu hz hzi ?_
    obtain ⟨r, rfl⟩ := hr'
    exact ⟨↑r⁻¹, by rw [← hr, map_units_inv]⟩
  | zero => exact ⟨0, zero_smul _ _, fun _ ↦ zero_mem _⟩
  | add x y _ _ hx hy =>
    obtain ⟨r, rfl, hr⟩ := hx
    obtain ⟨s, rfl, hs⟩ := hy
    exact ⟨r + s, add_smul _ _ _, fun h ↦ add_mem (hr h) (hs h)⟩
  | smul a x _ hx =>
    obtain ⟨r, rfl, hr⟩ := hx
    exact ⟨a * r, mul_smul _ _ _, fun h ↦ Ideal.mul_mem_left _ a (hr h)⟩

omit hσ [IsOpenImmersion j] hj in
/-- At the points of the torus the form `β` lies in the module generated over the local ring by the
$χ^u β$ with `u` in the interior of the dual cone. -/
theorem torusForm_mem_span [Module.Free ℤ M] [Module.Finite ℤ M] [Archimedean F]
    (hσ : IsRationalCone σ) {z : Z} (hz : z ∈ i.opensRange) :
    letI : Algebra k Z.functionField := Scheme.algebraStalkOfField k f (genericPoint Z)
    letI : Algebra (AddMonoidAlgebra k M) Z.functionField := i.toFunctionField.toAlgebra
    torusForm k Z.functionField b ∈ Submodule.span (Z.presheaf.stalk z)
      ((fun u ↦ (character k Z.functionField u : Z.functionField) •
        torusForm k Z.functionField b) '' positiveCharacters σ) := by
  let : Algebra k Z.functionField := Scheme.algebraStalkOfField k f (genericPoint Z)
  let : Algebra (AddMonoidAlgebra k M) Z.functionField := i.toFunctionField.toAlgebra
  obtain ⟨u, hu⟩ := hσ.nonempty_positiveCharacters
  obtain ⟨r, hr⟩ : (character k Z.functionField (-u) : Z.functionField) ∈ Z.regularAt z := by
    rw [coe_character]
    exact i.toFunctionField_mem_regularAt _ hz
  have h1 := Submodule.smul_mem _ r (Submodule.subset_span (R := Z.presheaf.stalk z)
    (Set.mem_image_of_mem (fun u ↦ (character k Z.functionField u : Z.functionField) •
      torusForm k Z.functionField b) hu))
  convert h1 using 1
  rw [← algebraMap_smul Z.functionField r, hr, smul_smul, ← Units.val_mul, ← character_add,
    neg_add_cancel, character_zero, Units.val_one, one_smul]

end Chart

variable {k : Type u} [Field k] [IsAlgClosed k]

section SplitTorus

variable {M : Type u} [AddCommGroup M] [Module.Free ℤ M] [Module.Finite ℤ M]
  {Z : Over (Spec (.of k))} [ModObj (splitTorus k M) Z] (i : splitTorus k M ⟶ Z)
  [h : IsToricVariety i] {d : ℕ} (hd : topologicalKrullDim Z.left = d)

include hd

/-- The canonical forms near a point `z` are multiples of the form `β` of the torus by elements of
the local ring, which are not invertible if `z` lies outside the torus; and `β` is a canonical form
near the points of the torus. -/
private theorem exists_smul_torusForm_canonicalForms :
    letI : Algebra k Z.left.functionField :=
      Scheme.algebraStalkOfField k Z.hom (genericPoint Z.left)
    ∃ β : ⋀[Z.left.functionField]^d Ω[Z.left.functionField⁄k], β ≠ 0 ∧ ∀ z : Z.left,
      (∀ (W : Z.left.Opens) (ω : ⋀[Z.left.functionField]^d Ω[Z.left.functionField⁄k]), z ∈ W →
        Scheme.genericSection Z.left _ W ω ∈ (Scheme.canonicalForms k Z.hom d).obj (op W) →
        ∃ r : Z.left.presheaf.stalk z, r • β = ω ∧
          (z ∉ i.left.opensRange → r ∈ IsLocalRing.maximalIdeal (Z.left.presheaf.stalk z))) ∧
      (z ∈ i.left.opensRange → ∃ W : Z.left.Opens, z ∈ W ∧
        Scheme.genericSection Z.left _ W β ∈ (Scheme.canonicalForms k Z.hom d).obj (op W)) := by
  let : Algebra k Z.left.functionField :=
    Scheme.algebraStalkOfField k Z.hom (genericPoint Z.left)
  have hi : i.left ≫ Z.hom =
      Spec.map (CommRingCat.ofHom (algebraMap k (AddMonoidAlgebra k M))) := Over.w i
  have : IsOpenImmersion (X := Spec (.of (AddMonoidAlgebra k M))) i.left := h.toIsOpenImmersion
  have := LocallyOfFiniteType.isLocallyNoetherian Z.hom
  let b : Basis (Fin d) ℤ M := finBasisOfFinrankEq ℤ M (finrank_eq_of_isToricVariety i hd)
  let : Algebra (AddMonoidAlgebra k M) Z.left.functionField :=
    (Scheme.Hom.toFunctionField (A := .of (AddMonoidAlgebra k M)) i.left).toAlgebra
  have := Scheme.Hom.isScalarTower_toFunctionField (A := AddMonoidAlgebra k M) Z.hom i.left hi
  have := Scheme.Hom.isFractionRing_toFunctionField (A := .of (AddMonoidAlgebra k M)) i.left
  refine ⟨torusForm k Z.left.functionField b, torusForm_ne_zero k _ b, fun z ↦ ?_⟩
  obtain ⟨σ, hσ, j, _, hz, hj⟩ := exists_isRationalCone_mem_opensRange i z
  have h1 := exists_genericSection_mem_canonicalForms_iff_mem_span Z.hom i.left hi hσ j hj b hz
  exact ⟨fun W ω hzW hω ↦ exists_smul_torusForm_of_mem_span Z.hom hσ j hj b hz ω
      ((h1 ω).1 ⟨W, hzW, hω⟩),
    fun hzi ↦ (h1 _).2 (torusForm_mem_span Z.hom b hσ hzi)⟩

/-- There is a map from the canonical forms of a normal toric variety to the structure sheaf that
is surjective at the points of the torus and whose values vanish at the points outside the torus. -/
private theorem exists_cosection_canonicalForms_splitTorus :
    ∃ Λ : Scheme.genericSubsheaf (Scheme.canonicalForms k Z.hom d) ⟶ Z.left.unitModule,
      (∀ z ∈ i.left.opensRange, ∃ (V : Z.left.Opens)
        (s : Γ(Scheme.genericSubsheaf (Scheme.canonicalForms k Z.hom d), V)),
        z ∈ Z.left.basicOpen (Λ.app V s : Γ(Z.left, V))) ∧
      ∀ z ∉ i.left.opensRange, ∀ (V : Z.left.Opens)
        (s : Γ(Scheme.genericSubsheaf (Scheme.canonicalForms k Z.hom d), V)),
        z ∉ Z.left.basicOpen (Λ.app V s : Γ(Z.left, V)) := by
  let : Algebra k Z.left.functionField :=
    Scheme.algebraStalkOfField k Z.hom (genericPoint Z.left)
  obtain ⟨β, hβ, h0⟩ := exists_smul_torusForm_canonicalForms i hd
  obtain ⟨Λ, hΛ⟩ := Scheme.exists_cosection_genericSheaf (Scheme.canonicalForms k Z.hom d) hβ
    fun U ω hω z hz ↦ by
      obtain ⟨r, hr, -⟩ := (h0 z).1 U ω hz hω
      exact ⟨_, ⟨r, rfl⟩, by rw [algebraMap_smul, hr]⟩
  refine ⟨Λ, fun z hz ↦ ?_, fun z hz V s hzs ↦ ?_⟩
  · obtain ⟨W, hzW, hW⟩ := (h0 z).2 hz
    have : Nonempty W := ⟨⟨z, hzW⟩⟩
    let a : Γ(Z.left, W) := Λ.app W (Scheme.genericSubsheafSection _ hW)
    have ha : a = 1 := by
      refine Z.left.germToFunctionField_injective W (smul_left_injective _ hβ ?_)
      change Z.left.germToFunctionField W a • β = Z.left.germToFunctionField W 1 • β
      rw [map_one, one_smul]
      exact hΛ W β hW
    refine ⟨W, Scheme.genericSubsheafSection _ hW, ?_⟩
    change z ∈ Z.left.basicOpen a
    rw [ha]
    simpa using hzW
  · let a : Γ(Z.left, V) := Λ.app V s
    have hzV : z ∈ V := Z.left.basicOpen_le a hzs
    have : Nonempty V := ⟨⟨z, hzV⟩⟩
    obtain ⟨ω, hω, rfl⟩ := Scheme.exists_genericSubsheafSection_eq _ s
    obtain ⟨r, hr, hr'⟩ := (h0 z).1 V ω hzV hω
    have h1 : Z.left.germToFunctionField V a • β = ω := hΛ V ω hω
    have h2 : r = Z.left.presheaf.germ V z hzV a := by
      refine FaithfulSMul.algebraMap_injective _ Z.left.functionField (smul_left_injective _ hβ ?_)
      change algebraMap _ Z.left.functionField r • β = algebraMap _ Z.left.functionField _ • β
      rw [algebraMap_smul, hr, Z.left.algebraMap_germ_eq_germToFunctionField hzV, h1]
    refine hr' hz ?_
    rw [h2]
    exact (Z.left.mem_basicOpen a z hzV).1 hzs

end SplitTorus

variable {T Z : Over (Spec (.of k))} [GrpObj T] [IsSplitTorus k T] [ModObj T Z] (i : T ⟶ Z)
  [h : IsToricVariety i] {d : ℕ}

/-- Let `Z` be a normal toric variety of dimension `d` over an algebraically closed field.  There is
a map from the canonical forms of `Z` to the structure sheaf that is surjective at the points of the
torus and whose values vanish at the points outside the torus. -/
theorem exists_cosection_canonicalForms (hd : topologicalKrullDim Z.left = d) :
    ∃ Λ : Scheme.genericSubsheaf (Scheme.canonicalForms k Z.hom d) ⟶ Z.left.unitModule,
      (∀ z ∈ i.left.opensRange, ∃ (V : Z.left.Opens)
        (s : Γ(Scheme.genericSubsheaf (Scheme.canonicalForms k Z.hom d), V)),
        z ∈ Z.left.basicOpen (Λ.app V s : Γ(Z.left, V))) ∧
      ∀ z ∉ i.left.opensRange, ∀ (V : Z.left.Opens)
        (s : Γ(Scheme.genericSubsheaf (Scheme.canonicalForms k Z.hom d), V)),
        z ∉ Z.left.basicOpen (Λ.app V s : Γ(Z.left, V)) := by
  obtain ⟨M, _, _, _, e, _⟩ := IsSplitTorus.exists_iso (k := k) (T := T)
  have : IsMonHom e.symm.hom := inferInstanceAs (IsMonHom e.inv)
  let := Mod.scalarRestriction e.symm.hom Z
  have := isToricVariety_scalarRestriction e.symm i
  have h1 : (e.symm.hom ≫ i).left.opensRange = i.left.opensRange :=
    Scheme.Hom.opensRange_comp_of_isIso e.symm.hom.left i.left
  rw [← h1]
  exact exists_cosection_canonicalForms_splitTorus (e.symm.hom ≫ i) hd

omit [IsAlgClosed k] in
/-- A proper curve in a toric variety is not contained in the torus. -/
theorem exists_notMem_opensRange_of_isCurve {C : Scheme.{u}} (g : C ⟶ Z.left) [IsClosedImmersion g]
    [IsProper Z.hom] [IsCurve k (g ≫ Z.hom)] : ∃ x, g x ∉ i.left.opensRange := by
  by_contra! hC
  obtain ⟨M, _, _, _, e, _⟩ := IsSplitTorus.exists_iso (k := k) (T := T)
  have : IsAffine (splitTorus k M).left :=
    inferInstanceAs (IsAffine (Spec (.of (AddMonoidAlgebra k M))))
  have : IsAffine T.left := .of_isIso e.hom.left
  have : IsOpenImmersion i.left := h.toIsOpenImmersion
  let l := IsOpenImmersion.lift i.left g (by rintro _ ⟨x, rfl⟩; exact hC x)
  have hl : l ≫ i.left = g := IsOpenImmersion.lift_fac ..
  have : IsClosedImmersion (l ≫ i.left) := hl ▸ inferInstance
  have : IsClosedImmersion l := .of_comp l i.left
  exact not_isAffine_of_isCurve k (g ≫ Z.hom) (isAffine_of_isAffineHom l)

/-- Let `Z` be a proper normal toric variety over an algebraically closed field and `C` a curve in
`Z` that meets the torus, such that the pullback of the canonical forms to `C` is an invertible
module `N`.  Then `N` has negative degree. -/
theorem invertibleCurveDegree_canonicalForms_neg (hd : topologicalKrullDim Z.left = d)
    [IsProper Z.hom] {C : Scheme.{u}} (g : C ⟶ Z.left) [IsClosedImmersion g]
    [IsCurve k (g ≫ Z.hom)] (N : C.Modules)
    [AlgebraicGeometry.SheafOfModules.IsInvertible C.presheaf C.ringCatSheaf.property N]
    (e : (Scheme.Modules.pullback g).obj
      (Scheme.genericSubsheaf (Scheme.canonicalForms k Z.hom d)) ≅ N) {x : C}
    (hx : g x ∈ i.left.opensRange) :
    invertibleCurveDegree k (g ≫ Z.hom)
      (IsCurve.topologicalKrullDim_eq_one (k := k) (f := g ≫ Z.hom)).le N < 0 := by
  obtain ⟨Λ, h1, h2⟩ := exists_cosection_canonicalForms i hd
  obtain ⟨x', hx'⟩ := exists_notMem_opensRange_of_isCurve i g
  obtain ⟨V, s, hs⟩ := h1 _ hx
  exact invertibleCurveDegree_neg_of_cosection Λ k (g ≫ Z.hom) g N e s hs (h2 _ hx')

attribute [local instance] HasDerivedCategory.standard in
/-- Let `Z` be a proper normal toric variety over an algebraically closed field, `ω` a module
isomorphic to the canonical forms of `Z`, and `C` a curve in `Z` that meets the torus.  If the
derived pullback of `ω` to `C` is an invertible module `L`, then `L` has negative degree. -/
theorem invertibleCurveDegree_neg_of_derivedPullbackModules_iso
    (hd : topologicalKrullDim Z.left = d) [IsProper Z.hom] {ω : Z.left.Modules}
    (e : ω ≅ Scheme.genericSubsheaf (Scheme.canonicalForms k Z.hom d)) {C : Scheme.{u}}
    (g : C ⟶ Z.left) [IsClosedImmersion g] [IsCurve k (g ≫ Z.hom)] (L : C.Modules)
    [AlgebraicGeometry.SheafOfModules.IsInvertible C.presheaf C.ringCatSheaf.property L]
    (eL : (Scheme.Modules.derivedPullbackModules g).obj
        ((DerivedCategory.singleFunctor Z.left.Modules 0).obj ω) ≅
      (DerivedCategory.singleFunctor C.Modules 0).obj L) {x : C} (hx : g x ∈ i.left.opensRange) :
    invertibleCurveDegree k (g ≫ Z.hom)
      (IsCurve.topologicalKrullDim_eq_one (k := k) (f := g ≫ Z.hom)).le L < 0 :=
  invertibleCurveDegree_canonicalForms_neg i hd g L
    ((Scheme.Modules.pullback g).mapIso e.symm ≪≫
      (DCAG.AlgebraicGeometry.TopDegreeBaseChange.homologyDerivedPullbackSingleIso
        g.toLRSHom.toShHom ω 0).symm ≪≫
      (DerivedCategory.homologyFunctor C.Modules 0).mapIso eL ≪≫
      DCAG.AlgebraicGeometry.TopDegreeBaseChange.homologySingleIso L 0) hx

end DCAG.Toric
