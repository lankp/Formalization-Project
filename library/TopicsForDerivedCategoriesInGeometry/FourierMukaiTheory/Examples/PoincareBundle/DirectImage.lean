/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.DerivedFibreOverField
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.ProperFlatModuleDirectImage
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.ProperFlatRankOpenUniversal
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.GroupScheme.PoincareSheaf
public import Preliminaries.CohomologyOfSheaves.DerivedPullback.CompositionUnconditional
public import SchemeTheory.AlgebraicCurves.GenusCurve.SmoothConnected
public import SchemeTheory.Varieties.AmpleDegreeCriterion.CurveInputs
public import SchemeTheory.Varieties.Geometrically.ProperGlobalSections
public import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.Examples.DualNumberSpectrum
public import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.Examples.PoincareBundle.PunctualSupport
public import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.Examples.PoincareBundle.Thickening

/-!
# The direct image of the Poincaré sheaf of an elliptic curve

For an abelian variety `A` of dimension one over an algebraically closed field, with neutral element
`e` and Poincaré sheaf `𝒫` on `A × A`, one has `R(p₁)_*𝒫 ≅ e_*𝒪[-1]` [Mum70, Section 13]. From it
`DCAG.Examples.isEquivalenceOn_transformOver_poincareKernel` deduces that the integral transform
with the kernel `𝒫` is an equivalence ([Lan26k, Example 5.3]).

## Main results

* `DCAG.Examples.nonempty_derivedPushforward_poincareSheaf_iso`: the isomorphism, given that `𝒫`
  has no cohomology on the fibres over the rational points other than `e` and is nontrivial along
  every nonconstant tangent vector at `e`.

## References

* [Mum70] D. Mumford, *Abelian varieties*, Section 13
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory
  AlgebraicGeometry
open scoped TensorProduct MonObj DualNumber
open DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces (derivedPullback derivedPushforward)

universe u

namespace DCAG.Examples

/-! ### The direct image of the Poincaré sheaf is perfect and commutes with base change -/

section Poincare

attribute [local instance] HasDerivedCategory.standard

variable {k : Type u} [Field k] (A : Over (Spec (.of k))) [GrpObj A]
  [AlgebraicGeometry.IsAbelianVariety k A] (hA : topologicalKrullDim A.left = 1)

include hA in
/-- The projection `p₁` of `A × A` is proper, flat and of finite presentation, and `𝒫` is of finite
presentation and flat over the first factor. -/
theorem poincareSheaf_fst_properties :
    IsProper (fst A A).left ∧ FinitePresentation (fst A A).left ∧
      (DCAG.Groupoids.poincareSheaf A : (A ⊗ A).left.Modules).IsFinitePresentation ∧
      IsFlatOver (fst A A).left.toLRSHom.toShHom
        (DCAG.Groupoids.poincareSheaf A : (A ⊗ A).left.Modules) := by
  have : IsProper A.hom := inferInstance
  have : Flat A.hom := inferInstance
  have hp : IsProper (fst A A).left := inferInstanceAs (IsProper (pullback.fst A.hom A.hom))
  have : Flat (fst A A).left := inferInstanceAs (Flat (pullback.fst A.hom A.hom))
  have : IsLocallyNoetherian A.left := LocallyOfFiniteType.isLocallyNoetherian A.hom
  have hfp : FinitePresentation (fst A A).left :=
    have : LocallyOfFinitePresentation (fst A A).left := inferInstance
    ⟨this, inferInstance, inferInstance⟩
  have h := ProperFlatFibreEulerCharacteristic.isFinitePresentation_and_isFlatOver_of_isInvertible
    (fst A A).left
    (DCAG.Groupoids.poincareSheaf A) (DCAG.Groupoids.isInvertible_poincareSheaf A hA)
  exact ⟨hp, hfp, h.1, h.2⟩

include hA in
/-- **`R(p₁)_*𝒫` commutes with every base change** ([Stacks, Tag 0DJ9]). -/
theorem nonempty_derivedPullback_derivedPushforward_poincareSheaf_iso {X' S' : Scheme.{u}}
    {g : S' ⟶ A.left} {f' : X' ⟶ S'} {g' : X' ⟶ (A ⊗ A).left}
    (hsq : IsPullback g' f' (fst A A).left g) :
    Nonempty ((derivedPullback g.toLRSHom.toShHom).obj
        ((derivedPushforward (fst A A).left.toLRSHom.toShHom).obj
          ((DerivedCategory.singleFunctor (A ⊗ A).left.Modules 0).obj
            (DCAG.Groupoids.poincareSheaf A))) ≅
      (derivedPushforward f'.toLRSHom.toShHom).obj
        ((DerivedCategory.singleFunctor X'.Modules 0).obj
          ((Scheme.Modules.pullback g').obj (DCAG.Groupoids.poincareSheaf A)))) := by
  obtain ⟨_, _, hF, hfl⟩ := poincareSheaf_fst_properties A hA
  have : (DCAG.Groupoids.poincareSheaf A : (A ⊗ A).left.Modules).IsQuasicoherent :=
    (DCAG.AlgebraicGeometry.CoherentTFAE.isQuasicoherent_isFiniteType_of_isFinitePresentation
      _ hF).1
  exact
    ProperFlatFibreEulerCharacteristic.nonempty_derivedPullback_derivedPushforward_singleFunctor_iso
    hsq _ this hfl

include hA in
/-- **`R(p₁)_*𝒫` is perfect** ([Stacks, Tag 0B91]). -/
theorem isPerfect_derivedPushforward_poincareSheaf :
    RingedSpace.IsPerfect.{u, u + 1} (X := A.left.toRingedSpace)
      ((derivedPushforward (fst A A).left.toLRSHom.toShHom).obj
        ((DerivedCategory.singleFunctor (A ⊗ A).left.Modules 0).obj
          (DCAG.Groupoids.poincareSheaf A))) := by
  obtain ⟨hp, hfp, hF, hfl⟩ := poincareSheaf_fst_properties A hA
  exact ProperFlatFibreEulerCharacteristic.isPerfect_derivedPushforward_singleFunctor_of_isProper
    (fst A A).left hfp hp _ hF hfl

omit [GrpObj A] [AlgebraicGeometry.IsAbelianVariety k A] in
/-- A rational point which is a closed immersion factors through an isomorphism of `Spec k` with
the spectrum of its residue field. -/
theorem exists_isIso_fromSpecResidueField (p : Spec (.of k) ⟶ A.left) [IsClosedImmersion p] :
    ∃ g : Spec (.of k) ⟶ Spec (A.left.residueField (p (IsLocalRing.closedPoint k))),
      IsIso g ∧ g ≫ A.left.fromSpecResidueField _ = p := by
  let φ := A.left.descResidueField (Scheme.stalkClosedPointTo (R := .of k) p)
  have hφ : Function.Surjective φ := by
    intro a
    have hs : Function.Surjective (Scheme.stalkClosedPointTo (R := .of k) p) := fun c => by
      obtain ⟨b, hb⟩ := (ConcreteCategory.bijective_of_isIso
        (AlgebraicGeometry.stalkClosedPointIso (.of k)).hom).2 c
      obtain ⟨d, hd⟩ := p.stalkMap_surjective (IsLocalRing.closedPoint k) b
      exact ⟨d, (congrArg (AlgebraicGeometry.stalkClosedPointIso (.of k)).hom hd).trans hb⟩
    obtain ⟨b, hb⟩ := hs a
    exact ⟨A.left.residue _ b, hb⟩
  have : IsIso φ := (ConcreteCategory.isIso_iff_bijective _).2 ⟨φ.hom.injective, hφ⟩
  exact ⟨Spec.map φ, inferInstance,
    Scheme.descResidueField_stalkClosedPointTo_fromSpecResidueField k A.left p⟩

/-- The point of `A` given by the unit. -/
abbrev unitPoint : A.left :=
  η[A].left (IsLocalRing.closedPoint k)

/-- The direct image `R(p₁)_*𝒫`. -/
abbrev directImagePoincare : DerivedCategory A.left.Modules :=
  (derivedPushforward (fst A A).left.toLRSHom.toShHom).obj
    ((DerivedCategory.singleFunctor (A ⊗ A).left.Modules 0).obj (DCAG.Groupoids.poincareSheaf A))

include hA in
/-- The local ring of a one-dimensional abelian variety at the unit is a discrete valuation
ring. -/
theorem isDiscreteValuationRing_stalk_unitPoint :
    IsDiscreteValuationRing (A.left.presheaf.stalk (unitPoint A)) := by
  have := isCurve_of_isAbelianVariety A hA
  have := DCAG.Groupoids.smoothOfRelativeDimension_one_of_isAbelianVariety A hA
  have := isIso_globalSections_of_geometricallyIntegral k A.hom
  have h0 : Module.finrank k (structureSheafCohomology A.hom 0) = 1 :=
    (structureSheafCohomologyIsoCohomologyOverField k A.hom 0).toLinearEquiv.finrank_eq.trans
      (finrank_cohomologyOverField_unit_zero_eq_one A.hom)
  exact isDiscreteValuationRing_stalk_of_section A.hom h0 (η[A]).left (Over.w η[A])

include hA in
/-- **[Mum70, Section 13]**: `R(p₁)_*𝒫 ≅ e_*𝒪[-1]` for a one-dimensional abelian
variety, given the cohomology of `𝒫` on the fibres of `p₁`. -/
theorem nonempty_derivedPushforward_poincareSheaf_iso_of_fibres
    (hfib : ∀ x : A.left, IsClosed ({x} : Set A.left) → x ≠ unitPoint A → ∀ j : ℤ, IsZero
      ((DerivedCategory.homologyFunctor (Spec (A.left.residueField x)).Modules j).obj
        ((derivedPullback (A.left.fromSpecResidueField x).toLRSHom.toShHom).obj
          (directImagePoincare A))))
    (h₁ : ∀ I : Ideal (A.left.presheaf.stalk (unitPoint A)),
      I = IsLocalRing.maximalIdeal (A.left.presheaf.stalk (unitPoint A)) ^ 1 →
      (∀ i : ℤ, i ≠ 0 → i ≠ 1 → IsZero ((DerivedCategory.homologyFunctor
        (Spec (CommRingCat.of (A.left.presheaf.stalk (unitPoint A) ⧸ I))).Modules i).obj
        ((derivedPullback (thickening A.left (unitPoint A) I).toLRSHom.toShHom).obj
          (directImagePoincare A)))) ∧
      IsSimpleModule (A.left.presheaf.stalk (unitPoint A) ⧸ I) (moduleSpecΓFunctor.obj
        ((DerivedCategory.homologyFunctor
          (Spec (CommRingCat.of (A.left.presheaf.stalk (unitPoint A) ⧸ I))).Modules 0).obj
          ((derivedPullback (thickening A.left (unitPoint A) I).toLRSHom.toShHom).obj
            (directImagePoincare A)))))
    (h₂ : ∀ I : Ideal (A.left.presheaf.stalk (unitPoint A)),
      I = IsLocalRing.maximalIdeal (A.left.presheaf.stalk (unitPoint A)) ^ 2 →
      ∀ x : moduleSpecΓFunctor.obj ((DerivedCategory.homologyFunctor
          (Spec (CommRingCat.of (A.left.presheaf.stalk (unitPoint A) ⧸ I))).Modules 0).obj
          ((derivedPullback (thickening A.left (unitPoint A) I).toLRSHom.toShHom).obj
            (directImagePoincare A))),
      ∀ a ∈ IsLocalRing.maximalIdeal (A.left.presheaf.stalk (unitPoint A)),
        Ideal.Quotient.mk I a • x = 0) :
    Nonempty (directImagePoincare A ≅ (DerivedCategory.singleFunctor A.left.Modules 1).obj
      ((Scheme.Modules.pushforward (η[A]).left).obj (SheafOfModules.unit _))) := by
  have := isDiscreteValuationRing_stalk_unitPoint A hA
  have : IsLocallyNoetherian A.left := LocallyOfFiniteType.isLocallyNoetherian A.hom
  have : JacobsonSpace A.left := LocallyOfFiniteType.jacobsonSpace A.hom
  have he : IsClosed ({unitPoint A} : Set A.left) :=
    isClosed_singleton_of_section A.hom (η[A]).left (Over.w η[A])
  have := DCAG.AlgebraicGeometry.RelativeProjSeparated.isClosedImmersion_of_section A.hom
    (η[A]).left (Over.w η[A])
  obtain ⟨g, hg, hgs⟩ := exists_isIso_fromSpecResidueField A (η[A]).left
  exact nonempty_iso_singleFunctor_one_pushforward_unit A.left _ he _
    (isPerfect_derivedPushforward_poincareSheaf A hA) hfib h₁ h₂ (η[A]).left g hgs

end Poincare

section Fibres

attribute [local instance] HasDerivedCategory.standard

variable {k : Type u} [Field k] (A : Over (Spec (.of k))) [GrpObj A]
  [AlgebraicGeometry.IsAbelianVariety k A] (hA : topologicalKrullDim A.left = 1)

include hA in
/-- The fibre of `R(p₁)_*𝒫` at a rational point `b` vanishes if `𝒫` restricted to `{b} × A` has
no cohomology. -/
theorem isZero_homology_pullback_point (b : 𝟙_ (Over (Spec (.of k))) ⟶ A)
    (hb : ∀ n : ℕ, n < 2 → IsZero (cohomologyOverField k A.hom
      ((Scheme.Modules.pullback (lift (toUnit A ≫ b) (𝟙 A)).left).obj
        (DCAG.Groupoids.poincareSheaf A)) n)) (i : ℤ) :
    IsZero ((DerivedCategory.homologyFunctor (𝟙_ (Over (Spec (.of k)))).left.Modules i).obj
      ((derivedPullback b.left.toLRSHom.toShHom).obj (directImagePoincare A))) := by
  obtain ⟨e⟩ := nonempty_derivedPullback_derivedPushforward_poincareSheaf_iso A hA
    (Over.isPullback_lift_point b A)
  refine IsZero.of_iso ?_ ((DerivedCategory.homologyFunctor _ i).mapIso e)
  have : IsProper A.hom := inferInstance
  by_cases hi : i < 0
  · exact DerivedFibreOverField.isZero_homology_derivedPushforwardModule_of_neg k A.hom _ hi
  obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le (not_lt.1 hi)
  refine isZero_of_isZero_sections_specField (Field.toIsField k) _ (IsZero.of_iso ?_
    (DerivedFibreOverField.sectionsHomologyDerivedPushforwardIso k A.hom _ n))
  by_cases hn : n < 2
  · exact hb n hn
  · exact isZero_cohomologyOverField_of_topologicalKrullDim_le k A.hom _ (d := 1)
      (by exact_mod_cast hA.le) (not_lt.1 hn)

include hA in
/-- The restriction of `𝒫` to the fibre over the neutral element is trivial. -/
theorem nonempty_iso_unit_poincareSheaf_neutral :
    Nonempty ((Scheme.Modules.pullback (lift (toUnit A ≫ η[A]) (𝟙 A)).left).obj
      (DCAG.Groupoids.poincareSheaf A) ≅ SheafOfModules.unit A.left.ringCatSheaf) :=
  DCAG.Groupoids.isTrivial_pullbackOver_one_id_mumfordSheaf A _ _
    (DCAG.Groupoids.isInvertible_invertibleSheaf_unitIdeal A hA)
    (DCAG.Groupoids.isInvertible_negativeTwist_unitIdeal A hA)
    (DCAG.Groupoids.isTrivial_invertibleSheaf_tensor_negativeTwist_unitIdeal A hA)

/-- The structure homomorphism of the local ring at the neutral element identifies the ground
field with the residue field. -/
theorem exists_stalk_structureMap :
    ∃ (φ : CommRingCat.of k ⟶ A.left.presheaf.stalk (unitPoint A))
      (ψ : A.left.residueField (unitPoint A) ⟶ CommRingCat.of k),
      Spec.map φ = A.left.fromSpecStalk (unitPoint A) ≫ A.hom ∧
      (η[A]).left = Spec.map ψ ≫ A.left.fromSpecResidueField (unitPoint A) ∧
      φ ≫ A.left.residue (unitPoint A) ≫ ψ = 𝟙 _ ∧
      Function.Bijective (fun c : k =>
        IsLocalRing.residue (A.left.presheaf.stalk (unitPoint A)) (φ c)) := by
  have := DCAG.AlgebraicGeometry.RelativeProjSeparated.isClosedImmersion_of_section A.hom
    (η[A]).left (Over.w η[A])
  obtain ⟨g, hg, hgs⟩ := exists_isIso_fromSpecResidueField A (η[A]).left
  obtain ⟨φ, hφ⟩ := Spec.map_surjective (A.left.fromSpecStalk (unitPoint A) ≫ A.hom)
  obtain ⟨ψ, hψ⟩ := Spec.map_surjective g
  have hη : (η[A]).left = Spec.map ψ ≫ A.left.fromSpecResidueField (unitPoint A) := by
    rw [hψ]
    exact hgs.symm
  have h1 : φ ≫ A.left.residue (unitPoint A) ≫ ψ = 𝟙 _ := by
    refine Spec.map_injective ?_
    rw [Spec.map_comp, Spec.map_comp, Spec.map_id, Category.assoc, hφ]
    have h := Over.w η[A]
    rw [hη, Scheme.fromSpecResidueField, Category.assoc, Category.assoc] at h
    exact h
  have : IsIso ψ := by
    have : IsIso (Scheme.Spec.map ψ.op) := by
      change IsIso (Spec.map ψ)
      rw [hψ]
      exact hg
    have := isIso_of_reflects_iso ψ.op Scheme.Spec
    exact isIso_of_op ψ
  have h2 : φ ≫ A.left.residue (unitPoint A) = inv ψ := by
    rw [← cancel_mono ψ, IsIso.inv_hom_id, Category.assoc, h1]
  refine ⟨φ, ψ, hφ, hη, h1, ?_⟩
  change Function.Bijective (φ ≫ A.left.residue (unitPoint A))
  rw [h2]
  exact ConcreteCategory.bijective_of_isIso (inv ψ)

omit [GrpObj A] [AlgebraicGeometry.IsAbelianVariety k A] in
/-- `R(p₁)_*𝒫` has no cohomology away from the neutral element if `𝒫` restricted to the fibres
over the other rational points has no cohomology. -/
theorem isZero_homology_pullback_fromSpecResidueField [IsAlgClosed k]
    [LocallyOfFiniteType A.hom] (E : DerivedCategory A.left.Modules) (x : A.left)
    (hx : IsClosed ({x} : Set A.left))
    (h : ∀ b : 𝟙_ (Over (Spec (.of k))) ⟶ A, b.left (IsLocalRing.closedPoint k) = x →
      ∀ i : ℤ, IsZero ((DerivedCategory.homologyFunctor
        (𝟙_ (Over (Spec (.of k)))).left.Modules i).obj
        ((derivedPullback b.left.toLRSHom.toShHom).obj E))) (j : ℤ) :
    IsZero ((DerivedCategory.homologyFunctor (Spec (A.left.residueField x)).Modules j).obj
      ((derivedPullback (A.left.fromSpecResidueField x).toLRSHom.toShHom).obj E)) := by
  let b : 𝟙_ (Over (Spec (.of k))) ⟶ A :=
    Over.homMk (pointOfClosedPoint A.hom x hx) (pointOfClosedPoint_comp A.hom x hx)
  have h0 : IsZero ((derivedPullback (pointOfClosedPoint A.hom x hx).toLRSHom.toShHom).obj E) :=
    (DerivedCategory.isZero_iff_forall_isZero_homology _).2
      (h b (pointOfClosedPoint_apply A.hom x hx _))
  let u : Spec (A.left.residueField x) ⟶ Spec (.of k) :=
    Spec.map (residueFieldIsoBase A.hom x hx).inv
  have hu : u ≫ pointOfClosedPoint A.hom x hx = A.left.fromSpecResidueField x := by
    change u ≫ Spec.map (residueFieldIsoBase A.hom x hx).hom ≫ A.left.fromSpecResidueField x = _
    rw [← Category.assoc, ← Spec.map_comp, Iso.hom_inv_id, Spec.map_id, Category.id_comp]
  have h1 : IsZero ((derivedPullback (A.left.fromSpecResidueField x).toLRSHom.toShHom).obj E) := by
    rw [← hu]
    exact ((derivedPullback u.toLRSHom.toShHom).map_isZero h0).of_iso
      ((DCAG.DerivedPullback.Composition.derivedPullbackCompIsoCanonical u.toLRSHom.toShHom
        (pointOfClosedPoint A.hom x hx).toLRSHom.toShHom).app E).symm
  exact (DerivedCategory.isZero_iff_forall_isZero_homology _).1 h1 j

include hA in
/-- The fibre of `R(p₁)_*𝒫` over the neutral element of `A`, over any spectrum of a field
`R` identified with `Spec k`: it has cohomology only in degrees `0` and `1`, and its `H⁰` is
one-dimensional. -/
theorem fibre_neutral_of_isAbelianVariety {R : CommRingCat.{u}} (hR : IsField R)
    (v : Spec (.of k) ⟶ Spec R) [IsIso v] (j : Spec R ⟶ A.left) (hj : v ≫ j = (η[A]).left) :
    (∀ i : ℤ, i ≠ 0 → i ≠ 1 → IsZero ((DerivedCategory.homologyFunctor (Spec R).Modules i).obj
        ((derivedPullback j.toLRSHom.toShHom).obj (directImagePoincare A)))) ∧
      IsSimpleModule R (moduleSpecΓFunctor.obj
        ((DerivedCategory.homologyFunctor (Spec R).Modules 0).obj
          ((derivedPullback j.toLRSHom.toShHom).obj (directImagePoincare A)))) := by
  let _ : Field R := hR.toField
  have hsq : IsPullback (lift (toUnit A ≫ η[A]) (𝟙 A)).left (A.hom ≫ v) (fst A A).left j :=
    (Over.isPullback_lift_point η[A] A).of_iso (Iso.refl _) (Iso.refl _) (asIso v) (Iso.refl _)
      (by simp) (by simp) (by simp) ((Category.comp_id _).trans hj.symm)
  have : IsProper A.hom := inferInstance
  have : IsProper (A.hom ≫ v) := inferInstance
  obtain ⟨e⟩ := nonempty_derivedPullback_derivedPushforward_poincareSheaf_iso A hA hsq
  refine ⟨fun i h0 h1 => IsZero.of_iso ?_ ((DerivedCategory.homologyFunctor _ i).mapIso e), ?_⟩
  · by_cases hi : i < 0
    · exact DerivedFibreOverField.isZero_homology_derivedPushforwardModule_of_neg R
        (A.hom ≫ v) _ hi
    obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le (not_lt.1 hi)
    exact isZero_of_isZero_sections_specField hR _ (IsZero.of_iso
      (isZero_cohomologyOverField_of_topologicalKrullDim_le R (A.hom ≫ v) _ (d := 1)
        (by exact_mod_cast hA.le) (by lia))
      (DerivedFibreOverField.sectionsHomologyDerivedPushforwardIso R (A.hom ≫ v) _ n))
  obtain ⟨t⟩ := nonempty_iso_unit_poincareSheaf_neutral A hA
  obtain ⟨c⟩ := nonempty_sections_homology_zero_iso (A.hom ≫ v)
    ((Scheme.Modules.pullback (lift (toUnit A ≫ η[A]) (𝟙 A)).left).obj
      (DCAG.Groupoids.poincareSheaf A))
  have := isIso_globalSections_of_geometricallyIntegral k A.hom
  have := isSimpleModule_of_sections_of_iso_unit k A.hom (asIso v) (A.hom ≫ v) rfl _ t
  exact IsSimpleModule.congr
    (moduleSpecΓFunctor.mapIso ((DerivedCategory.homologyFunctor (Spec R).Modules 0).mapIso e) ≪≫
      c).toLinearEquiv

/-- The global functions on an abelian variety over `k` form a field. -/
theorem isField_globalSections : IsField Γ(A.left, ⊤) := by
  have := isIso_globalSections_of_geometricallyIntegral k A.hom
  exact MulEquiv.isField (Field.toIsField k)
    (asIso ((Scheme.ΓSpecIso (.of k)).inv ≫ A.hom.appTop)).commRingCatIsoToRingEquiv.symm.toMulEquiv

include hA in
/-- Along a tangent vector `t` at the neutral element with nontrivial `(t × 𝟙)^*𝒫`, every global
section of the latter is killed by the functions on `Spec k[ε]` vanishing at the closed
point. -/
theorem smul_closedFibre_eq_zero (t : Over.mk (dualNumberHom k) ⟶ A)
    (hptt : dualNumberPoint k ≫ t = η[A])
    (htriv : ¬ DCAG.SheafOfModules.IsTrivial (Over.mk (dualNumberHom k) ⊗ A).left.presheaf
      (Over.mk (dualNumberHom k) ⊗ A).left.ringCatIsSheaf
      (DCAG.Groupoids.pullbackOver (lift (fst (Over.mk (dualNumberHom k)) A ≫ t)
        (snd (Over.mk (dualNumberHom k)) A)) (DCAG.Groupoids.poincareSheaf A)))
    (z : k[ε]) (hz : TrivSqZeroExt.fst z = 0)
    (s : Γ((Scheme.Modules.pullback (lift (fst (Over.mk (dualNumberHom k)) A ≫ t)
      (snd (Over.mk (dualNumberHom k)) A)).left).obj (DCAG.Groupoids.poincareSheaf A), ⊤)) :
    (fst (Over.mk (dualNumberHom k)) A).left.appTop
      ((Scheme.ΓSpecIso (.of k[ε])).inv z) • s = 0 := by
  let g := (lift (fst (Over.mk (dualNumberHom k)) A ≫ t)
    (snd (Over.mk (dualNumberHom k)) A)).left
  let i := (lift (toUnit A ≫ dualNumberPoint k) (𝟙 A)).left
  have hsq : IsPullback i A.hom (fst (Over.mk (dualNumberHom k)) A).left
      (Spec.map (CommRingCat.ofHom (TrivSqZeroExt.fstHom k k k).toRingHom)) :=
    Over.isPullback_lift_point (dualNumberPoint k) A
  have hclosed : IsClosedImmersion
      (Spec.map (CommRingCat.ofHom (TrivSqZeroExt.fstHom k k k).toRingHom)) :=
    IsClosedImmersion.spec_of_surjective _ fun c => ⟨TrivSqZeroExt.inl c, rfl⟩
  have : IsClosedImmersion i :=
    MorphismProperty.of_isPullback (P := @IsClosedImmersion) hsq.flip hclosed
  have : Surjective i := MorphismProperty.of_isPullback (P := @Surjective) hsq.flip
    (surjective_specMap_fstHom k)
  have hi : i ≫ g = (lift (toUnit A ≫ η[A]) (𝟙 A)).left := by
    rw [← Over.comp_left]
    congr 1
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ (by simp)
    simp [← hptt]
  obtain ⟨e₀⟩ := nonempty_iso_unit_poincareSheaf_neutral A hA
  let e : (Scheme.Modules.pullback i).obj ((Scheme.Modules.pullback g).obj
      (DCAG.Groupoids.poincareSheaf A)) ≅ SheafOfModules.unit A.left.ringCatSheaf :=
    (Scheme.Modules.pullbackComp i g).app _ ≪≫ (Scheme.Modules.pullbackCongr hi).app _ ≪≫ e₀
  have := DCAG.Groupoids.isInvertible_poincareSheaf A hA
  have : DCAG.SheafOfModules.IsInvertible (Over.mk (dualNumberHom k) ⊗ A).left.presheaf
      (Over.mk (dualNumberHom k) ⊗ A).left.ringCatSheaf.2
      ((Scheme.Modules.pullback g).obj (DCAG.Groupoids.poincareSheaf A)) :=
    DCAG.Groupoids.isInvertible_pullbackOver
      (lift (fst (Over.mk (dualNumberHom k)) A ≫ t) (snd (Over.mk (dualNumberHom k)) A)) _ this
  exact smul_eq_zero_of_not_trivial i _ e (isField_globalSections A) htriv _
    (fun U f hf => mul_eq_zero_of_isPullback_dualNumber hsq z hz U f hf) s

omit [AlgebraicGeometry.IsAbelianVariety k A] in
/-- A tangent vector which identifies `Spec k[ε]` with the second infinitesimal neighbourhood
of the neutral element of a curve is not constant. -/
theorem ne_one_of_tangentVector (e : A.left)
    [IsDomain (A.left.presheaf.stalk e)] [IsDiscreteValuationRing (A.left.presheaf.stalk e)]
    (ψ : A.left.residueField e ⟶ CommRingCat.of k)
    (hη : (η[A]).left = Spec.map ψ ≫ A.left.fromSpecResidueField e)
    (I : Ideal (A.left.presheaf.stalk e))
    (hI : I = IsLocalRing.maximalIdeal (A.left.presheaf.stalk e) ^ 2)
    (q : A.left.presheaf.stalk e ⧸ I →+* k[ε]) (hq : Function.Injective q)
    (t : Over.mk (dualNumberHom k) ⟶ A)
    (htq : t.left = Spec.map (CommRingCat.ofHom q) ≫ thickening A.left e I) : t ≠ 1 := by
  intro ht
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible (A.left.presheaf.stalk e)
  have hϖm : ϖ ∈ IsLocalRing.maximalIdeal (A.left.presheaf.stalk e) :=
    hϖ.maximalIdeal_eq ▸ Ideal.mem_span_singleton_self ϖ
  let mkI : A.left.presheaf.stalk e ⟶ .of (A.left.presheaf.stalk e ⧸ I) :=
    CommRingCat.ofHom (Ideal.Quotient.mk I)
  have h3 : mkI ≫ CommRingCat.ofHom q =
      A.left.residue e ≫ ψ ≫ CommRingCat.ofHom (algebraMap k k[ε]) := by
    refine Spec.map_injective ((cancel_mono (A.left.fromSpecStalk e)).1 ?_)
    have h4 : t.left = dualNumberHom k ≫ (η[A]).left := by
      rw [ht, Hom.one_def, Over.comp_left]
      exact congrArg (· ≫ (η[A]).left) (Over.toUnit_left ..)
    rw [htq] at h4
    change Spec.map (CommRingCat.ofHom q) ≫ Spec.map mkI ≫ A.left.fromSpecStalk e =
      dualNumberHom k ≫ (η[A]).left at h4
    rw [Spec.map_comp, Spec.map_comp, Spec.map_comp, Category.assoc, h4, hη,
      Scheme.fromSpecResidueField]
    simp only [Category.assoc]
  have h5 : q (Ideal.Quotient.mk I ϖ) = 0 := by
    have := congrArg (fun χ : A.left.presheaf.stalk e ⟶ .of k[ε] => χ ϖ) h3
    have hres : (A.left.residue e) ϖ = 0 := (IsLocalRing.residue_eq_zero_iff _).2 hϖm
    change q (Ideal.Quotient.mk I ϖ) = algebraMap k k[ε] (ψ (A.left.residue e ϖ)) at this
    rw [this, hres, map_zero, map_zero]
  rw [map_eq_zero_iff _ hq, Ideal.Quotient.eq_zero_iff_mem, hI, hϖ.maximalIdeal_eq,
    Ideal.span_singleton_pow, Ideal.mem_span_singleton] at h5
  have := (pow_dvd_pow_iff hϖ.ne_zero hϖ.not_isUnit).1 (h5.trans (pow_one ϖ).symm.dvd)
  lia

omit [AlgebraicGeometry.IsAbelianVariety k A] in
/-- A `k`-linear map `𝒪_{A, e}/I ⟶ k[ε]` gives a morphism `Spec k[ε] ⟶ A` over `k`. -/
theorem specMap_comp_thickening_comp_hom
    (φ : CommRingCat.of k ⟶ A.left.presheaf.stalk (unitPoint A))
    (hφ : Spec.map φ = A.left.fromSpecStalk (unitPoint A) ≫ A.hom)
    (I : Ideal (A.left.presheaf.stalk (unitPoint A)))
    (q : CommRingCat.of (A.left.presheaf.stalk (unitPoint A) ⧸ I) ⟶ .of k[ε])
    (hq : ∀ c : k, q (Ideal.Quotient.mk I (φ c)) = algebraMap k k[ε] c) :
    (Spec.map q ≫ thickening A.left (unitPoint A) I) ≫ A.hom = dualNumberHom k := by
  have : φ ≫ CommRingCat.ofHom (Ideal.Quotient.mk I) ≫ q =
      CommRingCat.ofHom (algebraMap k k[ε]) := CommRingCat.hom_ext (RingHom.ext hq)
  rw [thickening, Category.assoc, Category.assoc, ← hφ, ← Spec.map_comp, ← Spec.map_comp]
  exact congrArg Spec.map this

include hA in
/-- The tangent vector at the neutral element given by the second infinitesimal neighbourhood:
it restricts to the neutral element on the closed point and is not constant. -/
theorem exists_tangentVector (I : Ideal (A.left.presheaf.stalk (unitPoint A)))
    (hI : I = IsLocalRing.maximalIdeal (A.left.presheaf.stalk (unitPoint A)) ^ 2) :
    ∃ (α : DualNumber k ≃+* A.left.presheaf.stalk (unitPoint A) ⧸ I)
      (t : Over.mk (dualNumberHom k) ⟶ A),
      t.left = Spec.map (CommRingCat.ofHom α.symm.toRingHom) ≫
        thickening A.left (unitPoint A) I ∧
      dualNumberPoint k ≫ t = η[A] ∧ t ≠ 1 ∧
      ∀ a ∈ IsLocalRing.maximalIdeal (A.left.presheaf.stalk (unitPoint A)),
        TrivSqZeroExt.fst (α.symm (Ideal.Quotient.mk I a)) = 0 := by
  have := isDiscreteValuationRing_stalk_unitPoint A hA
  obtain ⟨φ, ψ, hφ, hη, h1, hbij⟩ := exists_stalk_structureMap A
  let _ : Algebra k (A.left.presheaf.stalk (unitPoint A)) := φ.hom.toAlgebra
  obtain ⟨α, hα1, hα2⟩ := IsDiscreteValuationRing.exists_dualNumber_ringEquiv (k := k) hbij I hI
  have hm : ∀ a ∈ IsLocalRing.maximalIdeal (A.left.presheaf.stalk (unitPoint A)),
      TrivSqZeroExt.fst (α.symm (Ideal.Quotient.mk I a)) = 0 := fun a ha =>
    (hα2 _).1 (by rw [α.apply_symm_apply]; exact Ideal.mem_map_of_mem _ ha)
  have hsymm : ∀ c : k, α.symm (Ideal.Quotient.mk I (φ c)) = algebraMap k (DualNumber k) c :=
    fun c ↦ α.symm_apply_eq.2 (hα1 c).symm
  let q : CommRingCat.of (A.left.presheaf.stalk (unitPoint A) ⧸ I) ⟶ .of k[ε] :=
    CommRingCat.ofHom α.symm.toRingHom
  let mkI : A.left.presheaf.stalk (unitPoint A) ⟶
      .of (A.left.presheaf.stalk (unitPoint A) ⧸ I) := CommRingCat.ofHom (Ideal.Quotient.mk I)
  let t : Over.mk (dualNumberHom k) ⟶ A :=
    Over.homMk (Spec.map q ≫ thickening A.left (unitPoint A) I)
      (specMap_comp_thickening_comp_hom A φ hφ I q hsymm)
  let fstk : CommRingCat.of k[ε] ⟶ .of k :=
    CommRingCat.ofHom (TrivSqZeroExt.fstHom k k k).toRingHom
  have hpt : mkI ≫ q ≫ fstk = A.left.residue (unitPoint A) ≫ ψ :=
    mk_comp_symm_comp_fst A.left (unitPoint A) φ ψ h1 hbij I α hsymm hm
  have hptt : dualNumberPoint k ≫ t = η[A] := by
    refine Over.OverMorphism.ext ?_
    change Spec.map fstk ≫ Spec.map q ≫ Spec.map mkI ≫ A.left.fromSpecStalk (unitPoint A) =
      (η[A]).left
    rw [hη, Scheme.fromSpecResidueField, ← Spec.map_comp_assoc, ← Spec.map_comp_assoc,
      ← Spec.map_comp_assoc]
    exact congrArg (fun χ => Spec.map χ ≫ A.left.fromSpecStalk (unitPoint A)) hpt
  refine ⟨α, t, rfl, hptt, fun ht => ?_, hm⟩
  refine ne_one_of_tangentVector A (unitPoint A) ψ hη I hI α.symm.toRingHom α.symm.injective
    t rfl ht

include hA in
/-- Let `j : Spec R ⟶ A` restrict to a tangent vector `t` along an isomorphism
`Spec k[ε] ≅ Spec R`, with `(t × 𝟙)^*𝒫` nontrivial. Then the `H⁰` of `Lj^*R(p₁)_*𝒫` is killed
by the elements of `R` which vanish at the closed point. -/
theorem smul_eq_zero_of_tangentVector {R : CommRingCat.{u}} (q : R ⟶ .of k[ε]) [IsIso q]
    (j : Spec R ⟶ A.left) (t : Over.mk (dualNumberHom k) ⟶ A) (ht : t.left = Spec.map q ≫ j)
    (hptt : dualNumberPoint k ≫ t = η[A])
    (htriv : ¬ DCAG.SheafOfModules.IsTrivial (Over.mk (dualNumberHom k) ⊗ A).left.presheaf
      (Over.mk (dualNumberHom k) ⊗ A).left.ringCatIsSheaf
      (DCAG.Groupoids.pullbackOver (lift (fst (Over.mk (dualNumberHom k)) A ≫ t)
        (snd (Over.mk (dualNumberHom k)) A)) (DCAG.Groupoids.poincareSheaf A)))
    (r : R) (hr : TrivSqZeroExt.fst (q r) = 0)
    (x : moduleSpecΓFunctor.obj ((DerivedCategory.homologyFunctor (Spec R).Modules 0).obj
      ((derivedPullback j.toLRSHom.toShHom).obj (directImagePoincare A)))) :
    r • x = 0 := by
  have hsq := (Over.isPullback_lift_prod t A).of_iso (Iso.refl _) (Iso.refl _) (asIso (Spec.map q))
    (Iso.refl _) (fst' := (lift (fst (Over.mk (dualNumberHom k)) A ≫ t)
      (snd (Over.mk (dualNumberHom k)) A)).left)
    (snd' := (fst (Over.mk (dualNumberHom k)) A).left ≫ Spec.map q) (f' := (fst A A).left)
    (g' := j) (by simp) (by simp) (by simp) ((Category.comp_id _).trans ht)
  obtain ⟨e⟩ := nonempty_derivedPullback_derivedPushforward_poincareSheaf_iso A hA hsq
  obtain ⟨c⟩ := nonempty_sections_homology_zero_iso
    ((fst (Over.mk (dualNumberHom k)) A).left ≫ Spec.map q)
    ((Scheme.Modules.pullback (lift (fst (Over.mk (dualNumberHom k)) A ≫ t)
      (snd (Over.mk (dualNumberHom k)) A)).left).obj (DCAG.Groupoids.poincareSheaf A))
  refine ModuleCat.smul_eq_zero_of_iso (moduleSpecΓFunctor.mapIso
    ((DerivedCategory.homologyFunctor (Spec R).Modules 0).mapIso e) ≪≫ c) _ (fun y => ?_) x
  refine (smul_sections_pushforward _ _ _ y).trans ?_
  have hz : ((fst (Over.mk (dualNumberHom k)) A).left ≫ Spec.map q).appTop
        ((Scheme.ΓSpecIso R).inv r) =
      (fst (Over.mk (dualNumberHom k)) A).left.appTop
        ((Scheme.ΓSpecIso (.of k[ε])).inv (q r)) := by
    rw [Scheme.Hom.comp_appTop, CommRingCat.comp_apply]
    congr 1
    exact (congrArg (fun χ => χ r) (Scheme.ΓSpecIso_inv_naturality q)).symm
  rw [hz]
  exact smul_closedFibre_eq_zero A hA t hptt htriv _ hr _

include hA in
/-- The `H⁰` of `R(p₁)_*𝒫` over the second infinitesimal neighbourhood of the neutral element
is killed by the maximal ideal, if `𝒫` is nontrivial on `Spec k[ε] × A` along every
nonconstant tangent vector. -/
theorem smul_eq_zero_second_neighbourhood
    (htan : ∀ t : Over.mk (dualNumberHom k) ⟶ A, t ≠ 1 →
      ¬ DCAG.SheafOfModules.IsTrivial (Over.mk (dualNumberHom k) ⊗ A).left.presheaf
        (Over.mk (dualNumberHom k) ⊗ A).left.ringCatIsSheaf
        (DCAG.Groupoids.pullbackOver (lift (fst (Over.mk (dualNumberHom k)) A ≫ t)
          (snd (Over.mk (dualNumberHom k)) A)) (DCAG.Groupoids.poincareSheaf A)))
    (I : Ideal (A.left.presheaf.stalk (unitPoint A)))
    (hI : I = IsLocalRing.maximalIdeal (A.left.presheaf.stalk (unitPoint A)) ^ 2) :
    ∀ x : moduleSpecΓFunctor.obj ((DerivedCategory.homologyFunctor
        (Spec (CommRingCat.of (A.left.presheaf.stalk (unitPoint A) ⧸ I))).Modules 0).obj
        ((derivedPullback (thickening A.left (unitPoint A) I).toLRSHom.toShHom).obj
          (directImagePoincare A))),
      ∀ a ∈ IsLocalRing.maximalIdeal (A.left.presheaf.stalk (unitPoint A)),
        Ideal.Quotient.mk I a • x = 0 := by
  refine Exists.elim (exists_tangentVector A hA I hI) fun α h => ?_
  refine Exists.elim h fun t h => ?_
  obtain ⟨ht, hptt, ht1, hfst⟩ := h
  intro x a ha
  have : IsIso (CommRingCat.ofHom α.symm.toRingHom) := α.symm.toCommRingCatIso.isIso_hom
  exact smul_eq_zero_of_tangentVector A hA (CommRingCat.ofHom α.symm.toRingHom)
    (thickening A.left (unitPoint A) I) t ht hptt (htan t ht1)
    (Ideal.Quotient.mk I a) (hfst a ha) x

include hA in
/-- **`R(p₁)_*𝒫 ≅ e_*𝒪[-1]`** for the Poincaré sheaf of an elliptic curve
[Mum70, Section 13], given that `𝒫` has no cohomology on the fibres over the
rational points other than `e`, and is nontrivial along every nonconstant tangent vector at
`e`. -/
theorem nonempty_derivedPushforward_poincareSheaf_iso [IsAlgClosed k]
    (hfib : ∀ b : 𝟙_ (Over (Spec (.of k))) ⟶ A, b ≠ η[A] → ∀ n : ℕ, n < 2 →
      IsZero (cohomologyOverField k A.hom
        ((Scheme.Modules.pullback (lift (toUnit A ≫ b) (𝟙 A)).left).obj
          (DCAG.Groupoids.poincareSheaf A)) n))
    (htan : ∀ t : Over.mk (dualNumberHom k) ⟶ A, t ≠ 1 →
      ¬ DCAG.SheafOfModules.IsTrivial (Over.mk (dualNumberHom k) ⊗ A).left.presheaf
        (Over.mk (dualNumberHom k) ⊗ A).left.ringCatIsSheaf
        (DCAG.Groupoids.pullbackOver (lift (fst (Over.mk (dualNumberHom k)) A ≫ t)
          (snd (Over.mk (dualNumberHom k)) A)) (DCAG.Groupoids.poincareSheaf A))) :
    Nonempty (directImagePoincare A ≅ (DerivedCategory.singleFunctor A.left.Modules 1).obj
      ((Scheme.Modules.pushforward (η[A]).left).obj (SheafOfModules.unit _))) := by
  refine nonempty_derivedPushforward_poincareSheaf_iso_of_fibres A hA (fun x hx hxe => ?_)
    (fun I hI => ?_) (fun I hI => smul_eq_zero_second_neighbourhood A hA htan I hI)
  · refine isZero_homology_pullback_fromSpecResidueField A (directImagePoincare A) x hx
      fun b hb => isZero_homology_pullback_point A hA b (hfib b fun h => hxe ?_)
    rw [← hb, h]
  · rw [pow_one] at hI
    subst hI
    have := DCAG.AlgebraicGeometry.RelativeProjSeparated.isClosedImmersion_of_section A.hom
      (η[A]).left (Over.w η[A])
    obtain ⟨g, hg, hgs⟩ := exists_isIso_fromSpecResidueField A (η[A]).left
    let _ : Field (A.left.presheaf.stalk (unitPoint A) ⧸
        IsLocalRing.maximalIdeal (A.left.presheaf.stalk (unitPoint A))) :=
      Ideal.Quotient.field _
    let v : Spec (.of k) ⟶ Spec (CommRingCat.of (A.left.presheaf.stalk (unitPoint A) ⧸
        IsLocalRing.maximalIdeal (A.left.presheaf.stalk (unitPoint A)))) := g
    have : IsIso v := hg
    exact fibre_neutral_of_isAbelianVariety A hA (Field.toIsField _) v _ hgs

end Fibres

end DCAG.Examples
