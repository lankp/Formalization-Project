/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/PseudoCoherent/SingleDegreeFreeFieldPoints.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library.
-/
module

public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.SmallZariskiSite
public import AlgebraicSpaceTheory.AlgebraicSpacesOverFields.Spaces.SmoothOverField
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.EtaleChartGeneralizations
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.QuasiSeparatedVeryReasonable
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.RelativeConditionComparisons
public import AlgebraicSpaceTheory.MoreOnMorphismsOfSpaces.RelativelyPerfectCanonical
public import AlgebraicSpaceTheory.MoreOnMorphismsOfSpaces.SliceGeometricPoints
public import AlgebraicSpaceTheory.MoreOnMorphismsOfSpaces.AffineEtaleCharts
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Fibres.DimensionSemicontinuity
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.LargeEnoughFields
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.QuasiCompactQuasiSeparatedOverAffine
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.GeometricDerivedStalk
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.OpenSubspaceCorrespondence
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SiteContainsSpec
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.RepresentedModuleStalk
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleDerivedModulePullback
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.AmplitudeFieldPoints
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.DerivedFibreBettiNumbers
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.PerfectLocalOnSquare
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.RepresentedPerfectAffine
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.SingleDegreeFreeGeometricPoint
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.SingleDegreeFreeLocality
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Spaces.TorIndependenceSchemeComparison
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.RelativeTorDimensionStalkBridge
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.RelativeDualizing.DerivedStalkModel
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.LocallyFree
public import Preliminaries.CohomologyOnSites.Slice.FlatLocality
public import Preliminaries.CohomologyOnSites.TorAmplitude.Basic
public import Preliminaries.CohomologyOnSites.TorAmplitude.Restriction
public import Preliminaries.MoreOnAlgebra.DerivedCategory.InverseSystem.Limits.PseudoCoherent.FiniteFreeLift
public import Preliminaries.MoreOnAlgebra.Perfect.Local
public import Preliminaries.MoreOnAlgebra.Tor.DerivedRestrictScalarsComp
public import Preliminaries.MoreOnAlgebra.TorAmplitude.RingIso
public import Preliminaries.SheavesOfModules.LocallyFree
public import Preliminaries.SitesAndSheaves.Simplicial.AbelianLowerShriek.Exact
public import Preliminaries.Tags.StacksAttribute
public import SchemeTheory.Descent.EtaleLocal.Properties
public import SchemeTheory.MoreOnFlatness.EtaleLocalization.TorAmplitudeHenselization
public import SchemeTheory.MoreOnFlatness.FlatteningStratification.AffineFlatness

/-!
# Pseudo-coherent complexes whose derived fibres are bounded

Let `Y` be a quasi-compact algebraic space and `E` a pseudo-coherent complex on `Y`. On an affine
étale chart `Spec A`, the complex is given by a bounded above complex of finite free `A`-modules,
whose derived fibres at the primes of `A` are those of `E`.

## Main results

* `isPerfect_of_isPseudoCoherent_of_forall_fieldValuedPoint_isZero_homology`: if the derived fibres
  of `E` at all field-valued points vanish outside `[a, b]`, then `E` is perfect.

## References

* [Stacks Project, Tag 068V](https://stacks.math.columbia.edu/tag/068V)
* [Stacks Project, Tag 08HG](https://stacks.math.columbia.edu/tag/08HG)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Space

open scoped DCAG.StandardDerivedModel

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S} {Y : AlgebraicSpaces B S hS}

/-- Let `Spec κ ⟶ U` be a field-valued point of a scheme and `φ : U ⟶ Y`. The morphism of the image
of this point in `Y` is the composite `Spec κ ⟶ U ⟶ Y`. -/
private theorem toSpace_map_mk {κ : Type u} [Field κ]
    (hκ : B.Contains (Spec (CommRingCat.of κ))) (gκ : B.obj hκ ⟶ B.obj hS) {U : BigFppfOver B S hS}
    (j : specFppfOver B S hS hκ gκ ⟶ U) (φ : (schemeSpace U : AlgebraicSpaces B S hS) ⟶ Y) :
    ((⟨κ, hκ, gκ.hom, j⟩ : FieldValuedPoint B S hS (yoneda.obj U)).map B S hS _ φ.hom).toSpace =
      schemeSpaceMap j ≫ φ := by
  let r : FieldValuedPoint B S hS (yoneda.obj U) := ⟨κ, hκ, gκ.hom, j⟩
  have hr : FieldValuedPoint.toSpace (Y := schemeSpace U) r = schemeSpaceMap j :=
    ObjectProperty.hom_ext _ (yonedaEquiv.symm_apply_eq.2 (yonedaEquiv_yoneda_map j).symm)
  rw [FieldValuedPoint.toSpace_map (Y := Y) φ r, hr]

/-- Let `Spec A ⟶ Y` be an étale chart on which `E` is given by a bounded above complex `P` of
finite free `A`-modules. If the cohomology in degree `i` of the derived fibre of `E` at every
field-valued point vanishes, then so does that of `κ(𝔭) ⊗ P` for every prime `𝔭` of `A`. -/
theorem isZero_homology_extendScalars_residueField_of_forall_fieldValuedPoint {A : Type u}
    [CommRing A] (hA : B.Contains (Spec (CommRingCat.of A))) (g : B.obj hA ⟶ B.obj hS)
    (φ : (schemeSpace (specFppfOver B S hS hA g) :
      AlgebraicSpaces B S hS) ⟶ Y) (hφ : IsEtale B S hS φ.hom)
    (E : DerivedCategory (Modules.{u, u} B S hS Y.1 Y.2))
    (P : CochainComplex (ModuleCat.{u} A) ℤ)
    (hP : DCAG.PseudoCoherence.IsBoundedAboveFiniteFree P)
    (eP : letI := etaleModulePullback_additive.{u, u} B S hS φ hφ
      letI := preservesFiniteLimits_etaleModulePullback B S hS φ hφ
      letI := preservesFiniteColimits_etaleModulePullback B S hS φ hφ
      (etaleModulePullback.{u, u} B S hS φ hφ).mapDerivedCategory.obj E ≅
        (representedDerivedAssociatedModule B S hS (specFppfOver B S hS hA g)).obj
          ((tilde.functor (CommRingCat.of A) ⋙ Scheme.Modules.restrictFunctor
            (Iso.refl ((BigFppfOver.toScheme B S hS).obj
              (specFppfOver B S hS hA g))).hom).mapDerivedCategory.obj
            (DerivedCategory.Q.obj P)))
    (i : ℤ)
    (h : ∀ p : FieldValuedPoint B S hS Y.1,
      IsZero ((DerivedCategory.homologyFunctor _ i).obj
        ((smallEtaleDerivedModulePullback B S hS p.toSpace).obj E)))
    (p : PrimeSpectrum A) :
    IsZero (((CochainComplex.extendScalars (algebraMap A p.asIdeal.ResidueField)).obj P).homology
      i) := by
  let := etaleModulePullback_additive.{u, u} B S hS φ hφ
  let := preservesFiniteLimits_etaleModulePullback B S hS φ hφ
  let := preservesFiniteColimits_etaleModulePullback B S hS φ hφ
  let κ := p.asIdeal.ResidueField
  have hκ : B.Contains (Spec (CommRingCat.of κ)) :=
    BigFppfSite.contains_spec_residueField_atPrime B hA p.asIdeal
  let gκ : B.obj hκ ⟶ B.obj hS :=
    (ObjectProperty.homMk (Spec.map (CommRingCat.ofHom (algebraMap A κ))) :
      B.obj hκ ⟶ B.obj hA) ≫ g
  let j := specFppfOverMap B S hS hA g hκ gκ rfl
  have := hasLeftDerivedFunctor_smallEtaleModulePullbackOnHomotopy B S hS
    (schemeSpaceMap j)
  obtain ⟨e₆⟩ := nonempty_smallEtaleDerivedModulePullback_chartModel_iso B S hS hA g hκ gκ rfl
    P hP
  obtain ⟨e₅⟩ := nonempty_etaleModulePullback_mapDerivedCategory_iso φ hφ E
  have := hasLeftDerivedFunctor_smallEtaleModulePullbackOnHomotopy B S hS φ
  have := hasLeftDerivedFunctor_smallEtaleModulePullbackOnHomotopy B S hS
    (schemeSpaceMap j ≫ φ)
  let r : FieldValuedPoint B S hS (yoneda.obj (specFppfOver B S hS hA g)) :=
    ⟨κ, hκ, gκ.hom, j⟩
  have hz := h (r.map B S hS _ φ.hom)
  rw [toSpace_map_mk hκ gκ j φ] at hz
  let e : (smallEtaleDerivedModulePullback B S hS (schemeSpaceMap j ≫ φ)).obj E ≅
      _ := ((smallEtaleDerivedPullbackCompIsoOfTwoIso B S hS (schemeSpaceMap j)
        φ).app E).symm ≪≫
      (smallEtaleDerivedModulePullback B S hS (schemeSpaceMap j)).mapIso
        (e₅.symm ≪≫ eP) ≪≫ e₆
  exact isZero_homology_of_isZero_homology_chartModel hκ gκ _ i
    (hz.of_iso ((DerivedCategory.homologyFunctor _ i).mapIso e.symm))

/-- Let `Spec A` be a scheme of the site and `P` a perfect complex of `A`-modules. The corresponding
complex of modules on the small étale site of `Spec A` is perfect. -/
private theorem isPerfect_representedDerivedAssociatedModule_of_isPerfect {A : Type u} [CommRing A]
    (hA : B.Contains (Spec (CommRingCat.of A))) (g : B.obj hA ⟶ B.obj hS)
    (P : CochainComplex (ModuleCat.{u} A) ℤ)
    (hP : DCAG.Perfect.IsPerfect (DerivedCategory.Q.obj P)) :
    (smallEtaleRingedSite B S hS (yoneda.obj (specFppfOver B S hS hA g))
      (isAlgebraicSpace_yoneda B S hS _)).IsPerfect
      ((representedDerivedAssociatedModule B S hS (specFppfOver B S hS hA g)).obj
        ((tilde.functor (CommRingCat.of A) ⋙ Scheme.Modules.restrictFunctor
          (Iso.refl ((BigFppfOver.toScheme B S hS).obj
            (specFppfOver B S hS hA g))).hom).mapDerivedCategory.obj
              (DerivedCategory.Q.obj P))) := by
  obtain ⟨C, c, d, hc, hd, hfin, hproj, ⟨eC⟩⟩ := hP
  have hCb : {i : ℤ | ¬ IsZero (C.X i)}.Finite :=
    (Set.finite_Icc c d).subset fun i hi =>
      ⟨not_lt.1 fun hlt => hi (C.isZero_of_isStrictlyGE c i (by lia)),
        not_lt.1 fun hlt => hi (C.isZero_of_isStrictlyLE d i (by lia))⟩
  obtain ⟨K, hK', ⟨e'⟩⟩ :=
    isPerfect_representedDerivedAssociatedModule_Q_tilde B S hS hA g.hom C hCb hfin hproj
  have := AlgebraicGeometry.tilde.preservesFiniteLimits (CommRingCat.of A)
  have : PreservesFiniteColimits (tilde.functor (CommRingCat.of A)) :=
    DCAG.AffineTilde.preservesFiniteColimits_tildeFunctor (CommRingCat.of A)
  let T := tilde.functor (CommRingCat.of A)
  let eQ : DerivedCategory.Q.obj ((T.mapHomologicalComplex (ComplexShape.up ℤ)).obj C) ≅
      DerivedCategory.Q.obj ((T.mapHomologicalComplex (ComplexShape.up ℤ)).obj P) :=
    (T.mapDerivedCategoryFactors.app C).symm ≪≫ T.mapDerivedCategory.mapIso eC.symm ≪≫
      T.mapDerivedCategoryFactors.app P
  exact ⟨K, hK', ⟨e' ≪≫
    (representedDerivedAssociatedModule B S hS (specFppfOver B S hS hA g)).mapIso
      (eQ ≪≫ (chartModelTildeIso B S hS hA g P).symm)⟩⟩

/-- Let `E` be a pseudo-coherent complex on a quasi-compact algebraic space. If the cohomology of
its derived fibres at all field-valued points vanishes outside `[a, b]`, then `E` is perfect. -/
theorem isPerfect_of_isPseudoCoherent_of_forall_fieldValuedPoint_isZero_homology
    (Y : AlgebraicSpaces B S hS) (hqc : IsQuasiCompactSpace B S hS Y.1)
    (E : DerivedCategory (Modules.{u, u} B S hS Y.1 Y.2))
    (hE : (smallEtaleRingedSite B S hS Y.1 Y.2).IsPseudoCoherent E) (a b : ℤ)
    (h : ∀ (p : FieldValuedPoint B S hS Y.1) (i : ℤ), i < a ∨ b < i →
      IsZero ((DerivedCategory.homologyFunctor _ i).obj
        ((smallEtaleDerivedModulePullback B S hS p.toSpace).obj E))) :
    (smallEtaleRingedSite B S hS Y.1 Y.2).IsPerfect E := by
  obtain ⟨A, _, hA, g, φ, hφ, hφs⟩ := exists_specFppfOver_surjective_etale_chart B S hS Y hqc
  let := etaleModulePullback_additive.{u, u} B S hS φ hφ
  let := preservesFiniteLimits_etaleModulePullback B S hS φ hφ
  let := preservesFiniteColimits_etaleModulePullback B S hS φ hφ
  obtain ⟨P, hP, ⟨eP⟩⟩ := exists_isBoundedAboveFiniteFree_etaleModulePullback_iso B S hS hA g φ hφ
    E hE
  have hK : DCAG.PseudoCoherence.IsPseudoCoherent (DerivedCategory.Q.obj P) :=
    ⟨P, hP, ⟨Iso.refl _⟩⟩
  have hvan : ∀ q : PrimeSpectrum A, ∀ i : ℤ, i < a ∨ b < i →
      DCAG.Perfect.FibreCohomologyVanishes.{u, u} q.asIdeal (DerivedCategory.Q.obj P) i :=
    fun q i hi =>
    ⟨P, hP, ⟨Iso.refl _⟩,
      isZero_homology_extendScalars_residueField_of_forall_fieldValuedPoint hA g φ hφ E P hP eP i
        (fun p => h p i hi) q⟩
  have hperf : DCAG.Perfect.IsPerfect (DerivedCategory.Q.obj P) :=
    ((DCAG.Perfect.isPerfect_and_torAmplitude_iff_fibreCohomologyVanishes.{u, u} _ hK a
      b).1.2 hvan).1
  exact isPerfect_of_isPerfect_etaleModulePullback B S hS (ι := PUnit.{1}) (fun _ => φ)
    (fun _ => hφ) (fun x => ⟨⟨⟩, hφs x⟩) E fun _ => RingedSite.IsPerfect.of_iso _
      (isPerfect_representedDerivedAssociatedModule_of_isPerfect hA g P hperf) eP.symm

end AlgebraicGeometry.Space

end
