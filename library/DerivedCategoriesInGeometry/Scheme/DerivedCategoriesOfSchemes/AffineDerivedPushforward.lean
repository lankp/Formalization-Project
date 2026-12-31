/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/QuasiCoherent/Coherator/AffineDerivedPushforward.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names, docstrings.
-/
module

public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ModulesAbelian
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.QuasicoherentClosure
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.AffinePushforwardAnyModel
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.TildeFactorization
public import Preliminaries.CohomologyOfSheaves.KFlat.SequentialColimits
public import Preliminaries.CohomologyOfSheaves.PseudoCoherence.Basic
public import Preliminaries.CohomologyOfSheaves.PushforwardClosedImmersion
public import Preliminaries.CohomologyOfSheaves.ToRingedSite
public import Preliminaries.CohomologyOnSites.DerivedSections.SheafificationOfTheCohomologyPresheaf
public import Preliminaries.CohomologyOnSites.DerivedTensor.ResolutionByExtensionsByZero
public import Preliminaries.CommutativeAlgebra.HomogeneousLocalization.BaseAlgebra
public import Preliminaries.CommutativeAlgebra.HomogeneousLocalization.DegreeZero.AtPrime
public import Preliminaries.DerivedCategories.ComponentIso
public import Preliminaries.DerivedCategories.DerivableOfInverts
public import Preliminaries.DerivedCategories.DerivedCategory.ExistsKInjectiveResolution
public import Preliminaries.DerivedCategories.Dualizing.MapDerivedCategory
public import Preliminaries.ModulesOnSites.ExtensionByZeroUnitSections
public import Preliminaries.ModulesOnSites.Presheaf.FlatSliceExtension
public import Preliminaries.ModulesOnSites.Presheaf.SliceExtensionFormula
public import Preliminaries.ModulesOnSites.Sheaf.LocalOnCover.FinitePresentation
public import Preliminaries.ModulesOnSites.Sheaf.ToposPullbackProperties
public import Preliminaries.MoreOnAlgebra.DerivedCategory.InverseSystem.Rlim
public import Preliminaries.SitesAndSheaves.GlobalSections
public import Preliminaries.ModulesOnSites.Sheaf.EvaluationConservative
public import SchemeTheory.CohomologyOfSchemes.CoherentDevissage.Ideals
public import SchemeTheory.Divisors.Transform.AffinePushforward
public import SchemeTheory.MoreOnMorphisms.PseudoCoherent.ClosedImmersion
public import SchemeTheory.Schemes.QuasiCoherent.Coherator.FlatPullback

/-!
# Derived pushforward of quasi-coherent modules along an affine morphism

Let `f : X ⟶ Y` be an affine morphism of schemes.  Then `f_* : QCoh(𝒪_X) ⥤ QCoh(𝒪_Y)` is exact, and
the functor `D(QCoh(𝒪_X)) ⥤ D(QCoh(𝒪_Y))` that it induces corresponds to
`Rf_* : D_QCoh(𝒪_X) ⥤ D_QCoh(𝒪_Y)` under the comparison functors of [Stacks, Tag 06VT].  This is
[Stacks, Tag 08D7].  For a ring map `R → S` and `f : Spec S ⟶ Spec R`, the functor `Rf_*`
corresponds to restriction of scalars `D(S) ⥤ D(R)` ([Stacks, Tag 0DJK]).

## Main definitions

* `AlgebraicGeometry.derivedQuasicoherentPushforward`: the functor
  `Rf_* : D_QCoh(𝒪_X) ⥤ D_QCoh(𝒪_Y)`.
* `AlgebraicGeometry.mapDerivedCategoryQuasicoherentPushforwardCompιIso`: on complexes of
  quasi-coherent modules `f_*` computes `Rf_*`.
* `AlgebraicGeometry.derivedQuasicoherentComparisonSquare`: the commutative square of [Stacks, Tag
  08D7].
* `AlgebraicGeometry.affinePushforwardTildeEquivIso`: for `Spec S ⟶ Spec R`, pushforward of
  quasi-coherent modules is restriction of scalars.
* `AlgebraicGeometry.derivedTildeCompDerivedQuasicoherentPushforwardIso`: the commutative square of
  [Stacks, Tag 0DJK].

## Main results

* `AlgebraicGeometry.quasicoherentPushforward_preservesFiniteLimits` and
  `AlgebraicGeometry.quasicoherentPushforward_preservesFiniteColimits`: `f_*` is exact on
  quasi-coherent modules.
* `AlgebraicGeometry.isIso_whiskerLeft_derivedPushforwardUnit`: the map `f_* ⟶ Rf_*` is an
  isomorphism on complexes of quasi-coherent modules.

## Implementation notes

The derived categories are taken in the locally small model.  The categories `X.Modules` and
`SheafOfModules X.ringCatSheaf` are definitionally equal, but instances are found for each
separately, whence the type ascriptions.

## References

* [Stacks Project, Tag 08D7](https://stacks.math.columbia.edu/tag/08D7)
* [Stacks Project, Tag 0DJK](https://stacks.math.columbia.edu/tag/0DJK)
* [Stacks Project, Tag 0A9F](https://stacks.math.columbia.edu/tag/0A9F)
* [Stacks Project, Tag 0G9N](https://stacks.math.columbia.edu/tag/0G9N)
* [Stacks Project, Tag 08D5](https://stacks.math.columbia.edu/tag/08D5)
* [Stacks Project, Tag 06VT](https://stacks.math.columbia.edu/tag/06VT)
* [Stacks Project, Tag 01I9](https://stacks.math.columbia.edu/tag/01I9)
-/

-- The derived categories in the locally small models, which are not global instances.
attribute [local instance] ModuleCat.hasDerivedCategory
attribute [local instance] SheafOfModules.hasDerivedCategory
attribute [local instance] AlgebraicGeometry.Scheme.Modules.hasDerivedCategory

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits
open DCAG.AlgebraicGeometry.QuasicoherentDerived
open AlgebraicGeometry.AnyModel (derivedPushforward derivedPushforwardUnit)

namespace AlgebraicGeometry

universe u

/-! ### Exactness of pushforward along an affine morphism on quasi-coherent modules -/

/-- The functor `f_*` on quasi-coherent modules is left exact, for `f` quasi-compact and
quasi-separated. -/
instance quasicoherentPushforward_preservesFiniteLimits {X Y : Scheme.{u}} (f : X ⟶ Y)
    [QuasiCompact f] [QuasiSeparated f] : PreservesFiniteLimits (quasicoherentPushforward f) := by
  have : PreservesLimitsOfSize.{0, 0} (quasicoherentPushforward f) :=
    (quasicoherentPullbackPushforwardAdjunction f).rightAdjoint_preservesLimits
  infer_instance

/-- For `f` affine, `f_*` carries epimorphisms of quasi-coherent modules to epimorphisms. -/
instance quasicoherentPushforward_preservesEpimorphisms {X Y : Scheme.{u}} (f : X ⟶ Y)
    [IsAffineHom f] : (quasicoherentPushforward f).PreservesEpimorphisms := by
  refine ⟨fun {A B} g _ ↦ ?_⟩
  have hA : A.obj.IsQuasicoherent := A.2
  have hB : B.obj.IsQuasicoherent := B.2
  have hg : @Epi X.Modules _ A.obj B.obj g.hom :=
    (SheafOfModules.isQuasicoherent X.ringCatSheaf).ι.map_epi g
  have hpf : Epi ((Scheme.Modules.pushforward f).map g.hom) :=
    epi_pushforward_map_of_isAffineHom f (M := A.obj) (N := B.obj) g.hom
  exact (SheafOfModules.isQuasicoherent Y.ringCatSheaf).ι.epi_of_epi_map
    (f := (quasicoherentPushforward f).map g) hpf

/-- For `f` affine, `f_*` is right exact on quasi-coherent modules. -/
instance quasicoherentPushforward_preservesFiniteColimits {X Y : Scheme.{u}} (f : X ⟶ Y)
    [IsAffineHom f] : PreservesFiniteColimits (quasicoherentPushforward f) := by
  have : (quasicoherentPushforward f).PreservesHomology :=
    Functor.preservesHomology_of_preservesEpis_and_kernels _
  exact Functor.preservesFiniteColimits_of_preservesHomology _

/-! ### Comparison with the derived direct image -/

/-- The functor `f_* : QCoh(𝒪_X) ⥤ QCoh(𝒪_Y)` followed by the inclusion is the restriction of `f_*`
on all modules. -/
def quasicoherentPushforwardCompιIso {X Y : Scheme.{u}} (f : X ⟶ Y)
    [QuasiCompact f] [QuasiSeparated f] :
    quasicoherentPushforward f ⋙ (SheafOfModules.isQuasicoherent Y.ringCatSheaf).ι ≅
      (SheafOfModules.isQuasicoherent X.ringCatSheaf).ι ⋙ pushforwardSheafOfModules f :=
  ObjectProperty.liftCompιIso _ _ _

/-- For `f` affine, the map `f_* ⟶ Rf_*` is an isomorphism on complexes of quasi-coherent modules
(see also [Stacks, Tag 0G9N]). -/
theorem isIso_whiskerLeft_derivedPushforwardUnit {X Y : Scheme.{u}} (f : X ⟶ Y)
    [IsAffineHom f] :
    IsIso (Functor.whiskerLeft
      ((SheafOfModules.isQuasicoherent X.ringCatSheaf).ι.mapHomotopyCategory (ComplexShape.up ℤ))
      (derivedPushforwardUnit.{u} f)) := by
  refine (NatTrans.isIso_iff_isIso_app _).2 fun L ↦ ?_
  obtain ⟨M, rfl⟩ := HomotopyCategory.quotient_obj_surjective L
  exact (NatTrans.isIso_app_iff_of_iso (derivedPushforwardUnit.{u} f)
    (((SheafOfModules.isQuasicoherent X.ringCatSheaf).ι.mapHomotopyCategoryFactors
      (ComplexShape.up ℤ)).app M)).2
    (AnyModel.isIso_derivedPushforwardUnit_app_of_isAffineHom f
      (((SheafOfModules.isQuasicoherent X.ringCatSheaf).ι.mapHomologicalComplex
        (ComplexShape.up ℤ)).obj M) (fun n ↦ (M.X n).2))

/-- **For `f` affine, `f_*` computes `Rf_*` on complexes of quasi-coherent modules**: the composites
`D(QCoh(𝒪_X)) ⥤ D(QCoh(𝒪_Y)) ⥤ D(𝒪_Y)` and `D(QCoh(𝒪_X)) ⥤ D(𝒪_X) ⥤ D(𝒪_Y)` are isomorphic.  See
also [Stacks, Tag 0G9N]. -/
def mapDerivedCategoryQuasicoherentPushforwardCompιIso {X Y : Scheme.{u}} (f : X ⟶ Y)
    [IsAffineHom f] :
    (quasicoherentPushforward f).mapDerivedCategory ⋙
        (SheafOfModules.isQuasicoherent Y.ringCatSheaf).ι.mapDerivedCategory ≅
      (SheafOfModules.isQuasicoherent X.ringCatSheaf).ι.mapDerivedCategory ⋙
        derivedPushforward.{u} f :=
  haveI := isIso_whiskerLeft_derivedPushforwardUnit f
  Localization.liftNatIso DerivedCategory.Qh
    (HomotopyCategory.quasiIso
      (SheafOfModules.isQuasicoherent X.ringCatSheaf).FullSubcategory (ComplexShape.up ℤ))
    (((quasicoherentPushforward f).mapHomotopyCategory (ComplexShape.up ℤ) ⋙
        DerivedCategory.Qh) ⋙
      (SheafOfModules.isQuasicoherent Y.ringCatSheaf).ι.mapDerivedCategory)
    (((SheafOfModules.isQuasicoherent X.ringCatSheaf).ι.mapHomotopyCategory
        (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh) ⋙ derivedPushforward.{u} f)
    _ _
    (Functor.associator _ _ _ ≪≫
      Functor.isoWhiskerLeft ((quasicoherentPushforward f).mapHomotopyCategory (ComplexShape.up ℤ))
        (SheafOfModules.isQuasicoherent Y.ringCatSheaf).ι.mapDerivedCategoryFactorsh ≪≫
      (Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight
        (Functor.mapHomotopyCategoryCompIso
            (Iso.refl (quasicoherentPushforward f ⋙
              (SheafOfModules.isQuasicoherent Y.ringCatSheaf).ι)) (ComplexShape.up ℤ) ≪≫
          (Functor.mapHomotopyCategoryCompIso (quasicoherentPushforwardCompιIso f).symm
            (ComplexShape.up ℤ)).symm)
        DerivedCategory.Qh ≪≫
      Functor.associator _ _ _ ≪≫
      asIso (Functor.whiskerLeft
        ((SheafOfModules.isQuasicoherent X.ringCatSheaf).ι.mapHomotopyCategory
          (ComplexShape.up ℤ)) (derivedPushforwardUnit.{u} f)) ≪≫
      (Functor.associator _ _ _).symm)

/-- **The functor `Rf_* : D_QCoh(𝒪_X) ⥤ D_QCoh(𝒪_Y)`** of an affine morphism `f`.  That `Rf_*`
preserves quasi-coherent cohomology is part (1) of [Stacks, Tag 08D5]. -/
def derivedQuasicoherentPushforward {X Y : Scheme.{u}} (f : X ⟶ Y) [IsAffineHom f] :
    (DerivedCategoryB.derivedCategoryB
        (SheafOfModules.isQuasicoherent X.ringCatSheaf)).FullSubcategory ⥤
      (DerivedCategoryB.derivedCategoryB
        (SheafOfModules.isQuasicoherent Y.ringCatSheaf)).FullSubcategory :=
  (DerivedCategoryB.derivedCategoryB (SheafOfModules.isQuasicoherent Y.ringCatSheaf)).lift
    ((DerivedCategoryB.derivedCategoryB (SheafOfModules.isQuasicoherent X.ringCatSheaf)).ι ⋙
      derivedPushforward.{u} f)
    (fun E n ↦
      AnyModel.isQuasicoherent_homologyFunctor_derivedPushforward_of_isAffineHom f E.1 E.2 n)

/-- **[Stacks, Tag 08D7], the commutative square.**  For `f : X ⟶ Y` affine, the square

```
D(QCoh(𝒪_X)) ----> D_QCoh(𝒪_X)
     |                  |
     v                  v
D(QCoh(𝒪_Y)) ----> D_QCoh(𝒪_Y)
```

commutes, where the horizontal functors are the comparison functors of [Stacks, Tag 06VT] and the
vertical functors are induced by `f_*` and equal to `Rf_*`. -/
@[stacks 08D7 "the commutative square"]
def derivedQuasicoherentComparisonSquare {X Y : Scheme.{u}} (f : X ⟶ Y) [IsAffineHom f] :
    derivedQuasicoherentComparison.{u} X ⋙ derivedQuasicoherentPushforward f ≅
      (quasicoherentPushforward f).mapDerivedCategory ⋙ derivedQuasicoherentComparison.{u} Y :=
  ((DerivedCategoryB.derivedCategoryB
      (SheafOfModules.isQuasicoherent Y.ringCatSheaf)).fullyFaithfulι.whiskeringRight
        (DerivedCategory
          (SheafOfModules.isQuasicoherent X.ringCatSheaf).FullSubcategory)).preimageIso
    (Functor.associator _ _ _ ≪≫
      Functor.isoWhiskerLeft (derivedQuasicoherentComparison.{u} X)
        (ObjectProperty.liftCompιIso _ _ _) ≪≫
      (Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight (derivedQuasicoherentComparisonCompι.{u} X)
        (derivedPushforward.{u} f) ≪≫
      (mapDerivedCategoryQuasicoherentPushforwardCompιIso f).symm ≪≫
      Functor.isoWhiskerLeft (quasicoherentPushforward f).mapDerivedCategory
        (derivedQuasicoherentComparisonCompι.{u} Y).symm ≪≫
      (Functor.associator _ _ _).symm)

/-! ### Morphisms of affine schemes -/

section Affine

variable {R S : CommRingCat.{u}} (φ : R ⟶ S)

/-- **Pushforward along `Spec S ⟶ Spec R` carries the quasi-coherent sheaf of an `S`-module to that
of the module with scalars restricted to `R`** ([Stacks, Tag 01I9]). -/
def affinePushforwardTildeEquivIso :
    (tildeEquiv (R := S)).functor ⋙ quasicoherentPushforward (Spec.map φ) ≅
      ModuleCat.restrictScalars φ.hom ⋙ (tildeEquiv (R := R)).functor :=
  ((SheafOfModules.isQuasicoherent (Spec R).ringCatSheaf).fullyFaithfulι.whiskeringRight
      (ModuleCat.{u} S)).preimageIso
    (show ((tildeEquiv (R := S)).functor ⋙ quasicoherentPushforward (Spec.map φ)) ⋙
        (SheafOfModules.isQuasicoherent (Spec R).ringCatSheaf).ι ≅
      (ModuleCat.restrictScalars φ.hom ⋙ (tildeEquiv (R := R)).functor) ⋙
        (SheafOfModules.isQuasicoherent (Spec R).ringCatSheaf).ι from
      pushforwardTildeIso R S φ)

/-- The functor `D(QCoh(𝒪_{Spec S})) ⥤ D(QCoh(𝒪_{Spec R}))` induced by pushforward corresponds to
restriction of scalars `D(S) ⥤ D(R)`. -/
def derivedAffinePushforwardTildeEquivIso :
    (DCAG.DerivedQCoh.derivedTildeEquiv.{u, u} S).functor ⋙
        (quasicoherentPushforward (Spec.map φ)).mapDerivedCategory ≅
      (ModuleCat.restrictScalars φ.hom).mapDerivedCategory ⋙
        (DCAG.DerivedQCoh.derivedTildeEquiv.{u, u} R).functor :=
  Dualizing.mapDerivedCategoryCompNatIso _ _ _ (affinePushforwardTildeEquivIso φ) ≪≫
    (Dualizing.mapDerivedCategoryCompNatIso _ _ _
      (Iso.refl (ModuleCat.restrictScalars φ.hom ⋙ (tildeEquiv (R := R)).functor))).symm

/-- A functor `P : D_QCoh(𝒪_{Spec S}) ⥤ D_QCoh(𝒪_{Spec R})` that corresponds to pushforward on
`D(QCoh(𝒪_{Spec S}))` corresponds to restriction of scalars `D(S) ⥤ D(R)`. -/
def derivedTildeCompIsoOfComparisonSquare
    (P : (DerivedCategoryB.derivedCategoryB (A := (Spec S).Modules)
        (SheafOfModules.isQuasicoherent (Spec S).ringCatSheaf)).FullSubcategory ⥤
      (DerivedCategoryB.derivedCategoryB (A := (Spec R).Modules)
        (SheafOfModules.isQuasicoherent (Spec R).ringCatSheaf)).FullSubcategory)
    (hsq : derivedQuasicoherentComparison.{u} (Spec S) ⋙ P ≅
      (quasicoherentPushforward (Spec.map φ)).mapDerivedCategory ⋙
        derivedQuasicoherentComparison.{u} (Spec R)) :
    derivedTilde S ⋙ P ≅
      (ModuleCat.restrictScalars φ.hom).mapDerivedCategory ⋙ derivedTilde R :=
  Functor.isoWhiskerRight (DCAG.DerivedQCoh.derivedTildeEquivCompComparisonIso S).symm P ≪≫
    Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft (DCAG.DerivedQCoh.derivedTildeEquiv.{u, u} S).functor hsq ≪≫
    (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight (derivedAffinePushforwardTildeEquivIso φ)
      (derivedQuasicoherentComparison.{u} (Spec R)) ≪≫
    Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft (ModuleCat.restrictScalars φ.hom).mapDerivedCategory
      (DCAG.DerivedQCoh.derivedTildeEquivCompComparisonIso R)

/-- **[Stacks, Tag 0DJK].**  For `f : Spec S ⟶ Spec R` the square

```
D(S) ----> D_QCoh(𝒪_{Spec S})
 |                 |
 v                 v
D(R) ----> D_QCoh(𝒪_{Spec R})
```

commutes, where the horizontal functors are induced by `M ↦ M^~` and the vertical functors are
restriction of scalars and `Rf_*`. -/
@[stacks 0DJK, stacks 0A9F "first assertion"]
def derivedTildeCompDerivedQuasicoherentPushforwardIso :
    derivedTilde S ⋙ derivedQuasicoherentPushforward (Spec.map φ) ≅
      (ModuleCat.restrictScalars φ.hom).mapDerivedCategory ⋙ derivedTilde R :=
  derivedTildeCompIsoOfComparisonSquare φ (derivedQuasicoherentPushforward (Spec.map φ))
    (derivedQuasicoherentComparisonSquare (Spec.map φ))

end Affine

end AlgebraicGeometry

end
