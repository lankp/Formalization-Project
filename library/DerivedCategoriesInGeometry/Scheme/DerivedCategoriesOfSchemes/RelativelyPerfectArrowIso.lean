/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Perfect/RelativelyPerfectArrowIso.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names, docstrings, proofs.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.RelativeDescentAffineSituation
public import Preliminaries.CohomologyOfSheaves.DerivedPullback.ExactAlongAnIsomorphism
public import Preliminaries.CohomologyOfSheaves.KFlat.SequentialColimits
public import Preliminaries.CohomologyOnSites.DerivedTensor.ResolutionByExtensionsByZero
public import Preliminaries.DerivedCategories.DerivedCategory.ExistsKInjectiveResolution
public import Preliminaries.ModulesOnSites.Presheaf.FlatSliceExtension
public import Preliminaries.MoreOnAlgebra.DerivedCategory.InverseSystem.MittagLeffler
public import Preliminaries.SheavesOnSpaces.ModulePullbackPseudofunctor.Basic
public import SchemeTheory.MorphismsOfSchemes.Conormal.ModulePushforwardIso
public import SchemeTheory.TopologiesOnSchemes.InverseImageArrow

/-!
# Relative perfectness and isomorphisms of arrows

Let `f : X ⟶ S` and `f' : X' ⟶ S'` be morphisms of schemes and `φ` an isomorphism between them in
the arrow category of ringed spaces.  Then `φ` induces an isomorphism
`(X, f⁻¹𝒪_S) ≅ (X', f'⁻¹𝒪_{S'})`, derived pullback along it commutes with derived restriction of
scalars, and relative perfectness transports along `φ`.

## Main definitions

* `DerivedCategory.mapDerivedCategoryObjSquareIso`: the isomorphism of derived functors induced by
  an isomorphism of two composites of exact functors, at an object.
* `AlgebraicGeometry.Scheme.Hom.derivedScalarRestrictionPullbackIso`: derived restriction of scalars
  commutes with derived pullback along `φ`.
* `AlgebraicGeometry.Scheme.Hom.ringedArrowIsoSpec`: a morphism of affine schemes is isomorphic to
  the spectrum of its map on global sections.

## Main results

* `AlgebraicGeometry.Scheme.Hom.isPerfectRelativeTo_arrowIso_iff`: relative perfectness transports
  along an isomorphism of arrows.

## References

* [Stacks Project, Tag 0DI0](https://stacks.math.columbia.edu/tag/0DI0)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits StrictlyPerfect
open RingedSpaceModuleAdjunction
open AlgebraicGeometry AlgebraicGeometry.RingedSpace
open DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces (derivedPullback)

attribute [local instance 10000] HasDerivedCategory.standard

universe u

/-- An isomorphism `F ⋙ G ≅ F' ⋙ G'` of composites of exact functors between abelian categories
induces an isomorphism of the composites of their derived functors at each object `E`. -/
def DerivedCategory.mapDerivedCategoryObjSquareIso {C₁ C₂ C₃ C₄ : Type*}
    [Category* C₁] [Abelian C₁] [HasDerivedCategory C₁]
    [Category* C₂] [Abelian C₂] [HasDerivedCategory C₂]
    [Category* C₃] [Abelian C₃] [HasDerivedCategory C₃]
    [Category* C₄] [Abelian C₄] [HasDerivedCategory C₄]
    (E : DerivedCategory C₁) (F : C₁ ⥤ C₂) (G : C₂ ⥤ C₄) (F' : C₁ ⥤ C₃) (G' : C₃ ⥤ C₄)
    [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    [G.Additive] [PreservesFiniteLimits G] [PreservesFiniteColimits G]
    [F'.Additive] [PreservesFiniteLimits F'] [PreservesFiniteColimits F']
    [G'.Additive] [PreservesFiniteLimits G'] [PreservesFiniteColimits G']
    (e : F ⋙ G ≅ F' ⋙ G') :
    G.mapDerivedCategory.obj (F.mapDerivedCategory.obj E) ≅
      G'.mapDerivedCategory.obj (F'.mapDerivedCategory.obj E) :=
  (DCAG.DerivedCategoryComparisons.mapDerivedCategoryCompIso F G).symm.app E ≪≫
    (DCAG.DerivedCategoryComparisons.mapDerivedCategoryIsoOfNatIso _ _ e).app E ≪≫
    (DCAG.DerivedCategoryComparisons.mapDerivedCategoryCompIso F' G').app E

namespace AlgebraicGeometry.Scheme.Hom

/-! ### The arrow of ringed spaces of a morphism of schemes -/

variable {X X' S S' : Scheme.{u}}

/-- A morphism of schemes as an arrow of ringed spaces. -/
abbrev ringedArrow (f : X ⟶ S) : Arrow RingedSpace.{u, u} :=
  Arrow.mk (Scheme.forgetToRingedSpace.map f)

/-- The morphism `(X, 𝒪_X) ⟶ (X, f⁻¹𝒪_S)` that is the identity on `X`. -/
abbrev arrowUnit (f : X ⟶ S) :
    X.toRingedSpace ⟶ RingedSpace.inverseImage S.toRingedSpace f.base :=
  inverseImageArrowUnit.app (ringedArrow f)

variable (f : X ⟶ S) (f' : X' ⟶ S') (φ : ringedArrow f ≅ ringedArrow f')

/-- The isomorphism `X ≅ X'` of ringed spaces given by `φ`. -/
abbrev arrowLeftIso : X.toRingedSpace ≅ X'.toRingedSpace := Arrow.leftFunc.mapIso φ

/-- The isomorphism `(X, f⁻¹𝒪_S) ≅ (X', f'⁻¹𝒪_{S'})` given by `φ`. -/
abbrev arrowInverseImageIso :
    RingedSpace.inverseImage S.toRingedSpace f.base ≅
      RingedSpace.inverseImage S'.toRingedSpace f'.base :=
  inverseImageArrow.mapIso φ

/-- The morphisms `(X, 𝒪_X) ⟶ (X, f⁻¹𝒪_S)` are natural in the arrow `f`. -/
theorem arrowLeftIso_inv_comp_arrowUnit :
    (arrowLeftIso f f' φ).inv ≫ arrowUnit f =
      arrowUnit f' ≫ (arrowInverseImageIso f f' φ).inv :=
  inverseImageArrowUnit.naturality φ.inv

/-- Pushforward along `(X, 𝒪_X) ⟶ (X, f⁻¹𝒪_S)` preserves finite limits. -/
instance preservesFiniteLimits_modulePushforward_arrowUnit :
    PreservesFiniteLimits (modulePushforward (arrowUnit f)) :=
  Scheme.Hom.preservesFiniteLimits_scalarRestriction f

/-- Pushforward along `(X, 𝒪_X) ⟶ (X, f⁻¹𝒪_S)` preserves finite colimits. -/
instance preservesFiniteColimits_modulePushforward_arrowUnit :
    PreservesFiniteColimits (modulePushforward (arrowUnit f)) :=
  Scheme.Hom.preservesFiniteColimits_scalarRestriction f

/-- Derived restriction of scalars is derived pushforward along `(X, 𝒪_X) ⟶ (X, f⁻¹𝒪_S)`. -/
theorem derivedScalarRestriction_eq_mapDerivedCategory :
    derivedScalarRestriction f = (modulePushforward (arrowUnit f)).mapDerivedCategory := rfl

/-- Restriction of scalars to the inverse image of the base commutes with pullback along `φ`. -/
def scalarRestrictionPullbackIso :
    modulePullback (arrowLeftIso f f' φ).hom ⋙ modulePushforward (arrowUnit f) ≅
      modulePushforward (arrowUnit f') ⋙ modulePullback (arrowInverseImageIso f f' φ).hom :=
  Functor.isoWhiskerRight (modulePullbackIsoPushforwardInv (arrowLeftIso f f' φ)) _ ≪≫
    modulePushforwardComp (arrowLeftIso f f' φ).inv (arrowUnit f) ≪≫
    eqToIso (congrArg modulePushforward (arrowLeftIso_inv_comp_arrowUnit f f' φ)) ≪≫
    (modulePushforwardComp (arrowUnit f')
      (arrowInverseImageIso f f' φ).inv).symm ≪≫
    Functor.isoWhiskerLeft _ (modulePullbackIsoPushforwardInv (arrowInverseImageIso f f' φ)).symm

/-- Derived pushforward along `(X, 𝒪_X) ⟶ (X, f⁻¹𝒪_S)` commutes with derived pullback along `φ`. -/
def derivedPushforwardArrowUnitPullbackIso
    (E : DerivedCategory (SheafOfModules.{u} (structureSheafRing X'.toRingedSpace))) :
    (modulePushforward (arrowUnit f)).mapDerivedCategory.obj
        ((derivedPullback (arrowLeftIso f f' φ).hom).obj E) ≅
      (derivedPullback (arrowInverseImageIso f f' φ).hom).obj
        ((modulePushforward (arrowUnit f')).mapDerivedCategory.obj E) :=
  (modulePushforward (arrowUnit f)).mapDerivedCategory.mapIso
      ((DCAG.Cohomology.DerivedPullbackAlongIso.derivedPullbackIsoMapDerivedCategory
        (arrowLeftIso f f' φ)).app E) ≪≫
    DerivedCategory.mapDerivedCategoryObjSquareIso E (modulePullback (arrowLeftIso f f' φ).hom)
      (modulePushforward (arrowUnit f)) (modulePushforward (arrowUnit f'))
      (modulePullback (arrowInverseImageIso f f' φ).hom)
      (scalarRestrictionPullbackIso f f' φ) ≪≫
    (DCAG.Cohomology.DerivedPullbackAlongIso.derivedPullbackIsoMapDerivedCategory
      (arrowInverseImageIso f f' φ)).symm.app
      ((modulePushforward (arrowUnit f')).mapDerivedCategory.obj E)

/-- **Derived restriction of scalars commutes with derived pullback along `φ`.** -/
def derivedScalarRestrictionPullbackIso (E : DerivedCategory (OXMod.{u, u} X'.toRingedSpace)) :
    (derivedScalarRestriction f).obj ((derivedPullback (arrowLeftIso f f' φ).hom).obj E) ≅
      (derivedPullback (arrowInverseImageIso f f' φ).hom).obj
        ((derivedScalarRestriction f').obj E) := by
  rw [derivedScalarRestriction_eq_mapDerivedCategory f,
    derivedScalarRestriction_eq_mapDerivedCategory f']
  exact derivedPushforwardArrowUnitPullbackIso f f' φ E

/-! ### Relative perfectness -/

/-- **Relative perfectness, [Stacks, Tag 0DI0], transports along an isomorphism of arrows of ringed
spaces.** -/
theorem isPerfectRelativeTo_arrowIso_iff [Flat f] [LocallyOfFinitePresentation f] [Flat f']
    [LocallyOfFinitePresentation f'] [CompactSpace X.carrier]
    (E : DerivedCategory (OXMod.{u, u} X'.toRingedSpace)) :
    f.IsPerfectRelativeTo (RingedSpace.canonicalCertifiedDerivedSheafTensoringFamily.{u + 1, u} _)
        ((derivedPullback (arrowLeftIso f f' φ).hom).obj E) ↔
      f'.IsPerfectRelativeTo
        (RingedSpace.canonicalCertifiedDerivedSheafTensoringFamily.{u + 1, u} _) E :=
  isPerfectRelativeTo_derivedPullback_iso_iff f f' (arrowLeftIso f f' φ)
    (arrowInverseImageIso f f' φ) E (derivedScalarRestrictionPullbackIso f f' φ E)

/-- A morphism of affine schemes is isomorphic, as an arrow of ringed spaces, to the spectrum of its
map on global sections. -/
def ringedArrowIsoSpec (g : X ⟶ S) [IsAffine X] [IsAffine S] :
    ringedArrow g ≅ ringedArrow (Spec.map g.appTop) :=
  Arrow.isoMk (Scheme.forgetToRingedSpace.mapIso X.isoSpec)
    (Scheme.forgetToRingedSpace.mapIso S.isoSpec) (by
      change Scheme.forgetToRingedSpace.map X.isoSpec.hom ≫
          Scheme.forgetToRingedSpace.map (Spec.map g.appTop) =
        Scheme.forgetToRingedSpace.map g ≫ Scheme.forgetToRingedSpace.map S.isoSpec.hom
      rw [← Scheme.forgetToRingedSpace.map_comp, ← Scheme.forgetToRingedSpace.map_comp]
      exact congrArg Scheme.forgetToRingedSpace.map (Scheme.toSpecΓ_naturality g).symm)

end AlgebraicGeometry.Scheme.Hom

end
