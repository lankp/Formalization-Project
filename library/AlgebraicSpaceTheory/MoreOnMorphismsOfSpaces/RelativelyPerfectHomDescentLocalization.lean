/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Morphisms/PseudoCoherent/RelativelyPerfectHomDescentLocalization.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import AlgebraicSpaceTheory.MoreOnMorphismsOfSpaces.DerivedPullbackTriangulated
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.Perfect.MayerVietorisTag
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.EtaleModulePullbackUnitComp
public import Preliminaries.DerivedCategories.Dualizing.MapDerivedCategory
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Spaces.RepresentedDerivedPullbackQuasicoherent
public import Preliminaries.CohomologyOfSheaves.ExtensionByZero.DerivedAdjunction
public import Preliminaries.CohomologyOfSheaves.DerivedPullback.AlongAnIsomorphism

/-!
# Extension by zero and the conclusion of Stacks 0DKV

In Situation 0DKU let `u : U₀ ⟶ X₀` be étale, and restrict the situation along `u`
(`AlgebraicGeometry.Space.RelativeDescentSituation.restrict`), so that its stages are
`Uᵢ = Xᵢ ×_{X₀} U₀` and `U = X ×_{X₀} U₀`.  For `A ∈ D(𝒪_{U₀})` and `L ∈ D(𝒪_{X₀})` this file
compares the conclusion of Stacks 0DKV for the pair `(u_!A, L)` in the situation with its
conclusion for the pair `(A, Lu^*L)` in the restricted situation.

## Main definitions

* `AlgebraicGeometry.Space.smallEtaleDerivedModulePullbackIsoOfIsEtale`: along an étale
  morphism the derived pullback `Lu^*` is the functor induced on derived categories by étale
  restriction of modules.
* `AlgebraicGeometry.Space.etaleDerivedLowerShriekAdjunction`: `u_! ⊣ Lu^*` on unbounded
  derived categories, with `u_!` induced by extension by zero.

## References

* [Stacks Project, Tag 0DKV](https://stacks.math.columbia.edu/tag/0DKV)
* [Stacks Project, Tag 03LW](https://stacks.math.columbia.edu/tag/03LW)
* [Stacks Project, Tag 03DJ](https://stacks.math.columbia.edu/tag/03DJ)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace AlgebraicGeometry.Space

universe u v

/-- Pullbacks of presheaves on the big fppf site of `S`, supplied directly: since Lean v4.35.0
instance search times out finding them through the functor-category limit instances. -/
local instance (priority := high)
    hasLimit_cospan_presheaf_RelativelyPerfectHomDescentLocalization (B : BigFppfSite.{u})
    (S : Scheme.{u}) (hS : B.Contains S) {X Y Z : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    (f : X ⟶ Z) (g : Y ⟶ Z) : HasLimit (cospan f g) :=
  @HasLimitsOfShape.has_limit _ _ _ _ functorCategoryHasLimitsOfShape _

/- The abelian structure of the modules is taken to be `SheafOfModules.instAbelian`, and their
preadditive structure the one it induces, which is how `DerivedCategory.Qh` reads it: with one
spelling of these instances throughout, the statements below unify with those of the derived
pullback and of the homotopy category without unfolding. -/
attribute [local instance 2000] SheafOfModules.instAbelian
attribute [local instance 3000] Abelian.toPreadditive

section Adjunction

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- Étale restriction of modules, in the spelling of the sheaves of rings of the small étale
ringed topoi that the derived pullback is indexed by. -/
abbrev etaleRestriction {X Y : AlgebraicSpaces B S hS} (f : X ⟶ Y) (hf : IsEtale B S hS f.hom) :
    SheafOfModules.{u} (ringedToposStructureRingSheaf B S hS Y) ⥤
      SheafOfModules.{u} (ringedToposStructureRingSheaf B S hS X) :=
  etaleModulePullback.{u, u} B S hS f hf

/-- Extension by zero, in the spelling of `AlgebraicGeometry.Space.etaleRestriction`. -/
abbrev etaleExtensionByZero {X Y : AlgebraicSpaces B S hS} (f : X ⟶ Y)
    (hf : IsEtale B S hS f.hom) :
    SheafOfModules.{u} (ringedToposStructureRingSheaf B S hS X) ⥤
      SheafOfModules.{u} (ringedToposStructureRingSheaf B S hS Y) :=
  etaleModuleLowerShriek B S hS f hf

/-- Étale restriction of modules is additive. -/
instance additive_etaleRestriction {X Y : AlgebraicSpaces B S hS} (f : X ⟶ Y)
    (hf : IsEtale B S hS f.hom) : (etaleRestriction B S hS f hf).Additive :=
  etaleModulePullback_additive B S hS f hf

/-- Étale restriction of modules preserves finite limits. -/
instance preservesFiniteLimits_etaleRestriction {X Y : AlgebraicSpaces B S hS} (f : X ⟶ Y)
    (hf : IsEtale B S hS f.hom) : PreservesFiniteLimits (etaleRestriction B S hS f hf) :=
  preservesFiniteLimits_etaleModulePullback B S hS f hf

/-- Étale restriction of modules preserves finite colimits. -/
instance preservesFiniteColimits_etaleRestriction {X Y : AlgebraicSpaces B S hS} (f : X ⟶ Y)
    (hf : IsEtale B S hS f.hom) : PreservesFiniteColimits (etaleRestriction B S hS f hf) :=
  preservesFiniteColimits_etaleModulePullback B S hS f hf

/-- Extension by zero along an étale morphism is additive. -/
instance additive_etaleExtensionByZero {X Y : AlgebraicSpaces B S hS} (f : X ⟶ Y)
    (hf : IsEtale B S hS f.hom) : (etaleExtensionByZero B S hS f hf).Additive :=
  etaleModuleLowerShriek_additive B S hS f hf

/-- Extension by zero along an étale morphism preserves finite limits. -/
instance preservesFiniteLimits_etaleExtensionByZero {X Y : AlgebraicSpaces B S hS} (f : X ⟶ Y)
    (hf : IsEtale B S hS f.hom) : PreservesFiniteLimits (etaleExtensionByZero B S hS f hf) :=
  preservesFiniteLimits_etaleModuleLowerShriek B S hS f hf

/-- Extension by zero along an étale morphism preserves finite colimits. -/
instance preservesFiniteColimits_etaleExtensionByZero {X Y : AlgebraicSpaces B S hS}
    (f : X ⟶ Y) (hf : IsEtale B S hS f.hom) :
    PreservesFiniteColimits (etaleExtensionByZero B S hS f hf) :=
  preservesFiniteColimits_etaleModuleLowerShriek B S hS f hf

/-- Pullback of modules along the morphism of small étale ringed topoi of an étale morphism is
étale restriction: Stacks 03LW read in the spelling the derived pullback is built from. -/
def pullbackModulesIsoEtaleRestriction {X Y : AlgebraicSpaces B S hS} (f : X ⟶ Y)
    (hf : IsEtale B S hS f.hom) :
    (smallEtaleRingedToposHom B S hS f).toModulesHom.pullbackModules ≅
      etaleRestriction B S hS f hf :=
  eqToIso (pullbackModules_eq_modulePullback B S hS f) ≪≫
    modulePullbackIsoEtaleModulePullback B S hS f hf

/- The derived pullback `AlgebraicGeometry.Space.smallEtaleDerivedModulePullback` is stated for
the standard model of the derived category, so the declarations below are stated at it too. -/
attribute [local instance 10000] HasDerivedCategory.standard

/-- **Along an étale morphism the derived pullback is étale restriction.**  Étale restriction is
exact, so the functor it induces on derived categories is a left derived functor of degreewise
pullback followed by localization, as `Lu^*` is. -/
def smallEtaleDerivedModulePullbackIsoOfIsEtale {X Y : AlgebraicSpaces B S hS} (f : X ⟶ Y)
    (hf : IsEtale B S hS f.hom) :
    smallEtaleDerivedModulePullback B S hS f ≅
      (etaleRestriction B S hS f hf).mapDerivedCategory :=
  letI := Functor.isLeftDerivedFunctor_of_inverts (smallEtaleModuleQuasiIso B S hS Y)
    (etaleRestriction B S hS f hf).mapDerivedCategory
    (etaleRestriction B S hS f hf).mapDerivedCategoryFactorsh
  Functor.leftDerivedNatIso (smallEtaleDerivedModulePullback B S hS f) _
    (smallEtaleDerivedModulePullbackComparison B S hS f)
    (etaleRestriction B S hS f hf).mapDerivedCategoryFactorsh.hom
    (smallEtaleModuleQuasiIso B S hS Y)
    (Functor.isoWhiskerRight
      (DCAG.Cohomology.DerivedPullbackAlongIso.mapHomotopyCategoryIso
        (pullbackModulesIsoEtaleRestriction B S hS f hf) (ComplexShape.up ℤ))
      DerivedCategory.Qh)

/-- **Extension by zero is left adjoint to the derived pullback along an étale morphism**, on
unbounded derived categories: the adjunction of Stacks 03DJ induced on derived categories,
read through `AlgebraicGeometry.Space.smallEtaleDerivedModulePullbackIsoOfIsEtale`. -/
def etaleDerivedLowerShriekAdjunction {X Y : AlgebraicSpaces B S hS} (f : X ⟶ Y)
    (hf : IsEtale B S hS f.hom) :
    (etaleExtensionByZero B S hS f hf).mapDerivedCategory ⊣
      smallEtaleDerivedModulePullback B S hS f :=
  (Adjunction.mapDerivedCategory (F := etaleExtensionByZero B S hS f hf)
      (G := etaleRestriction B S hS f hf)
      (etaleModuleLowerShriekAdjunction B S hS f hf)).ofNatIsoRight
    (smallEtaleDerivedModulePullbackIsoOfIsEtale B S hS f hf).symm

end Adjunction

namespace DerivedPullbackComposition

/- The derived pullback `AlgebraicGeometry.Space.smallEtaleDerivedModulePullback` is stated for
the standard model of the derived category, so the declarations below are stated at it too. -/
attribute [local instance 10000] HasDerivedCategory.standard

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}
  (P : DerivedPullbackComposition B S hS)

/-- The identification `Lt'^*(Lu^*M) ≅ Lu'^*(Lt^*M)` attached to a commutative square
`u' ≫ t = t' ≫ u`. -/
def squareIso {T T' U Z : AlgebraicSpaces B S hS} (u' : T' ⟶ T) (t : T ⟶ Z) (t' : T' ⟶ U)
    (u : U ⟶ Z) (h : u' ≫ t = t' ≫ u) :
    smallEtaleDerivedModulePullback B S hS u ⋙ smallEtaleDerivedModulePullback B S hS t' ≅
      smallEtaleDerivedModulePullback B S hS t ⋙ smallEtaleDerivedModulePullback B S hS u' :=
  P.iso t' u (u' ≫ t) h.symm ≪≫ (P.iso u' t (u' ≫ t) rfl).symm

/-- **The base change map for extension by zero**, `u'_!(Lt'^*A) ⟶ Lt^*(u_!A)`, attached to a
commutative square `u' ≫ t = t' ≫ u` with `u` and `u'` étale: the mate of
`AlgebraicGeometry.Space.DerivedPullbackComposition.squareIso` under `u_! ⊣ Lu^*` and
`u'_! ⊣ Lu'^*`. -/
def extensionByZeroBaseChange {T T' U Z : AlgebraicSpaces B S hS} (u' : T' ⟶ T) (t : T ⟶ Z)
    (t' : T' ⟶ U) (u : U ⟶ Z) (hu : IsEtale B S hS u.hom) (hu' : IsEtale B S hS u'.hom)
    (h : u' ≫ t = t' ≫ u) :
    smallEtaleDerivedModulePullback B S hS t' ⋙
        (etaleExtensionByZero B S hS u' hu').mapDerivedCategory ⟶
      (etaleExtensionByZero B S hS u hu).mapDerivedCategory ⋙
        smallEtaleDerivedModulePullback B S hS t :=
  ((mateEquiv (etaleDerivedLowerShriekAdjunction B S hS u hu)
    (etaleDerivedLowerShriekAdjunction B S hS u' hu')).symm
      (TwoSquare.mk _ _ _ _ (P.squareIso u' t t' u h).hom))

/-- The component at `A` of the base change map for extension by zero is `u'_!` of `Lt'^*` of the
unit `A ⟶ Lu^*(u_!A)` followed by the identification of the square, composed with the counit of
`u'_! ⊣ Lu'^*` at `Lt^*(u_!A)`. -/
theorem extensionByZeroBaseChange_app {T T' U Z : AlgebraicSpaces B S hS} (u' : T' ⟶ T)
    (t : T ⟶ Z) (t' : T' ⟶ U) (u : U ⟶ Z) (hu : IsEtale B S hS u.hom)
    (hu' : IsEtale B S hS u'.hom) (h : u' ≫ t = t' ≫ u)
    (A : DerivedCategory (SheafOfModules.{u} (ringedToposStructureRingSheaf B S hS U))) :
    (P.extensionByZeroBaseChange u' t t' u hu hu' h).app A =
      (etaleExtensionByZero B S hS u' hu').mapDerivedCategory.map
          ((smallEtaleDerivedModulePullback B S hS t').map
              ((etaleDerivedLowerShriekAdjunction B S hS u hu).unit.app A) ≫
            (P.squareIso u' t t' u h).hom.app
              ((etaleExtensionByZero B S hS u hu).mapDerivedCategory.obj A)) ≫
        (etaleDerivedLowerShriekAdjunction B S hS u' hu').counit.app
          ((smallEtaleDerivedModulePullback B S hS t).obj
            ((etaleExtensionByZero B S hS u hu).mapDerivedCategory.obj A)) := by
  simp [extensionByZeroBaseChange, mateEquiv]

end DerivedPullbackComposition

end AlgebraicGeometry.Space

end
