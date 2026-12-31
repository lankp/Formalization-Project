/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Morphisms/PseudoCoherent/RelativelyPerfectHomDescentLocalization.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names, docstrings and proofs.
-/
module

public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.EtaleModuleExtensionByZeroExact
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.EtaleModulePullbackRestriction
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleBinaryProducts
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleDerivedPullbackLocallyFree
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleModuleCompIso
public import Mathlib.AlgebraicGeometry.Sites.ConstantSheaf
public import Mathlib.RingTheory.Etale.Finite
public import Preliminaries.CohomologyOfSheaves.DerivedPullback.AlongAnIsomorphism
public import Preliminaries.CohomologyOfSheaves.ExtensionByZero.DerivedAdjunction
public import Preliminaries.CohomologyOfSheaves.PseudoCoherence.HomologyMap
public import Preliminaries.CohomologyOnSites.Slice.FlatLocality
public import Preliminaries.ModulesOnSites.FlatMorphisms.RingedTopoi
public import Preliminaries.ModulesOnSites.Sites.RingedLocalization.FlatPullbackExact
public import Preliminaries.MoreOnAlgebra.ExtensionSquareMateUnit
public import Preliminaries.MoreOnAlgebra.TensorComplex.SingleBifunctorTensor
public import Preliminaries.MoreOnAlgebra.TorAmplitude.Local
public import Preliminaries.SheavesOfModules.LocallyFree
public import Preliminaries.SheavesOnSpaces.OpenImmersion.ModuleAdjunction
public import Preliminaries.SitesAndSheaves.RingedLocalization.RingedToposHomModulesComparison

/-!
# Extension by zero and derived pullback along an étale morphism

Let `f : X ⟶ Y` be an étale morphism of algebraic spaces.

## Main definitions

* `etaleRestriction`, `etaleExtensionByZero`: restriction and extension by zero of modules.
* `smallEtaleDerivedModulePullbackIsoOfIsEtale`: the derived pullback `Lf^*` is induced by the
  restriction of modules.
* `etaleDerivedLowerShriekAdjunction`: the adjunction `f_! ⊣ Lf^*`.
* `DerivedPullbackComposition.extensionByZeroBaseChange`: the base change map
  `u'_!(Lt'^* A) ⟶ Lt^*(u_! A)` of a commutative square.

## Implementation notes

The local instances fix the structures of abelian and preadditive category on modules for which the
derived pullback is stated.

## References

* [Stacks Project](https://stacks.math.columbia.edu), Tags 03DJ, 03LW
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace AlgebraicGeometry.Space

universe u

attribute [local instance 2000] SheafOfModules.instAbelian
attribute [local instance 3000] Abelian.toPreadditive

section Adjunction

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- The restriction of modules along an étale morphism, for the structure sheaves of the small étale
ringed topoi. -/
abbrev etaleRestriction {X Y : AlgebraicSpaces B S hS} (f : X ⟶ Y) (hf : IsEtale B S hS f.hom) :
    SheafOfModules.{u} (ringedToposStructureRingSheaf B S hS Y) ⥤
      SheafOfModules.{u} (ringedToposStructureRingSheaf B S hS X) :=
  etaleModulePullback.{u, u} B S hS f hf

/-- The extension by zero of modules along an étale morphism, for the structure sheaves of the small
étale ringed topoi. -/
abbrev etaleExtensionByZero {X Y : AlgebraicSpaces B S hS} (f : X ⟶ Y)
    (hf : IsEtale B S hS f.hom) :
    SheafOfModules.{u} (ringedToposStructureRingSheaf B S hS X) ⥤
      SheafOfModules.{u} (ringedToposStructureRingSheaf B S hS Y) :=
  etaleModuleLowerShriek B S hS f hf

/-- The restriction along an étale morphism is additive. -/
instance additive_etaleRestriction {X Y : AlgebraicSpaces B S hS} (f : X ⟶ Y)
    (hf : IsEtale B S hS f.hom) : (etaleRestriction B S hS f hf).Additive :=
  etaleModulePullback_additive B S hS f hf

/-- The restriction along an étale morphism preserves finite limits. -/
instance preservesFiniteLimits_etaleRestriction {X Y : AlgebraicSpaces B S hS} (f : X ⟶ Y)
    (hf : IsEtale B S hS f.hom) : PreservesFiniteLimits (etaleRestriction B S hS f hf) :=
  preservesFiniteLimits_etaleModulePullback B S hS f hf

/-- The restriction along an étale morphism preserves finite colimits. -/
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

/-- The pullback of modules along an étale morphism is the restriction. -/
def pullbackModulesIsoEtaleRestriction {X Y : AlgebraicSpaces B S hS} (f : X ⟶ Y)
    (hf : IsEtale B S hS f.hom) :
    (smallEtaleRingedToposHom B S hS f).toModulesHom.pullbackModules ≅
      etaleRestriction B S hS f hf :=
  eqToIso (RingedToposHom.pullbackModules_eq_pullbackModules_toRingedToposModulesHom
      (smallEtaleRingedToposHom B S hS f) :
    (smallEtaleRingedToposHom B S hS f).toModulesHom.pullbackModules = modulePullback B S hS f) ≪≫
    modulePullbackIsoEtaleModulePullback B S hS f hf

attribute [local instance 10000] HasDerivedCategory.standard

/-- The derived pullback along an étale morphism is induced by the restriction of modules. -/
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

/-- For `f` étale, extension by zero is left adjoint to the derived pullback `Lf^*` on derived
categories. -/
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

attribute [local instance 10000] HasDerivedCategory.standard

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}
  (P : DerivedPullbackComposition B S hS)

/-- The isomorphism `Lu^* ⋙ Lt'^* ≅ Lt^* ⋙ Lu'^*` of a commutative square `u' ≫ t = t' ≫ u`. -/
def squareIso {T T' U Z : AlgebraicSpaces B S hS} (u' : T' ⟶ T) (t : T ⟶ Z) (t' : T' ⟶ U)
    (u : U ⟶ Z) (h : u' ≫ t = t' ≫ u) :
    smallEtaleDerivedModulePullback B S hS u ⋙ smallEtaleDerivedModulePullback B S hS t' ≅
      smallEtaleDerivedModulePullback B S hS t ⋙ smallEtaleDerivedModulePullback B S hS u' :=
  P.iso t' u (u' ≫ t) h.symm ≪≫ (P.iso u' t (u' ≫ t) rfl).symm

/-- The base change map `u'_!(Lt'^* A) ⟶ Lt^*(u_! A)` of a commutative square `u' ≫ t = t' ≫ u` with
`u` and `u'` étale: the inverse mate of `squareIso`. -/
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

/-- The base change map in terms of the unit of `u_! ⊣ Lu^*`, the isomorphism `squareIso` and the
counit of `u'_! ⊣ Lu'^*`. -/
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
