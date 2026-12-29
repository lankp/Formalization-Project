/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/RepresentedModuleFunctorPullback.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import SchemeTheory.PropertiesOfSchemes.AffinePullbackCentral
public import SchemeTheory.PropertiesOfSchemes.QuasicoherentPullbackScheme
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.RepresentedModulePullbackBaseChange
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.SchemeAsSpace
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.RepresentedModulePullbackBaseChangeEquivalence

/-!
# Inverse images of quasi-coherent modules on represented algebraic spaces

For an object `U` of the big fppf site, quasi-coherent modules on the scheme underlying `U` and on
the algebraic space `h_U` correspond
(`AlgebraicGeometry.Space.representedQuasicoherentSchemeEquivalence`). This file shows that the
correspondence intertwines the inverse images along a morphism `g : U' ⟶ U`, as an isomorphism of
functors.

## Main definitions

* `AlgebraicGeometry.Space.representedModuleFunctor`: the comparison `𝓕 ↦ 𝓕^a` from
  quasi-coherent Zariski modules on `U` to modules on `h_U`.
* `AlgebraicGeometry.Space.representedModuleFunctorPullbackIso`: `g^*(𝓕^a) ≅ (g^*𝓕)^a`,
  naturally in `𝓕`.
* `AlgebraicGeometry.Space.representedModuleFunctorFullyFaithful`: the comparison is fully
  faithful.
-/

@[expose] public section

open CategoryTheory

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- The comparison `𝓕 ↦ 𝓕^a` from quasi-coherent Zariski modules on the scheme underlying `U`
to modules on the algebraic space `h_U`. -/
noncomputable abbrev representedModuleFunctor (U : BigFppfOver B S hS) :
    (SheafOfModules.isQuasicoherent
        ((BigFppfOver.toScheme B S hS).obj U).ringCatSheaf).FullSubcategory ⥤
      Modules.{u, u} B S hS (schemeSpace U).1 (schemeSpace U).2 :=
  ObjectProperty.ι _ ⋙
    _root_.AlgebraicGeometry.SmallEtale.associatedModule (associatedBigEtaleSite B)
      ((BigFppfOver.toScheme B S hS).obj U) U.left.property ⋙
    (representedSmallEtaleModuleEquivalence B S hS U).functor

/-- The comparison intertwines inverse images: `g^*(𝓕^a) ≅ (g^*𝓕)^a`, naturally in the
quasi-coherent module `𝓕`. -/
noncomputable def representedModuleFunctorPullbackIso {U' U : BigFppfOver B S hS} (g : U' ⟶ U) :
    representedModuleFunctor B S hS U ⋙ modulePullback B S hS (schemeSpaceMap g) ≅
      DCAG.Modules.pullbackQcoh ((BigFppfOver.toScheme B S hS).map g) ⋙
        representedModuleFunctor B S hS U' :=
  Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft _ (Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft _ (representedSmallEtaleModuleEquivalencePullbackIso B S hS g) ≪≫
    (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight (_root_.AlgebraicGeometry.SmallEtale.associatedModuleBaseChangeIso
      (associatedBigEtaleSite B) g.left).symm _ ≪≫ Functor.associator _ _ _) ≪≫
    (Functor.associator _ _ _).symm

/-- The comparison is fully faithful. -/
noncomputable def representedModuleFunctorFullyFaithful (U : BigFppfOver B S hS) :
    (representedModuleFunctor B S hS U).FullyFaithful :=
  ((representedQuasicoherentSchemeEquivalence B S hS U).fullyFaithfulFunctor.comp
    (ObjectProperty.fullyFaithfulι _))

/-- Every quasi-coherent module on `h_U` is in the essential image of the comparison. -/
theorem exists_representedModuleFunctor_iso (U : BigFppfOver B S hS)
    (M : Modules.{u, u} B S hS (schemeSpace U).1 (schemeSpace U).2) (hM : M.IsQuasicoherentOnSite) :
    ∃ N, Nonempty ((representedModuleFunctor B S hS U).obj N ≅ M) :=
  ⟨(representedQuasicoherentSchemeEquivalence B S hS U).inverse.obj ⟨M, hM⟩,
    ⟨(ObjectProperty.ι _).mapIso
      ((representedQuasicoherentSchemeEquivalence B S hS U).counitIso.app ⟨M, hM⟩)⟩⟩

end AlgebraicGeometry.Space

end
