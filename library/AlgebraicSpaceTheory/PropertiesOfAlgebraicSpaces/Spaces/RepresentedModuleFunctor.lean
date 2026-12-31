/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/RepresentedModuleFunctorPullback.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.RepresentedModulePullbackBaseChangeEquivalence

/-!
# Quasi-coherent modules on a scheme and on the algebraic space it represents

## Main definitions

* `AlgebraicGeometry.Space.representedModuleFunctor`: the functor from the quasi-coherent modules on
  a scheme $U$ to the modules on $h_U$.
* `AlgebraicGeometry.Space.representedModuleFunctorPullbackIso`: its compatibility with pullbacks.
* `AlgebraicGeometry.Space.representedModuleFunctorFullyFaithful`: it is fully faithful.

## Main results

* `AlgebraicGeometry.Space.exists_representedModuleFunctor_iso`: its essential image is the
  quasi-coherent modules.
-/

@[expose] public section

open CategoryTheory

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- The functor from the quasi-coherent modules on a scheme $U$ to the modules on the algebraic
space $h_U$. -/
noncomputable abbrev representedModuleFunctor (U : BigFppfOver B S hS) :
    (SheafOfModules.isQuasicoherent
        ((BigFppfOver.toScheme B S hS).obj U).ringCatSheaf).FullSubcategory ⥤
      Modules.{u, u} B S hS (schemeSpace U).1 (schemeSpace U).2 :=
  ObjectProperty.ι _ ⋙
    _root_.AlgebraicGeometry.SmallEtale.associatedModule (associatedBigEtaleSite B)
      ((BigFppfOver.toScheme B S hS).obj U) U.left.property ⋙
    (representedSmallEtaleModuleEquivalence B S hS U).functor

/-- For a morphism $g \colon U' \to U$ of schemes, the functor to the modules on the algebraic
spaces commutes with the pullback along $g$. -/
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

/-- The functor from the quasi-coherent modules on $U$ to the modules on $h_U$ is fully faithful. -/
noncomputable def representedModuleFunctorFullyFaithful (U : BigFppfOver B S hS) :
    (representedModuleFunctor B S hS U).FullyFaithful :=
  ((representedQuasicoherentSchemeEquivalence B S hS U).fullyFaithfulFunctor.comp
    (ObjectProperty.fullyFaithfulι _))

/-- Every quasi-coherent module on $h_U$ is isomorphic to the associated module of a quasi-coherent
module on $U$. -/
theorem exists_representedModuleFunctor_iso (U : BigFppfOver B S hS)
    (M : Modules.{u, u} B S hS (schemeSpace U).1 (schemeSpace U).2) (hM : M.IsQuasicoherentOnSite) :
    ∃ N, Nonempty ((representedModuleFunctor B S hS U).obj N ≅ M) :=
  ⟨(representedQuasicoherentSchemeEquivalence B S hS U).inverse.obj ⟨M, hM⟩,
    ⟨(ObjectProperty.ι _).mapIso
      ((representedQuasicoherentSchemeEquivalence B S hS U).counitIso.app ⟨M, hM⟩)⟩⟩

end AlgebraicGeometry.Space
