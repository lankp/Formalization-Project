/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/AssociatedSheafIsos.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.ModulesOnSites.Sheaf.Algebras
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.AssociatedSheafComparison

/-!
# Locally bijective morphisms under a change of universe, and sections of an associated sheaf

## Main definitions

* `DCAG.AssociatedSheaf.associatedPresheafFunctor`: the functor that sends an `R`-module `M` to the
  presheaf `U ↦ 𝒪_X(U) ⊗_R M`.
* `DCAG.AssociatedSheaf.tensorUnitSection`: the section `1 ⊗ m` over `U` of the sheaf associated to
  an `R`-module.

## Main results

* `CategoryTheory.Presheaf.isLocallySurjective_whiskerRight_uliftFunctor`: a locally surjective
  morphism of presheaves of abelian groups is locally surjective in a larger universe.
* `CategoryTheory.Presheaf.isLocallyInjective_whiskerRight_uliftFunctor`: a locally injective
  morphism of presheaves of abelian groups is locally injective in a larger universe.

## References

* [Stacks Project, Tag 01BH](https://stacks.math.columbia.edu/tag/01BH)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace

universe v₁ u₁ w z t u v

namespace CategoryTheory.Presheaf

variable {C : Type u₁} [Category.{v₁} C] (J : GrothendieckTopology C)
  {F G : Cᵒᵖ ⥤ AddCommGrpCat.{z}} (f : F ⟶ G)

/-- The image sieve of a section does not change under a change of universe. -/
lemma imageSieve_whiskerRight_uliftFunctor {U : C}
    (s : (G ⋙ AddCommGrpCat.uliftFunctor.{t}).obj (op U)) :
    imageSieve (Functor.whiskerRight f AddCommGrpCat.uliftFunctor.{t}) s = imageSieve f s.down := by
  ext V i
  simp only [imageSieve_apply]
  exact ⟨fun ⟨x, hx⟩ ↦ ⟨x.down, congrArg ULift.down hx⟩,
    fun ⟨x, hx⟩ ↦ ⟨ULift.up x, congrArg ULift.up hx⟩⟩

/-- The equalizer sieve of two sections does not change under a change of universe. -/
lemma equalizerSieve_whiskerRight_uliftFunctor {U : C}
    (x y : (F ⋙ AddCommGrpCat.uliftFunctor.{t}).obj (op U)) :
    equalizerSieve (F := F ⋙ AddCommGrpCat.uliftFunctor.{t}) x y =
      equalizerSieve x.down y.down := by
  ext V i
  simp only [equalizerSieve_apply]
  exact ⟨fun h ↦ congrArg ULift.down h, fun h ↦ congrArg ULift.up h⟩

/-- A locally surjective morphism of presheaves of abelian groups is locally surjective in a larger
universe. -/
instance isLocallySurjective_whiskerRight_uliftFunctor [IsLocallySurjective J f] :
    IsLocallySurjective J (Functor.whiskerRight f AddCommGrpCat.uliftFunctor.{t}) where
  imageSieve_mem s := by
    rw [imageSieve_whiskerRight_uliftFunctor]
    exact imageSieve_mem J f _

/-- A locally injective morphism of presheaves of abelian groups is locally injective in a larger
universe. -/
instance isLocallyInjective_whiskerRight_uliftFunctor [IsLocallyInjective J f] :
    IsLocallyInjective J (Functor.whiskerRight f AddCommGrpCat.uliftFunctor.{t}) where
  equalizerSieve_mem x y h := by
    rw [equalizerSieve_whiskerRight_uliftFunctor]
    exact equalizerSieve_mem J f _ _ (congrArg ULift.down h)

end CategoryTheory.Presheaf

namespace DCAG.AssociatedSheaf

open AlgebraicGeometry
open scoped TensorProduct

section Comparison

variable (X : RingedSpace.{u, u}) {R : Type u} [CommRing R] (α : R →+* X.presheaf.obj (op ⊤))

/-- The functor that sends an `R`-module `M` to the presheaf `U ↦ 𝒪_X(U) ⊗_R M`. -/
abbrev associatedPresheafFunctor : ModuleCat.{v} R ⥤
    PresheafOfModules.{max u v} (structureSheafRing X).obj :=
  constantModuleFunctor.{u, v} X ⋙ DCAG.PresheafOfModules.ChangeOfRings.changeOfRings
    (globalSectionsMap X α)

/-- The section `1 ⊗ m` over `U` of the sheaf associated to an `R`-module. -/
def tensorUnitSection (M : ModuleCat.{v} R) (U : (Opens X.carrier)ᵒᵖ) (m : M) :
    (associatedSheaf X α M).val.obj U :=
  letI := hasModuleSheafify.{u, v} X
  letI := moduleSheafifyWEqualsLocallyBijective.{u, v} X
  letI : Algebra R (X.presheaf.obj U) := ((globalSectionsMap X α).app U).hom.toAlgebra
  PresheafOfModules.Hom.app
    ((PresheafOfModules.sheafificationAdjunction.{max u v}
      (R := structureSheafRing X)
      (𝟙 (structureSheafRing X).obj)).unit.app
        (associatedPresheaf X α M)) U ((1 : X.presheaf.obj U) ⊗ₜ[R] m)

end Comparison

end DCAG.AssociatedSheaf

end
