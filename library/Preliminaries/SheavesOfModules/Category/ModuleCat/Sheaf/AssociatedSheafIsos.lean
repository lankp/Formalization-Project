/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/AssociatedSheafIsos.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Category.Grp.Ulift
public import Mathlib.Algebra.Category.ModuleCat.Ulift
public import Mathlib.CategoryTheory.Sites.LocallyBijective
public import Preliminaries.ModulesOnSites.Presheaf.ChangeOfRingsAdjunction
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.AssociatedSheafComparison
public import Preliminaries.ModulesOnSites.Sheaf.SheafificationTensor
public import Preliminaries.Tags.StacksAttribute

/-!
# Universe lifts of sheaves of modules, and the comparison of constructions (1) and (3) of 01BH

Let `(X, 𝒪_X)` be a ringed space, let `α : R → Γ(X, 𝒪_X)` be a ring homomorphism and let `M` be
an `R`-module. Of the constructions of the associated sheaf of `𝒪_X`-modules — pullback along
`π : X → ({*}, R)`, the cokernel of a presentation matrix over `𝒪_X`, and the sheafification of
`U ↦ 𝒪_X(U) ⊗_R M` — this file identifies the first with the third, naturally in `M`, together
with the equation that characterizes the comparison. It also constructs the universe lifts of
presheaves and sheaves of modules, and shows that sheafification commutes with them.

## Main definitions

* `DCAG.AssociatedSheaf.associatedPresheafFunctor` and
  `DCAG.AssociatedSheaf.moduleSheafification`: construction (3) split as the tensor presheaf
  followed by module sheafification.
* `DCAG.AssociatedSheaf.tensorUnitSection`: the section `1 ⊗ m` of construction (3) on an
  open `U`.

## References

* [Stacks Project, Tag 01BH](https://stacks.math.columbia.edu/tag/01BH)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace

universe v₁ u₁ w z t u v

namespace CategoryTheory.Presheaf

variable {C : Type u₁} [Category.{v₁} C] (J : GrothendieckTopology C)
  {F G : Cᵒᵖ ⥤ AddCommGrpCat.{z}} (f : F ⟶ G)

/-- The image sieve of a lifted section under the universe lift of `f` is the image sieve of the
section under `f`. -/
lemma imageSieve_whiskerRight_uliftFunctor {U : C}
    (s : (G ⋙ AddCommGrpCat.uliftFunctor.{t}).obj (op U)) :
    imageSieve (Functor.whiskerRight f AddCommGrpCat.uliftFunctor.{t}) s = imageSieve f s.down := by
  ext V i
  simp only [imageSieve_apply]
  exact ⟨fun ⟨x, hx⟩ ↦ ⟨x.down, congrArg ULift.down hx⟩,
    fun ⟨x, hx⟩ ↦ ⟨ULift.up x, congrArg ULift.up hx⟩⟩

/-- The equalizer sieve of two lifted sections is the equalizer sieve of the sections they
lift. -/
lemma equalizerSieve_whiskerRight_uliftFunctor {U : C}
    (x y : (F ⋙ AddCommGrpCat.uliftFunctor.{t}).obj (op U)) :
    equalizerSieve (F := F ⋙ AddCommGrpCat.uliftFunctor.{t}) x y =
      equalizerSieve x.down y.down := by
  ext V i
  simp only [equalizerSieve_apply]
  exact ⟨fun h ↦ congrArg ULift.down h, fun h ↦ congrArg ULift.up h⟩

/-- The universe lift of a locally surjective morphism of presheaves of abelian groups is locally
surjective. -/
instance isLocallySurjective_whiskerRight_uliftFunctor [IsLocallySurjective J f] :
    IsLocallySurjective J (Functor.whiskerRight f AddCommGrpCat.uliftFunctor.{t}) where
  imageSieve_mem s := by
    rw [imageSieve_whiskerRight_uliftFunctor]
    exact imageSieve_mem J f _

/-- The universe lift of a locally injective morphism of presheaves of abelian groups is locally
injective. -/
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

/-- Construction (3) before sheafification, as a functor of the module: the presheaf
`U ↦ 𝒪_X(U) ⊗_R M`. -/
abbrev associatedPresheafFunctor : ModuleCat.{v} R ⥤
    PresheafOfModules.{max u v} (structureSheafRing X).obj :=
  constantModuleFunctor.{u, v} X ⋙ DCAG.PresheafOfModules.ChangeOfRings.changeOfRings
    (globalSectionsMap X α)

/-- The image of `1 ⊗ m` under the canonical map into construction (3) on an open `U`. -/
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
