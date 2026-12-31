/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/SheafSectionEssentiallySmall.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.CategoryTheory.Sites.Equivalence

/-!
# Local sections as morphisms out of a sheafified representable, on an essentially small site

On a locally `m`-small site a section over `U` of a sheaf of sets `M` with values in `Type m` is
the same as a morphism `h_U^# ⟶ M` out of the sheafification of the presheaf
`shrinkYoneda.{m}.obj U`.

## Main definitions

* `DCAG.Sites.SheafSection.sectionEquivSmall`: the bijection.

## Main results

* `DCAG.Sites.SheafSection.OfEssentiallySmall.hasSheafify`: an essentially `m`-small site has
  sheafification of presheaves with values in `Type m`.

## Implementation notes

The hypothesis of `OfEssentiallySmall.hasSheafify` is reached again through the topology of the
small model, so it is an instance of low priority, scoped to its namespace.
-/

@[expose] public noncomputable section

open CategoryTheory Opposite

universe m v u₁

namespace DCAG.Sites.SheafSection

variable {C : Type u₁} [Category.{v} C]

/-- Sections over `U` of a sheaf of sets `M` with values in `Type m` are the morphisms to `M` from
the sheafification of `shrinkYoneda.{m}.obj U`. -/
def sectionEquivSmall (J : GrothendieckTopology C) [LocallySmall.{m} C]
    [HasWeakSheafify J (Type m)] (U : Cᵒᵖ) (M : Sheaf J (Type m)) :
    M.obj.obj U ≃ ((presheafToSheaf J (Type m)).obj (shrinkYoneda.{m}.obj U.unop) ⟶ M) :=
  shrinkYonedaEquiv.symm.trans ((sheafificationAdjunction J (Type m)).homEquiv _ _).symm

/-- The bijection `sectionEquivSmall` is natural in the sheaf. -/
theorem sectionEquivSmall_comp (J : GrothendieckTopology C) [LocallySmall.{m} C]
    [HasWeakSheafify J (Type m)] (U : Cᵒᵖ) {M N : Sheaf J (Type m)} (morphism : M ⟶ N)
    (element : M.obj.obj U) :
    sectionEquivSmall J U N (morphism.hom.app U element) =
      sectionEquivSmall J U M element ≫ morphism := by
  dsimp [sectionEquivSmall]
  rw [show shrinkYonedaEquiv.symm (morphism.hom.app U element) =
      shrinkYonedaEquiv.symm element ≫ morphism.hom from
    shrinkYonedaEquiv.injective (by rw [shrinkYonedaEquiv_comp, Equiv.apply_symm_apply,
      Equiv.apply_symm_apply])]
  exact (sheafificationAdjunction J (Type m)).homEquiv_naturality_right_symm _ _

namespace OfEssentiallySmall

/-- An essentially `m`-small site has sheafification of presheaves with values in `Type m`. -/
scoped instance (priority := low) hasSheafify (J : GrothendieckTopology C)
    [EssentiallySmall.{m} C] : HasSheafify J (Type m) :=
  hasSheafifyEssentiallySmallSite J (Type m)

end OfEssentiallySmall

end DCAG.Sites.SheafSection
