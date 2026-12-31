/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/GrothendieckExistence/HomBijection/BaseIdealSheaf.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names, docstrings and proofs.
-/
module

public import Preliminaries.ModulesOnSites.Sheaf.MonoImageSubsheaf

/-!
# The image of a monomorphism of sheaves of modules

## Main definitions

* `DCAG.SheafOfModules.ImageSubsheaf.isoImageSubmoduleOfMono`: a monomorphism `f : M ⟶ N` of sheaves
  of modules is an isomorphism onto its image.
-/

@[expose] public noncomputable section

open CategoryTheory Opposite

universe v u' t

namespace DCAG.SheafOfModules.ImageSubsheaf

variable {C : Type u'} [Category.{v} C] {J : GrothendieckTopology C} {R : Sheaf J RingCat.{t}}
  {M N : _root_.SheafOfModules.{t} R} (f : M ⟶ N) [Mono f]

/-- A monomorphism of sheaves of modules is an isomorphism onto its image. -/
def isoImageSubmoduleOfMono : M ≅ (imageSubmodule f).toSheafOfModules :=
  (_root_.SheafOfModules.fullyFaithfulForget R).preimageIso <| PresheafOfModules.isoMk
    (fun U ↦ (LinearEquiv.ofBijective
      ((f.val.app U).hom.codRestrict ((imageSubmodule f).obj U)
        fun m ↦ apply_mem_imageSubmodule f m)
      ⟨fun _ _ h ↦ PresheafOfModules.injective_of_mono (f := f.val) U (congrArg Subtype.val h),
        fun y ↦ (exists_app_eq_of_mem_imageSubmodule f y.1 y.2).imp
          fun _ h ↦ Subtype.ext h⟩).toModuleIso)
    fun U V g ↦ by ext x; exact Subtype.ext (PresheafOfModules.naturality_apply f.val g x)

end DCAG.SheafOfModules.ImageSubsheaf
