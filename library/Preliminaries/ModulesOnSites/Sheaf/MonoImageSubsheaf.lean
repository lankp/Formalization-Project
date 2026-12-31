/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/MonoImageSubsheaf.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings.
-/
module

public import Preliminaries.ModulesOnSites.Sheaf.EpiImageSubsheaf
public import Preliminaries.ModulesOnSites.Sheaf.InvertibleEssentiallySmall
public import Preliminaries.ModulesOnSites.Sheaf.SubmoduleFactorThru
public import Preliminaries.ModulesOnSites.Sheaf.ULiftUnit

/-!
# The image of a monomorphism of sheaves of modules
-/

@[expose] public section

open CategoryTheory Limits Opposite

universe v u t

namespace DCAG.SheafOfModules.ImageSubsheaf

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C} {R : Sheaf J RingCat.{t}}
  {M N : SheafOfModules.{t} R}

/-- A section that lies locally in the range of a monomorphism lies in its range. -/
theorem exists_app_eq_of_mem_imageSubmodule (f : M ⟶ N) [Mono f] {X : Cᵒᵖ}
    (x : N.val.obj X) (hx : x ∈ (imageSubmodule f).obj X) :
    ∃ m : M.val.obj X, f.val.app X m = x := by
  set P := M.val.presheaf ⋙ CategoryTheory.forget AddCommGrpCat.{t}
  set Q := N.val.presheaf ⋙ CategoryTheory.forget AddCommGrpCat.{t}
  have hS : (rangeSubmodule f).toSubfunctor.sieveOfSection x ∈ J X.unop :=
    (mem_localImageObj_iff f x).1 hx
  set S : Sieve X.unop := (rangeSubmodule f).toSubfunctor.sieveOfSection x
  have hpre : ∀ ⦃Y : C⦄ (g : Y ⟶ X.unop), S.arrows g →
      ∃ m : M.val.obj (op Y), f.val.app (op Y) m = Q.map g.op x :=
    fun _ g hg ↦ (sieveOfSection_rangeSubmodule_apply f x g).1 hg
  let fam : Presieve.FamilyOfElements P (S : Presieve X.unop) := fun Y g hg ↦ (hpre g hg).choose
  have hfam : ∀ ⦃Y : C⦄ (g : Y ⟶ X.unop) (hg : S.arrows g),
      f.val.app (op Y) (fam g hg) = Q.map g.op x := fun Y g hg ↦ (hpre g hg).choose_spec
  have hnat : ∀ {Y Z : Cᵒᵖ} (g : Y ⟶ Z) (y : M.val.obj Y),
      f.val.app Z (P.map g y) = Q.map g (f.val.app Y y) := fun g y ↦
    PresheafOfModules.naturality_apply f.val g y
  have hcomp : fam.Compatible := by
    rw [Presieve.compatible_iff_sieveCompatible]
    intro Y Z g h hg
    refine PresheafOfModules.injective_of_mono (f := f.val) (op Z) ?_
    rw [hfam (h ≫ g) (S.downward_closed hg h), hnat h.op (fam g hg), hfam g hg]
    exact Functor.map_comp_apply Q g.op h.op x
  obtain ⟨m, hm, -⟩ := (isSheaf_forgetPresheaf M S hS) fam hcomp
  refine ⟨m, (isSheaf_forgetPresheaf N S hS).isSeparatedFor.ext fun {Y} g hg ↦ ?_⟩
  change Q.map g.op (f.val.app X m) = Q.map g.op x
  rw [← hnat g.op m, show P.map g.op m = fam g hg from hm g hg, hfam g hg]

/-- The sections of the image of a monomorphism are the images of sections. -/
theorem mem_imageSubmodule_obj_iff_of_mono (f : M ⟶ N) [Mono f] {X : Cᵒᵖ} (x : N.val.obj X) :
    x ∈ (imageSubmodule f).obj X ↔ ∃ m : M.val.obj X, f.val.app X m = x :=
  ⟨exists_app_eq_of_mem_imageSubmodule f x,
    fun ⟨m, hm⟩ ↦ hm ▸ apply_mem_imageSubmodule f m⟩

end DCAG.SheafOfModules.ImageSubsheaf
