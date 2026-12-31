/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/SubmoduleKer.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings.
-/
module

public import Preliminaries.ModulesOnSites.Sheaf.SubmoduleFactorThru

/-!
# The kernel of a morphism of sheaves of modules as a submodule

## References

* [Stacks Project, Tag 01AP](https://stacks.math.columbia.edu/tag/01AP)
-/

@[expose] public section

universe v v₁ u₁ u

open CategoryTheory CategoryTheory.Limits Opposite

namespace PresheafOfModules.Submodule

variable {C : Type u₁} [Category.{v₁} C] {R : Cᵒᵖ ⥤ RingCat.{u}}

/-- The kernel of a morphism of presheaves of modules, as a submodule. -/
noncomputable def ker {M N : PresheafOfModules.{v} R} (f : M ⟶ N) : M.Submodule where
  obj X := LinearMap.ker (Hom.app f X).hom
  map {X Y} g x hx := by
    refine _root_.Submodule.mem_comap.mpr (LinearMap.mem_ker.mpr ?_)
    change Hom.app f Y (M.map g x) = 0
    rw [naturality_apply f g x, LinearMap.mem_ker.mp hx]
    exact map_zero _

end PresheafOfModules.Submodule

namespace SheafOfModules.Submodule

variable {C : Type u₁} [Category.{v₁} C] {J : GrothendieckTopology C} {R : Sheaf J RingCat.{u}}

/-- The kernel of a morphism of sheaves of modules, as a submodule. -/
noncomputable def ker {M N : SheafOfModules.{v} R} (f : M ⟶ N) : M.Submodule where
  toSubmodule := PresheafOfModules.Submodule.ker f.val
  isSheaf {X} s hs := by
    refine N.isSheaf.isSeparated X.unop _ hs (PresheafOfModules.Hom.app f.val X s) 0
      fun Y g hg ↦ ?_
    rw [map_zero]
    change N.val.map g.op (PresheafOfModules.Hom.app f.val X s) = 0
    rw [← PresheafOfModules.naturality_apply f.val g.op s]
    exact hg

/-- The submodule of presheaves of `ker f` is the kernel of presheaves. -/
@[simp]
lemma toSubmodule_ker {M N : SheafOfModules.{v} R} (f : M ⟶ N) :
    (ker f).toSubmodule = PresheafOfModules.Submodule.ker f.val := rfl

/-- A section lies in `ker f` if and only if `f` takes it to zero. -/
lemma mem_ker {M N : SheafOfModules.{v} R} (f : M ⟶ N) (X : Cᵒᵖ) (x : M.val.obj X) :
    x ∈ (ker f).obj X ↔ PresheafOfModules.Hom.app f.val X x = 0 := Iff.rfl

/-- The inclusion of `ker f` followed by `f` is zero. -/
@[reassoc (attr := simp)]
lemma ker_ι_comp {M N : SheafOfModules.{v} R} (f : M ⟶ N) : (ker f).ι ≫ f = 0 := by
  ext X x
  exact x.2

/-- The inclusion of `ker f` is a kernel of `f`. -/
noncomputable def isLimitKernelFork {M N : SheafOfModules.{v} R} (f : M ⟶ N) :
    IsLimit (KernelFork.ofι (ker f).ι (ker_ι_comp f)) :=
  KernelFork.IsLimit.ofι' _ _ fun {P} k hk ↦
    ⟨(ker f).factorThru k fun X x ↦ (mem_ker f X _).2
      (by rw [show PresheafOfModules.Hom.app f.val X (PresheafOfModules.Hom.app k.val X x)
          = PresheafOfModules.Hom.app (k ≫ f).val X x from rfl, hk]; rfl),
      (ker f).factorThru_ι k _⟩

/-- The sheaf of modules `ker f` is the kernel of `f`. -/
noncomputable def kerIsoKernel {M N : SheafOfModules.{v} R} (f : M ⟶ N) [HasKernel f] :
    (ker f).toSheafOfModules ≅ kernel f :=
  IsLimit.conePointUniqueUpToIso (isLimitKernelFork f) (limit.isLimit (parallelPair f 0))

end SheafOfModules.Submodule
