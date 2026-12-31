/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/KernelIdealSheaf.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings.
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Sheaf.ChangeOfRings
public import Mathlib.RingTheory.Ideal.Maps
public import Preliminaries.DifferentialGradedSheaves.Category.ModuleCat.Sheaf.GradedModuleAbelian

/-!
# The kernel of a homomorphism of sheaves of rings

## References

* [Stacks Project, Tag 08M3](https://stacks.math.columbia.edu/tag/08M3)
-/

@[expose] public section

open CategoryTheory

universe u v' u'

namespace SheafOfModules

variable {C : Type u'} [Category.{v'} C] {J : GrothendieckTopology C}
  {R R' : Sheaf J RingCat.{u}} (α : R ⟶ R')

/-- A homomorphism `α : R ⟶ R'` of sheaves of rings as a morphism of `R`-modules. -/
noncomputable def unitToRestrictScalarsObjUnit :
    unit R ⟶ (restrictScalars.{u} α).obj (unit R') where
  val.app U := ModuleCat.homMk ((forget₂ RingCat AddCommGrpCat).map (α.hom.app U)) (fun r ↦ by
    ext a
    exact ((α.hom.app U).hom.map_mul r a).symm)
  val.naturality f := by
    ext
    exact ConcreteCategory.congr_hom (α.hom.naturality f) _

/-- `unitToRestrictScalarsObjUnit α` is `α` on sections. -/
@[simp]
lemma unitToRestrictScalarsObjUnit_val_app_apply {U : Cᵒᵖ} (a : R.obj.obj U) :
    (unitToRestrictScalarsObjUnit α).val.app U a = α.hom.app U a :=
  rfl

/-- The kernel of `α : R ⟶ R'` as a submodule of `R`. -/
noncomputable def kerIdeal : (unit R).Submodule :=
  kerSubmodule (unitToRestrictScalarsObjUnit α)

/-- A section of `R` is in the kernel of `α` if and only if `α` takes it to zero. -/
lemma mem_kerIdeal (U : Cᵒᵖ) (a : R.obj.obj U) :
    a ∈ (kerIdeal α).obj U ↔ a ∈ RingHom.ker (α.hom.app U).hom := by
  rw [RingHom.mem_ker]
  exact mem_kerSubmodule (unitToRestrictScalarsObjUnit α) U a

end SheafOfModules
