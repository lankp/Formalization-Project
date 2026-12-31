/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/FreePowerFree.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Mathlib.LinearAlgebra.ExteriorPower.Basis
public import Preliminaries.CommutativeAlgebra.SymmetricPower.FreePresentation
public import Preliminaries.ModulesOnSites.Sheaf.SectionwiseAlgebras
public import Preliminaries.ModulesOnSites.Sheaf.SymmetricPowerSheafification
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.StalkFreeCover

/-!
# Powers of the sections of a finite free sheaf of modules

Let `ι` be a finite type. The symmetric and exterior powers of the sections of the free sheaf of
modules on `ι` over an object are finite free modules.

## Main definitions

* `DCAG.SheafOfModules.basisSymPowSections`: the basis of the symmetric power.
* `DCAG.SheafOfModules.basisExtPowSections`: the basis of the exterior power.

## References

* [Stacks Project, Tag 00DN](https://stacks.math.columbia.edu/tag/00DN)
* [Stacks Project, Tag 01CG](https://stacks.math.columbia.edu/tag/01CG)
* [Stacks Project, Tag 01CK](https://stacks.math.columbia.edu/tag/01CK)
* [Stacks Project, Tag 01CL](https://stacks.math.columbia.edu/tag/01CL)
* [Stacks Project, Section 17.21](https://stacks.math.columbia.edu/tag/01CF)
-/


@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite
open SheafOfModules.GradedAlgebra (ringSheafOfIsSheaf)

universe v u₁ u

namespace DCAG.SheafOfModules

variable {C : Type u₁} [Category.{v} C] {J : GrothendieckTopology C}
  {O : Cᵒᵖ ⥤ CommRingCat.{u}}
  (hO : Presheaf.IsSheaf J (O ⋙ forget₂ CommRingCat RingCat))
  [HasWeakSheafify J AddCommGrpCat.{u}] [J.WEqualsLocallyBijective AddCommGrpCat.{u}]

/-! ### The sections of a finite free sheaf of modules -/

/-- The coordinates of a section of a finite free sheaf of modules, as a linear equivalence. -/
noncomputable def freeCoordLinearEquiv {ι : Type u} [DecidableEq ι] [Finite ι] (V : Cᵒᵖ) :
    ToType ((_root_.SheafOfModules.free (R := ringSheafOfIsSheaf hO) ι).val.obj V) ≃ₗ[
        ToType ((ringSheafOfIsSheaf hO).obj.obj V)]
      (ι → ToType ((ringSheafOfIsSheaf hO).obj.obj V)) :=
  LinearEquiv.ofBijective
    ({ toFun := freeCoord (S := ringSheafOfIsSheaf hO) V
       map_add' := fun a b => funext fun i =>
         ((freeProj (S := ringSheafOfIsSheaf hO) i).val.app V).hom.map_add a b
       map_smul' := fun r a => funext fun i =>
         ((freeProj (S := ringSheafOfIsSheaf hO) i).val.app V).hom.map_smul r a } :
      ToType ((_root_.SheafOfModules.free (R := ringSheafOfIsSheaf hO) ι).val.obj V) →ₗ[
          ToType ((ringSheafOfIsSheaf hO).obj.obj V)]
        (ι → ToType ((ringSheafOfIsSheaf hO).obj.obj V)))
    (freeCoord_bijective V)

/-- The linear equivalence `freeCoordLinearEquiv` sends a section to its family of coordinates
`freeCoord`. -/
@[simp]
theorem freeCoordLinearEquiv_apply {ι : Type u} [DecidableEq ι] [Finite ι] (V : Cᵒᵖ)
    (e : ToType ((_root_.SheafOfModules.free (R := ringSheafOfIsSheaf hO) ι).val.obj V)) :
    freeCoordLinearEquiv hO V e = freeCoord (S := ringSheafOfIsSheaf hO) V e :=
  rfl

/-- The basis of the sections of a finite free sheaf of modules over an object, indexed by the
index type of the free sheaf and dual to the coordinates. -/
noncomputable def freeCoordBasis {ι : Type u} [DecidableEq ι] [Finite ι] (V : Cᵒᵖ) :
    Module.Basis ι (ToType ((ringSheafOfIsSheaf hO).obj.obj V))
      (ToType ((_root_.SheafOfModules.free (R := ringSheafOfIsSheaf hO) ι).val.obj V)) :=
  (Pi.basisFun (ToType ((ringSheafOfIsSheaf hO).obj.obj V)) ι).map
    (freeCoordLinearEquiv hO V).symm

/-- The sections of a finite free sheaf of modules over an object form a free module. -/
instance free_freeSections {ι : Type u} [Finite ι] (V : Cᵒᵖ) :
    Module.Free (ToType ((ringSheafOfIsSheaf hO).obj.obj V))
      (ToType ((_root_.SheafOfModules.free (R := ringSheafOfIsSheaf hO) ι).val.obj V)) := by
  classical
  exact Module.Free.of_basis (freeCoordBasis hO V)

/-- The sections of a finite free sheaf of modules over an object form a finite module. -/
instance finite_freeSections {ι : Type u} [Finite ι] (V : Cᵒᵖ) :
    Module.Finite (ToType ((ringSheafOfIsSheaf hO).obj.obj V))
      (ToType ((_root_.SheafOfModules.free (R := ringSheafOfIsSheaf hO) ι).val.obj V)) := by
  classical
  exact Module.Finite.of_basis (freeCoordBasis hO V)

/-! ### The sectionwise symmetric powers of a finite free sheaf of modules -/

/-- The monomial basis of the sectionwise symmetric power of a finite free sheaf of modules. -/
noncomputable def basisSymPowSections {ι : Type u} [DecidableEq ι] [Finite ι] (n : ℕ)
    (V : Cᵒᵖ) :
    Module.Basis {d : ι →₀ ℕ | d.degree = n} (ToType ((ringSheafOfIsSheaf hO).obj.obj V))
      (ToType ((PresheafOfModules.symPow n
        (_root_.SheafOfModules.free (R := ringSheafOfIsSheaf hO) ι).val).obj V)) :=
  (SymPow.basisSymmetricPower (freeCoordBasis hO V) n).map
    (PresheafOfModules.symPowSections n
      (_root_.SheafOfModules.free (R := ringSheafOfIsSheaf hO) ι).val V).symm

/-- The sectionwise symmetric power of a finite free sheaf of modules is free over every object. -/
instance free_symPowSections {ι : Type u} [Finite ι] (n : ℕ) (V : Cᵒᵖ) :
    Module.Free (ToType ((ringSheafOfIsSheaf hO).obj.obj V))
      (ToType ((PresheafOfModules.symPow n
        (_root_.SheafOfModules.free (R := ringSheafOfIsSheaf hO) ι).val).obj V)) :=
  Module.Free.of_equiv
    (PresheafOfModules.symPowSections n
      (_root_.SheafOfModules.free (R := ringSheafOfIsSheaf hO) ι).val V).symm

/-- The sectionwise symmetric power of a finite free sheaf of modules is of finite rank over every
object. -/
instance finite_symPowSections {ι : Type u} [Finite ι] (n : ℕ) (V : Cᵒᵖ) :
    Module.Finite (ToType ((ringSheafOfIsSheaf hO).obj.obj V))
      (ToType ((PresheafOfModules.symPow n
        (_root_.SheafOfModules.free (R := ringSheafOfIsSheaf hO) ι).val).obj V)) :=
  Module.Finite.equiv
    (PresheafOfModules.symPowSections n
      (_root_.SheafOfModules.free (R := ringSheafOfIsSheaf hO) ι).val V).symm

/-! ### The sectionwise exterior powers of a finite free sheaf of modules -/

/-- A basis of the sectionwise exterior power of a finite free sheaf of modules. -/
noncomputable def basisExtPowSections {ι : Type u} [LinearOrder ι] [Finite ι] (n : ℕ)
    (V : Cᵒᵖ) :
    Module.Basis ↥(Set.powersetCard ι n) (ToType ((ringSheafOfIsSheaf hO).obj.obj V))
      (ToType ((PresheafOfModules.extPow n
        (_root_.SheafOfModules.free (R := ringSheafOfIsSheaf hO) ι).val).obj V)) :=
  ((freeCoordBasis hO V).exteriorPower n).map
    (PresheafOfModules.extPowSections n
      (_root_.SheafOfModules.free (R := ringSheafOfIsSheaf hO) ι).val V).symm

/-- The sectionwise exterior power of a finite free sheaf of modules is free over every object. -/
instance free_extPowSections {ι : Type u} [Finite ι] (n : ℕ) (V : Cᵒᵖ) :
    Module.Free (ToType ((ringSheafOfIsSheaf hO).obj.obj V))
      (ToType ((PresheafOfModules.extPow n
        (_root_.SheafOfModules.free (R := ringSheafOfIsSheaf hO) ι).val).obj V)) :=
  Module.Free.of_equiv
    (PresheafOfModules.extPowSections n
      (_root_.SheafOfModules.free (R := ringSheafOfIsSheaf hO) ι).val V).symm

/-- The sectionwise exterior power of a finite free sheaf of modules is of finite rank over every
object. -/
instance finite_extPowSections {ι : Type u} [Finite ι] (n : ℕ) (V : Cᵒᵖ) :
    Module.Finite (ToType ((ringSheafOfIsSheaf hO).obj.obj V))
      (ToType ((PresheafOfModules.extPow n
        (_root_.SheafOfModules.free (R := ringSheafOfIsSheaf hO) ι).val).obj V)) :=
  Module.Finite.equiv
    (PresheafOfModules.extPowSections n
      (_root_.SheafOfModules.free (R := ringSheafOfIsSheaf hO) ι).val V).symm

end DCAG.SheafOfModules

end
