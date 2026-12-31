/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/EtaSheaf.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to what this library needs;
revised to the conventions of this library; names of modules.
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Presheaf.ColimitFunctor
public import Mathlib.CategoryTheory.Comma.LocallySmall
public import Mathlib.CategoryTheory.Functor.ReflectsIso.Jointly
public import Mathlib.RingTheory.GradedAlgebra.TensorProduct
public import Preliminaries.CohomologyOfSheaves.Category.ModuleCat.Sheaf.IdealTorsionFree
public import Preliminaries.CommutativeAlgebra.GradedAlgebra.Proj.LaurentAway
public import Preliminaries.CommutativeAlgebra.HomogeneousLocalization.DegreeZero.AtPrime
public import Preliminaries.ModulesOnSites.Sheaf.InvertibleBraidingSelf
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.InvertibleRankOne
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.SheafHomLeftExact
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.TensorStalkRingedSpace
public import Preliminaries.SheavesOfModules.Colimits
public import Preliminaries.SheavesOfModules.LocallyFree
public import Preliminaries.SheavesOnSpaces.Functors.Module.SemilinearStalk

/-!
# Module structures on the stalks and sections of a sheaf of modules

Let `X` be a ringed space whose structure sheaf is given as a sheaf of commutative rings on the site
of opens. The stalks and the sections of a sheaf of modules are modules over the stalks and the
sections of the structure sheaf in the form used by `DCAG.SheafOfModules.TensorStalkRingedSpace`.

## Main definitions

* `DCAG.IdealTorsion.Eta.moduleGrpStalk`, `DCAG.IdealTorsion.Eta.moduleTensorStalkSections`.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace

open DCAG.SheafOfModules.TensorStalkRingedSpace (ringStalk grpStalk)

universe u

namespace DCAG.IdealTorsion.Eta

variable (X : RingedSpace.{u})

local notation "Oₓ" => (DCAG.SheafOfModules.Tensor.ringSheaf
    (CategoryTheory.ObjectProperty.FullSubcategory.mk X.presheaf X.IsSheaf))

/-- The stalk of a sheaf of `O_X`-modules at `x` is an `O_{X,x}`-module. -/
public noncomputable instance moduleGrpStalk (M : SheafOfModules.{u} Oₓ) (x : X) :
    Module (ringStalk X x) (grpStalk X M.val x) :=
  DCAG.SheafOfModules.TensorStalkRingedSpace.stalkModule X M.val x

/-- The sections of a sheaf of `O_X`-modules over `U` are a module over the sections of the
structure sheaf. -/
public instance moduleTensorStalkSections (M : SheafOfModules.{u} Oₓ) (U : (Opens X)ᵒᵖ) :
    Module ((DCAG.SheafOfModules.TensorStalkRingedSpace.O X).obj U) (M.val.obj U) :=
  inferInstanceAs (Module ((Oₓ).obj.obj U) (M.val.obj U))

end DCAG.IdealTorsion.Eta
