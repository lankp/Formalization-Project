/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Homology/DerivedCategory/StandardModuleCatModel.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names, proofs, docstrings.
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
public import Mathlib.Algebra.Homology.DerivedCategory.ExactFunctor

/-!
# The standard derived category of modules over a ring

This file names the derived category `D(R)` of the modules over a commutative ring `R` for the
standard choice of the localization.

## Main definitions

* `DCAG.ringHasDerivedCategory R`: the standard localization.
* `DCAG.ringDerivedCategory R`: the derived category `D(R)`.
* `DCAG.ringRestrictScalars f`: restriction of scalars `D(A) ⥤ D(R)` along `f : R →+* A`.

## Implementation notes

The library has another derived category of modules, `ModuleCat.hasDerivedCategory`, with morphisms
in `Type u`. In a file that makes it an instance, `DerivedCategory (ModuleCat R)` means that one.
The names here mean the standard one, with morphisms in `Type (u + 1)`, in every file. They are
abbreviations, so that they agree with the terms of files in which the standard one is an instance.
-/

@[expose] public noncomputable section

open CategoryTheory

universe u

namespace DCAG

/-- The standard localization that defines the derived category of `R`-modules. It is not an
instance. -/
abbrev ringHasDerivedCategory (R : Type u) [CommRing R] :
    HasDerivedCategory.{u + 1} (ModuleCat.{u} R) :=
  HasDerivedCategory.standard _

/-- The derived category `D(R)` of `R`-modules, for the standard localization. -/
abbrev ringDerivedCategory (R : Type u) [CommRing R] :=
  @DerivedCategory (ModuleCat.{u} R) _ _ (ringHasDerivedCategory R)

/-- The restriction of scalars `D(A) ⥤ D(R)` along `f : R →+* A`, for the standard localizations. -/
abbrev ringRestrictScalars {R A : Type u} [CommRing R] [CommRing A] (f : R →+* A) :
    ringDerivedCategory A ⥤ ringDerivedCategory R :=
  letI := ringHasDerivedCategory A
  letI := ringHasDerivedCategory R
  (ModuleCat.restrictScalars f).mapDerivedCategory

end DCAG
