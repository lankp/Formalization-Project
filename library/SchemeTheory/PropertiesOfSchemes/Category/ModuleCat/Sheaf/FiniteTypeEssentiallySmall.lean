/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/FiniteTypeEssentiallySmall.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules, docstrings and
proofs.
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Presheaf.Generator
public import Mathlib.Algebra.Category.ModuleCat.Presheaf.Sheafification
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Generators
public import Mathlib.Algebra.Category.Ring.Limits
public import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.SheafOfModules
public import Mathlib.CategoryTheory.Abelian.Subobject
public import Mathlib.CategoryTheory.ObjectProperty.Small
public import Mathlib.Geometry.RingedSpace.Basic
import Preliminaries.Tags.StacksAttribute
import SchemeTheory.PropertiesOfSchemes.CardinalGeneratedSmall

/-!
# Modules of finite type form a set up to isomorphism

## Main results

* `DCAG.SheafOfModules.essentiallySmall_isFiniteType`: the modules of finite type on a ringed space
  are essentially small.

## References

* [Stacks Project, Tag 01BC](https://stacks.math.columbia.edu/tag/01BC)
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry TopologicalSpace

universe u

namespace DCAG.SheafOfModules

-- The statement below is elaborated with this finite-limits instance; the imports provide
-- another candidate.
attribute [local instance 101] CategoryTheory.Limits.hasFiniteLimits_of_hasLimits

/-- The modules of finite type on a ringed space have only a set of isomorphism classes. -/
@[stacks 01BC,
  stacks 04U5 "finite type modules"]
theorem essentiallySmall_isFiniteType (X : RingedSpace.{u, u}) :
    ObjectProperty.EssentiallySmall.{u}
      (fun M : SheafOfModules.{u}
          ((sheafCompose (Opens.grothendieckTopology X)
            (forget₂ CommRingCat RingCat)).obj X.sheaf) ↦
        SheafOfModules.IsFiniteType M) := by
  refine (AlgebraicGeometry.CardinalGenerated.essentiallySmall_isCardinalGenerated X
    Cardinal.aleph0).of_le fun M hM ↦ ?_
  obtain ⟨σ, hσ⟩ := hM.exists_localGeneratorsData
  exact ⟨σ, fun i ↦ have := (hσ.isFiniteType i).finite; Cardinal.mk_le_aleph0⟩

end DCAG.SheafOfModules
