/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/EtaleCohomology/DerivedEtale.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings.
-/
module

public import Mathlib.Algebra.Homology.DerivedCategory.ExactFunctor
public import Mathlib.AlgebraicGeometry.Sites.Etale
public import Mathlib.CategoryTheory.Functor.Derived.RightDerived
public import Mathlib.CategoryTheory.Sites.GlobalSections
import Mathlib.Algebra.Category.Grp.Abelian
import Mathlib.CategoryTheory.Functor.Derived.PointwiseRightDerived
import Mathlib.CategoryTheory.Sites.Abelian

/-!
# Exact functors and global sections on derived categories

## Main results

* `DCAG.DerivedFunctor.isRightDerivedFunctor_mapDerivedCategory`: an exact functor is its own right
  derived functor.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry AlgebraicGeometry.Scheme

universe u

namespace DCAG.DerivedFunctor

variable {A₁ : Type*} [Category* A₁] [Abelian A₁] [HasDerivedCategory A₁]
  {A₂ : Type*} [Category* A₂] [Abelian A₂] [HasDerivedCategory A₂]
  (F : A₁ ⥤ A₂) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]

/-- The functor that an exact functor `F` induces on derived categories is the right derived functor
of `F`. -/
instance isRightDerivedFunctor_mapDerivedCategory :
    F.mapDerivedCategory.IsRightDerivedFunctor F.mapDerivedCategoryFactorsh.inv
      (HomotopyCategory.quasiIso A₁ (.up ℤ)) :=
  Functor.isRightDerivedFunctor_of_inverts _ F.mapDerivedCategory
    F.mapDerivedCategoryFactorsh

end DCAG.DerivedFunctor

namespace DCAG.EtaleCohomology

attribute [local instance] HasDerivedCategory.standard

/-- The functor of global sections on étale sheaves of abelian groups is additive. -/
instance smallEtaleGlobalSectionsAb_additive (X : Scheme.{u}) :
    (Sheaf.Γ (smallEtaleTopology X) Ab.{u + 1}).Additive :=
  Functor.additive_of_preserves_binary_products _

end DCAG.EtaleCohomology
