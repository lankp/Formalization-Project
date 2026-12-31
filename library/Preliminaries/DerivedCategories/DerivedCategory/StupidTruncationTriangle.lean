/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Homology/DerivedCategory/StupidTruncationTriangle.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Homology.DerivedCategory.ShortExact
public import Preliminaries.DerivedCategories.DerivedCategory.BoundedComplexInduction

/-!
# Induction on the terms of a bounded complex, with distinguished triangles

## Main results

* `DCAG.DerivedCategory.BoundedInduction.property_of_bounded_complex_of_distTriang`: a property of
  objects of a derived category that is closed under extensions and holds for the terms of a bounded
  complex, each in its degree, holds for the complex.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open HomologicalComplex ComplexShape

namespace DCAG.DerivedCategory.BoundedInduction

open DCAG.StupidTruncation

variable {A : Type*} [Category* A] [Abelian A] [HasDerivedCategory A]

/-- Let `P` be a property of objects of the derived category that is invariant under isomorphisms,
holds for zero objects and, for every distinguished triangle, holds for the second object if it
holds for the first and the third. If it holds for the terms of a bounded complex `K`, each in its
degree, then it holds for `K`. -/
theorem property_of_bounded_complex_of_distTriang (P : DerivedCategory A → Prop)
    (hiso : ∀ {X Y : DerivedCategory A}, (X ≅ Y) → P X → P Y)
    (hzero : ∀ X : DerivedCategory A, IsZero X → P X)
    (hext : ∀ T : Triangle (DerivedCategory A), T ∈ distTriang (DerivedCategory A) →
      P T.obj₁ → P T.obj₃ → P T.obj₂)
    (K : CochainComplex A ℤ) (hK : {i : ℤ | ¬ IsZero (K.X i)}.Finite)
    (hsingle : ∀ i, P ((DerivedCategory.singleFunctor A i).obj (K.X i))) :
    P (DerivedCategory.Q.obj K) :=
  property_of_bounded_complex P hiso hzero
    (fun _ hS h₁ h₃ ↦ hext _ (DerivedCategory.triangleOfSES_distinguished hS) h₁ h₃) K hK
    hsingle

end DCAG.DerivedCategory.BoundedInduction

end
