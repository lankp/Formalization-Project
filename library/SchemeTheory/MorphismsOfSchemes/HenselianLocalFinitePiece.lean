/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Morphisms/HenselianLocalFinitePiece.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.Finite
public import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
public import Mathlib.AlgebraicGeometry.Morphisms.QuasiFinite
public import Preliminaries.CommutativeAlgebra.Henselian.FiniteType.Basic.EtaleSection
public import Preliminaries.CommutativeAlgebra.Henselian.FiniteType.Basic.QuasiFiniteSplit
public import Preliminaries.CommutativeAlgebra.Henselian.FiniteType.Basic.ProductOfLocalRings
public import Mathlib.RingTheory.Localization.Away.Lemmas
import Preliminaries.Tags.EgaSgaAttribute

/-!
# Composites of morphisms of schemes at a point

* `AlgebraicGeometry.Scheme.Hom.apply_eq_of_comp_eq`: the value at a point of a composite given by
  an equation of morphisms. -/

@[expose] public section

universe u

open CategoryTheory IsLocalRing

namespace AlgebraicGeometry

/-- If `a ≫ b = c`, then `b (a x) = c x`. -/
theorem Scheme.Hom.apply_eq_of_comp_eq {X Y Z : Scheme.{u}} {a : X ⟶ Y} {b : Y ⟶ Z}
    {c : X ⟶ Z} (h : a ≫ b = c) (x : X) : b (a x) = c x := by
  rw [← h, Scheme.Hom.comp_apply]

end AlgebraicGeometry

end
