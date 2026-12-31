/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/DerivedSupportTriangulated.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ShortExactSupport
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SupportMonoEpi

/-!
# Modules supported on a subset of an algebraic space

## Main definitions

* `AlgebraicGeometry.Space.supportedModules`: the modules on an algebraic space $X$ with support in
  $T \subseteq |X|$.

## Main results

* `AlgebraicGeometry.Space.supportedModules_isSerreClass`: these modules form a Serre subcategory.

## References

* [Stacks Project, Tag 04KA](https://stacks.math.columbia.edu/tag/04KA)
* [Stacks Project, Tag 02MO](https://stacks.math.columbia.edu/tag/02MO)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite ZeroObject

universe u

namespace AlgebraicGeometry.Space

attribute [local instance 5000] SheafOfModules.instAbelian

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S) (X : AlgebraicSpaces B S hS)

/-- The modules on an algebraic space $X$ whose support lies in $T \subseteq |X|$. -/
def supportedModules (T : Set (points B S hS X.1)) :
    ObjectProperty (Modules.{u, u} B S hS X.1 X.2) :=
  fun F ↦ supportOfSheaf B S hS X.1 ((SheafOfModules.toSheaf _).obj F) ⊆ T

/-- The modules on an algebraic space $X$ with support in $T \subseteq |X|$ form a Serre
subcategory. -/
theorem supportedModules_isSerreClass (T : Set (points B S hS X.1)) :
    (supportedModules B S hS X T).IsSerreClass :=
  { exists_zero := ⟨0, isZero_zero _, by
      simp [supportedModules,
        (supportOfSheaf_eq_empty_iff_isZero B S hS X 0).2 (isZero_zero _)]⟩
    prop_of_mono := fun f _ hY ↦
      (supportOfSheaf_toSheaf_subset_of_mono B S hS X f).trans hY
    prop_of_epi := fun f _ hX ↦
      (supportOfSheaf_toSheaf_subset_of_epi B S hS X f).trans hX
    prop_X₂_of_shortExact := fun hE h₁ h₃ ↦
      (supportOfSheaf_middle_subset_union B S hS X _ hE).trans (Set.union_subset h₁ h₃) }

end AlgebraicGeometry.Space
