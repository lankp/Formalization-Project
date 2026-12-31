/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/Cocontinuous/AlmostCocontinuousDefs.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.CategoryTheory.Sites.Grothendieck

/-!
# Almost cocontinuous functors

## Main definitions

* `SheafTheoreticallyEmptySite`: an object of a site is sheaf theoretically empty.
* `IsAlmostCocontinuous`: a functor between sites is almost cocontinuous.

## References

* [Stacks Project, Tag 04B7](https://stacks.math.columbia.edu/tag/04B7)
-/

@[expose] public section

open CategoryTheory

variable {C : Type*} [Category C] {D : Type*} [Category D]

/-- An object of a site is sheaf theoretically empty if the empty sieve covers it. -/
def SheafTheoreticallyEmptySite
    (K : GrothendieckTopology D) (X : D) : Prop :=
  (⊥ : Sieve X) ∈ K X

/-- A functor `u : C ⥤ D` between sites is almost cocontinuous if for each object `U` of `C` and
each covering sieve `S` of `u(U)` there is a covering sieve `T` of `U` such that for each `f : V ⟶
U` in `T`, either `u(V)` is sheaf theoretically empty or `u(f)` is in `S`. -/
@[stacks 04B7]
def IsAlmostCocontinuous (u : C ⥤ D) (J : GrothendieckTopology C)
    (K : GrothendieckTopology D) : Prop :=
  ∀ (U : C) {S : Sieve (u.obj U)}, S ∈ K (u.obj U) →
    ∃ T : Sieve U, T ∈ J U ∧
      ∀ ⦃V : C⦄ (f : V ⟶ U), T f →
        SheafTheoreticallyEmptySite K (u.obj V) ∨ S (u.map f)
