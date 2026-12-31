/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Divisors/AssociatedPoints/RelativeWeakAssassin.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs.
-/
module

public import SchemeTheory.Divisors.AssociatedPoints.WeaklyAssociated

/-!
# The relative weak assassin

For a morphism of schemes `f : X ⟶ S` and an `𝒪_X`-module `F`, the relative weak assassin is the
union of the weakly associated points of the restrictions of `F` to the fibres.

## Main definitions

* `AlgebraicGeometry.relativeWeaklyAssociatedPoints`: the relative weak assassin.

## Main results

* `AlgebraicGeometry.relativeWeaklyAssociatedPoints_eq_relativeAssassin`: for `f` locally of finite
  type it is the relative assassin.

## References

* [Stacks Project, Tag 05AV](https://stacks.math.columbia.edu/tag/05AV)
* [Stacks Project, Tag 05F2](https://stacks.math.columbia.edu/tag/05F2)
-/

@[expose] public section

open CategoryTheory

universe u

namespace AlgebraicGeometry

/-- The relative weak assassin of an `𝒪_X`-module `F` along `f : X ⟶ S`, viewed as a set of points
of `X`. -/
@[stacks 05AV]
noncomputable abbrev relativeWeaklyAssociatedPoints {X S : Scheme.{u}} (f : X ⟶ S)
    (F : X.Modules) : Set X :=
  ⋃ s : S, (f.fiberι s) ''
    (DCAG.Divisors.weaklyAssociatedPoints ((Scheme.Modules.pullback (f.fiberι s)).obj F))

/-- For a morphism locally of finite type the relative weak assassin of a module is its relative
assassin. -/
@[stacks 05F2]
theorem relativeWeaklyAssociatedPoints_eq_relativeAssassin {X S : Scheme.{u}} (f : X ⟶ S)
    [LocallyOfFiniteType f] (F : X.Modules) :
    relativeWeaklyAssociatedPoints f F = DCAG.Divisors.relativeAssassin f F := by
  unfold relativeWeaklyAssociatedPoints DCAG.Divisors.relativeAssassin
  congr 1
  funext s
  have hnoeth : IsLocallyNoetherian (f.fiber s) := by
    have hspec : IsLocallyNoetherian (Spec (S.residueField s)) := inferInstance
    have hft : LocallyOfFiniteType (f.fiberToSpecResidueField s) := by
      change LocallyOfFiniteType (Limits.pullback.snd f (S.fromSpecResidueField s))
      infer_instance
    exact LocallyOfFiniteType.isLocallyNoetherian (f.fiberToSpecResidueField s)
  rw [associatedPoints_eq_weaklyAssociatedPoints]

end AlgebraicGeometry
