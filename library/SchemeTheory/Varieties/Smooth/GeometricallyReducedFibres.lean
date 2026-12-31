/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/Smooth/GeometricallyReducedFibres.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules; proofs,
docstrings.
-/
module

public import Mathlib.AlgebraicGeometry.Geometrically.Reduced
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Preliminaries.CommutativeAlgebra.Smooth.Reduced
public import Preliminaries.Tags.StacksAttribute

/-!
# Smooth morphisms have geometrically reduced fibres

A smooth morphism of schemes is geometrically reduced: its base changes to spectra of fields are
reduced.

## Main results

* `AlgebraicGeometry.isReduced_of_smooth_of_isAffine`: a scheme smooth over a reduced affine scheme
  is reduced.
* `AlgebraicGeometry.geometricallyReduced_of_smooth`: a smooth morphism is geometrically reduced.

## References

* [Stacks Project, Tag 056T](https://stacks.math.columbia.edu/tag/056T)
* [Stacks Project, Tag 033B](https://stacks.math.columbia.edu/tag/033B)
-/

@[expose] public section

open CategoryTheory Limits

universe u

namespace AlgebraicGeometry

/-- A scheme smooth over a reduced affine scheme is reduced. -/
theorem isReduced_of_smooth_of_isAffine {X Y : Scheme.{u}} (f : X ⟶ Y) [Smooth f]
    [IsAffine Y] [IsReduced Y] : IsReduced X := by
  have h (i) : IsReduced (X.affineCover.X i) := by
    let : Algebra Γ(Y, ⊤) Γ(X.affineCover.X i, ⊤) :=
      ((X.affineCover.f i ≫ f).appTop).hom.toAlgebra
    have : Algebra.Smooth Γ(Y, ⊤) Γ(X.affineCover.X i, ⊤) :=
      (HasRingHomProperty.appTop @Smooth (X.affineCover.f i ≫ f) inferInstance).toAlgebra
    have := Algebra.isReduced_of_smooth Γ(Y, ⊤) Γ(X.affineCover.X i, ⊤)
    exact isReduced_of_isAffine_isReduced (X.affineCover.X i)
  exact IsReduced.of_openCover X X.affineCover

/-- A smooth morphism of schemes is geometrically reduced. -/
@[stacks 056T "geometrically reduced",
  ega "IV 17.15.2" "smooth ⇒ reduced",
  sga "1 II 3.1" "base a field, reduced", ega "IV 7.3.9" "special case"]
theorem geometricallyReduced_of_smooth {X Y : Scheme.{u}} (f : X ⟶ Y) [Smooth f] :
    GeometricallyReduced f := by
  rw [geometricallyReduced_iff, geometrically_iff_of_isClosedUnderIsomorphisms]
  exact fun K _ y ↦ isReduced_of_smooth_of_isAffine (pullback.snd f y)

end AlgebraicGeometry
