/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Variety/Smooth/GeometricallyRegularNormal.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules; proofs,
docstrings.
-/
module

public import SchemeTheory.Schemes.Limits.ReducedInducedSubscheme
public import SchemeTheory.PropertiesOfSchemes.Serre
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Preliminaries.Tags.StacksAttribute
public import SchemeTheory.PropertiesOfSchemes.Regular
public import SchemeTheory.PropertiesOfSchemes.RegularCharacterization
public import SchemeTheory.Varieties.Geometrically.NormalTFAE
public import SchemeTheory.Varieties.Geometrically.Regular
public import SchemeTheory.Varieties.Smooth.Regular

/-!
# Smooth schemes over a field are geometrically regular and geometrically normal

A scheme smooth over a field is geometrically regular and geometrically normal.

## Main results

* `AlgebraicGeometry.isGeometricallyRegular_of_smooth`: a scheme smooth over a field is
  geometrically regular.
* `AlgebraicGeometry.isGeometricallyNormal_of_smooth`: a scheme smooth over a field is
  geometrically normal.

## References

* [Stacks Project, Tag 056T](https://stacks.math.columbia.edu/tag/056T)
* [Stacks Project, Tag 056S](https://stacks.math.columbia.edu/tag/056S)
* [Stacks Project, Tag 0569](https://stacks.math.columbia.edu/tag/0569)
* [Stacks Project, Tag 038O](https://stacks.math.columbia.edu/tag/038O)
* [Stacks Project, Tag 02IT](https://stacks.math.columbia.edu/tag/02IT)
-/

@[expose] public section

open CategoryTheory Limits

universe u

namespace AlgebraicGeometry

/-- The base change of a scheme smooth over a field to a field extension is regular. -/
private theorem isRegular_pullback_of_smooth {k : Type u} [Field k] {X : Scheme.{u}}
    (f : X ⟶ Spec (.of k)) [Smooth f] (K : Type u) [Field K] [Algebra k K] :
    IsRegular (pullback f (Spec.map (CommRingCat.ofHom (algebraMap k K)))) :=
  isRegular_of_smooth_over_field (pullback.snd f _)

/-- A scheme smooth over a field is geometrically regular. -/
@[stacks 056T "geometrically regular",
  ega "IV 17.15.2" "necessity",
  ega "IV 17.5.2" "field base, smooth⇒reg",
  sga "1 II 3.1" "base a field, regular",
  sga "3 XI 1.2" "Proposition 1.2(i)"]
theorem isGeometricallyRegular_of_smooth {k : Type u} [Field k] {X : Scheme.{u}}
    (f : X ⟶ Spec (.of k)) [Smooth f] : IsGeometricallyRegular f :=
  fun _ K _ _ _ x' _ ↦ by
    have h := ((isRegular_tfae _).out 1 2).mp (isRegular_pullback_of_smooth f K)
    exact h.2 x'

/-- A scheme smooth over a field is geometrically normal. -/
@[stacks 056T "geometrically normal",
  sga "1 II 3.1" "base a field, normal",
  ega "IV 7.3.9" "special case"]
theorem isGeometricallyNormal_of_smooth {k : Type u} [Field k] {X : Scheme.{u}}
    (f : X ⟶ Spec (.of k)) [Smooth f] : IsGeometricallyNormal f := by
  apply ((geometricallyNormal_tfae k X f).out 4 1).mp
  intro K _ _ _ _
  exact isNormal_of_isRegular _ (isRegular_pullback_of_smooth f K)

end AlgebraicGeometry
