/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Chow/RelativeCycles/SmoothSupportSpecialization.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import Mathlib.Algebra.Homology.DerivedCategory.KProjective
public import Mathlib.Algebra.Module.StablyFree.FreeOfInvertible
public import Mathlib.CategoryTheory.Abelian.Projective.Extend
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.RingTheory.Ideal.UFD
public import Mathlib.RingTheory.LocalRing.MaximalIdeal.Square
public import Preliminaries.CommutativeAlgebra.DiscreteValuationRing.RegularLocalRing
public import Preliminaries.MoreOnAlgebra.Grothendieck.Determinant
public import Preliminaries.MoreOnAlgebra.Grothendieck.PerfectComplex
public import Preliminaries.MoreOnAlgebra.Projective.Invertible
public import Preliminaries.MoreOnAlgebra.RegularLocalRing.UniqueFactorization
public import SchemeTheory.ChowHomologyAndChernClasses.FieldSituation
public import SchemeTheory.MorphismsOfSchemes.FibreDimension.Smooth
public import SchemeTheory.PicardSchemesOfCurves.RelativeDivisor.SmoothCurve
public import SchemeTheory.PropertiesOfSchemes.RegularStalk

/-!
# The dimension of a smooth scheme over a field

## Main results

* `AlgebraicGeometry.topologicalKrullDimAt_eq_of_smoothOfRelativeDimension_over_field`: a scheme
  that is smooth of relative dimension `n` over a field has dimension `n` at every point.
* `AlgebraicGeometry.topologicalKrullDim_eq_of_smoothOfRelativeDimension_over_field`: such a scheme
  has dimension `n` if it is not empty.

## References

* [Stacks Project, Tag 0B9D](https://stacks.math.columbia.edu/tag/0B9D)
* [Stacks Project, Tag 0H5B](https://stacks.math.columbia.edu/tag/0H5B)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace

universe u

namespace AlgebraicGeometry

/-- A scheme that is smooth of relative dimension `n` over a field has Krull dimension `n` at every
point. See [Stacks Project, Tag 0B9D]. -/
theorem topologicalKrullDimAt_eq_of_smoothOfRelativeDimension_over_field
    {k : Type u} [Field k] {Y : Scheme.{u}} (n : ℕ) (p : Y ⟶ Spec (.of k))
    [SmoothOfRelativeDimension n p] (y : Y) :
    topologicalKrullDimAt Y y = (n : WithBot ℕ∞) := by
  have hfiber := fiberDimensionAt_eq_of_smoothOfRelativeDimension p n y
  have hpre : p ⁻¹' {p y} = Set.univ := by
    ext z
    change p z = p y ↔ True
    exact ⟨fun _ ↦ trivial, fun _ ↦ Subsingleton.elim _ _⟩
  let e : p.fiber (p y) ≃ₜ Y :=
    (p.fiberHomeo (p y)).trans ((Homeomorph.setCongr hpre).trans (Homeomorph.Set.univ Y))
  have he : e (p.asFiber y) = y :=
    congrArg Subtype.val ((p.fiberHomeo (p y)).apply_symm_apply ⟨y, rfl⟩)
  have hdim : topologicalKrullDimAt (p.fiber (p y)) (p.asFiber y) =
      topologicalKrullDimAt Y y := by
    simpa only [he] using topologicalKrullDimAt_eq_of_homeomorph e (p.asFiber y)
  rw [← hdim, hfiber]

/-- A nonempty scheme that is smooth of relative dimension `n` over a field has Krull dimension
`n`. -/
theorem topologicalKrullDim_eq_of_smoothOfRelativeDimension_over_field
    {k : Type u} [Field k] {Y : Scheme.{u}} [Nonempty Y] (n : ℕ) (p : Y ⟶ Spec (.of k))
    [SmoothOfRelativeDimension n p] : topologicalKrullDim Y = (n : WithBot ℕ∞) := by
  have hloc (y : Y) : topologicalKrullDimAt Y y = (n : WithBot ℕ∞) :=
    topologicalKrullDimAt_eq_of_smoothOfRelativeDimension_over_field n p y
  rw [topologicalKrullDim_eq_iSup_topologicalKrullDimAt, iSup_congr hloc, iSup_const]

end AlgebraicGeometry
