/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Morphisms/Syntomic/FiberCriterion.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Mathlib.AlgebraicGeometry.Fiber
public import Preliminaries.Tags.StacksAttribute
public import SchemeTheory.MorphismsOfSchemes.Syntomic.Defs
public import SchemeTheory.MorphismsOfSchemes.SyntomicBaseChange.Basic

/-!
# Syntomic morphisms and fibres

* `AlgebraicGeometry.syntomic_of_lci_fibers`: a flat morphism locally of finite presentation whose
  fibres are local complete intersections is syntomic.

## References

* [Stacks Project, Tag 01UF](https://stacks.math.columbia.edu/tag/01UF)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry

/-- **Stacks 01UF.** A flat morphism of schemes locally of finite presentation whose fibres are
local complete intersections over the residue fields is syntomic. -/
@[stacks 01UF]
theorem syntomic_of_lci_fibers {X S : Scheme.{u}} (f : X ⟶ S) [Flat f]
    [LocallyOfFinitePresentation f]
    (hlci : ∀ s : S, IsLocalCompleteIntersectionOverField (f.fiberToSpecResidueField s)) :
    Syntomic f := by
  intro x
  have hmem : f.asFiber x ∈ {z | IsSyntomicAt (f.fiberToSpecResidueField (f x)) z} :=
    hlci (f x) (f.asFiber x)
  rw [syntomicLocus_eq_preimage (f.fiberι (f x)) (f.fiberToSpecResidueField (f x)) f
    (S.fromSpecResidueField (f x)) (IsPullback.of_hasPullback ..)] at hmem
  have hx : IsSyntomicAt f (f.fiberι (f x) (f.asFiber x)) := hmem
  rw [Scheme.Hom.fiberι_asFiber] at hx
  exact hx

end AlgebraicGeometry

end
