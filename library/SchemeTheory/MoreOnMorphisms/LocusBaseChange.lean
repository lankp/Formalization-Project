/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Morphisms/CohenMacaulay/LocusBaseChange.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules, docstrings and
proofs.
-/
module

public import SchemeTheory.MoreOnMorphisms.BaseChange
public import SchemeTheory.MoreOnMorphisms.Locus

/-!
# Base change of the Cohen–Macaulay locus

## Main results

* `AlgebraicGeometry.isCohenMacaulayAt_pullback_locus`: the Cohen–Macaulay locus of a flat morphism
  locally of finite presentation commutes with base change.

## References

* [Stacks Project, Tag 045U](https://stacks.math.columbia.edu/tag/045U)
-/

@[expose] public section

open CategoryTheory Limits

universe u

namespace AlgebraicGeometry

/-- The Cohen–Macaulay locus of a flat morphism locally of finite presentation commutes with base
change.  See also [EGA IV, 6.8.2]. -/
@[stacks 045U "cm_locus_base_change"]
public theorem isCohenMacaulayAt_pullback_locus {X S S' : Scheme.{u}}
    (f : X ⟶ S) (g : S' ⟶ S) [Flat f] [LocallyOfFinitePresentation f] :
    let f' := pullback.snd f g
    let g' := pullback.fst f g
    let hf : ∀ s : S, IsLocallyNoetherian (f.fiber s) := fun s ↦
      isLocallyNoetherian_fiber_of_locallyOfFinitePresentation f s
    let hf' : ∀ s' : S', IsLocallyNoetherian (f'.fiber s') := fun s' ↦
      isLocallyNoetherian_fiber_of_locallyOfFinitePresentation f' s'
    {x' : (pullback f g : Scheme) | Scheme.Hom.IsCohenMacaulayAt f' hf' x'} =
      g'.base ⁻¹' {x : X | Scheme.Hom.IsCohenMacaulayAt f hf x} := by
  dsimp only
  rw [isCohenMacaulayAt_set_eq_fiberLocalRing, isCohenMacaulayAt_set_eq_fiberLocalRing]
  ext x'
  exact (isCohenMacaulayLocalRing_fiber_pullback_iff f g (.inl inferInstance)
    (isLocallyNoetherian_fiber_of_locallyOfFinitePresentation f)
    (isLocallyNoetherian_fiber_of_locallyOfFinitePresentation _) x').symm

end AlgebraicGeometry
