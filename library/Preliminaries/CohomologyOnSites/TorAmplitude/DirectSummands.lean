/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/Cohomology/TorAmplitude/DirectSummands.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.CohomologyOfSheaves.TorAmplitude.DirectSummands
public import Preliminaries.CohomologyOnSites.TorAmplitude.Defs
import Preliminaries.Tags.StacksAttribute

/-!
# Tor amplitude passes to direct summands

Let `(C, O)` be a ringed site and let `T` be a derived tensor product on `D(O)`. If a direct sum
`K ⊕ L` of objects of `D(O)` has Tor amplitude in `[a, b]`, then so do `K` and `L`. The same
argument, unchanged, gives Tor amplitude to an arbitrary retract.

## Main results

* `DCAG.SheafOfModules.DerivedTensorProduct.hasTorAmplitude_of_retract`: Tor amplitude passes
  to a retract.

## Implementation notes

The argument needs no additivity of the derived tensor product, only its functoriality: for each
`O`-module `F` and each degree `i` the composite `E ↦ H^i(E ⊗^L_O F[0])` is a functor, and a
functor carries a retract of an object with zero image to an object whose identity factors
through zero. Both summands are retracts of the biproduct, via `biprod.inl`/`biprod.fst` and
`biprod.inr`/`biprod.snd`, so neither summand needs the braiding either: Stacks 08G3 is the
retract statement read at those two retractions.

The retract statement is what the direct-summand step of the proof of the first assertion of
Stacks 0FPV consumes, where `M` is exhibited as a retract of a bounded complex of flat modules
and its Tor amplitude is read off `DCAG.SheafOfModules.DerivedTensorProduct`
`.hasTorAmplitude_of_flatRepresentative`. Going through
`CategoryTheory.Pretriangulated.exists_iso_biprod_of_retraction` first, as
`DCAG.SheafOfModules.DerivedTensorProduct.isPerfect_of_retract` does at the perfectness level,
is unnecessary here — Tor amplitude is a vanishing statement about the image of a functor, and
that is inherited by a retract directly.

## References

* [Stacks Project, Tag 08G3](https://stacks.math.columbia.edu/tag/08G3)
* [Stacks Project, Tag 08FZ](https://stacks.math.columbia.edu/tag/08FZ)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u v w d

namespace DCAG.SheafOfModules.DerivedTensorProduct

variable {X : RingedSite.{u, v, w}}
  [HasSheafify X.J AddCommGrpCat.{w}]
  [X.J.WEqualsLocallyBijective AddCommGrpCat.{w}]
  [HasDerivedCategory.{d} (RingedSite.Modules.{u, v, w} X)]
  [(DCAG.SheafOfModules.Tensor.sheafTensor.{u, v, w, w, w} X.O).Additive]
  [∀ M, ((DCAG.SheafOfModules.Tensor.sheafTensor.{u, v, w, w, w} X.O).obj M).Additive]
  [∀ (K L : CochainComplex (RingedSite.Modules.{u, v, w} X) ℤ),
    HomologicalComplex.HasMapBifunctor K L (DCAG.SheafOfModules.Tensor.sheafTensor X.O)
      (ComplexShape.up ℤ)]

variable (T : DerivedTensorProduct.{u, v, w, d} X)

/-- **Tor amplitude passes to a retract.** If `M` is a retract of an object `K` of `D(O)` with
Tor amplitude in `[a, b]`, then `M` has Tor amplitude in `[a, b]`: in each degree `i` and against
each `O`-module `F`, the identity of `H^i(M ⊗^L_O F[0])` factors through `H^i(K ⊗^L_O F[0])`,
which is zero. -/
theorem hasTorAmplitude_of_retract {M K : RingedSite.DerivedModules.{u, v, w, d} X}
    (i : M ⟶ K) (r : K ⟶ M) (hir : i ≫ r = 𝟙 M) (a b : ℤ)
    (h : HasTorAmplitude T K a b) : HasTorAmplitude T M a b := fun F j hj =>
  DCAG.Cohomology.TorAmplitude.isZero_obj_of_retract
    (T.tensorModule F ⋙ DerivedCategory.homologyFunctor (RingedSite.Modules.{u, v, w} X) j)
    i r hir (h F j hj)

end DCAG.SheafOfModules.DerivedTensorProduct

end
