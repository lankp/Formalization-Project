/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/BaseChange/TorIndependence/ProjectionFormulaInterchanged.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names, docstrings, proofs.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.DerivedVarieties.FourierMukai.ProjectionFormulaDischarged
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.KunnethSchemeTorIndependent
import Preliminaries.Tags.StacksAttribute

/-!
# The projection formula with the tensor factors interchanged

Let `f : X ⟶ S` be a quasi-compact quasi-separated morphism of schemes and `K`, `A` objects of
`D(𝒪_X)` and `D(𝒪_S)` with quasi-coherent cohomology.  Then the morphism
`A ⊗ᴸ Rf_*K ⟶ Rf_*(Lf^*A ⊗ᴸ K)` is invertible.  This is [Stacks, Tag 08EU] with the tensor factors
interchanged.

## Main results

* `AlgebraicGeometry.isIso_adjunctionTensorMapRight_of_quasicoherent`: the statement above.

## References

* [Stacks Project, Tag 08EU](https://stacks.math.columbia.edu/tag/08EU)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory
open DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces (derivedAdjunction derivedPushforward)
open DCAG.DerivedTensor.RingedSite (derivedTensorProductFunctor)
open DCAG.Cohomology.DerivedProjectionFormula (pullbackTensorComparison)
open DCAG.Cohomology.DerivedRelativeCupProduct (derivedBraiding derivedBraiding_naturality
  pullbackTensorComparisonBraided)
open DCAG.Cohomology.DerivedKunneth (isIso_derivedBraiding
  isIso_adjunctionTensorMapRight_of_braiding)

universe u

namespace AlgebraicGeometry

attribute [local instance 100000] HasDerivedCategory.standard
-- `structureSheafRing` and `DCAG.SheafOfModules.Tensor.ringSheaf` are two names of the structure
-- sheaf of a ringed space, which instance search identifies only by unfolding.
attribute [local implicit_reducible] structureSheafRing

/-- **The projection formula with the two tensor factors interchanged.**  For a quasi-compact
quasi-separated morphism of schemes `f : X ⟶ S` and complexes `K` on `X` and `A` on `S` with
quasi-coherent cohomology, the morphism `A ⊗ᴸ Rf_*K ⟶ Rf_*(Lf^*A ⊗ᴸ K)` is invertible.  See also
[Stacks, Tag 08EU]. -/
theorem isIso_adjunctionTensorMapRight_of_quasicoherent {X S : Scheme.{u}} (f : X ⟶ S)
    (hqc : QuasiCompact f) (hqs : QuasiSeparated f)
    (K : DerivedCategory (SheafOfModules.{u} (structureSheafRing X.toRingedSpace)))
    (A : DerivedCategory (SheafOfModules.{u} (structureSheafRing S.toRingedSpace)))
    (hK : ∀ j : ℤ, ((DerivedCategory.homologyFunctor
      (SheafOfModules.{u} (structureSheafRing X.toRingedSpace)) j).obj K).IsQuasicoherent)
    (hA : ∀ j : ℤ, ((DerivedCategory.homologyFunctor
      (SheafOfModules.{u} (structureSheafRing S.toRingedSpace)) j).obj A).IsQuasicoherent) :
    IsIso (adjunctionTensorMapSnd (derivedAdjunction f.toLRSHom.toShHom)
      (Functor.uncurry.obj (derivedTensorProductFunctor S.toRingedSpace.sheaf))
      (Functor.uncurry.obj (derivedTensorProductFunctor X.toRingedSpace.sheaf))
      (pullbackTensorComparison f.toLRSHom.toShHom) A K) :=
  isIso_adjunctionTensorMapRight_of_braiding (derivedAdjunction f.toLRSHom.toShHom)
    (Functor.uncurry.obj (derivedTensorProductFunctor S.toRingedSpace.sheaf))
    (Functor.uncurry.obj (derivedTensorProductFunctor X.toRingedSpace.sheaf))
    (pullbackTensorComparison f.toLRSHom.toShHom)
    (derivedBraiding S.toRingedSpace) (derivedBraiding X.toRingedSpace)
    (fun g g' ↦ derivedBraiding_naturality X.toRingedSpace g g')
    (pullbackTensorComparisonBraided f.toLRSHom.toShHom) A K
    (isIso_derivedBraiding S.toRingedSpace _ _) (isIso_derivedBraiding X.toRingedSpace _ _)
    (projectionFormulaIsIsoOnQuasicoherent f hqc hqs K A hK hA)

end AlgebraicGeometry

end
