/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/DerivedAffineMorphism/PullbackPushforwardDerivedTensor.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.PushforwardTExactness
public import Preliminaries.CohomologyOfSheaves.DerivedQCoh.StructureSheafAsADerivedUnit
public import Mathlib.CategoryTheory.Category.Basic
public import Mathlib.CategoryTheory.Iso
public import Preliminaries.CohomologyOfSheaves.DerivedPushforward.ProjectionFormulaInvertibility
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.Sheaves.Cohomology.DerivedPushforward.ProjectionFormulaQuasiCoherent
import Preliminaries.Tags.StacksAttribute

/-!
# `Rf_*Lf^*E = E ⊗^𝐋 f_*𝒪_X` for an affine morphism

Let `f : X ⟶ S` be an affine morphism of schemes.  [Stacks, Tag 08I9] asserts that

`Rf_* Lf^* E ≅ E ⊗^𝐋_{𝒪_S} f_*𝒪_X`

for every `E` in `D_QCoh(𝒪_S)`, with the *derived* tensor product and with no boundedness
hypothesis on `E`.  It is the case `E = 𝒪_X[0]` of the projection formula [Stacks, Tag 08EU],
combined with the left unit law of the derived tensor product and with `Rf_*𝒪_X = f_*𝒪_X`, which
holds because `f` is affine.

## Main results

* `isQuasicoherent_homology_singleFunctor_obj`: every cohomology sheaf of a quasi-coherent sheaf
  placed in one degree is quasi-coherent.

## Implementation notes

The model of the derived category is `CategoryTheory.HasDerivedCategory.standard`.

The isomorphism carries a quasi-coherence hypothesis on `E`, because [Stacks, Tag 08EU] does, so
its naturality is naturality over the morphisms of the full subcategory of `D(𝒪_S)` that the
hypothesis cuts out, not a natural isomorphism of functors on `D(𝒪_S)`.

## References

* [Stacks Project, Tag 08I9](https://stacks.math.columbia.edu/tag/08I9)
* [Stacks Project, Tag 08EU](https://stacks.math.columbia.edu/tag/08EU)
* [Stacks Project, Tag 01XC](https://stacks.math.columbia.edu/tag/01XC)
* [Stacks Project, Tag 0FPT](https://stacks.math.columbia.edu/tag/0FPT)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace
open AlgebraicGeometry
open DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces (derivedPushforward derivedPullback)
open DCAG.Cohomology.DerivedProjectionFormula (projectionFormulaMap singleUnit)

open DCAG.DerivedTensor.RingedSite (derivedTensorProductFunctor)
open RingedSpaceModuleAdjunction (modulePushforward)

universe u

namespace DCAG.AlgebraicGeometry.AffinePushforwardTExactness

attribute [local instance 10000] HasDerivedCategory.standard

variable {X S : Scheme.{u}}

/-- Every cohomology sheaf of a quasi-coherent sheaf placed in one degree is quasi-coherent: in
degree `n` it is the sheaf itself and in the other degrees it is a zero object. -/
theorem isQuasicoherent_homology_singleFunctor_obj (n : ℤ)
    (M : SheafOfModules.{u} (structureSheafRing X.toRingedSpace)) (hM : M.IsQuasicoherent)
    (k : ℤ) :
    ((DerivedCategory.homologyFunctor
      (SheafOfModules.{u} (structureSheafRing X.toRingedSpace)) k).obj
      ((DerivedCategory.singleFunctor
        (SheafOfModules.{u} (structureSheafRing X.toRingedSpace)) n).obj M)).IsQuasicoherent := by
  have hP : (SheafOfModules.isQuasicoherent (structureSheafRing X.toRingedSpace)).ContainsZero :=
    containsZero_isQuasicoherent X
  by_cases hk : k = n
  · subst hk
    exact (SheafOfModules.isQuasicoherent (structureSheafRing X.toRingedSpace)).prop_of_iso
      ((DerivedCategory.singleFunctorCompHomologyFunctorIso
        (SheafOfModules.{u} (structureSheafRing X.toRingedSpace)) k).app M).symm hM
  · refine (SheafOfModules.isQuasicoherent (structureSheafRing X.toRingedSpace)).prop_of_isZero ?_
    exact (((DerivedCategory.homologyFunctorFactors
          (SheafOfModules.{u} (structureSheafRing X.toRingedSpace)) k).app
        ((CochainComplex.singleFunctor
          (SheafOfModules.{u} (structureSheafRing X.toRingedSpace)) n).obj M)).isZero_iff).2
      (HomologicalComplex.isZero_single_obj_homology (ComplexShape.up ℤ) n M k hk)

end DCAG.AlgebraicGeometry.AffinePushforwardTExactness

end
