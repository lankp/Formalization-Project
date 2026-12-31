/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Topology/Sheaves/Cohomology/TorAmplitude/FlatRepresentative.lean and
StacksFrontier/Topology/Sheaves/Cohomology/TorAmplitude/BoundedFlatRepresentative.lean and
StacksFrontier/Topology/Sheaves/Cohomology/TorAmplitude/FlatCokernel.lean and
StacksFrontier/Topology/Sheaves/Cohomology/TorAmplitude/FlatOpcycles.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names, docstrings and proofs.
-/
module

import Preliminaries.ModulesOnSites.Presheaf.FlatSliceExtension
import Preliminaries.CohomologyOnSites.DerivedTensor.ResolutionByExtensionsByZero
import Preliminaries.CohomologyOfSheaves.KFlat.SequentialColimits
import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.FlatColimits
import Preliminaries.ModulesOnSites.Presheaf.SliceExtensionFormula
import Preliminaries.ModulesOnSites.ExtensionByZeroUnitSections
import Preliminaries.ModulesOnSites.Sheaf.FiniteTypeKernel
public import Preliminaries.CohomologyOnSites.DerivedTensor.ResolutionBySumsOfExtensionsByZero
import Mathlib.CategoryTheory.Sites.EpiMono
import Mathlib.Algebra.Category.ModuleCat.Products
public import Preliminaries.CohomologyOfSheaves.TorAmplitude.OnARingedSpace
import Preliminaries.CohomologyOnSites.TorAmplitude.FlatOpcycles
import Preliminaries.Tags.EgaSgaAttribute

/-!
# Tor amplitude and complexes of flat modules

Let `X` be a ringed space. An object of `D(O_X)` has Tor amplitude in `[a, b]` if and only if it is
represented by a complex of flat `O_X`-modules which vanishes outside `[a, b]`. The proofs are those
for ringed sites.

## Main results

* `DCAG.Cohomology.TorAmplitude.hasTorAmplitude_iff_exists_flat_representative`: the
  characterization by flat representatives.
* `DCAG.Cohomology.TorAmplitude.isFlat_cokernel_of_hasTorAmplitude`: the cokernel of the
  differential to degree `a` of a bounded above complex of flat modules of Tor amplitude in `[a, b]`
  is flat.
* `DCAG.Cohomology.TorAmplitude.isFlat_opcycles_of_hasTorAmplitude_truncGE`: flatness of the
  cokernel below a truncation of bounded Tor amplitude.

## References

* [Stacks Project, Tag 08CI](https://stacks.math.columbia.edu/tag/08CI)
* [Stacks Project, Tag 08CH](https://stacks.math.columbia.edu/tag/08CH)
-/

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open StrictlyPerfect RingedSpace.KFlatDerivedPullback
open DCAG.SheafOfModules.DerivedTensorProduct (hasTorAmplitude_of_flatRepresentative
  exists_flatRepresentative_of_hasTorAmplitude)

namespace DCAG.Cohomology.TorAmplitude

universe u d

variable {X : RingedSpace.{u, u}} [HasDerivedCategory.{d} (OXMod.{u, u} X)]

attribute [local instance] hasDerivedCategoryModules

/-- An object of `D(O_X)` represented by a complex of flat `O_X`-modules which vanishes outside
`[a, b]` has Tor amplitude in `[a, b]`. -/
theorem hasTorAmplitude_of_flat_representative (E : DerivedCategory (OXMod.{u, u} X)) (a b : ℤ)
    (K : CochainComplex (OXMod.{u, u} X) ℤ)
    (hflat : ∀ i : ℤ, AlgebraicGeometry.SheafOfModules.IsFlat.{u, u, u, u} (O := X.sheaf) (K.X i))
    (hzero : ∀ i : ℤ, i ∉ Set.Icc a b → IsZero (K.X i)) (e : DerivedCategory.Q.obj K ≅ E) :
    HasTorAmplitude X E a b :=
  hasTorAmplitude_of_flatRepresentative (derTensorSite X) E a b K hflat hzero e

/-- An object of Tor amplitude in `[a, b]` has no cohomology outside `[a, b]`. -/
theorem isZero_homology_of_hasTorAmplitude (E : DerivedCategory (Modules X)) (a b : ℤ)
    (hE : HasTorAmplitude X E a b) (i : ℤ) (hi : i ∉ Set.Icc a b) :
    IsZero ((DerivedCategory.homologyFunctor (Modules X) i).obj E) :=
  DCAG.SheafOfModules.DerivedTensorProduct.isZero_homology_of_hasTorAmplitude
    (derTensorSite X) E hE hi

/-- An object of `D(O_X)` has Tor amplitude in `[a, b]` if and only if it is
represented by a complex of flat `O_X`-modules which vanishes outside `[a, b]`. -/
@[stacks 08CI, sga "4 XVII 4.1.9" "(i), (iii)", sga "6 I 5.1" "ringed space case"]
theorem hasTorAmplitude_iff_exists_flat_representative (E : DerivedCategory (Modules X))
    (a b : ℤ) :
    HasTorAmplitude X E a b ↔
      ∃ K : CochainComplex (Modules X) ℤ,
        (∀ i : ℤ, AlgebraicGeometry.SheafOfModules.IsFlat.{u, u, u, u} (O := X.sheaf) (K.X i)) ∧
        (∀ i : ℤ, i ∉ Set.Icc a b → IsZero (K.X i)) ∧
        Nonempty (DerivedCategory.Q.obj K ≅ E) where
  mp hE := exists_flatRepresentative_of_hasTorAmplitude (derTensorSite X) E a b hE
  mpr := fun ⟨K, hflat, hzero, ⟨e⟩⟩ ↦
    hasTorAmplitude_of_flat_representative E a b K hflat hzero e

/-- Let `K` be a bounded above complex of flat `O_X`-modules which has Tor amplitude in `[a, b]`.
Then the cokernel of the differential `K^{a-1} ⟶ K^a` is flat. -/
@[stacks 08CH]
theorem isFlat_cokernel_of_hasTorAmplitude (K : CochainComplex (Modules X) ℤ) (a b : ℤ)
    (hbound : ∃ n : ℤ, K.IsStrictlyLE n)
    (hflat : ∀ i : ℤ, AlgebraicGeometry.SheafOfModules.IsFlat.{u, u, u, u} (O := X.sheaf) (K.X i))
    (hamp : HasTorAmplitude X (DerivedCategory.Q.obj K) a b) :
    AlgebraicGeometry.SheafOfModules.IsFlat.{u, u, u, u} (O := X.sheaf)
      (cokernel (K.d (a - 1) a)) :=
  DCAG.SheafOfModules.DerivedTensorProduct.isFlat_cokernel_of_hasTorAmplitude
    (derTensorSite X) K a b hbound hflat hamp

/-- An `O_X`-module which, placed in degree `n`, has Tor amplitude in `[n, b]` is flat. -/
theorem isFlat_of_hasTorAmplitude_single (N : Modules X) (n b : ℤ)
    (hamp : HasTorAmplitude X ((DerivedCategory.singleFunctor (Modules X) n).obj N) n b) :
    AlgebraicGeometry.SheafOfModules.IsFlat.{u, u, u, u} (O := X.sheaf) N :=
  DCAG.SheafOfModules.DerivedTensorProduct.isFlat_of_hasTorAmplitudeGE_singleFunctor
    (derTensorSite X) N n hamp.hasTorAmplitudeGE

/-- Let `P` be a complex of flat `O_X`-modules in degrees `≤ b` such that `τ_{≥ a} P` has Tor
amplitude in `[a, b]`. Then the cokernel of `P^{a-1} ⟶ P^a` is flat. -/
theorem isFlat_opcycles_of_hasTorAmplitude_truncGE (P : CochainComplex (Modules X) ℤ) (a b : ℤ)
    [P.IsStrictlyLE b]
    (hflat : ∀ i : ℤ, AlgebraicGeometry.SheafOfModules.IsFlat.{u, u, u, u} (O := X.sheaf) (P.X i))
    (hamp : HasTorAmplitude X (DerivedCategory.Q.obj (P.truncGE a)) a b) :
    AlgebraicGeometry.SheafOfModules.IsFlat.{u, u, u, u} (O := X.sheaf) (P.opcycles a) :=
  DCAG.SheafOfModules.DerivedTensorProduct.isFlat_opcycles_of_hasTorAmplitudeGE_truncGE
    (derTensorSite X) P a b hflat hamp.hasTorAmplitudeGE

end DCAG.Cohomology.TorAmplitude

end
