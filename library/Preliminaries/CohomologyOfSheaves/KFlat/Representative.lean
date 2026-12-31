/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Topology/Sheaves/Cohomology/TorAmplitude/DerivedTensorStalk.lean and
StacksFrontier/Topology/Sheaves/Cohomology/TorAmplitude/LocalTorAmplitude.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names, docstrings and proofs.
-/
module

public import Preliminaries.HomologicalAlgebra.DoubleComplex.Pages
public import Preliminaries.ModulesOnSites.Sheaf.Abelian
public import Preliminaries.MoreOnAlgebra.KFlat.BifunctorBoundedAbove
public import Preliminaries.DerivedCategories.DerivedCategory.KInjective.Locality
public import Preliminaries.DerivedCategories.DerivedCategory.KInjective.InverseLimit
public import Preliminaries.DerivedCategories.DerivedCategory.KInjective.AdjointAndProducts
public import Preliminaries.CohomologyOnSites.DerivedTensor.ResolutionBySumsOfExtensionsByZero
public import Mathlib.CategoryTheory.Sites.Spaces
public import Preliminaries.CohomologyOnSites.DerivedTensor.OnARingedSite

/-!
# K-flat representatives

Let `R` be a sheaf of commutative rings on a topological space. Every object of `D(R)` is
represented by a K-flat complex.

## Main definitions

* `DCAG.SheafOfModules.kFlatModel`: a chosen K-flat complex representing an object of `D(R)`.

## Main results

* `DCAG.SheafOfModules.exists_kFlat_representative`: the existence of K-flat representatives.
-/

@[expose] public noncomputable section

open CategoryTheory TopologicalSpace

universe u d

namespace DCAG.SheafOfModules

/-- Stated here because instance search does not find it below a quantifier over modules. -/
local instance instWEqualsLocallyBijectiveOpens (X : TopCat.{u}) :
    (Opens.grothendieckTopology X).WEqualsLocallyBijective AddCommGrpCat.{u} :=
  inferInstance

variable {X : TopCat.{u}}
  (R : CategoryTheory.Sheaf.{u, u, u, u + 1} (Opens.grothendieckTopology X) CommRingCat.{u})
  [HasDerivedCategory.{d} (DCAG.DerivedTensor.RingedSite.Modules R)]
  (E : DerivedCategory (DCAG.DerivedTensor.RingedSite.Modules R))

/-- Every object of `D(R)` is represented by a K-flat complex. -/
theorem exists_kFlat_representative :
    ∃ K : CochainComplex (DCAG.DerivedTensor.RingedSite.Modules R) ℤ,
      KFlat R K ∧ Nonempty (DerivedCategory.Q.obj K ≅ E) := by
  obtain ⟨K, q, hK, -, hq, -⟩ :=
    KFlatResolution.exists_kFlatResolution R (DerivedCategory.Q.objPreimage E)
  have : IsIso (DerivedCategory.Q.map q) := (DerivedCategory.isIso_Q_map_iff_quasiIso _ _).2 hq
  exact ⟨K, hK, ⟨asIso (DerivedCategory.Q.map q) ≪≫ DerivedCategory.Q.objObjPreimageIso E⟩⟩

/-- A chosen K-flat complex representing an object of `D(R)`. -/
def kFlatModel : CochainComplex (DCAG.DerivedTensor.RingedSite.Modules R) ℤ :=
  (exists_kFlat_representative R E).choose

/-- The chosen representative is K-flat. -/
theorem kFlat_kFlatModel : KFlat R (kFlatModel R E) :=
  (exists_kFlat_representative R E).choose_spec.1

/-- The chosen representative of an object is isomorphic to it in `D(R)`. -/
def kFlatModelIso : DerivedCategory.Q.obj (kFlatModel R E) ≅ E :=
  (exists_kFlat_representative R E).choose_spec.2.some

end DCAG.SheafOfModules

end
