/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Topology/Sheaves/Cohomology/PerfectComplexes/TensorProduct.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Preliminaries.Categories.Functor.NatIsoMonoEpi
public import Preliminaries.CohomologyOfSheaves.DerivedPullback.RestrictionToAnOpen
public import Preliminaries.CohomologyOfSheaves.KFlatAndDerivedPullback.PullbackOfApproximations
public import Preliminaries.CohomologyOfSheaves.KFlatAndDerivedPullback.PullbackOfQuasiIsomorphisms
public import Preliminaries.CohomologyOfSheaves.KFlatAndDerivedPullback.StrictlyPerfectIsKFlat
public import Preliminaries.CohomologyOfSheaves.PerfectComplexes.LocalCriterion
public import Preliminaries.CohomologyOfSheaves.PerfectComplexes.MappingCone
public import Preliminaries.CohomologyOfSheaves.PerfectComplexes.NestedRestriction
public import Preliminaries.CohomologyOfSheaves.PseudoCoherence.Basic
public import Preliminaries.CohomologyOfSheaves.PseudoCoherence.Representatives
public import Preliminaries.CohomologyOfSheaves.StrictlyPerfect.LocalRepresentation
public import Preliminaries.CohomologyOfSheaves.StrictlyPerfect.TensorProduct
public import Preliminaries.CohomologyOfSheaves.StrictlyPerfectRestriction.PullbackOnRingedSpaces
public import Preliminaries.CohomologyOnSites.DerivedTensor.ExistenceOnARingedSite
public import Preliminaries.CohomologyOnSites.Monoidal.ComplexesOfModules
public import Preliminaries.DerivedCategories.DerivedCategory.RightDerivedFunctorInjective.AcyclicResolutions
public import Preliminaries.DerivedCategories.DerivedCategory.TriangleApproximation
public import Preliminaries.ModulesOnSites.RingedSpace.RestrictTransitive
public import Preliminaries.SheavesOnSpaces.RingedSpace.ModuleFunctors
import Preliminaries.HomologicalAlgebra.Homology.QuasiIso
import Preliminaries.MoreOnAlgebra.HomotopyCategoryFiveLemma

/-!
# The derived tensor product of perfect objects is perfect

Locally both factors receive quasi-isomorphisms from strictly perfect complexes, whose tensor
product is strictly perfect. If one factor is K-flat, the tensor product of the quasi-isomorphisms
is one.

## Main results

* `AlgebraicGeometry.RingedSpace.isPerfectComplex_tensorComplex`: the total tensor complex of two
  perfect complexes, the second of them K-flat, is perfect.
* `AlgebraicGeometry.RingedSpace.isPerfect_derivedTensorProduct`,
  `AlgebraicGeometry.RingedSpace.isPerfect_canonicalDerivedTensorProduct`: the derived tensor
  product of two perfect objects of `D(𝒪_X)` is perfect.

## References

* [Stacks Project, Tag 06YC](https://stacks.math.columbia.edu/tag/06YC)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace
open AlgebraicGeometry.RingedSpace.KFlatDerivedPullback
open StrictlyPerfect

namespace AlgebraicGeometry.RingedSpace

universe d u

/-! ### The total tensor complex of two perfect complexes -/

/-- The total tensor complex of two perfect complexes, the second of them K-flat, is perfect. -/
theorem isPerfectComplex_tensorComplex {X : RingedSpace.{u, u}}
    {A B : CochainComplex (KFlatDerivedPullback.Modules X) ℤ} (hA : IsPerfectComplex A)
    (hB : IsPerfectComplex B) (hB' : KFlat X B) :
    IsPerfectComplex (((DCAG.SheafOfModules.Tensor.tensorComplex X.sheaf).obj A).obj B) := by
  refine isPerfectComplex_of_forall_exists fun x ↦ ?_
  obtain ⟨U₁, hx₁, P₁, hP₁, p₁, hp₁⟩ := hA.exists_local x
  obtain ⟨U₂, hx₂, Q₁, hQ₁, q₁, hq₁⟩ := hB.exists_local x
  obtain ⟨P, hP, p, hp⟩ := exists_restricted_quasiIso (inf_le_left : U₁ ⊓ U₂ ≤ U₁) A P₁ hP₁ p₁ hp₁
  obtain ⟨Q, hQ, q, hq⟩ := exists_restricted_quasiIso (inf_le_right : U₁ ⊓ U₂ ≤ U₂) B Q₁ hQ₁ q₁ hq₁
  have hBW : KFlat (X.restrict (U₁ ⊓ U₂).isOpenEmbedding) (restrictComplex B (U₁ ⊓ U₂)) :=
    kFlat_restrictComplex _ B hB'
  have hq' := CochainComplex.KFlatBifunctor.quasiIso_of_kFlatLeft
    (DCAG.SheafOfModules.Tensor.sheafTensor (X.restrict (U₁ ⊓ U₂).isOpenEmbedding).sheaf) P
    (DCAG.DerivedTensor.RingedSite.kFlatLeft_of_kFlat _ (kFlat_of_isStrictlyPerfect P hP)) q hq
  have hp' := CochainComplex.KFlatBifunctor.quasiIso_of_kFlat
    (DCAG.SheafOfModules.Tensor.sheafTensor (X.restrict (U₁ ⊓ U₂).isOpenEmbedding).sheaf) _ hBW
    p hp
  refine ⟨U₁ ⊓ U₂, ⟨hx₁, hx₂⟩, _, isStrictlyPerfect_tensorComplex _ P Q hP hQ,
    ((DCAG.SheafOfModules.Tensor.tensorComplex
        (X.restrict (U₁ ⊓ U₂).isOpenEmbedding).sheaf).obj P).map q ≫
      ((DCAG.SheafOfModules.Tensor.tensorComplex
        (X.restrict (U₁ ⊓ U₂).isOpenEmbedding).sheaf).map p).app _ ≫
      (DCAG.Cohomology.RestrictionTensor.restrictComplexTensorIso X (U₁ ⊓ U₂) A B).inv, ?_⟩
  exact (quasiIso_iff_isIso_homologyMap _).2 fun j ↦ isIso_homologyMap_comp _ _ j
    ((quasiIso_iff_isIso_homologyMap _).1 hq' j) (isIso_homologyMap_comp _ _ j
      ((quasiIso_iff_isIso_homologyMap _).1 hp' j) (isIso_homologyMap_of_iso
        (DCAG.Cohomology.RestrictionTensor.restrictComplexTensorIso X (U₁ ⊓ U₂) A B).symm j))

/-! ### The derived tensor product of perfect objects -/

section Main

variable (X : RingedSpace.{u, u})
  [HasDerivedCategory.{d} (DCAG.DerivedTensor.RingedSite.Modules X.sheaf)]

/-- A derived category of modules over `X.sheaf` is one for `StrictlyPerfect.OXMod X`. The two
categories agree only by unfolding. The priority is low, so that another choice on
`StrictlyPerfect.OXMod X` is preferred. -/
instance (priority := low) hasDerivedCategoryOXMod : HasDerivedCategory.{d} (OXMod.{u, u} X) :=
  inferInstanceAs (HasDerivedCategory.{d} (DCAG.DerivedTensor.RingedSite.Modules X.sheaf))

/-- The derived tensor product of two perfect objects of `D(𝒪_X)` is perfect. See also
[SGA 6, Expose I, 4.19]. -/
@[stacks 09J5, sga "6 0 4.2" "more general"]
theorem isPerfect_derivedTensorProduct
    (T : DCAG.DerivedTensor.RingedSite.DerivedTensorProduct X.sheaf)
    (K L : DerivedCategory (OXMod.{u, u} X)) (hK : IsPerfect K) (hL : IsPerfect L) :
    IsPerfect ((T.tensor.obj K).obj L) := by
  obtain ⟨E, hE, ⟨eK⟩⟩ := hK
  obtain ⟨F, hF, ⟨eL⟩⟩ := hL
  obtain ⟨B, q, hB, -, hq, -⟩ := exists_kFlatResolution X F
  have eG : (DerivedCategory.Q (C := OXMod.{u, u} X)).obj
      (((DCAG.SheafOfModules.Tensor.tensorComplex X.sheaf).obj E).obj B) ≅
      (T.tensor.obj K).obj L :=
    (T.comparisonRight E B hB).symm ≪≫ (T.tensor.mapIso eK).app _ ≪≫
      (T.tensor.obj K).mapIso (_root_.CochainComplex.derivedIsoOfQuasiIso q hq ≪≫ eL)
  exact ⟨_, isPerfectComplex_tensorComplex hE ((isPerfectComplex_iff_of_quasiIso q hq).2 hF) hB,
    ⟨eG⟩⟩

/-- The canonical derived tensor product of two perfect objects of `D(𝒪_X)` is perfect. -/
theorem isPerfect_canonicalDerivedTensorProduct
    (K L : DerivedCategory (OXMod.{u, u} X)) (hK : IsPerfect K) (hL : IsPerfect L) :
    IsPerfect
      (((DCAG.DerivedTensor.RingedSite.canonicalDerivedTensorProduct
        X.sheaf).tensor.obj K).obj L) :=
  isPerfect_derivedTensorProduct X _ K L hK hL

end Main

end AlgebraicGeometry.RingedSpace

end
