/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/Cohomology/InternalHom/PseudoCoherentHomComparison.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.CohomologyOnSites.InternalHom.DerivedCurryingSourceNaturality
public import Preliminaries.CohomologyOnSites.InternalHom.DerivedCurryingInternalHomNaturality
public import Preliminaries.CohomologyOnSites.InternalHom.DerivedCurryTargetNaturality
public import Preliminaries.CohomologyOnSites.InternalHom.DerivedSectionsTargetNaturality
public import Preliminaries.Categories.Monoidal.Rigid
public import Preliminaries.CohomologyOnSites.InternalHom.DerivedCurrySourceNaturality
public import Preliminaries.CohomologyOnSites.Monoidal.InterfaceDerivedTensorComparison
public import Preliminaries.CohomologyOnSites.Perfect.DualityPairing
public import Preliminaries.CohomologyOfSheaves.DerivedPushforward.InternalHomPullbackLocality
public import Preliminaries.CohomologyOfSheaves.DerivedPushforward.InternalHomEquivalenceTransport
public import Preliminaries.Categories.Monoidal.InternalHomOfDualizable
public import Preliminaries.MoreOnAlgebra.DerivedCategory.Monoidal.KFlatExactPairing
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Limits
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.PushforwardContinuous
public import Preliminaries.ModulesOnSites.Sheaf.CoproductSheafification
public import Preliminaries.ModulesOnSites.Sheaf.SheafifiedDirectSum
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Products
public import Mathlib.CategoryTheory.Sites.LeftExact
public import Mathlib.CategoryTheory.Sites.LocallyBijective
public import Mathlib.Topology.LocallyFinite
public import Mathlib.Topology.Sets.OpenCover
public import Mathlib.Topology.Sheaves.Abelian
public import Mathlib.Topology.Sheaves.Functors
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.LeftDualLocalDualBasis
public import Preliminaries.ModulesOnSites.Sheaf.MonoidalStrictColimits
public import Mathlib.CategoryTheory.Monoidal.Rigid.OfEquivalence
public import Mathlib.Algebra.Homology.Monoidal
public import Mathlib.CategoryTheory.Monoidal.Rigid.Basic
public import Mathlib.CategoryTheory.GradedObject.Monoidal
public import Mathlib.CategoryTheory.Monoidal.Preadditive
public import Preliminaries.DerivedCategories.KoszulSymmetric
public import Mathlib.CategoryTheory.Functor.ReflectsIso.Jointly
public import Preliminaries.MoreOnAlgebra.MapHomologicalComplexMonoidal
public import Preliminaries.DerivedCategories.InternalHomComplex
public import Preliminaries.ModulesOnSites.Sheaf.TensorAssociatorSections
public import Preliminaries.ModulesOnSites.Sheaf.SliceRestrictionMonoidal
public import Preliminaries.CohomologyOnSites.Slice.RestrictionOfComplexes
public import Preliminaries.CohomologyOnSites.StrictlyPerfect.FlatFinitelyPresentedSummands
public import Preliminaries.CohomologyOnSites.Monoidal.DerivedCategory
public import Preliminaries.CohomologyOnSites.KFlat.BoundedAboveFlatComplexes
public import Preliminaries.CohomologyOnSites.StrictlyPerfect.FlatnessOfFiniteFreeSummands
public import Preliminaries.ModulesOnSites.OverFunctorFree
public import Preliminaries.ModulesOnSites.Sheaf.MonoidalStrictSheafTensorAgree
public import Preliminaries.CohomologyOnSites.KFlat.StrictlyPerfectIsKFlat
public import Preliminaries.ModulesOnSites.Sheaf.LocalOnCover.Quasicoherence
public import Preliminaries.Categories.Monoidal.RigidJointlyFaithful
public import Preliminaries.CohomologyOfSheaves.DerivedPushforward.InternalHomPullbackPseudoCoherent
public import Preliminaries.MoreOnAlgebra.DerivedCategory.MapHomologyIso
import Preliminaries.Tags.EgaSgaAttribute

/-!
# The comparison of a monoidal t-exact functor at a pseudo-coherent approximation

Let `Ψ : D(O_X) ⥤ D(O_Y)` be a monoidal triangulated functor between derived categories of
ringed sites which preserves the bounds `D^{≤ n}`, `D^{≥ n}` and invertibility on each
cohomology sheaf — the derived functor of an exact monoidal functor, for instance. This file
proves the two steps of the proof of Stacks 08JP, case (1), that happen on one open:

* **the base case**: the comparison `Ψ RSheafHom(Q P, M) ⟶ RSheafHom(Ψ Q P, Ψ M)` is an
  isomorphism for a strictly perfect complex `P`, which is dualizable in `D(O_X)`
  (`DCAG.SheafOfModules.Strict.exactPairingQStrictlyPerfect`) — Lemma A;
* **the truncation estimate**: if `α : P ⟶ E` is invertible on cohomology in degrees `> m` and
  surjective in degree `m`, and `M` is bounded below by `a`, the comparison at `(Q E, M)` is
  invertible on cohomology in every degree `j < a - m`. This is the argument of the ringed-space
  clause (2) of Stacks 0GM7 (`isIso_homologyMap_derivedPullbackSheafHomMap_of_distTriang`), with
  the derived pullback along a flat morphism replaced by `Ψ`.

## Main results

* `CategoryTheory.Functor.isGE_mapDerivedCategory_obj`,
  `CategoryTheory.Functor.isLE_mapDerivedCategory_obj`,
  `CategoryTheory.Functor.isIso_homologyMap_mapDerivedCategory_map`: an exact functor is t-exact
  on derived categories.

## References

* [Stacks Project, Tag 08JP](https://stacks.math.columbia.edu/tag/08JP)
* [Stacks Project, Tag 0GM7](https://stacks.math.columbia.edu/tag/0GM7)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory Opposite
open CategoryTheory.Pretriangulated
open DCAG.Cohomology.DerivedInternalHomPullback

universe u

namespace CategoryTheory.Functor

variable {C D : Type*} [Category C] [Category D] [Abelian C] [Abelian D]
  [HasDerivedCategory C] [HasDerivedCategory D]
  (F : C ⥤ D) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]

/-- An exact functor preserves vanishing of cohomology in a degree. -/
@[sga "6 I 2.13" "special case"]
theorem isZero_homology_mapDerivedCategory_obj (K : DerivedCategory C) (j : ℤ)
    (hK : IsZero ((DerivedCategory.homologyFunctor C j).obj K)) :
    IsZero ((DerivedCategory.homologyFunctor D j).obj (F.mapDerivedCategory.obj K)) :=
  (Functor.map_isZero F hK).of_iso
    ((DCAG.DerivedCategoryHomology.mapDerivedCategoryHomologyIso F j).app K)

/-- An exact functor preserves lower bounds of cohomology. -/
theorem isGE_mapDerivedCategory_obj (K : DerivedCategory C) (n : ℤ) (hK : K.IsGE n) :
    (F.mapDerivedCategory.obj K).IsGE n := by
  rw [DerivedCategory.isGE_iff] at hK ⊢
  exact fun i hi => isZero_homology_mapDerivedCategory_obj F K i (hK i hi)

/-- An exact functor preserves upper bounds of cohomology. -/
@[sga "6 I 2.13" "special case"]
theorem isLE_mapDerivedCategory_obj (K : DerivedCategory C) (n : ℤ) (hK : K.IsLE n) :
    (F.mapDerivedCategory.obj K).IsLE n := by
  rw [DerivedCategory.isLE_iff] at hK ⊢
  exact fun i hi => isZero_homology_mapDerivedCategory_obj F K i (hK i hi)

end CategoryTheory.Functor

end
