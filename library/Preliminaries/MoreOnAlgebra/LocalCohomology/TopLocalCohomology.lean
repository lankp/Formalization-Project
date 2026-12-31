/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/LocalCohomology/TopLocalCohomology.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names, proofs, docstrings.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DualizingComplexes.Normalized
public import Preliminaries.CohomologyOfSheaves.Locality.CohomologyVanishesLocally
public import Preliminaries.CommutativeAlgebra.CompleteIntersection.FieldGlobalToRingMap
public import Preliminaries.CommutativeAlgebra.KrullDimension.Module
public import Preliminaries.CommutativeAlgebra.Length.Finiteness
public import Preliminaries.DerivedCategories.DerivedCategory.ProjectiveCorepresents
public import Preliminaries.MoreOnAlgebra.AscentAlongRegularRingHom
public import Preliminaries.MoreOnAlgebra.Catenary.Formal
public import Preliminaries.MoreOnAlgebra.Dualizing.CoextendRestrictComparison.HomologyExt
public import Preliminaries.MoreOnAlgebra.Dualizing.ExtRegularElement
public import Preliminaries.MoreOnAlgebra.Dualizing.LocalCohomology.LocalDualityExt
public import Preliminaries.MoreOnAlgebra.Dualizing.UpperShriek.Defs
public import Preliminaries.MoreOnAlgebra.ExtendScalars.DerivedHomology
public import Preliminaries.MoreOnAlgebra.Module.InjectiveHull.DirectSum
public import Preliminaries.MoreOnAlgebra.Module.InjectiveHull.Existence
public import Preliminaries.MoreOnAlgebra.Module.InjectiveHull.Indecomposable
public import Preliminaries.MoreOnAlgebra.Tor.DerivedExtensionScalarsTor
public import Preliminaries.SitesAndSheaves.GlobalSections.ModuleCohomologyComparisonDef

/-!
# Extensions of the ring and normalized dualizing complexes

Let `A` be a commutative ring and `K` an object of `D(A)`. Then `Ext^i_A(A, K) = Hⁱ(K)`. For a
Noetherian local ring, the notion of a normalized dualizing complex does not depend on the universe
in which the residue field is taken.

## Main definitions

* `DCAG.LocalCohomology.extSingleRegularLinearEquivHomology`: the linear isomorphism of
  `Ext^i_A(A, K)` with `Hⁱ(K)`.

## Main results

* `DCAG.LocalCohomology.isNormalizedDualizingComplex_of_ulift_zero`: the change of the universe.

## References

* [Stacks Project, Tag 0A7V](https://stacks.math.columbia.edu/tag/0A7V)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

attribute [local instance] HasDerivedCategory.standard

universe u

namespace DCAG.LocalCohomology

/-- The module `Ext^i_A(A, K)` is `Hⁱ(K)`. -/
def extSingleRegularLinearEquivHomology (A : Type u) [CommRing A]
    (K : DerivedCategory (ModuleCat.{u} A)) (i : ℤ) :
    DerivedCategory.Ext
        ((DerivedCategory.singleFunctor (ModuleCat.{u} A) 0).obj (ModuleCat.of A A)) K i ≃ₗ[A]
      (DerivedCategory.homologyFunctor (ModuleCat.{u} A) i).obj K :=
  letI : Projective (ModuleCat.of A A) :=
    ModuleCat.projective_of_free (Module.Free.chooseBasis A A)
  (Dualizing.extFromSingleEquiv A i (ModuleCat.of A A) K).symm.trans
    (((DerivedCategory.homologyFromSingleLinearEquiv (ModuleCat.of A A) K i A).trans
      ModuleCat.homLinearEquiv).trans (LinearMap.ringLmapEquivSelf A A _))

/-- A normalized dualizing complex is one for the residue field lifted to the universe `u`. -/
theorem isNormalizedDualizingComplex_of_ulift_zero {A : Type u} [CommRing A]
    [IsNoetherianRing A] [IsLocalRing A] {ω : DerivedCategory (ModuleCat.{u} A)}
    (h : Dualizing.IsNormalizedDualizingComplex.{u, 0} ω) :
    Dualizing.IsNormalizedDualizingComplex.{u, u} ω :=
  ⟨h.1, h.2.map fun e ↦ e.trans
    ((DerivedCategory.singleFunctor (ModuleCat.{u} (IsLocalRing.ResidueField A)) 0).mapIso
      (LinearEquiv.toModuleIso
        (ULift.moduleEquiv.trans ULift.moduleEquiv.symm)))⟩

end DCAG.LocalCohomology
