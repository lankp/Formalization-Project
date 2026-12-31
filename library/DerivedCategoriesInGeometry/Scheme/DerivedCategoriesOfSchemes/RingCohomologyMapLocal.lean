/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/BaseChange/TorIndependence/RingCohomologyMapLocal.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to what this library needs,
and revised to its conventions.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.RingCohomologyMapConstruction
public import DerivedCategoriesInGeometry.Scheme.DualizingComplexes.DerivedHomDuality.Duality
public import Mathlib
public import Preliminaries.CohomologyOnSites.ModulesOnACategory.QuasiCoherenceOnAChaoticSite
public import Preliminaries.CohomologyOnSites.ModulesOnACategory.QuasiCoherentObjects
public import Preliminaries.CommutativeAlgebra.AdicCompletion.EvalFactorPow
public import Preliminaries.CommutativeAlgebra.Etale.Basic.FirstProperties
public import Preliminaries.CommutativeAlgebra.Module.LocallyFree.FiniteProjective
public import Preliminaries.CommutativeAlgebra.Module.Projective.Lifting
public import Preliminaries.CommutativeAlgebra.Nakayama
public import Preliminaries.CommutativeAlgebra.TensorProduct.IsBaseChangeSpan
public import Preliminaries.DerivedCategories.CompactObjects.CompactGenerators
public import Preliminaries.DerivedCategories.DerivedCategory.MapDerivedCategoryHomologyFactorsh
public import Preliminaries.DerivedCategories.ShortComplex.MapHomologyComp
public import Preliminaries.ModulesOnSites.ExtendScalarsAlongSurjection
public import Preliminaries.ModulesOnSites.Topologies.QuasicoherentCokernels
public import Preliminaries.MoreOnAlgebra.ComparisonMate
public import Preliminaries.MoreOnAlgebra.HomComplex.RHom.HomModuleBaseChange
public import Preliminaries.MoreOnAlgebra.LiftAcyclicComplex
public import Preliminaries.MoreOnAlgebra.Perfect.BaseChange
public import Preliminaries.MoreOnAlgebra.Perfect.MinimalRepresentative
public import Preliminaries.MoreOnAlgebra.Projective.StablyFreeLift
public import Preliminaries.MoreOnAlgebra.PseudoCoherent.Ext
public import Preliminaries.MoreOnAlgebra.RelativelyPerfect.BaseChange
public import Preliminaries.MoreOnAlgebra.Tor.DerivedChangeOfRingsAdjunction
public import Preliminaries.MoreOnAlgebra.Tor.DerivedExtensionScalarsTotalComp
public import Preliminaries.MoreOnAlgebra.Tor.Independence
public import Preliminaries.MoreOnAlgebra.TorAmplitude.Composition
public import Preliminaries.MoreOnAlgebra.ZariskiPair

/-!
# The comparison map of derived extensions of scalars

Let `R → A`, `R → R'`, `A → A'`, `R' → A'` be a commutative square of commutative rings.  For `K`
in `D(A)` there is a natural map `K ⊗ᴸ_R R' ⟶ K ⊗ᴸ_A A'`, [Stacks, Tag 065Z].

## Main definitions

* `RingTheory.TorIndependence.ringHomSquareComparison`: this map.
* `RingTheory.TorIndependence.totalDerivedExtensionScalarsAdjunction`: derived extension of scalars
  is left adjoint to restriction of scalars, [Stacks, Tag 0GMT].

## References

* [Stacks Project, Tag 065Z](https://stacks.math.columbia.edu/tag/065Z)
* [Stacks Project, Tag 0GMT](https://stacks.math.columbia.edu/tag/0GMT)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits
open scoped TensorProduct
open scoped ChangeOfRings

universe u

namespace RingTheory.TorIndependence

attribute [local instance] HasDerivedCategory.standard

section Paste

variable {R A R' P A' : Type u} [CommRing R] [CommRing A] [CommRing R'] [CommRing P]
  [CommRing A']

/-- The map `K ⊗ᴸ_R R' ⟶ K ⊗ᴸ_A A'` of [Stacks, Tag 065Z] for a commutative square of ring maps,
natural in `K`. -/
abbrev ringHomSquareComparison (f : R →+* A) (g : R →+* R') (h : A →+* A') (i : R' →+* A')
    (sq : h.comp f = i.comp g) :
    (ModuleCat.restrictScalars f).mapDerivedCategory ⋙
        (CochainComplex.DerivedExtensionScalars.totalDerivedExtensionScalars.{u, u, u} g).functor ⟶
      (CochainComplex.DerivedExtensionScalars.totalDerivedExtensionScalars.{u, u, u} h).functor ⋙
        (ModuleCat.restrictScalars i).mapDerivedCategory :=
  (@derivedBaseChangeComparison.{u, u, u, u, u, u + 1, u + 1, u + 1, u + 1}
    R A R' A' _ _ _ _ _ _ _ _ f g h i sq
    (CochainComplex.DerivedExtensionScalars.totalDerivedExtensionScalars.{u, u, u} g).functor
    (CochainComplex.DerivedExtensionScalars.totalDerivedExtensionScalars.{u, u, u} h).functor
    (CochainComplex.DerivedExtensionScalars.totalDerivedExtensionScalars.{u, u, u} g).comparison
    (CochainComplex.DerivedExtensionScalars.totalDerivedExtensionScalars.{u, u, u} h).comparison
    (CochainComplex.DerivedExtensionScalars.totalDerivedExtensionScalars.{u, u, u} g).isLeftDerived
    (CochainComplex.DerivedExtensionScalars.totalDerivedExtensionScalars.{u, u, u}
      h).isLeftDerived).2.1

/-- Derived extension of scalars is left adjoint to restriction of scalars ([Stacks, Tag 0GMT]). -/
abbrev totalDerivedExtensionScalarsAdjunction (f : A →+* P) :
    (CochainComplex.DerivedExtensionScalars.totalDerivedExtensionScalars.{u, u, u} f).functor ⊣
      (ModuleCat.restrictScalars.{u} f).mapDerivedCategory :=
  @CochainComplex.DerivedExtensionScalars.derivedExtensionScalarsAdjunction.{u, u, u} A P _ _ f
    _ _ (CochainComplex.DerivedExtensionScalars.totalDerivedExtensionScalars.{u, u, u} f).functor
    (CochainComplex.DerivedExtensionScalars.totalDerivedExtensionScalars.{u, u, u} f).comparison
    (CochainComplex.DerivedExtensionScalars.totalDerivedExtensionScalars.{u, u, u} f).isLeftDerived

end Paste

end RingTheory.TorIndependence

end
