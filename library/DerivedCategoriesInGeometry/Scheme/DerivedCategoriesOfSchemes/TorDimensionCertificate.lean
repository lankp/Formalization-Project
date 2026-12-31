/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Perfect/TorDimensionCertificate.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to what this library needs;
names, docstrings and proofs.
-/
module

public import Mathlib.Algebra.Homology.DerivedCategory.Fractions
public import Mathlib.CategoryTheory.Functor.Derived.PointwiseLeftDerived
public import Preliminaries.Categories.Functor.NatIsoMonoEpi
public import Preliminaries.CohomologyOfSheaves.Perfect.TorDimension
public import Preliminaries.CohomologyOfSheaves.PseudoCoherence.Basic
public import Preliminaries.CohomologyOfSheaves.PseudoCoherence.HomologyMap
public import Preliminaries.CohomologyOfSheaves.PseudoCoherence.Representatives
public import Preliminaries.CohomologyOfSheaves.StrictlyPerfect.LocalLifting
public import Preliminaries.CohomologyOfSheaves.StrictlyPerfect.LocalLiftingOverASlice
public import Preliminaries.CohomologyOfSheaves.StrictlyPerfect.LocalNullHomotopy
public import Preliminaries.CohomologyOfSheaves.StrictlyPerfect.LocalRepresentation
public import Preliminaries.CohomologyOfSheaves.StrictlyPerfect.Truncation
public import Preliminaries.DerivedCategories.StrictlyPerfectApproximation
public import Preliminaries.ModulesOnSites.OverFunctorFree
public import Preliminaries.ModulesOnSites.RingedSpace.RestrictTransitive
public import Preliminaries.SheavesOfModules.ClosedImmersion.DerivedPushforwardComparison
public import SchemeTheory.MorphismsOfSchemes.Support.FiniteType

/-!
# Tor amplitude depends only on the underived tensor product

A total left derived functor is unique up to isomorphism. So Tor amplitude and finite Tor dimension,
defined by a tensor product and its derived functor, depend only on the tensor product.

## Main results

* `AlgebraicGeometry.RingedSpace.CertifiedDerivedSheafTensoring.hasTorAmplitudeIn_congr`
* `AlgebraicGeometry.RingedSpace.CertifiedDerivedSheafTensoring.hasFiniteTorDimension_congr`
* `AlgebraicGeometry.RingedSpace.locallyHasFiniteTorDimension_congr`

## References

* [Stacks Project, Tag 08CG](https://stacks.math.columbia.edu/tag/08CG)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace StrictlyPerfect

universe d d' u

namespace AlgebraicGeometry.RingedSpace

section Congr

variable {X : RingedSpace.{u, u}} [HasDerivedCategory.{d} (OXMod.{u, u} X)]

namespace CertifiedDerivedSheafTensoring

/-- Two total left derived functors of one functor have zero cohomology in the same degrees. -/
public theorem isZero_homology_iff_of_isLeftDerived
    {G : CochainComplex (OXMod.{u, u} X) ℤ ⥤ DerivedCategory (OXMod.{u, u} X)}
    (LF₁ LF₂ : DerivedCategory (OXMod.{u, u} X) ⥤ DerivedCategory (OXMod.{u, u} X))
    (α₁ : DerivedCategory.Q ⋙ LF₁ ⟶ G) (α₂ : DerivedCategory.Q ⋙ LF₂ ⟶ G)
    [LF₁.IsLeftDerivedFunctor α₁
      (HomologicalComplex.quasiIso (OXMod.{u, u} X) (ComplexShape.up ℤ))]
    [LF₂.IsLeftDerivedFunctor α₂
      (HomologicalComplex.quasiIso (OXMod.{u, u} X) (ComplexShape.up ℤ))]
    (E : DerivedCategory (OXMod.{u, u} X)) (i : ℤ) :
    IsZero ((DerivedCategory.homologyFunctor (OXMod.{u, u} X) i).obj (LF₁.obj E)) ↔
      IsZero ((DerivedCategory.homologyFunctor (OXMod.{u, u} X) i).obj (LF₂.obj E)) := by
  have e : LF₁ ≅ LF₂ :=
    Functor.leftDerivedUnique LF₂ LF₁ α₁ α₂
      (HomologicalComplex.quasiIso (OXMod.{u, u} X) (ComplexShape.up ℤ))
  exact ⟨fun h ↦ h.of_iso
      ((DerivedCategory.homologyFunctor (OXMod.{u, u} X) i).mapIso (e.app E).symm),
    fun h ↦ h.of_iso
      ((DerivedCategory.homologyFunctor (OXMod.{u, u} X) i).mapIso (e.app E))⟩

/-- Tor amplitude depends only on the underived tensor product. -/
public theorem hasTorAmplitudeIn_congr (D₁ D₂ : CertifiedDerivedSheafTensoring.{d, u} X)
    (h : D₁.tensor = D₂.tensor) (E : DerivedCategory (OXMod.{u, u} X)) (a b : ℤ) :
    D₁.HasTorAmplitudeIn E a b ↔ D₂.HasTorAmplitudeIn E a b := by
  obtain ⟨t₁, add₁, dt₁, c₁, il₁⟩ := D₁
  obtain ⟨t₂, add₂, dt₂, c₂, il₂⟩ := D₂
  dsimp only at h
  subst h
  refine forall_congr' fun F ↦ forall_congr' fun i ↦ imp_congr_right fun _ ↦ ?_
  let _ := add₁ F
  exact isZero_homology_iff_of_isLeftDerived
    (dt₁.flip.obj ((DerivedCategory.singleFunctor (OXMod.{u, u} X) 0).obj F))
    (dt₂.flip.obj ((DerivedCategory.singleFunctor (OXMod.{u, u} X) 0).obj F))
    (c₁ F) (c₂ F) E i

/-- Finite Tor dimension depends only on the underived tensor product. -/
public theorem hasFiniteTorDimension_congr (D₁ D₂ : CertifiedDerivedSheafTensoring.{d, u} X)
    (h : D₁.tensor = D₂.tensor) (E : DerivedCategory (OXMod.{u, u} X)) :
    D₁.HasFiniteTorDimension E ↔ D₂.HasFiniteTorDimension E :=
  exists_congr fun a ↦ exists_congr fun b ↦ hasTorAmplitudeIn_congr D₁ D₂ h E a b

end CertifiedDerivedSheafTensoring

end Congr

section CongrLocal

variable (X : RingedSpace.{u, u}) [HasDerivedCategory.{d} (OXMod.{u, u} X)]
  [∀ U : Opens X.carrier,
    HasDerivedCategory.{d'} (OXMod.{u, u} (X.restrict U.isOpenEmbedding))]

/-- Locally finite Tor dimension depends only on the underived tensor products on the open
subspaces. -/
public theorem locallyHasFiniteTorDimension_congr
    (D₁ D₂ : ∀ U : Opens X.carrier,
      CertifiedDerivedSheafTensoring.{d', u} (X.restrict U.isOpenEmbedding))
    (h : ∀ U : Opens X.carrier, (D₁ U).tensor = (D₂ U).tensor)
    (E : DerivedCategory (OXMod.{u, u} X)) :
    LocallyHasFiniteTorDimension X D₁ E ↔ LocallyHasFiniteTorDimension X D₂ E :=
  exists_congr fun _ ↦ exists_congr fun U ↦ and_congr_right fun _ ↦
    forall_congr' fun i ↦
      CertifiedDerivedSheafTensoring.hasFiniteTorDimension_congr (D₁ (U i)) (D₂ (U i)) (h (U i))
        ((derivedRestrictModules X (U i)).obj E)

end CongrLocal

end AlgebraicGeometry.RingedSpace

end
