/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import SchemeTheory.ConstructionsOfSchemes.Constructions.ProjectiveSpaceCoordinates
public import Preliminaries.MoreOnAlgebra.ExtensionSquareMateUnit
public import Preliminaries.CommutativeAlgebra.AffineBlowup.ModelComparison
public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.FittingIdealChain
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.ReducedSingleton
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Affine.Support
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Supported.Basic
public import DerivedCategoriesInGeometry.Scheme.WeakApproximability.SupportedWeakApproximability

/-!
# The derived category with supports of an affine algebraic space

Let `h_U = yoneda.obj U` be the algebraic space represented by an object `U` of the big fppf site
over `S` whose underlying scheme is affine, `R` its ring of functions, and `I ⊆ R` a finitely
generated ideal.  The category `D_{qc,V(I)}(h_U)` of the objects of `D_qc(h_U)` supported on `V(I)`,
`DCAG.AlgebraicSpace.DqcSupported (space U) (zeroLocusPoints U I)`, is equivalent to the
full subcategory `D_{V(I)}(R)` of `D(R)`.  This carries the affine base case of [LP26, Corollary
1.2] (`cor:weak_approx_spaces`) from modules to algebraic spaces.

## Main definitions

* `DCAG.AlgebraicSpace.Affine.supportedComparison`: the functor
  `D_{V(I)}(R) ⥤ D_{qc,V(I)}(h_U)` induced by `Φ : D(R) ⥤ D(𝒪_{h_U})`.

## Main results

* `DCAG.AlgebraicSpace.Affine.dqcSupported_eq_map`: `D_{qc,V(I)}(h_U)` is the essential
  image of `D_{V(I)}(R)` under `Φ`.
* `DCAG.AlgebraicSpace.Affine.instIsTriangulatedDqcSupported`: `D_{qc,T}(h_U)` is a
  triangulated subcategory of `D(𝒪_{h_U})`, an instance.
* `DCAG.AlgebraicSpace.Affine.isEquivalence_supportedComparison`: the comparison functor is
  an equivalence.

## Implementation notes

The AxiomMath theorems used are Stacks 06Z0 for `h_U`
(`AlgebraicGeometry.Space.preservesFiniteLimits_representedAffineAssociated`,
`isQuasicoherentOnSite_representedAffineAssociated_obj`,
`isEquivalence_representedAffineDerivedAssociatedQcoh`) and Stacks 04KA, 07TY
(`mem_supportOfSheaf_representedAssociatedModule_iff`).

## References

* [LP26] Corollary 1.2.
* [Stacks Project](https://stacks.math.columbia.edu), Tags 04KA, 06Z0, 07TY.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space

namespace DCAG.AlgebraicSpace.Affine

universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance] pointTopology

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

section

variable {X : AlgebraicSpaces B S hS}

/-- Being supported on `T` is invariant under isomorphism. -/
theorem cohomologySupportedOn_of_iso {T : Set (points B S hS X.1)} {E F : D B S hS X}
    (e : E ≅ F) (hE : Space.CohomologySupportedOn.{u, u} B S hS X.1 X.2 T E) :
    Space.CohomologySupportedOn.{u, u} B S hS X.1 X.2 T F := fun n ↦ by
  rw [← supportOfSheaf_eq_of_iso
    ((DerivedCategory.homologyFunctor (Space.Modules.{u, u} B S hS X.1 X.2) n).mapIso e)]
  exact hE n

end

section Main

variable (U : BigFppfOver B S hS) [IsAffine ((BigFppfOver.toScheme B S hS).obj U)]
  [PreservesFiniteLimits (associated U)]

/-- `Φ`, as a functor `D(R) ⥤ D_qc(h_U)` (AxiomMath's `representedAffineDerivedAssociatedQcoh`,
by its body). -/
def derivedAssociatedQcoh :
    DerivedCategory (ModuleCat.{u} Γ((BigFppfOver.toScheme B S hS).obj U, ⊤)) ⥤
      (Dqc (space U)).FullSubcategory :=
  (Dqc (space U)).lift (derivedAssociated U) (dqc_derivedAssociated U)

/-- The functor `D(R) ⥤ D_qc(h_U)` followed by the inclusion is `Φ : D(R) ⥤ D(𝒪_{h_U})`. -/
def derivedAssociatedQcohCompιIso :
    derivedAssociatedQcoh U ⋙ (Dqc (space U)).ι ≅ derivedAssociated U :=
  (Dqc (space U)).liftCompιIso _ (dqc_derivedAssociated U)

/-- `D(R) ⥤ D_qc(h_U)` is an equivalence (Stacks 06Z0, AxiomMath's
`AlgebraicGeometry.Space.isEquivalence_representedAffineDerivedAssociatedQcoh`). -/
instance instIsEquivalenceDerivedAssociatedQcoh : (derivedAssociatedQcoh U).IsEquivalence :=
  AlgebraicGeometry.Space.isEquivalence_representedAffineDerivedAssociatedQcoh B S hS U

/-- `Φ : D(R) ⥤ D(𝒪_{h_U})` is fully faithful, from Stacks 06Z0
(`AlgebraicGeometry.Space.isEquivalence_representedAffineDerivedAssociatedQcoh`): it is the
equivalence `D(R) ≌ D_qc(h_U)` followed by the inclusion. -/
def fullyFaithfulDerivedAssociated
    : (derivedAssociated U).FullyFaithful :=
  ((Functor.FullyFaithful.ofFullyFaithful (derivedAssociatedQcoh U)).comp
    (Dqc (space U)).fullyFaithfulι).ofIso (derivedAssociatedQcohCompιIso U)

/-- `Φ : D(R) ⥤ D(𝒪_{h_U})` is full (Stacks 06Z0). -/
theorem full_derivedAssociated :
    (derivedAssociated U).Full :=
  (fullyFaithfulDerivedAssociated U).full

/-- `Φ : D(R) ⥤ D(𝒪_{h_U})` is faithful (Stacks 06Z0). -/
theorem faithful_derivedAssociated
    : (derivedAssociated U).Faithful :=
  (fullyFaithfulDerivedAssociated U).faithful

/-- **`D_{qc,V(I)}(h_U)` is the essential image of `D_{V(I)}(R)` under `Φ`**: from Stacks 06Z0
(every object of `D_qc(h_U)` is `Φ` of an object of `D(R)`) and the support matching
`cohomologySupportedOn_iff`. -/
theorem dqcSupported_eq_map
    (I : Ideal Γ((BigFppfOver.toScheme B S hS).obj U, ⊤)) (hI : I.FG) :
    DqcSupported (space U) (zeroLocusPoints U I) =
      (Dualizing.derivedPowerTorsionProperty
        Γ((BigFppfOver.toScheme B S hS).obj U, ⊤) I hI).map (derivedAssociated U) := by
  funext E
  apply propext
  constructor
  · rintro ⟨hE, hs⟩
    let F := derivedAssociatedQcoh U
    let e : (derivedAssociated U).obj (F.objPreimage ⟨E, hE⟩) ≅ E :=
      (derivedAssociatedQcohCompιIso U).symm.app _ ≪≫
        (Dqc (space U)).ι.mapIso (F.objObjPreimageIso ⟨E, hE⟩)
    exact ⟨F.objPreimage ⟨E, hE⟩,
      (cohomologySupportedOn_iff U I hI _).1 (cohomologySupportedOn_of_iso e.symm hs), ⟨e⟩⟩
  · rintro ⟨M, hM, ⟨e⟩⟩
    exact ⟨fun n ↦ SheafOfModules.IsQuasicoherentOnSite.of_iso
        ((DerivedCategory.homologyFunctor _ n).mapIso e) (dqc_derivedAssociated U M n),
      cohomologySupportedOn_of_iso e ((cohomologySupportedOn_iff U I hI M).2 hM)⟩

/-- `D_{qc,T}(h_U)` is a triangulated subcategory of `D(𝒪_{h_U})`: the instance
`DCAG.AlgebraicSpace.instIsTriangulatedDqcSupported` at `h_U`, where instance search does not
find it, since `h_U` is given by its two components. -/
instance instIsTriangulatedDqcSupported (T : Set (points B S hS (space U).1)) :
    (DqcSupported (space U) T).IsTriangulated :=
  AlgebraicSpace.instIsTriangulatedDqcSupported (space U) T

section Comparison

variable (I : Ideal Γ((BigFppfOver.toScheme B S hS).obj U, ⊤)) (hI : I.FG)

/-- **The comparison functor** `D_{V(I)}(R) ⥤ D_{qc,V(I)}(h_U)`, `M ↦ Φ(M)`. -/
def supportedComparison :
    Dualizing.PowerTorsionDerivedCategory Γ((BigFppfOver.toScheme B S hS).obj U, ⊤) I hI ⥤
      (DqcSupported (space U) (zeroLocusPoints U I)).FullSubcategory :=
  (DqcSupported (space U) (zeroLocusPoints U I)).lift
    ((Dualizing.derivedPowerTorsionProperty _ I hI).ι ⋙ derivedAssociated U)
    (fun M ↦ ⟨dqc_derivedAssociated U M.obj,
      (cohomologySupportedOn_iff U I hI M.obj).2 M.property⟩)

/-- The complex of `Φ(M)` is the one associated with the complex of `M`. -/
theorem supportedComparison_obj_obj
    (M : Dualizing.PowerTorsionDerivedCategory Γ((BigFppfOver.toScheme B S hS).obj U, ⊤) I hI) :
    ((supportedComparison U I hI).obj M).obj = (derivedAssociated U).obj M.obj :=
  rfl

/-- On morphisms the comparison functor is `derivedAssociated`. -/
theorem supportedComparison_map_hom
    {M N : Dualizing.PowerTorsionDerivedCategory Γ((BigFppfOver.toScheme B S hS).obj U, ⊤) I hI}
    (φ : M ⟶ N) :
    ((supportedComparison U I hI).map φ).hom = (derivedAssociated U).map φ.hom :=
  rfl

/-- **The comparison functor is an equivalence** `D_{V(I)}(R) ≌ D_{qc,V(I)}(h_U)`. -/
theorem isEquivalence_supportedComparison :
    (supportedComparison U I hI).IsEquivalence := by
  let P := DqcSupported (space U) (zeroLocusPoints U I)
  let e := P.liftCompιIso ((Dualizing.derivedPowerTorsionProperty _ I hI).ι ⋙
    derivedAssociated U) (fun M ↦ ⟨dqc_derivedAssociated U M.obj,
      (cohomologySupportedOn_iff U I hI M.obj).2 M.property⟩)
  let hff : (supportedComparison U I hI ⋙ P.ι).FullyFaithful :=
    (((Dualizing.derivedPowerTorsionProperty _ I hI).fullyFaithfulι.comp
      (fullyFaithfulDerivedAssociated U))).ofIso e.symm
  let hF : (supportedComparison U I hI).FullyFaithful := hff.ofCompFaithful
  have := hF.full
  have := hF.faithful
  have : (supportedComparison U I hI).EssSurj := ⟨fun Y ↦ by
    obtain ⟨M, hM, ⟨f⟩⟩ := (dqcSupported_eq_map U I hI).le Y.obj Y.property
    exact ⟨⟨M, hM⟩, ⟨P.fullyFaithfulι.preimageIso f⟩⟩⟩
  exact { }

/-- The comparison functor commutes with the shifts, compatibly with distinguished triangles. -/
theorem exists_commShift_isTriangulated_supportedComparison :
    ∃ _ : (supportedComparison U I hI).CommShift ℤ, (supportedComparison U I hI).IsTriangulated :=
  ⟨ObjectProperty.commShiftLift _ _ _, ObjectProperty.isTriangulated_lift _ _ _⟩

end Comparison

end Main

end DCAG.AlgebraicSpace.Affine
