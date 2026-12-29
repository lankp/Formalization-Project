/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.DerivedPullbackSupport
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.DerivedSupportEtaleRestriction
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleDerivedModulePullbackEtale
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.InternalHom.TensorHomNatural
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Points.PointwiseSupTensor
public import TopicsForDerivedCategoriesInGeometry.BaseChange.BoundedCoherent.Converse
public import TopicsForDerivedCategoriesInGeometry.BaseChange.Properness.PerfectnessCoincide
public import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.Openness.ConeSupport
public import TopicsForDerivedCategoriesInGeometry.Perfectness.NonVacuity
public import TopicsForDerivedCategoriesInGeometry.RelativelyQuasiPerfect.BoxGeneration.BoxProduct

/-!
# The support of the dual of a perfect object

A perfect object of the derived category of a Noetherian algebraic space and its dual have the same
support, and morphisms out of a perfect object are cohomology classes of a tensor product with its
dual.

## Main definitions

* `DCAG.AlgebraicSpace.homShiftEquivDualTensor`: `Hom(P, Q[j]) ≃ H^j(X, P^∨ ⊗ Q)` for a
  perfect object `P`.

## Main results

* `DCAG.AlgebraicSpace.supp_dual`: `Supp(P^∨) = Supp(P)` for a perfect object `P` of a
  Noetherian algebraic space.
* `DCAG.AlgebraicSpace.dbCoh_tensorObj_dual`: `P^∨ ⊗ Q` is bounded with coherent cohomology
  when `P` is perfect and `Q` is bounded with coherent cohomology.

## References

* [Lan26k] P. Lank, *Krull dimension is a Fourier–Mukai invariant*, Lemma 4.1.
* [Stacks Project](https://stacks.math.columbia.edu), Tags 07TZ, 08JB, 08JJ.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space Opposite

namespace DCAG.AlgebraicSpace

open DCAG.BaseChange DCAG.IntegralTransform

universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian
attribute [local instance] pointTopology
attribute [-instance] DCAG.Cohomology.SiteModules.moduleSheavesAbelian
  DCAG.Cohomology.SiteModules.moduleSheavesGrothendieck
  CategoryTheory.Sheaf.hasSheafifyAddCommGrpCat
  CategoryTheory.Sheaf.wEqualsLocallyBijectiveAddCommGrpCat

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}
  {X : AlgebraicSpaces B S hS}

/-- For an étale morphism `j : U ⟶ X`, `j^* E` is zero exactly when the support of `E` is disjoint
from the image of `j`. -/
theorem isZero_pull_iff_supp_subset_compl_range {U : AlgebraicSpaces B S hS} (j : U ⟶ X)
    (hj : IsEtale B S hS j.hom) (E : D B S hS X) :
    IsZero ((pull j).obj E) ↔ supp X E ⊆ (Set.range (ptsMap j))ᶜ := by
  constructor
  · intro h
    exact (cohomologySupportedOn_iff_supp_subset X _ E).1
      (cohomologySupportedOn_compl_range_of_isZero_etaleModulePullback B S hS j hj E
        (h.of_iso ((smallEtaleDerivedModulePullbackIsoEtale B S hS j hj).app E).symm))
  · intro h
    refine Openness.isZero_of_supp_eq_empty (Set.subset_empty_iff.1 ?_)
    refine ((cohomologySupportedOn_iff_supp_subset U _ _).1
      (cohomologySupportedOn_smallEtaleDerivedModulePullback j E
        ((cohomologySupportedOn_iff_supp_subset X _ E).2 h))).trans ?_
    exact fun y hy ↦ hy ⟨y, rfl⟩

/-- `Supp(P^∨) ⊆ Supp(P)` for a perfect object `P` with closed support: `P` is zero on the open
complement of its support, and the dual commutes with restriction to open subspaces (AxiomMath's
Stacks 08JB). -/
theorem supp_dual_subset {P : D B S hS X} (hP : Perf X P) (hc : IsClosed (supp X P)) :
    supp X (dual P) ⊆ supp X P := by
  let G := (openSubspacesOrderIso B S hS X.1 X.2).symm ⟨(supp X P)ᶜ, hc.isOpen_compl⟩
  let U : AlgebraicSpaces B S hS := ⟨G.1.toFunctor, G.2.1⟩
  let j : U ⟶ X := ObjectProperty.homMk G.1.ι
  have hj : IsOpenImmersion B S hS j.hom := G.2.2
  have hr : Set.range (ptsMap j) = (supp X P)ᶜ :=
    range_openSubspacesOrderIso_symm B S hS X.1 X.2 _ hc
  have h := (isZero_pull_iff_supp_subset_compl_range j
    (isEtale_of_isOpenImmersion B S hS hj) P).2 (by rw [hr, compl_compl])
  have h' : IsZero ((pull j).obj (dual P)) :=
    ((Perfectness.isZero_sheafHomObj_of_isZero h _).of_iso
      (sheafHomUnitIsoDual _ (isPerfect_smallEtaleDerivedModulePullback j P hP)).symm).of_iso
      (dualPullIso j P hP)
  simpa [hr] using (isZero_pull_iff_supp_subset_compl_range j
    (isEtale_of_isOpenImmersion B S hS hj) _).1 h'

/-- `Supp(P^∨) = Supp(P)` for a perfect object `P` of a Noetherian algebraic space. -/
theorem supp_dual (hX : IsNoetherianSpace X) {P : D B S hS X} (hP : Perf X P) :
    supp X (dual P) = supp X P := by
  have hc {E : D B S hS X} (hE : Perf X E) : IsClosed (supp X E) :=
    Openness.isClosed_supp_of_dbCoh hX (Perfectness.perf_le_dbCoh hX.1 _ hE)
  refine (supp_dual_subset hP (hc hP)).antisymm ?_
  have h := supp_dual_subset (perf_dual hP) (hc (perf_dual hP))
  rwa [supp_eq_of_iso (smallEtaleDerivedBidualIso B S hS X P hP)] at h

/-- For a perfect object `P`, `Hom(P, Q[j])` is `H^j(X, P^∨ ⊗ Q)`, the group
`Hom(O_X, (P^∨ ⊗ Q)[j])`: adjunction of the tensor product and the internal Hom, and
`RHom(P, Q) ≅ P^∨ ⊗ Q`. -/
def homShiftEquivDualTensor {P : D B S hS X} (hP : Perf X P) (Q : D B S hS X) (j : ℤ) :
    (P ⟶ Q⟦j⟧) ≃ (structureObj X ⟶ (tensorObj (dual P) Q)⟦j⟧) :=
  letI := (smallEtaleDerivedTensorProduct B S hS X).commShift_right (dual P)
  ((RelativelyQuasiPerfect.leftUnitIso P).homCongr (Iso.refl _)).symm.trans <|
    ((tensorSheafHomAdj P).homEquiv _ _).trans <|
      (Iso.refl _).homCongr ((sheafHomIsoTensorDualLeft P hP).app _ ≪≫
        (((tensor X).obj (dual P)).commShiftIso j).app Q)

/-- `P^∨ ⊗ Q` is bounded with coherent cohomology when `P` is perfect and `Q` is bounded with
coherent cohomology, on a Noetherian algebraic space. -/
theorem dbCoh_tensorObj_dual (hX : IsNoetherianSpace X) {P Q : D B S hS X} (hP : Perf X P)
    (hQ : DbCoh X Q) : DbCoh X (tensorObj (dual P) Q) := by
  have hPc := Perfectness.perf_le_dbCoh hX.1 _ (perf_dual hP)
  have h := (supp_tensorObj_and_supAt_tensorObj hX.2.2
    (BaseChange.dminusCoh_of_isPseudoCoherent hX hPc.1.2 hPc.2)
    (BaseChange.dminusCoh_of_isPseudoCoherent hX hQ.1.2 hQ.2)).1
  obtain ⟨b, hb⟩ := (Perfectness.perf_le_dbCoh hX.1 _ hP).1.1.2
  obtain ⟨a, ha⟩ := hQ.1.1.1
  have : P.IsLE b := (P.isLE_iff b).2 hb
  have hQa : Q.IsGE a := (Q.isGE_iff a).2 ha
  have hge : DerivedCategory.TStructure.t.IsGE (sheafHomObj P Q) (a - b) := by
    rw [DerivedCategory.TStructure.t.isGE_iff_orthogonal (a - b - 1) (a - b) (by lia)]
    intro Y f hY
    have : Y.IsLE (a - b - 1) := hY
    have : DerivedCategory.TStructure.t.IsLE (((tensor X).flip.obj P).obj Y) (a - b - 1 + b) :=
      isLE_tensorObj Y P (a - b - 1) b
    refine ((tensorSheafHomAdj P).homEquiv Y Q).symm.injective ?_
    rw [DerivedCategory.TStructure.t.zero (((tensorSheafHomAdj P).homEquiv Y Q).symm f)
      (a - b - 1 + b) a (by lia), DerivedCategory.TStructure.t.zero
        (((tensorSheafHomAdj P).homEquiv Y Q).symm 0) (a - b - 1 + b) a (by lia)]
  have hge' : (tensorObj (dual P) Q).IsGE (a - b) :=
    DerivedCategory.TStructure.t.isGE_of_iso ((sheafHomIsoTensorDualLeft P hP).app Q) _
  exact (dbCoh_iff_of_isNoetherian hX _).2
    ⟨⟨⟨a - b, ((tensorObj (dual P) Q).isGE_iff _).1 hge'⟩, h.1⟩,
      fun i ↦ { toIsQuasicoherentOnSite := (h.2 i).1, toIsCoherentOnSite := (h.2 i).2 }⟩

end DCAG.AlgebraicSpace
