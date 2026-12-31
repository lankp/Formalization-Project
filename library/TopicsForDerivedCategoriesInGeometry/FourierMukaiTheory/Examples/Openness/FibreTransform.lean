/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import SchemeTheory.PropertiesOfSchemes.FiniteTypeSubmodule.Affine
public import Preliminaries.Topology.Specialization.Lifting
public import Preliminaries.MoreOnAlgebra.TorAmplitude.NilpotentCertified
public import Preliminaries.MoreOnAlgebra.FiniteTorDimension
public import Preliminaries.MoreOnAlgebra.ExtensionSquareMateDerived
public import Preliminaries.MoreOnAlgebra.ExtensionModelIsoComponent
public import TopicsForDerivedCategoriesInGeometry.BaseChange.BoundedCoherent.NonVacuity
public import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.Examples.BaseChange.BoundedCoherent
public import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.Openness.ConeSupport
public import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.Openness.Deformation
public import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.Openness.FourierMukaiLocus
public import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.Openness.OpenLoci
public import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.Openness.PartnerSurjectivity
public import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.Openness.Partners
public import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.Openness.RepresentativeIndependence

/-!
# Fibres of integral transforms and their loci: the zero kernel

Every hypothesis-carrying notion of
`library/TopicsForDerivedCategoriesInGeometry/FourierMukaiTheory/Openness/` (GL26 §12) is
satisfiable.  The *cube setup* below is that of `BaseChange.IsFMCubeSetup` (GL26 Setup 2.20): `f₁`,
`f₂` proper and flat over a Noetherian `S'`, and `t : T ⟶ S'` with `T` Noetherian.

* **Lemma 12.2** (`fFOrEquivOn_fibreTransform_iff_of_point_eq`): the cube setup is satisfiable
  (`setup_hypotheses_satisfiable`); the zero kernel lies in `D_qc`, is pseudo-coherent
  and relatively perfect over both factors
  (`fFOrEquivOn_fibreTransform_iff_of_point_eq_nonVacuity`); every point of `|S'|` has a
  representative (`Representative.exists_represents`), and two representatives of one point exist
  (`x = y`).
* **Corollary 12.4** (`preimage_fmLocus_eq_and_preimage_FMLocus_eq`):
  its hypotheses are the same, with
  a morphism `t : T ⟶ S'` of Noetherian algebraic spaces (an identity).
* **Corollary 12.5** (`fFOrEquivOn_dbCoh_baseChange_and_surjective_descent`): the same hypotheses;
  `ffLocus` is `fm`/`FM`
  (`ffLocus_false`, `ffLocus_true`); a surjective `t` exists (an identity,
  `descent_dbCoh_quasiAffine_faithfullyFlat_nonVacuity`).
* **Theorem 12.9, Theorem 1.2**
  (`isOpen_FMLocus_and_preimage_FMLocus_eq_and_isEquivalenceOn_of_point_eq`,
  `isOpen_FMLocus_and_preimage_FMLocus_eq`,
  `isOpen_FMLocus_fmLocus_and_preimage_eq`): the cube setup is satisfiable and
  the zero kernel lies in `D^b_coh` and in `D^-_coh`
  (`nonVacuity_fibreTransform_preserves_dbCoh_and_perf`); the open subspace
  `openPointsSubspace` is defined for every open `W ⊆ |S'|` (e.g. `W = |S'|`).
* **Remark 2.7** (`Invariance.isRelPerfOver_of_isEquivalenceOn`) and
  `isPseudoCoherent_push_of_isProper`: proper morphisms exist (identities), the zero kernel
  lies in `D^-_coh` (`nonVacuity_fibreTransform_preserves_dbCoh_and_perf`),
  and "`Φ_K` induces an equivalence on
  `D_qc`" is satisfiable for a functor (`CategoricalPreliminaries.isEquivalenceOn_id`); no kernel
  inducing an equivalence is constructed here.
* **Fourier–Mukai partners** (`AreFourierMukaiPartners`, `areFourierMukaiPartners_baseChange`):
  the definition asks for a kernel in `D^b_coh` (the zero kernel is one) inducing an equivalence
  on `D_qc` (`CategoricalPreliminaries.isEquivalenceOn_id` for the notion); the hypotheses of the
  base change statement are those of `fFOrEquivOn_dbCoh_baseChange_and_surjective_descent`.  No pair
  of partners is constructed here.
* **Theorem 12.3, the supports** (`loci_eq_compl_of_cones`, `isZero_pull_fst_iff`,
  `isClosed_supp_of_dbCoh`): zero objects lie in `D^b_coh(Y_i)` (`dbCoh_of_isZero`) and are
  pseudo-coherent objects of `D_qc`; `FullyFaithfulOn`, `IsEquivalenceOn` are satisfiable
  (`CategoricalPreliminaries.isEquivalenceOn_id`).  The two hypotheses of `loci_eq_compl_of_cones`
  on the fibre transforms hold in Theorem 12.3 for the cones of the unit and the counit; no instance
  of them is constructed here.
* **Theorem 12.3** (`isOpen_FMLocus_and_isOpen_fmLocus`, `fibre_iff_isIso_pull_unit`): Setup 2.20 is
  satisfiable; the
  zero kernel lies in `D_qc`, is pseudo-coherent, relatively perfect over each `Y_i`
  (`fFOrEquivOn_fibreTransform_iff_of_point_eq_nonVacuity`), quasi-perfect
  (`isQuasiPerfect_of_isZero`) and in `D^b_coh`
  (`dbCoh_of_isZero`); compact generators of `D_qc(Y_i)` exist
  (`RelativelyQuasiPerfect.exists_isCompactGeneratorQc`); a quasi-affine `t` from a Noetherian `T`
  exists (an identity, or a representative `Spec k ⟶ S'`:
  `AlgebraicSpace.Representative.isQuasiAffineHom_hom`, `BaseChange.isNoetherianSpace_space`).
* **Proposition 10.11 (1)** (`Equivalence.descent_dbCoh_quasiAffine_faithfullyFlat`):
  an identity
  morphism is quasi-affine, flat and surjective
  (`descent_dbCoh_quasiAffine_faithfullyFlat_nonVacuity`), so its
  hypotheses on `t` are satisfiable; the hypotheses on `K` are those of Lemma 12.2.
* `pullEquivalence`, `spanTransformIso`, `cubeIso`: isomorphisms of algebraic spaces exist
  (identities), and `cubeIso` is defined for every pair of composable morphisms.
* `ffOrEquivOn_conj`: identity functors and `𝟭 ⋙ F ⋙ 𝟭 ≅ F`.

## Main results

* `DCAG.Examples.fFOrEquivOn_fibreTransform_iff_of_point_eq_nonVacuity`: non-vacuity of
  Lemma 12.2: a zero kernel lies in `D_qc(Y₁ ×_{S'} Y₂)`, is pseudo-coherent and is relatively
  perfect over `Y₁` and over `Y₂`.
* `DCAG.Examples.descent_dbCoh_quasiAffine_faithfullyFlat_nonVacuity`: non-vacuity of
  Proposition 10.11 (1): an identity morphism is quasi-affine, flat and surjective.

## References

* [GL26] Corollary 1.4, Lemma 2.9.
-/

public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space

namespace DCAG.Examples

open DCAG.Openness

open DCAG.AlgebraicSpace

open DCAG.BaseChange DCAG.RelativelyPerfect

universe u

attribute [local instance 10000] HasDerivedCategory.standard

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

/-- **Non-vacuity of Lemma 12.2**: a zero kernel lies in `D_qc(Y₁ ×_{S'} Y₂)`, is pseudo-coherent
and is relatively perfect over `Y₁` and over `Y₂`. -/
theorem fFOrEquivOn_fibreTransform_iff_of_point_eq_nonVacuity {S' Y₁ Y₂ : AlgebraicSpaces B S hS}
    (f₁ : Y₁ ⟶ S') (f₂ : Y₂ ⟶ S')
    {K : D B S hS (pullback f₁ f₂)} (hK : IsZero K) :
    Dqc _ K ∧ AlgebraicSpace.IsPseudoCoherent _ K ∧ IsRelPerfOverFst f₁ f₂ K ∧
      IsRelPerfOverSnd f₁ f₂ K :=
  have h := nonVacuity_fibreTransform_preserves_dbCoh_and_perf f₁ f₂ hK
  ⟨h.2.1.1.2, h.2.1.2, h.2.2.1, h.2.2.2⟩

/-- **Non-vacuity of Proposition 10.11 (1)**: an identity morphism is quasi-affine, flat and
surjective. -/
theorem descent_dbCoh_quasiAffine_faithfullyFlat_nonVacuity (X : AlgebraicSpaces B S hS) :
    AlgebraicSpace.IsQuasiAffineHom (𝟙 X) ∧ IsFlatHom (𝟙 X) ∧ IsSurjective B S hS
      (𝟙 X : X ⟶ X).hom :=
  ⟨isQuasiAffineHom_id X, isFlatHom_and_isSurjective_id X⟩

end DCAG.Examples
