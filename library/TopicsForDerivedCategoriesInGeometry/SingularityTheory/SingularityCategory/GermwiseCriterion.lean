/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import SchemeTheory.Divisors.MeromorphicGenericPointDecomposition.Basic
public import SchemeTheory.ConstructionsOfSchemes.TwistPullbackChart.Chart
public import Preliminaries.SitesAndSheaves.QuasiCompact.CoveringSetOfObjects
public import TopicsForDerivedCategoriesInGeometry.BaseChange.Adjoints.Basic
public import TopicsForDerivedCategoriesInGeometry.SingularityTheory.SingularityCategory.LocusOpen
public import TriangulatedCategories.Generation.Generators

/-!
# The germwise criterion on singularity categories

Let `f_i : Y_i ⟶ S'` be proper flat morphisms to a Noetherian algebraic space, and let
`E ∈ D^b_coh(Y₁ ×_{S'} Y₂)` and the kernel `E_R = 𝐑𝓗om(E, p₂^!𝒪_{Y₂})` of the right adjoint of `Φ_E`
be relatively perfect over each `Y_i`.  This is the *adjoint situation* ([Lan26g, Setup 4.2]). The
functor `Φ_E^sg` on singularity categories is fully faithful, respectively an equivalence, if and
only if it is so at every point of `|S'|`, and if and only if it is so at every closed point.

## Main results

* `DCAG.SingularityCategory.full_and_faithful_transformSg_tfae`, `…isEquivalence_transformSg_tfae`:
  the criterion for given classical generators.
* `DCAG.SingularityCategory.tfae_full_and_faithful_transformSg_of_isQuasiExcellentSpace`,
  `…tfae_isEquivalence_transformSg_of_isQuasiExcellentSpace`: the criterion over a quasi-excellent
  base (Proposition 6.2).

## References

* [Lan26g] P. Lank, *Germwise singular Fourier–Mukai partnerships*, Proposition 6.2.
* [GL26, Remark 3.11, Proposition 3.12].

## Tags

Fourier–Mukai locus, étale germ, singularity category, closed point
-/

public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space

namespace DCAG.SingularityCategory

open AlgebraicSpace DCAG.BaseChange DCAG.RelativelyPerfect
open DCAG.BaseChange (dbCoh_le_dqc)
open DCAG.BaseChange (properRightAdjointKernel)
open Pretriangulated (Triangle)

universe u

attribute [local instance 10000] HasDerivedCategory.standard

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

/-- An open subset of `|X|` that contains all closed points is `|X|`, for `X` Noetherian
([GL26, Remark 3.11]). -/
theorem eq_univ_of_isOpen_of_forall_isClosedPt_mem {X : AlgebraicSpaces B S hS}
    (hX : IsNoetherianSpace X) {U : Set (Pts X)} (hU : IsOpen U)
    (h : ∀ p : Pts X, IsClosedPt p → p ∈ U) : U = Set.univ := by
  refine Set.eq_univ_of_forall fun q ↦ ?_
  obtain ⟨p, hp, hpq⟩ := DCAG.AlgebraicSpace.exists_isClosedPt_mem_closure hX.1 hX.2.1 q
  obtain ⟨_, hq, rfl⟩ := mem_closure_iff.1 hpq U hU (h p hp)
  exact hq

/-- Let `C ∈ D^b_coh(Y)` for `Y` Noetherian.  If the derived fibres of `C` at all points of `Y` are
bounded coherent, then `C` is perfect ([GL26, Proposition 3.12]). -/
theorem perf_of_compl_boundedFibreLocus_eq_empty {Y : AlgebraicSpaces B S hS}
    (hY : IsNoetherianSpace Y) {C : D B S hS Y} (hC : DbCoh Y C)
    (h : (boundedFibreLocus C)ᶜ = ∅) : Perf Y C := by
  refine DCAG.Perfectness.perf_of_fibreBoundedSomeClosed hY.1 hY.2.1 hC.dbqc
    hC.isPseudoCoherent
    (DCAG.Perfectness.fibreBoundedSomeClosed_iff.2 fun y _ ↦ ?_)
  obtain ⟨t, ht, ht'⟩ := mem_boundedFibreLocus_iff_exists.1 <|
    (Set.compl_empty_iff.1 h).ge (Set.mem_univ y)
  exact ⟨t, ht, ht'.dbqc⟩

/-- The pullback of a morphism with perfect cone has perfect cone (Stacks, Tag 08H6). -/
theorem trW_pull_map {Y Y' : AlgebraicSpaces B S hS} (g : Y' ⟶ Y) {A A' : D B S hS Y} (φ : A ⟶ A')
    (h : (Perf Y).trW φ) : (Perf Y').trW ((pull g).map φ) := by
  obtain ⟨C, a, b, hT⟩ := Pretriangulated.distinguished_cocone_triangle φ
  exact ((Perf Y').trW_iff_of_distinguished _ ((pull g).map_distinguished _ hT)).2
    (DCAG.Perfectness.perf_pull g (((Perf Y).trW_iff_of_distinguished _ hT).1 h))

section Criterion

variable {S' Y₁ Y₂ : AlgebraicSpaces B S hS} (f₁ : Y₁ ⟶ S') (f₂ : Y₂ ⟶ S')
  (hS' : IsNoetherianSpace S') (hf₁ : IsProperHom f₁) (hfl₁ : IsFlatHom f₁)
  (hf₂ : IsProperHom f₂) (hfl₂ : IsFlatHom f₂)
  (E : (Dqc (pullback f₁ f₂)).FullSubcategory) (hE : DbCoh _ E.obj)
  (hE₁ : IsRelPerfOverFst f₁ f₂ E.obj) (hE₂ : IsRelPerfOverSnd f₁ f₂ E.obj)
  {Q : D B S hS (pullback f₁ f₂) ⥤ (Dqc (pullback f₁ f₂)).FullSubcategory}
  (adjZ : (Dqc (pullback f₁ f₂)).ι ⊣ Q)
  (hR₁ : IsRelPerfOverFst f₁ f₂ (properRightAdjointKernel f₁ f₂ hS' hf₁ hf₂ adjZ E).obj)
  (hR₂ : IsRelPerfOverSnd f₁ f₂ (properRightAdjointKernel f₁ f₂ hS' hf₁ hf₂ adjZ E).obj)

include hfl₁ hfl₂ hR₁ hR₂ in
/-- **Proposition 6.2** for a given classical generator `G₁` of `D^b_coh(Y₁)`, full faithfulness: in
the adjoint situation the following are equivalent: `Φ_E^sg` is fully faithful; it is fully faithful
at every `p ∈ |S'|`, that is, `p ∈ fm_sg(E)`; it is fully faithful at every closed point `p` of
`|S'|`. -/
theorem full_and_faithful_transformSg_tfae {G₁ : D B S hS Y₁}
    (hgen₁ : (ObjectProperty.singleton G₁).triangEnvelope = DbCoh Y₁) :
    [(transformSg f₁ f₂ hS' hf₁ hf₂ hE hE₁ hE₂).Full ∧
        (transformSg f₁ f₂ hS' hf₁ hf₂ hE hE₁ hE₂).Faithful,
      ∀ p : Pts S', p ∈ fullyFaithfulLocus f₁ f₂ E.obj,
      ∀ p : Pts S', IsClosedPt p →
        p ∈ fullyFaithfulLocus f₁ f₂ E.obj].TFAE := by
  have hG₁ : DbCoh Y₁ G₁ := ObjectProperty.prop_of_triangEnvelope_singleton_eq hgen₁
  obtain ⟨adj⟩ := nonempty_transform_adjunction f₁ f₂ hS' hf₁ hf₂ E hE hE₂ adjZ
  have crit := full_and_faithful_transformSg_iff_trW_unit_app f₁ f₂ hS' hf₁ hf₂ E hE hE₁ hE₂ adjZ
    hR₁ hR₂ (DCAG.BaseChange.transformCompιIso _ _ _ _ _)
    (DCAG.BaseChange.transformCompιIso _ _ _ _ _) adj (G₁ := ⟨G₁, hG₁⟩)
    (ObjectProperty.triangEnvelope_singleton_eq_top_of_le _ _ hgen₁.ge)
  tfae_have 1 → 2 := fun h p ↦ by
    obtain ⟨s⟩ := EtaleGerm.nonempty S' p
    exact (mem_fullyFaithfulLocus_iff f₁ f₂ hS' hf₁ hfl₁ hf₂ hfl₂ hE hE₁ hE₂).2
      ⟨s, (full_and_faithful_germTransformSg_iff f₁ f₂ hS' hf₁ hfl₁ hf₂ hfl₂ E hE hE₁ hE₂ adjZ
        hR₁ hR₂ adj hG₁ hgen₁ s).2 (trW_pull_map _ _ (crit.1 h))⟩
  tfae_have 2 → 3 := fun h p _ ↦ h p
  tfae_have 3 → 1 := fun h ↦ by
    obtain ⟨C₁, g₁, k₁, hT₁⟩ := Pretriangulated.distinguished_cocone_triangle
      (adj.unit.app ⟨G₁, dbCoh_le_dqc _ hG₁⟩).hom
    have hC₁ : DbCoh Y₁ C₁ := (DbCoh Y₁).ext_of_isTriangulatedClosed₃ _ hT₁ hG₁
      ((dbCoh_qcTransform_comp f₁ f₂ hS' hf₁ hf₂ E hE hE₁ hE₂ adjZ hR₁ hR₂).1
        ⟨_, dbCoh_le_dqc _ hG₁⟩ hG₁)
    have hU := eq_univ_of_isOpen_of_forall_isClosedPt_mem hS' (isOpen_fullyFaithfulLocus f₁ f₂ hS'
      hf₁ hfl₁ hf₂ hfl₂ E hE hE₁ hE₂ adjZ hR₁ hR₂ hgen₁) h
    have hc := compl_fullyFaithfulLocus_eq f₁ f₂ hS' hf₁ hfl₁ hf₂ hfl₂ E hE hE₁ hE₂ adjZ hR₁ hR₂ adj
      hG₁ hgen₁ hT₁
    rw [hU, Set.compl_univ, eq_comm, Set.image_eq_empty] at hc
    exact crit.2 (((Perf Y₁).trW_iff_of_distinguished _ hT₁).2
      (perf_of_compl_boundedFibreLocus_eq_empty (isNoetherianSpace_of_isProperHom f₁ hS' hf₁) hC₁
        hc))
  tfae_finish

include hR₁ hR₂ in
/-- In the adjoint situation, let `Φ_E ⊣ Φ_{E_R}` be an adjunction on `D_qc` and let `G_i` be
classical generators of `D^b_coh(Y_i)`.  The functor `Φ_E^sg` is an equivalence if and only if the
cones of the unit at `G₁` and of the counit at `G₂` are perfect: it is an equivalence if and only if
it and its right adjoint are fully faithful. -/
theorem isEquivalence_transformSg_iff_trW_app
    (adj : qcTransform f₁ f₂ hS' hf₁ hf₂ E ⊣
      qcSymmTransform f₁ f₂ hS' hf₁ hf₂ (properRightAdjointKernel f₁ f₂ hS' hf₁ hf₂ adjZ E))
    {G₁ : D B S hS Y₁} {G₂ : D B S hS Y₂} (hG₁ : DbCoh Y₁ G₁) (hG₂ : DbCoh Y₂ G₂)
    (hgen₁ : (ObjectProperty.singleton G₁).triangEnvelope = DbCoh Y₁)
    (hgen₂ : (ObjectProperty.singleton G₂).triangEnvelope = DbCoh Y₂) :
    (transformSg f₁ f₂ hS' hf₁ hf₂ hE hE₁ hE₂).IsEquivalence ↔
      (Perf Y₁).trW (adj.unit.app ⟨G₁, dbCoh_le_dqc _ hG₁⟩).hom ∧
        (Perf Y₂).trW (adj.counit.app ⟨G₂, dbCoh_le_dqc _ hG₂⟩).hom := by
  obtain ⟨adjSg⟩ := nonempty_transformSg_adjunction f₁ f₂ hS' hf₁ hf₂ E hE hE₁ hE₂ adjZ hR₁ hR₂
  exact adjSg.isEquivalence_left_iff.trans (and_congr
    (full_and_faithful_transformSg_iff_trW_unit_app f₁ f₂ hS' hf₁ hf₂ E hE hE₁ hE₂ adjZ hR₁ hR₂
      (DCAG.BaseChange.transformCompιIso _ _ _ _ _)
    (DCAG.BaseChange.transformCompιIso _ _ _ _ _) adj (G₁ := ⟨G₁, hG₁⟩)
      (ObjectProperty.triangEnvelope_singleton_eq_top_of_le _ _ hgen₁.ge))
    (full_and_faithful_symmTransformSg_iff_trW_counit_app f₁ f₂ hS' hf₁ hf₂ E hE hE₁ hE₂ adjZ hR₁
      hR₂ (DCAG.BaseChange.transformCompιIso _ _ _ _ _)
    (DCAG.BaseChange.transformCompιIso _ _ _ _ _) adj (G₂ := ⟨G₂, hG₂⟩)
      (ObjectProperty.triangEnvelope_singleton_eq_top_of_le _ _ hgen₂.ge)))

include hE hE₁ hE₂ hfl₁ hfl₂ hR₁ hR₂ in
/-- In the adjoint situation, if the equivalence locus of `E` is `|S'|`, the cones of the unit at
`G₁` and of the counit at `G₂` are perfect: their derived fibres are bounded at all points. -/
theorem trW_app_of_equivalenceLocus_eq_univ
    (adj : qcTransform f₁ f₂ hS' hf₁ hf₂ E ⊣
      qcSymmTransform f₁ f₂ hS' hf₁ hf₂ (properRightAdjointKernel f₁ f₂ hS' hf₁ hf₂ adjZ E))
    {G₁ : D B S hS Y₁} {G₂ : D B S hS Y₂} (hG₁ : DbCoh Y₁ G₁) (hG₂ : DbCoh Y₂ G₂)
    (hgen₁ : (ObjectProperty.singleton G₁).triangEnvelope = DbCoh Y₁)
    (hgen₂ : (ObjectProperty.singleton G₂).triangEnvelope = DbCoh Y₂)
    (hU : equivalenceLocus f₁ f₂ E.obj = Set.univ) :
    (Perf Y₁).trW (adj.unit.app ⟨G₁, dbCoh_le_dqc _ hG₁⟩).hom ∧
      (Perf Y₂).trW (adj.counit.app ⟨G₂, dbCoh_le_dqc _ hG₂⟩).hom := by
  obtain ⟨C₁, g₁, k₁, hT₁⟩ := Pretriangulated.distinguished_cocone_triangle
    (adj.unit.app ⟨G₁, dbCoh_le_dqc _ hG₁⟩).hom
  obtain ⟨C₂, g₂, k₂, hT₂⟩ := Pretriangulated.distinguished_cocone_triangle
    (adj.counit.app ⟨G₂, dbCoh_le_dqc _ hG₂⟩).hom
  have hd := dbCoh_qcTransform_comp f₁ f₂ hS' hf₁ hf₂ E hE hE₁ hE₂ adjZ hR₁ hR₂
  have hC₁ : DbCoh Y₁ C₁ := (DbCoh Y₁).ext_of_isTriangulatedClosed₃ _ hT₁ hG₁
    (hd.1 ⟨_, dbCoh_le_dqc _ hG₁⟩ hG₁)
  have hC₂ : DbCoh Y₂ C₂ := (DbCoh Y₂).ext_of_isTriangulatedClosed₃ _ hT₂
    (hd.2 ⟨_, dbCoh_le_dqc _ hG₂⟩ hG₂) hG₂
  have hc := compl_equivalenceLocus_eq f₁ f₂ hS' hf₁ hfl₁ hf₂ hfl₂ E hE hE₁ hE₂ adjZ hR₁ hR₂ adj
    hG₁ hgen₁ hT₁ hG₂ hgen₂ hT₂
  rw [hU, Set.compl_univ, eq_comm, Set.union_empty_iff, Set.image_eq_empty,
    Set.image_eq_empty] at hc
  exact ⟨((Perf Y₁).trW_iff_of_distinguished _ hT₁).2
      (perf_of_compl_boundedFibreLocus_eq_empty (isNoetherianSpace_of_isProperHom f₁ hS' hf₁)
        hC₁ hc.1),
    ((Perf Y₂).trW_iff_of_distinguished _ hT₂).2
      (perf_of_compl_boundedFibreLocus_eq_empty (isNoetherianSpace_of_isProperHom f₂ hS' hf₂)
        hC₂ hc.2)⟩

include hfl₁ hfl₂ hR₁ hR₂ in
/-- **Proposition 6.2** for given classical generators `G_i` of `D^b_coh(Y_i)`, equivalences: in the
adjoint situation the following are equivalent: `Φ_E^sg` is an equivalence; it is an equivalence at
every `p ∈ |S'|`, that is, `p ∈ FM_sg(E)`; it is an equivalence at every closed point `p` of `|S'|`.
-/
theorem isEquivalence_transformSg_tfae {G₁ : D B S hS Y₁} {G₂ : D B S hS Y₂}
    (hgen₁ : (ObjectProperty.singleton G₁).triangEnvelope = DbCoh Y₁)
    (hgen₂ : (ObjectProperty.singleton G₂).triangEnvelope = DbCoh Y₂) :
    [(transformSg f₁ f₂ hS' hf₁ hf₂ hE hE₁ hE₂).IsEquivalence,
      ∀ p : Pts S', p ∈ equivalenceLocus f₁ f₂ E.obj,
      ∀ p : Pts S', IsClosedPt p →
        p ∈ equivalenceLocus f₁ f₂ E.obj].TFAE := by
  have hG₁ : DbCoh Y₁ G₁ := ObjectProperty.prop_of_triangEnvelope_singleton_eq hgen₁
  have hG₂ : DbCoh Y₂ G₂ := ObjectProperty.prop_of_triangEnvelope_singleton_eq hgen₂
  obtain ⟨adj⟩ := nonempty_transform_adjunction f₁ f₂ hS' hf₁ hf₂ E hE hE₂ adjZ
  have crit := isEquivalence_transformSg_iff_trW_app f₁ f₂ hS' hf₁ hf₂ E hE hE₁ hE₂ adjZ hR₁ hR₂ adj
    hG₁ hG₂ hgen₁ hgen₂
  tfae_have 1 → 2 := fun h p ↦ by
    obtain ⟨s⟩ := EtaleGerm.nonempty S' p
    exact (mem_equivalenceLocus_iff f₁ f₂ hS' hf₁ hfl₁ hf₂ hfl₂ hE hE₁ hE₂).2
      ⟨s, (isEquivalence_germTransformSg_iff f₁ f₂ hS' hf₁ hfl₁ hf₂ hfl₂ E hE hE₁ hE₂ adjZ hR₁
        hR₂ adj hG₁ hgen₁ hG₂ hgen₂ s).2
        ⟨trW_pull_map _ _ (crit.1 h).1, trW_pull_map _ _ (crit.1 h).2⟩⟩
  tfae_have 2 → 3 := fun h p _ ↦ h p
  tfae_have 3 → 1 := fun h ↦ crit.2 (trW_app_of_equivalenceLocus_eq_univ f₁ f₂ hS' hf₁ hfl₁ hf₂
    hfl₂ E hE hE₁ hE₂ adjZ hR₁ hR₂ adj hG₁ hG₂ hgen₁ hgen₂
      (eq_univ_of_isOpen_of_forall_isClosedPt_mem hS' (isOpen_equivalenceLocus f₁ f₂ hS' hf₁ hfl₁
        hf₂ hfl₂ E hE hE₁ hE₂ adjZ hR₁ hR₂ hgen₁ hgen₂) h))
  tfae_finish

variable (hqe : IsQuasiExcellentSpace S')

include hfl₁ hfl₂ hR₁ hR₂ hqe in
/-- **Proposition 6.2** (`prop:germwise_criteria`), full faithfulness: in the adjoint situation with
`S'` quasi-excellent the following are equivalent: (1) `Φ_E^sg` is fully faithful; (2) it is fully
faithful at all `p ∈ |S'|`; (3) it is fully faithful at all closed points `p` of `|S'|`.  "At `p`"
means `p ∈ fm_sg(E)` (Definition 5.2).

Source statement: "Assume \Cref{setup:relatively_perfect_adjoint_pair}. The following are
equivalent: (1) $\Phi_E^{\operatorname{sg}}$ is fully faithful (resp.\ an equivalence) (2)
$\Phi_E^{\operatorname{sg}}$ is fully faithful (resp.\ an equivalence) at all $p\in |S|$ (3)
$\Phi_E^{\operatorname{sg}}$ is fully faithful (resp.\ an equivalence) at all closed points $p\in
|S|$."  Here `S'` is Noetherian, which follows from the printed hypotheses
(`IsQuasiExcellentSpace.isNoetherianSpace`), and `adjZ` is a choice of the coherator.  Proposition
1.6 (`introprop:germwise_criteria`) of the introduction is the same statement. -/
@[paper Lan26g "prop:germwise_criteria" "(fully faithful)",
  paper Lan26g "introprop:germwise_criteria" "(fully faithful)"]
theorem tfae_full_and_faithful_transformSg_of_isQuasiExcellentSpace :
    [(transformSg f₁ f₂ hS' hf₁ hf₂ hE hE₁ hE₂).Full ∧
        (transformSg f₁ f₂ hS' hf₁ hf₂ hE hE₁ hE₂).Faithful,
      ∀ p : Pts S', p ∈ fullyFaithfulLocus f₁ f₂ E.obj,
      ∀ p : Pts S', IsClosedPt p →
        p ∈ fullyFaithfulLocus f₁ f₂ E.obj].TFAE := by
  obtain ⟨G₁, hgen₁⟩ := exists_triangEnvelope_singleton_eq_of_isProperHom hS' hqe f₁ hf₁
  exact full_and_faithful_transformSg_tfae f₁ f₂ hS' hf₁ hfl₁ hf₂ hfl₂ E hE hE₁ hE₂ adjZ hR₁ hR₂
    hgen₁

include hfl₁ hfl₂ hR₁ hR₂ hqe in
/-- **Proposition 6.2** (`prop:germwise_criteria`), equivalences: in the adjoint situation with `S'`
quasi-excellent the following are equivalent: (1) `Φ_E^sg` is an equivalence; (2) it is an
equivalence at all `p ∈ |S'|`; (3) it is an equivalence at all closed points `p` of `|S'|`.  "At
`p`" means `p ∈ FM_sg(E)` (Definition 5.2). The source statement is quoted at
`tfae_full_and_faithful_transformSg_of_isQuasiExcellentSpace`. -/
@[paper Lan26g "prop:germwise_criteria" "(equivalence)",
  paper Lan26g "introprop:germwise_criteria" "(equivalence)"]
theorem tfae_isEquivalence_transformSg_of_isQuasiExcellentSpace :
    [(transformSg f₁ f₂ hS' hf₁ hf₂ hE hE₁ hE₂).IsEquivalence,
      ∀ p : Pts S', p ∈ equivalenceLocus f₁ f₂ E.obj,
      ∀ p : Pts S', IsClosedPt p →
        p ∈ equivalenceLocus f₁ f₂ E.obj].TFAE := by
  obtain ⟨G₁, hgen₁⟩ := exists_triangEnvelope_singleton_eq_of_isProperHom hS' hqe f₁ hf₁
  obtain ⟨G₂, hgen₂⟩ := exists_triangEnvelope_singleton_eq_of_isProperHom hS' hqe f₂ hf₂
  exact isEquivalence_transformSg_tfae f₁ f₂ hS' hf₁ hfl₁ hf₂ hfl₂ E hE hE₁ hE₂ adjZ hR₁ hR₂ hgen₁
    hgen₂

end Criterion

end DCAG.SingularityCategory
