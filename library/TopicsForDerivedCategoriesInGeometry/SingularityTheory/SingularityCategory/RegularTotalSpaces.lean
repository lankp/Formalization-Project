/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import SchemeTheory.ConstructionsOfSchemes.TwistPullbackChart.Chart
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Regularity.RegularGerm
public import Preliminaries.Categories.Functor.IsZero
public import TopicsForDerivedCategoriesInGeometry.Perfectness.RegularLocus
public import TopicsForDerivedCategoriesInGeometry.SingularityTheory.SingularityCategory.Generators
public import TopicsForDerivedCategoriesInGeometry.SingularityTheory.SingularityCategory.Regular
import TopicsForDerivedCategoriesInGeometry.SingularityTheory.SingularityCategory.Locus

/-!
# The singular Fourier–Mukai locus and the regular loci of the total spaces

The singularity category of a Noetherian algebraic space is zero if and only if the space is
regular
(`library/TopicsForDerivedCategoriesInGeometry/SingularityTheory/SingularityCategory/Regular.lean`).
Hence, for a kernel
`E` on `Y₁ ×_{S'} Y₂` relatively perfect over each `Y_i`, the locus `FM_sg(E)` contains the points
of `|S'|` over which `Y₁` and `Y₂` are regular.

## Main results

* `DCAG.SingularityCategory.compl_image_compl_regularLocus_subset_equivalenceLocus`,
  `…isOpen_compl_image_compl_regularLocus_union_of_isQuasiExcellentSpace`: the locus of equivalence
  contains the points over which `Y₁` and `Y₂` are regular, and these form an open set over a
  quasi-excellent base (Corollary 8.2).
* `DCAG.SingularityCategory.isOpen_compl_image_compl_regularLocus_union`: the openness for
  given classical generators.

## References

* [Lan26g] P. Lank, *Germwise singular Fourier–Mukai partnerships*, Corollary 8.2.
* [GL26b, Lemma 5.6].

## Tags

singularity category, Fourier–Mukai locus, regular locus
-/

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space

namespace DCAG.SingularityCategory

open AlgebraicSpace DCAG.BaseChange DCAG.Perfectness DCAG.RelativelyPerfect

universe u

attribute [local instance 10000] HasDerivedCategory.standard

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

variable {S' Y₁ Y₂ : AlgebraicSpaces B S hS} (f₁ : Y₁ ⟶ S') (f₂ : Y₂ ⟶ S')
  (hS' : IsNoetherianSpace S') (hf₁ : IsProperHom f₁) (hfl₁ : IsFlatHom f₁)
  (hf₂ : IsProperHom f₂) (hfl₂ : IsFlatHom f₂) {E : D B S hS (pullback f₁ f₂)} (hE : DbCoh _ E)
  (h₁ : IsRelPerfOverFst f₁ f₂ E) (h₂ : IsRelPerfOverSnd f₁ f₂ E)

include hS' hf₁ hfl₁ hf₂ hfl₂ hE h₁ h₂ in
/-- **Corollary 8.2** (`cor:regular_total_spaces`), the inclusion.  Let `f_i : Y_i ⟶ S'` be proper
and flat with `S'` Noetherian, and let `E ∈ D^b_coh(Y₁ ×_{S'} Y₂)` be relatively perfect over each
`Y_i`.  Then `FM_sg(E)` contains every point of `|S'|` outside
`|f₁|(|Y₁| ∖ reg(Y₁)) ∪ |f₂|(|Y₂| ∖ reg(Y₂))`.

Source statement: "Assume \Cref{setup:relatively_perfect_adjoint_pair}. Then
$\operatorname{FM}_{\operatorname{sg}}(E)$ contains the open subset
$$|S|\setminus(|f_1|(|Y_1|\setminus\operatorname{reg}(Y_1))\cup
|f_2|(|Y_2|\setminus\operatorname{reg}(Y_2))).$$"  Neither the kernel of the right adjoint nor the
quasi-excellence of `S'` enters; that the subset is open is
`isOpen_compl_image_compl_regularLocus_union_of_isQuasiExcellentSpace`. -/
@[paper Lan26g "cor:regular_total_spaces" "(contained)"]
theorem compl_image_compl_regularLocus_subset_equivalenceLocus :
    (ptsMap f₁ '' (AlgebraicSpace.regularLocus Y₁)ᶜ ∪ ptsMap f₂ ''
      (AlgebraicSpace.regularLocus Y₂)ᶜ)ᶜ ⊆
      equivalenceLocus f₁ f₂ E := by
  intro p hp
  obtain ⟨s⟩ := EtaleGerm.nonempty S' p
  have hzero {Y : AlgebraicSpaces B S hS} {f : Y ⟶ S'} (hf : IsProperHom f)
      (h : p ∉ ptsMap f '' (AlgebraicSpace.regularLocus Y)ᶜ)
      (A : Dsg (pullback f s.localHom)) : IsZero A :=
    (isRegularSpace_iff_forall_isZero_dsg (isNoetherianSpace_of_isProperHom _
      (s.isNoetherianSpace_localSpace hS') (isProperHom_snd hf))).1
        ((s.isRegularSpace_pullback_localHom_iff hS' hf).2
          fun y hy ↦ by_contra fun hn ↦ h ⟨y, hn, hy⟩) A
  exact (mem_equivalenceLocus_iff f₁ f₂ hS' hf₁ hfl₁ hf₂ hfl₂ hE h₁ h₂).2
    ⟨s, Functor.isEquivalence_of_forall_isZero _
      (hzero hf₁ fun h ↦ hp (.inl h)) (hzero hf₂ fun h ↦ hp (.inr h))⟩

include hS' hf₁ hf₂ in
/-- **Corollary 8.2** (`cor:regular_total_spaces`), openness, for given classical generators `G_i`
of `D^b_coh(Y_i)`: the subset `|S'| ∖ (|f₁|(|Y₁| ∖ reg(Y₁)) ∪ |f₂|(|Y₂| ∖ reg(Y₂)))` is open. -/
theorem isOpen_compl_image_compl_regularLocus_union {G₁ : D B S hS Y₁} {G₂ : D B S hS Y₂}
    (hgen₁ : (ObjectProperty.singleton G₁).triangEnvelope = DbCoh Y₁)
    (hgen₂ : (ObjectProperty.singleton G₂).triangEnvelope = DbCoh Y₂) :
    IsOpen (ptsMap f₁ '' (AlgebraicSpace.regularLocus Y₁)ᶜ ∪ ptsMap f₂ ''
      (AlgebraicSpace.regularLocus Y₂)ᶜ)ᶜ := by
  rw [Set.compl_union]
  exact (isOpen_compl_image_compl_regularLocus hf₁
    (isOpen_regularLocus_of_exists_triangEnvelope_singleton_eq
      (isNoetherianSpace_of_isProperHom f₁ hS' hf₁) ⟨G₁, hgen₁⟩)).inter
    (isOpen_compl_image_compl_regularLocus hf₂
      (isOpen_regularLocus_of_exists_triangEnvelope_singleton_eq
        (isNoetherianSpace_of_isProperHom f₂ hS' hf₂) ⟨G₂, hgen₂⟩))

include hS' hf₁ hf₂ in
/-- **Corollary 8.2** (`cor:regular_total_spaces`), openness: for `S'` quasi-excellent, the subset
`|S'| ∖ (|f₁|(|Y₁| ∖ reg(Y₁)) ∪ |f₂|(|Y₂| ∖ reg(Y₂)))` is open.  The source statement is quoted at
`compl_image_compl_regularLocus_subset_equivalenceLocus`. -/
@[paper Lan26g "cor:regular_total_spaces" "(open)"]
theorem isOpen_compl_image_compl_regularLocus_union_of_isQuasiExcellentSpace
    (hqe : IsQuasiExcellentSpace S') :
    IsOpen (ptsMap f₁ '' (AlgebraicSpace.regularLocus Y₁)ᶜ ∪ ptsMap f₂ ''
      (AlgebraicSpace.regularLocus Y₂)ᶜ)ᶜ := by
  obtain ⟨G₁, hgen₁⟩ := exists_triangEnvelope_singleton_eq_of_isProperHom hS' hqe f₁ hf₁
  obtain ⟨G₂, hgen₂⟩ := exists_triangEnvelope_singleton_eq_of_isProperHom hS' hqe f₂ hf₂
  exact isOpen_compl_image_compl_regularLocus_union f₁ f₂ hS' hf₁ hf₂ hgen₁ hgen₂

end DCAG.SingularityCategory
