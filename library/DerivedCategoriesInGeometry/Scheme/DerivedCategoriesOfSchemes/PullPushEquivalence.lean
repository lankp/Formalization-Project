/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.AmplePowers
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.Duality.TwistedInverseImage.QcqsRightAdjoint
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.QcqsCompactGeneration
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.QuasiCoherentDerivedPullbackBraided
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.QuasiCoherentDerivedTensorExact
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.QuasiCoherentDirectSumsLocallySmall
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.RightAdjointPushforward.ProjectionFormulaQuasiCoherent
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.RightAdjointPushforward.PullbackComparisonUnconditional
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.TwistedInverseImageFTS.Composition
public import Preliminaries.Categories.Monoidal.PullPushFullyFaithful
public import Preliminaries.DerivedCategories.BrownRepresentability
public import Preliminaries.DerivedCategories.CompactGenerationAdjunction
public import TriangulatedCategories.Generation.CompactlyGeneratedEquivalence
import Preliminaries.Categories.Adjunction.Square

/-!
# A pull-push functor that is an equivalence

For a commutative square $q_1p_1=q_2p_2$ of quasi-compact and quasi-separated schemes, a criterion
for $Rp_{2*}\circ Lp_1^*$ to be an equivalence of the derived categories with quasi-coherent
cohomology, by compact generators pulled back from the base and one twist.

## Main results

* `CategoryTheory.Adjunction.rightOrthogonal_shiftClosure_ofObj_iff`:
  orthogonality under an adjunction.
* `DCAG.Duality.isEquivalence_comp_quasiCoherentDerivedPullback`: the equivalence.
-/

@[expose] public section

open CategoryTheory Limits Pretriangulated

namespace CategoryTheory.Adjunction

variable {C D : Type*} [Category C] [Category D] [Preadditive C] [Preadditive D] [HasShift C ℤ]
  [HasShift D ℤ] {L : C ⥤ D} {R : D ⥤ C} [L.CommShift ℤ] [L.Additive]

/-- For `L ⊣ R` with `L` commuting with the shifts, an object `K` receives only zero morphisms from
the shifts of the objects `L (E i)` if and only if `R K` does from the shifts of the `E i`. -/
theorem rightOrthogonal_shiftClosure_ofObj_iff (adj : L ⊣ R) {ι : Type*} (E : ι → C) (K : D) :
    ((ObjectProperty.ofObj fun i ↦ L.obj (E i)).shiftClosure ℤ).rightOrthogonal K ↔
      ((ObjectProperty.ofObj E).shiftClosure ℤ).rightOrthogonal (R.obj K) := by
  rw [_root_.CategoryTheory.Pretriangulated.rightOrthogonal_shiftClosure_ofObj_iff,
    _root_.CategoryTheory.Pretriangulated.rightOrthogonal_shiftClosure_ofObj_iff]
  have h₀ (A : C) : (adj.homEquiv A K).symm 0 = 0 := by simp [adj.homEquiv_counit]
  have hz (A : C) (g : A ⟶ R.obj K) : (adj.homEquiv A K).symm g = 0 ↔ g = 0 := by
    rw [← h₀ A, (adj.homEquiv A K).symm.injective.eq_iff]
  refine forall_congr' fun i ↦ forall_congr' fun a ↦ ⟨fun h g ↦ ?_, fun h g ↦ ?_⟩
  · exact (hz _ g).1 ((cancel_epi ((L.commShiftIso a).app (E i)).inv).1
      ((h _).trans comp_zero.symm))
  · have := (hz _ (adj.homEquiv _ _ (((L.commShiftIso a).app (E i)).hom ≫ g))).2 (h _)
    rw [Equiv.symm_apply_apply] at this
    rwa [← cancel_epi ((L.commShiftIso a).app (E i)).hom, comp_zero]

end CategoryTheory.Adjunction

end

@[expose] public noncomputable section

open CategoryTheory Limits MonoidalCategory AlgebraicGeometry DCAG.Duality.DerivedPushforward

universe u

attribute [local instance] AlgebraicGeometry.Scheme.Modules.hasDerivedCategory
attribute [local instance] CategoryTheory.isClosedUnderIsomorphisms_isCompactObject

namespace DCAG.Duality
/-- Derived pullback on the derived categories with quasi-coherent cohomology. -/
local notation "Lp" => quasiCoherentDerivedPullback'
/-- Derived pushforward on the derived categories with quasi-coherent cohomology. -/
local notation "Rp" => qcqsRestrictedDerivedPushforward
/-- The adjunction between derived pullback and derived pushforward along a quasi-compact and
quasi-separated morphism, on the derived categories with quasi-coherent cohomology. -/
local notation "adjQ" f:max => quasiCoherentDerivedAdjunction f
  (isQuasicoherent_homology_derivedPullback' f)
  (isQuasicoherent_homology_derivedPushforward_of_qcqs f)

/-- The functor $- \otimes^{\mathbf L} N$ on $D_{qc}(X)$ preserves coproducts. -/
instance (X : Scheme.{u}) (N : quasiCoherentDerivedCategory X) (J : Type u) :
    PreservesColimitsOfShape (Discrete J) (MonoidalCategory.tensorRight N) :=
  preservesColimitsOfShape_of_natIso (quasiCoherentTensorRightIso N)

section Generators
variable {X Y : Scheme.{u}} (q : Y ⟶ X) [QuasiCompact q] [QuasiSeparated q] [CompactSpace X]
  {N N' : quasiCoherentDerivedCategory Y} [ExactPairing N N']
  {ι : Type u} (E : ι → quasiCoherentDerivedCategory X)

/-- The family of the objects $Lq^*E_i$ and $Lq^*E_i\otimes N$. -/
private abbrev pullbackTwistFamily (N : quasiCoherentDerivedCategory Y) :
    ι ⊕ ι → quasiCoherentDerivedCategory Y :=
  Sum.elim (fun i ↦ (Lp q).obj (E i)) fun i ↦ (Lp q).obj (E i) ⊗ N

include N' in
/-- If the $E_i$ are compact, so are the $Lq^*E_i$ and the $Lq^*E_i\otimes N$. -/
private theorem isCompactObject_pullbackTwistFamily (hE : ∀ i, IsCompactObject.{u} (E i))
    (i : ι ⊕ ι) : IsCompactObject.{u} (pullbackTwistFamily q E N i) := by
  let := commShift_quasiCoherentDerivedPullback q (isQuasicoherent_homology_derivedPullback' q)
    (isQuasicoherent_homology_derivedPushforward_of_qcqs q)
  have := isTriangulated_quasiCoherentDerivedPullback' q
    (isQuasicoherent_homology_derivedPushforward_of_qcqs q)
  have h (i : ι) : IsCompactObject.{u} ((Lp q).obj (E i)) :=
    isCompactObject_map_of_adjunction (adjQ q) (hE i)
  obtain i | i := i
  · exact h i
  · exact isCompactObject_map_of_adjunction (tensorRightAdjunction N N') (h i)

/-- Suppose that the $E_i$ generate $D_{qc}(X)$ and that $K=0$ as soon as $Rq_*K=0$ and
$Rq_*(K\otimes N^\vee)=0$.  Then the $Lq^*E_i$ and the $Lq^*E_i\otimes N$ generate $D_{qc}(Y)$. -/
private theorem isWeakTriangulatedGenerator_pullbackTwistFamily
    (hE : (ObjectProperty.ofObj E).IsWeakTriangulatedGenerator)
    (h : ∀ K, IsZero ((Rp q).obj K) → IsZero ((Rp q).obj (K ⊗ N')) → IsZero K) :
    (ObjectProperty.ofObj (pullbackTwistFamily q E N)).IsWeakTriangulatedGenerator := by
  let := commShift_quasiCoherentDerivedPullback q (isQuasicoherent_homology_derivedPullback' q)
    (isQuasicoherent_homology_derivedPushforward_of_qcqs q)
  have := isTriangulated_quasiCoherentDerivedPullback' q
    (isQuasicoherent_homology_derivedPushforward_of_qcqs q)
  intro K hK
  rw [Pretriangulated.rightOrthogonal_shiftClosure_ofObj_iff] at hK
  refine h K (hE _ ?_) (hE _ ?_)
  · refine ((adjQ q).rightOrthogonal_shiftClosure_ofObj_iff E K).1 ?_
    rw [Pretriangulated.rightOrthogonal_shiftClosure_ofObj_iff]
    exact fun i ↦ hK (.inl i)
  · refine (((adjQ q).comp
      (tensorRightAdjunction N N')).rightOrthogonal_shiftClosure_ofObj_iff E K).1 ?_
    rw [Pretriangulated.rightOrthogonal_shiftClosure_ofObj_iff]
    exact fun i ↦ hK (.inr i)
end Generators

/-- If $\mathcal O_Y\to Rp_*\mathcal O_X$ is an isomorphism, then $Lp^*$ is fully faithful. -/
theorem full_and_faithful_quasiCoherentDerivedPullback {X Y : Scheme.{u}} (p : X ⟶ Y)
    [QuasiCompact p] [QuasiSeparated p] [CompactSpace Y]
    [IsIso ((adjQ p).unit.app (𝟙_ _))] :
    (Lp p).Full ∧ (Lp p).Faithful := by
  have h (K) := (adjQ p).isIso_unit_app_of_tensorUnit K
  have : IsIso (adjQ p).unit := NatIso.isIso_of_isIso_app _
  exact ⟨(adjQ p).fullyFaithfulLOfIsIsoUnit.full, (adjQ p).fullyFaithfulLOfIsIsoUnit.faithful⟩

section Equivalence

variable {X Y₁ Y₂ W : Scheme.{u}} (p₁ : W ⟶ Y₁) (p₂ : W ⟶ Y₂) (q₁ : Y₁ ⟶ X) (q₂ : Y₂ ⟶ X)
  (hpq : p₁ ≫ q₁ = p₂ ≫ q₂)
  [QuasiCompact p₁] [QuasiSeparated p₁] [QuasiCompact p₂] [QuasiSeparated p₂]
  [QuasiCompact q₁] [QuasiSeparated q₁] [QuasiCompact q₂] [QuasiSeparated q₂]
  [CompactSpace X] [CompactSpace Y₁] [CompactSpace Y₂]
  [IsIso ((adjQ p₁).unit.app (𝟙_ _))] [IsIso ((adjQ p₂).unit.app (𝟙_ _))]
  {N N' : quasiCoherentDerivedCategory Y₁} {M M' : quasiCoherentDerivedCategory Y₂}
  [ExactPairing N' N] [IsIso (ε_ N' N)] [ExactPairing M' M] [IsIso (η_ M' M)]
  (e : M ≅ (Rp p₂).obj ((Lp p₁).obj N)) (e' : N' ≅ (Rp p₁).obj ((Lp p₂).obj M'))

omit [QuasiCompact q₁] [QuasiSeparated q₁] [QuasiCompact q₂] [QuasiSeparated q₂]
  [CompactSpace X] in
include hpq e e' in
/-- The functor $Rp_{2*}\circ Lp_1^*$ carries the $Lq_1^*E_i$ and $Lq_1^*E_i\otimes N$ to the
$Lq_2^*E_i$ and $Lq_2^*E_i\otimes M$, and it is bijective on the morphisms from these objects. -/
private theorem nonempty_iso_and_bijective_pullbackTwistFamily {ι : Type u}
    (E : ι → quasiCoherentDerivedCategory X) (i : ι ⊕ ι) :
    Nonempty (pullbackTwistFamily q₂ E M i ≅
      (Lp p₁ ⋙ Rp p₂).obj (pullbackTwistFamily q₁ E N i)) ∧
    ∀ B, Function.Bijective
      ((Lp p₁ ⋙ Rp p₂).map : (pullbackTwistFamily q₁ E N i ⟶ B) → _) := by
  let := BraidedCategory.exactPairing_swap N' N
  let := BraidedCategory.exactPairing_swap M' M
  obtain ⟨_, _⟩ := full_and_faithful_quasiCoherentDerivedPullback p₁
  obtain ⟨_, _⟩ := full_and_faithful_quasiCoherentDerivedPullback p₂
  let s := ((adjQ p₂).homEquiv _ _).symm e.hom
  let u := ((adjQ p₁).homEquiv _ _).symm e'.hom
  have : IsIso ((Rp p₂).map s) := (adjQ p₂).isIso_map_homEquiv_symm e.hom inferInstance
    inferInstance
  have : IsIso ((Rp p₁).map u) := (adjQ p₁).isIso_map_homEquiv_symm e'.hom inferInstance
    inferInstance
  let θ (i : ι) : (Lp p₂).obj ((Lp q₂).obj (E i)) ≅ (Lp p₁).obj ((Lp q₁).obj (E i)) :=
    (quasiCoherentDerivedPullbackCompIso p₂ q₂ ≪≫ quasiCoherentDerivedPullbackCongr hpq.symm ≪≫
      (quasiCoherentDerivedPullbackCompIso p₁ q₁).symm).app (E i)
  obtain i | i := i
  · exact ⟨(adjQ p₂).nonempty_iso_obj_of_iso (θ i), (adjQ p₂).bijective_comp_map_of_iso (θ i)⟩
  · exact ⟨(adjQ p₂).nonempty_iso_obj_tensor s (θ i),
      Adjunction.bijective_comp_map_tensor_right (adjQ p₁) (adjQ p₂) s u (θ i)⟩

include hpq e e' in
/-- **An equivalence $Rp_{2*}\circ Lp_1^*$.**  Let $p_i\colon W\to Y_i$ and $q_i\colon Y_i\to X$ be
morphisms with $q_1p_1=q_2p_2$ and $\mathcal O=Rp_{i*}\mathcal O$.  Let $N$ and $M$ be invertible
objects of $D_{qc}(Y_1)$ and $D_{qc}(Y_2)$ with $M\cong Rp_{2*}Lp_1^*N$ and
$N^\vee\cong Rp_{1*}Lp_2^*M^\vee$.  Suppose that $K=0$ as soon as
$Rq_{1*}K=0$ and $Rq_{1*}(K\otimes N^\vee)=0$, and similarly on $Y_2$.  Then
$Rp_{2*}\circ Lp_1^*\colon D_{qc}(Y_1)\to D_{qc}(Y_2)$ is an equivalence. -/
theorem isEquivalence_comp_quasiCoherentDerivedPullback [QuasiSeparatedSpace X]
    (h₁ : ∀ K, IsZero ((Rp q₁).obj K) → IsZero ((Rp q₁).obj (K ⊗ N')) → IsZero K)
    (h₂ : ∀ K, IsZero ((Rp q₂).obj K) → IsZero ((Rp q₂).obj (K ⊗ M')) → IsZero K) :
    (Lp p₁ ⋙ Rp p₂).IsEquivalence := by
  let := BraidedCategory.exactPairing_swap N' N
  let := BraidedCategory.exactPairing_swap M' M
  let := commShift_quasiCoherentDerivedPullback p₁ (isQuasicoherent_homology_derivedPullback' p₁)
    (isQuasicoherent_homology_derivedPushforward_of_qcqs p₁)
  have := isTriangulated_quasiCoherentDerivedPullback' p₁
    (isQuasicoherent_homology_derivedPushforward_of_qcqs p₁)
  have (J : Type u) : PreservesColimitsOfShape (Discrete J) (Lp p₁) :=
    have := (adjQ p₁).leftAdjoint_preservesColimits
    inferInstance
  obtain ⟨ι, _, E, hEc, hE⟩ := QcqsGeneration.exists_finite_compact_generators X
  have hc₁ := isCompactObject_pullbackTwistFamily q₁ (N := N) (N' := N') E hEc
  have hc₂ := isCompactObject_pullbackTwistFamily q₂ (N := M) (N' := M') E hEc
  have hg₁ := ObjectProperty.localizingClosure_ofObj_eq_top _ hc₁
    (isWeakTriangulatedGenerator_pullbackTwistFamily q₁ E hE h₁)
  have hg₂ := ObjectProperty.localizingClosure_ofObj_eq_top _ hc₂
    (isWeakTriangulatedGenerator_pullbackTwistFamily q₂ E hE h₂)
  have hF := nonempty_iso_and_bijective_pullbackTwistFamily p₁ p₂ q₁ q₂ hpq e e' E
  obtain ⟨_, _⟩ := (Lp p₁ ⋙ Rp p₂).full_and_faithful_of_localizingClosure hg₁
    (by rintro _ ⟨i⟩; exact hc₁ i)
    (by rintro _ ⟨i⟩; exact (hF i).1.elim fun e ↦
      ObjectProperty.prop_of_iso (P := IsCompactObject.{u}) e (hc₂ i))
    (by rintro _ ⟨i⟩; exact ⟨_, hg₁, fun B _ n ↦ (hF i).2 _⟩)
  exact (Lp p₁ ⋙ Rp p₂).isEquivalence_of_localizingClosure hg₂
    (by rintro _ ⟨i⟩; exact (hF i).1.elim fun e ↦ ⟨_, ⟨e.symm⟩⟩)
end Equivalence

end DCAG.Duality
