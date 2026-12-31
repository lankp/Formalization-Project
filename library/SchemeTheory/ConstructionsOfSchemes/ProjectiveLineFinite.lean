/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Preliminaries.Topology.Dimension.CatenaryOfDimensionFunction
import Mathlib.Algebra.Colimit.Ring
import Preliminaries.CommutativeAlgebra.Algebra.DirectLimit.IsDirectedColimit
import SchemeTheory.LimitsOfSchemes.DescendingMorphisms.Relative
public import Mathlib.AlgebraicGeometry.Morphisms.Finite
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
import SchemeTheory.EtaleCohomology.CohomologicalDimension.ProjectiveLineCompactification
import SchemeTheory.LimitsOfSchemes.DescendingMorphisms.Finite
public import SchemeTheory.MoreOnMorphisms.Morphisms.FibreDimension.Basic
import SchemeTheory.MorphismsOfSchemes.Integral.Dimension
import SchemeTheory.Schemes.Glueing.ProjectiveLineProper
public import SchemeTheory.Schemes.Glueing.ProjectiveLine

/-!
# Schemes finite over the projective line

Let `W` be a scheme over `Spec A` that is the union of two affine open subschemes `Spec C₁` and
`Spec C₂` with affine intersection `Spec C₀`.  Two ring maps `A[t] ⟶ C₁` and `A[t⁻¹] ⟶ C₂` which
agree in `C₀`, and for which `Spec C₀` is the locus where the image of `t`, respectively of `t⁻¹`,
is invertible, glue to a morphism `W ⟶ ℙ¹_A`.  If both ring maps are finite, this morphism is
finite.  Hence `W` is proper over `Spec A`, with fibres of dimension at most one.

## Main results

* `AlgebraicGeometry.exists_isFinite_hom_projectiveLine`: the finite morphism `W ⟶ ℙ¹_A`.
* `AlgebraicGeometry.isProper_of_isFinite_hom_projectiveLine`: a scheme finite over `ℙ¹_A` is proper
  over `Spec A`.
* `AlgebraicGeometry.fiberDimension_le_one_of_isFinite_hom_projectiveLine`: its fibres have
  dimension at most one.

## References

* [Stacks Project](https://stacks.math.columbia.edu), Tags 01NG, 01WI, 01WN and 01WL.

## Tags

projective line, finite morphism, proper morphism, dimension of the fibres
-/

public section

open CategoryTheory CategoryTheory.Limits Polynomial TopologicalSpace

universe u

namespace AlgebraicGeometry

variable {A : Type u} [CommRing A]

section Glueing

variable {W : Scheme.{u}} {C₁ C₂ C₀ : Type u} [CommRing C₁] [CommRing C₂] [CommRing C₀]
  {j₁ : Spec (.of C₁) ⟶ W} {j₂ : Spec (.of C₂) ⟶ W} [IsOpenImmersion j₁] [IsOpenImmersion j₂]
  {i₁ : C₁ →+* C₀} {i₂ : C₂ →+* C₀} {φ₁ : A[X] →+* C₁} {φ₂ : A[X] →+* C₂}

/-- The morphisms from `Spec C₁` and `Spec C₂` to the two charts of the projective line agree on
`Spec C₀`. -/
private theorem specMap_comp_projectiveLineXChart (hC : ∀ a, i₁ (φ₁ (C a)) = i₂ (φ₂ (C a)))
    (hX : i₁ (φ₁ X) * i₂ (φ₂ X) = 1) :
    Spec.map (CommRingCat.ofHom i₁) ≫ Spec.map (CommRingCat.ofHom φ₁) ≫ projectiveLineXChart A =
      Spec.map (CommRingCat.ofHom i₂) ≫ Spec.map (CommRingCat.ofHom φ₂) ≫
        projectiveLineYChart A := by
  let θ : LaurentPolynomial A →+* C₀ :=
    LaurentPolynomial.eval₂ (i₁.comp (φ₁.comp C)) (Units.mkOfMulEqOne _ _ hX)
  have h₁ : i₁.comp φ₁ = θ.comp (Polynomial.toLaurent (R := A)) :=
    Polynomial.ringHom_ext (fun a ↦ by simp [θ, LaurentPolynomial.eval₂_C]) (by simp [θ])
  have h₂ : i₂.comp φ₂ = θ.comp (projectiveLineOverlapInverseCoordinate A).toRingHom := by
    refine Polynomial.ringHom_ext (fun a ↦ ?_) ?_
    · simp [θ, projectiveLineOverlapInverseCoordinate, LaurentPolynomial.eval₂_C, hC]
    · have : projectiveLineOverlapInverseCoordinate A X = LaurentPolynomial.T (-1) := by
        simp [projectiveLineOverlapInverseCoordinate]
      simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_comp, RingHom.coe_coe, Function.comp_apply,
        this, θ, LaurentPolynomial.eval₂_T]
      exact (congrArg Units.val (zpow_neg_one (Units.mkOfMulEqOne _ _ hX))).symm
  rw [← Spec.map_comp_assoc, ← Spec.map_comp_assoc, ← CommRingCat.ofHom_comp,
    ← CommRingCat.ofHom_comp, h₁, h₂, CommRingCat.ofHom_comp, CommRingCat.ofHom_comp,
    Spec.map_comp_assoc, Spec.map_comp_assoc, (isPullback_projectiveLineCharts A).w]

/-- In the first chart of the projective line, the second chart is the locus where the coordinate is
invertible. -/
private theorem projectiveLineXChart_mem_range_yChart_iff (p : PrimeSpectrum A[X]) :
    projectiveLineXChart A p ∈ Set.range (projectiveLineYChart A) ↔
      (Polynomial.X : A[X]) ∉ p.asIdeal := by
  have h := isPullback_projectiveLineCharts A
  rw [← mem_range_projectiveLinePuncturedChart_iff A p, ← h.isoPullback_hom_fst]
  have : Set.range (h.isoPullback.hom ≫ pullback.fst (projectiveLineXChart A)
      (projectiveLineYChart A)) = Set.range (pullback.fst (projectiveLineXChart A)
        (projectiveLineYChart A)) := by
    rw [Scheme.Hom.comp_base, TopCat.coe_comp, Set.range_comp,
      h.isoPullback.hom.surjective.range_eq, Set.image_univ]
  exact (Set.ext_iff.1 (this.trans (Scheme.Pullback.range_fst ..)) p).symm

/-- A morphism `h : W ⟶ Y` which on the open subschemes `V₁` and `V₂` covering `W` is given by
morphisms to the open subschemes `Y₁` and `Y₂` of `Y` restricts to a cartesian square over `Y₁` if
the points of `V₂` that map to `Y₁` lie in `V₁`. -/
private theorem isPullback_of_opensRange_sup_eq_top {Y V₁ V₂ Y₁ Y₂ : Scheme.{u}} {h : W ⟶ Y}
    {j₁ : V₁ ⟶ W} {j₂ : V₂ ⟶ W} {y₁ : Y₁ ⟶ Y} {y₂ : Y₂ ⟶ Y} [IsOpenImmersion j₁]
    [IsOpenImmersion j₂] [IsOpenImmersion y₁] {g₁ : V₁ ⟶ Y₁} {g₂ : V₂ ⟶ Y₂}
    (hcov : j₁.opensRange ⊔ j₂.opensRange = ⊤) (w₁ : j₁ ≫ h = g₁ ≫ y₁) (w₂ : j₂ ≫ h = g₂ ≫ y₂)
    (hr : ∀ v, y₂ (g₂ v) ∈ Set.range y₁ → j₂ v ∈ Set.range j₁) : IsPullback g₁ j₁ y₁ h := by
  refine IsOpenImmersion.isPullback _ _ _ _ w₁ (Opens.ext (Set.ext fun z ↦ ⟨fun hz ↦ ?_, ?_⟩))
  · obtain hz' | ⟨v, rfl⟩ : z ∈ j₁.opensRange ⊔ j₂.opensRange := hcov ▸ trivial
    · exact hz'
    · refine hr v ?_
      rw [← Scheme.Hom.comp_apply, ← w₂, Scheme.Hom.comp_apply]
      exact hz
  · rintro ⟨v, rfl⟩
    exact ⟨g₁ v, by rw [← Scheme.Hom.comp_apply, ← w₁, Scheme.Hom.comp_apply]⟩

/-- The covering of `W` by two open subschemes whose union is `W`. -/
private def openCoverOfSup {V₁ V₂ : Scheme.{u}} {j₁ : V₁ ⟶ W} {j₂ : V₂ ⟶ W} [IsOpenImmersion j₁]
    [IsOpenImmersion j₂] (hcov : j₁.opensRange ⊔ j₂.opensRange = ⊤) : W.OpenCover :=
  .mkOfCovers Bool (fun b ↦ match b with | false => V₁ | true => V₂)
    (fun b ↦ match b with | false => j₁ | true => j₂) (fun z ↦ by
      obtain ⟨v, hv⟩ | ⟨v, hv⟩ : z ∈ j₁.opensRange ⊔ j₂.opensRange := hcov ▸ trivial
      · exact ⟨false, v, hv⟩
      · exact ⟨true, v, hv⟩) (fun b ↦ match b with | false => ‹_› | true => ‹_›)

/-- Morphisms from `Spec C₁` and `Spec C₂` to `Y` which agree on the intersection `Spec C₀` glue to
a morphism from `W`. -/
private theorem exists_hom_comp_eq_of_isPullback {Y : Scheme.{u}}
    (hcov : j₁.opensRange ⊔ j₂.opensRange = ⊤)
    (sq : IsPullback (Spec.map (CommRingCat.ofHom i₁)) (Spec.map (CommRingCat.ofHom i₂)) j₁ j₂)
    {g₁ : Spec (.of C₁) ⟶ Y} {g₂ : Spec (.of C₂) ⟶ Y}
    (hg : Spec.map (CommRingCat.ofHom i₁) ≫ g₁ = Spec.map (CommRingCat.ofHom i₂) ≫ g₂) :
    ∃ h : W ⟶ Y, j₁ ≫ h = g₁ ∧ j₂ ≫ h = g₂ := by
  let 𝒰 := openCoverOfSup hcov
  let g (b : Bool) : 𝒰.X b ⟶ Y := match b with | false => g₁ | true => g₂
  refine ⟨𝒰.glueMorphisms g ?_, 𝒰.ι_glueMorphisms _ _ false, 𝒰.ι_glueMorphisms _ _ true⟩
  rintro (_ | _) (_ | _)
  · exact congrArg (· ≫ _) ((cancel_mono j₁).1 pullback.condition)
  · exact (cancel_epi sq.isoPullback.hom).1 ((sq.isoPullback_hom_fst_assoc _).trans
      (hg.trans (sq.isoPullback_hom_snd_assoc _).symm))
  · exact (cancel_epi sq.flip.isoPullback.hom).1 ((sq.flip.isoPullback_hom_fst_assoc _).trans
      (hg.symm.trans (sq.flip.isoPullback_hom_snd_assoc _).symm))
  · exact congrArg (· ≫ _) ((cancel_mono j₂).1 pullback.condition)

omit [IsOpenImmersion j₁] [IsOpenImmersion j₂] in
/-- A morphism to the projective line which over the two charts is given by finite ring maps is
finite. -/
private theorem isFinite_of_isPullback_projectiveLineCharts {h : W ⟶ projectiveLine A}
    (q₁ : IsPullback j₁ (Spec.map (CommRingCat.ofHom φ₁)) h (projectiveLineXChart A))
    (q₂ : IsPullback j₂ (Spec.map (CommRingCat.ofHom φ₂)) h (projectiveLineYChart A))
    (h₁ : φ₁.Finite) (h₂ : φ₂.Finite) : IsFinite h := by
  have := isZariskiLocalAtTarget_isFinite.{u}
  have := (IsFinite.SpecMap_iff (CommRingCat.ofHom φ₁)).2 h₁
  have := (IsFinite.SpecMap_iff (CommRingCat.ofHom φ₂)).2 h₂
  refine (IsZariskiLocalAtTarget.iff_of_openCover (P := @IsFinite)
    (openCoverOfSup
      (opensRange_projectiveLineXChart_sup_opensRange_projectiveLineYChart A))).2 ?_
  rintro (_ | _)
  · change IsFinite (pullback.snd h (projectiveLineXChart A))
    rw [← q₁.isoPullback_inv_snd]
    infer_instance
  · change IsFinite (pullback.snd h (projectiveLineYChart A))
    rw [← q₂.isoPullback_inv_snd]
    infer_instance

/-- **A finite morphism to the projective line**: let `p : W ⟶ Spec A` be a morphism such that `W`
is the union of two affine open subschemes `Spec C₁` and `Spec C₂` with intersection `Spec C₀`.
Let `A[t] ⟶ C₁` and `A[t⁻¹] ⟶ C₂` be finite homomorphisms of `A`-algebras such that the images of
`t` and `t⁻¹` in `C₀` are inverse to each other and the loci in `Spec C₁` and `Spec C₂` where the
images of `t` and `t⁻¹` are invertible lie in `Spec C₀`.  Then the two morphisms of spectra glue to
a finite morphism `W ⟶ ℙ¹_A` over `Spec A`. -/
theorem exists_isFinite_hom_projectiveLine {p : W ⟶ Spec (.of A)}
    (hcov : j₁.opensRange ⊔ j₂.opensRange = ⊤)
    (sq : IsPullback (Spec.map (CommRingCat.ofHom i₁)) (Spec.map (CommRingCat.ofHom i₂)) j₁ j₂)
    (hp₁ : j₁ ≫ p = Spec.map (CommRingCat.ofHom (φ₁.comp C)))
    (hp₂ : j₂ ≫ p = Spec.map (CommRingCat.ofHom (φ₂.comp C)))
    (hX : i₁ (φ₁ X) * i₂ (φ₂ X) = 1) (h₁ : φ₁.Finite) (h₂ : φ₂.Finite)
    (hr₁ : ∀ q : PrimeSpectrum C₁, φ₁ X ∉ q.asIdeal → q ∈ Set.range (PrimeSpectrum.comap i₁))
    (hr₂ : ∀ q : PrimeSpectrum C₂, φ₂ X ∉ q.asIdeal → q ∈ Set.range (PrimeSpectrum.comap i₂)) :
    ∃ h : W ⟶ projectiveLine A, IsFinite h ∧ h ≫ (projectiveLine A ↘ Spec (.of A)) = p := by
  have hC (a : A) : i₁ (φ₁ (C a)) = i₂ (φ₂ (C a)) := by
    have := (Category.assoc _ _ p).symm.trans ((congrArg (· ≫ p) sq.w).trans (Category.assoc _ _ p))
    rw [hp₁, hp₂, ← Spec.map_comp, ← Spec.map_comp] at this
    exact congrArg (fun f ↦ f.hom a) (Spec.map_injective this)
  obtain ⟨h, w₁, w₂⟩ :=
    exists_hom_comp_eq_of_isPullback hcov sq (specMap_comp_projectiveLineXChart hC hX)
  have hw (c : Spec (.of C₀)) : j₁ (Spec.map (CommRingCat.ofHom i₁) c) =
      j₂ (Spec.map (CommRingCat.ofHom i₂) c) := by
    rw [← Scheme.Hom.comp_apply, sq.w, Scheme.Hom.comp_apply]
  have q₁ : IsPullback j₁ (Spec.map (CommRingCat.ofHom φ₁)) h (projectiveLineXChart A) :=
    (isPullback_of_opensRange_sup_eq_top hcov w₁ w₂ fun v hv ↦ by
      obtain ⟨c, hc⟩ := hr₂ v ((projectiveLineYChart_mem_range_xChart_iff A _).1 hv)
      exact ⟨_, (hw c).trans (congrArg j₂ hc)⟩).flip
  have q₂ : IsPullback j₂ (Spec.map (CommRingCat.ofHom φ₂)) h (projectiveLineYChart A) :=
    (isPullback_of_opensRange_sup_eq_top ((sup_comm _ _).trans hcov) w₂ w₁ fun v hv ↦ by
      obtain ⟨c, hc⟩ := hr₁ v ((projectiveLineXChart_mem_range_yChart_iff _).1 hv)
      exact ⟨_, (hw c).symm.trans (congrArg j₁ hc)⟩).flip
  refine ⟨h, isFinite_of_isPullback_projectiveLineCharts q₁ q₂ h₁ h₂, ?_⟩
  refine (openCoverOfSup hcov).hom_ext _ _ fun b ↦ ?_
  match b with
  | false =>
    change j₁ ≫ h ≫ _ = j₁ ≫ p
    rw [reassoc_of% w₁, hp₁, projectiveLineXChart_comp_structureMorphism]
    exact (Spec.map_comp _ _).symm
  | true =>
    change j₂ ≫ h ≫ _ = j₂ ≫ p
    rw [reassoc_of% w₂, hp₂, projectiveLineYChart_comp_structureMorphism]
    exact (Spec.map_comp _ _).symm

end Glueing

/-! ### Properness and the dimension of the fibres -/

variable {W : Scheme.{u}}

/-- A scheme with a finite morphism to `ℙ¹_A` is proper over `Spec A`. -/
theorem isProper_of_isFinite_hom_projectiveLine (h : W ⟶ projectiveLine A) [IsFinite h] :
    IsProper (h ≫ (projectiveLine A ↘ Spec (.of A))) :=
  inferInstance

/-- The fibres over `Spec A` of a scheme with a finite morphism to `ℙ¹_A` have dimension at most
one: they are finite over the fibres of `ℙ¹_A`. -/
theorem fiberDimension_le_one_of_isFinite_hom_projectiveLine (h : W ⟶ projectiveLine A)
    [IsFinite h] (z : Spec (.of A)) :
    (h ≫ (projectiveLine A ↘ Spec (.of A))).fiberDimension z ≤ 1 := by
  let q := projectiveLine A ↘ Spec (.of A)
  let k := pullback.map (h ≫ q) ((Spec (.of A)).fromSpecResidueField z) q
    ((Spec (.of A)).fromSpecResidueField z) h (𝟙 _) (𝟙 _) (by simp) (by simp)
  have sq : IsPullback k (pullback.fst _ _) (pullback.fst _ _) h :=
    .of_right (by simpa [k] using (IsPullback.of_hasPullback (h ≫ q) _).flip) (by simp [k])
      (IsPullback.of_hasPullback q ((Spec (.of A)).fromSpecResidueField z)).flip
  have : IsFinite k := MorphismProperty.of_isPullback sq.flip ‹_›
  exact (topologicalKrullDim_le_of_isIntegralHom k).trans
    (topologicalKrullDim_fiber_projectiveLine_le_one A z)

end AlgebraicGeometry
