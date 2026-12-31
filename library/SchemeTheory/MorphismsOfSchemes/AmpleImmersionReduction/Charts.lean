/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/AmpleImmersionReduction/Charts.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import SchemeTheory.ConstructionsOfSchemes.ProjectiveSpace.Dimension.Basic
public import SchemeTheory.ConstructionsOfSchemes.ProjPolyChart.Away
public import SchemeTheory.ConstructionsOfSchemes.Constructions.ProjectiveSpaceCharts
public import SchemeTheory.MorphismsOfSchemes.AmpleImmersionReduction.Basic

/-!
# The preimages of the standard charts of projective space

Let `p : X ⟶ ℙⁿ_S` be the morphism of generating sections `s₀, …, sₙ` of an invertible module. The
preimage of `D₊(Tᵢ)` is the nonvanishing open `X_{sᵢ}`.

## Main results

* `AlgebraicGeometry.projectiveSpaceOver.irrelevant_coordGrading_le_span_X`: the variables generate
  the irrelevant ideal of `ℤ[T₀, …, Tₙ]`.
* `DCAG.AmpleImmersionReduction.preimage_standardOpen`: the preimage of `D₊(Tᵢ)` is `X_{sᵢ}`.

## References

* [Stacks Project, Tag 01NE](https://stacks.math.columbia.edu/tag/01NE)
* [Stacks Project, Tag 01VS](https://stacks.math.columbia.edu/tag/01VS)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open DCAG.Ample DCAG.ProjectiveFromSections DCAG.AmpleProjectiveImmersion
open DCAG.SectionsToProjectiveSpace

universe u

namespace AlgebraicGeometry.projectiveSpaceOver

attribute [local instance] MvPolynomial.gradedAlgebra

/-- The variables generate the irrelevant ideal of `ℤ[T₀, …, Tₙ]`. -/
theorem irrelevant_coordGrading_le_span_X (n : ℕ) :
    (HomogeneousIdeal.irrelevant (coordGrading.{u} n)).toIdeal ≤
      Ideal.span (Set.range (MvPolynomial.X : Fin (n + 1) → coordRing.{u} n)) := by
  rw [HomogeneousIdeal.toIdeal_irrelevant_le]
  intro d hd q hq
  have hqh : (q : coordRing.{u} n).IsHomogeneous d :=
    (MvPolynomial.mem_homogeneousSubmodule d q).mp hq
  have himg : (Set.range (MvPolynomial.X : Fin (n + 1) → coordRing.{u} n)) =
      MvPolynomial.X '' (Set.univ : Set (Fin (n + 1))) := (Set.image_univ).symm
  rw [Submodule.mem_toAddSubmonoid, himg, MvPolynomial.mem_ideal_span_X_image]
  intro m hm
  have hsum := hqh (MvPolynomial.mem_support_iff.mp hm)
  obtain ⟨j, hj⟩ : ∃ j, m j ≠ 0 := by
    by_contra hcon
    push Not at hcon
    rw [show m = 0 from Finsupp.ext hcon] at hsum
    simp only [map_zero] at hsum
    lia
  exact ⟨j, Set.mem_univ j, hj⟩

end AlgebraicGeometry.projectiveSpaceOver

namespace DCAG.AmpleImmersionReduction

attribute [local instance] MvPolynomial.gradedAlgebra

variable {X : Scheme.{u}} {L : X.Modules} [DCAG.Ample.IsInvertibleModule X L] {n : ℕ}

/-- Let `p : X ⟶ ℙⁿ_S` be given on each `X_{sₖ}` by the ratios of generating sections `s₀, …, sₙ`.
The preimage of `D₊(Tᵢ)` is `X_{sᵢ}`. -/
theorem preimage_standardOpen {S : Scheme.{u}} (s : Fin (n + 1) → Γ(L, ⊤))
    (hs : GeneratesStalks s) (p : X ⟶ projectiveSpaceOver n S)
    (hchart : ∀ k, (nvCover s k).ι ≫ p ≫ projectiveSpaceOver.toIntegralAtUniverse n S =
      toProjectiveSpaceAtUniverse (chartRatio s k) (span_range_chartRatio s k))
    (i : Fin (n + 1)) :
    p ⁻¹ᵁ ProjectiveSpace.standardOpen n S i = nvCover s i := by
  have key : ∀ k, p ⁻¹ᵁ ProjectiveSpace.standardOpen n S i ⊓ nvCover s k =
      nvCover s i ⊓ nvCover s k := by
    intro k
    have h1 : (nvCover s k).ι ⁻¹ᵁ (p ⁻¹ᵁ ProjectiveSpace.standardOpen n S i) =
        (nvCover s k).toScheme.basicOpen (chartRatio s k i) := by
      have hc : (nvCover s k).ι ⁻¹ᵁ (p ⁻¹ᵁ ProjectiveSpace.standardOpen n S i) =
          ((nvCover s k).ι ≫ p ≫ projectiveSpaceOver.toIntegralAtUniverse n S) ⁻¹ᵁ
            Proj.basicOpen (coordGrading.{u} n) (MvPolynomial.X i) := rfl
      rw [hc, hchart k]
      exact DCAG.SectionsToProjectiveSpace.preimage_basicOpen (chartRatio s k)
        (span_range_chartRatio s k) i
    have h2 := congrArg (fun W ↦ (nvCover s k).ι ''ᵁ W) h1
    rw [Scheme.Hom.image_preimage_eq_opensRange_inf, Scheme.Opens.opensRange_ι,
      chartRatio, Scheme.Opens.ι_image_basicOpen_topIso_inv, inf_comm] at h2
    rw [h2]
    exact (DCAG.SectionExtension.nonvanishingOpen_inf_eq_basicOpen (s k) (s i)
      le_rfl (ratio s k i) (ratio_smul s k i).symm).symm
  refine TopologicalSpace.Opens.ext (Set.ext fun x ↦ ?_)
  obtain ⟨k, hk⟩ := exists_mem_nvCover_of_generatesStalks s hs x
  have h := SetLike.ext_iff.mp (key k) x
  exact ⟨fun hx ↦ (h.mp ⟨hx, hk⟩).1, fun hx ↦ (h.mpr ⟨hx, hk⟩).1⟩

/-- If `X_{sᵢ}` has a closed immersion into an open part of `D₊(Tᵢ)` that agrees with `p`, it has an
immersion into `D₊(Tᵢ)` that agrees with `p`. -/
theorem exists_isImmersion_standardOpen_of_isClosedImmersion_le {S : Scheme.{u}}
    (s : Fin (n + 1) → Γ(L, ⊤)) (p : X ⟶ projectiveSpaceOver n S) (i : Fin (n + 1))
    (V : (projectiveSpaceOver n S).Opens)
    (hV : V ≤ ProjectiveSpace.standardOpen n S i)
    (g : (nvCover s i).toScheme ⟶ V.toScheme) [IsClosedImmersion g]
    (hfac : g ≫ V.ι = (nvCover s i).ι ≫ p) :
    ∃ g' : (nvCover s i).toScheme ⟶ (ProjectiveSpace.standardOpen n S i).toScheme,
      IsImmersion g' ∧
        g' ≫ (ProjectiveSpace.standardOpen n S i).ι = (nvCover s i).ι ≫ p :=
  ⟨g ≫ (projectiveSpaceOver n S).homOfLE hV, inferInstance, by
    rw [Category.assoc, Scheme.homOfLE_ι, hfac]⟩

end DCAG.AmpleImmersionReduction
