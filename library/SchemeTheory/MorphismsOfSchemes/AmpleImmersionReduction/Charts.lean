/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/AmpleImmersionReduction/Charts.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.RingTheory.MvPolynomial.Ideal
public import SchemeTheory.MorphismsOfSchemes.AmpleImmersionReduction.Basic

/-!
# The standard charts of the morphism to projective space, and step 4 of Stacks Tag 01VS

Step 4 of the proof of [Stacks, Tag 01VS] has two halves. The first is a comparison of
coordinates: for the morphism `p : X ⟶ ℙⁿ_S` attached by [Stacks, Tag 01NE] to a generating family
`s₀, …, sₙ` of global sections of an invertible `𝒪_X`-module, the preimage of the `i`-th standard
chart of `ℙⁿ_S` is exactly the nonvanishing open `X_{sᵢ}`. The second is an assembly: given that, a
morphism which is an immersion into each standard chart is an immersion.

Both halves are proved here, unconditionally in ampleness and in the finite type hypothesis.
Together they localise `DCAG.AmpleImmersionReduction.ChartImmersion` — one of the four named
inputs of `library/SchemeTheory/MorphismsOfSchemes/AmpleImmersionReduction/Basic.lean` — to
`DCAG.AmpleImmersionReduction.ChartwiseImmersion`, which says only that the restriction of `p` to
each chart `X_{sᵢ}` is an immersion into the `i`-th chart of `ℙⁿ_S`. The two are *equivalent*; what
the localisation buys is that the surviving condition is local on the target, hence — the charts
being affine for the family step 1 produces — a statement about a ring map, which is the form step
2 of the source answers it in. No claim is made that it is a smaller statement.

## The comparison of coordinates

The morphism is pinned on every chart: on `X_{s_k}` it is the morphism attached to the ratio family
`sⱼ / s_k`, which is what
`DCAG.ProjGlobalSectionsAppTop.exists_hom_projectiveSpaceOver_of_generatesStalks` produces. The
preimage of `D₊(Tᵢ)` under *that* morphism is the basic open of its `i`-th member
(`DCAG.SectionsToProjectiveSpace.preimage_basicOpen`), namely `X.basicOpen (sᵢ / s_k)`, and that
basic open is `X_{sᵢ} ⊓ X_{s_k}` by
`DCAG.SectionExtension.nonvanishingOpen_inf_eq_basicOpen`. So

`p ⁻¹ᵁ (i-th chart) ⊓ X_{s_k} = X_{sᵢ} ⊓ X_{s_k}` for every `k`,

and the `X_{s_k}` cover `X`, which gives the identification. **Every chart is used to identify one
chart**: the inclusion `X_{sᵢ} ≤ p ⁻¹ᵁ (i-th chart)` needs only `k = i` and `sᵢ / sᵢ = 1`, but the
reverse inclusion needs the pinning at every `k`.

## The assembly

`AlgebraicGeometry.IsImmersion` is Zariski local on the target, and the standard charts cover
`ℙⁿ_S` because the variables span the irrelevant ideal of `ℤ[T₀, …, Tₙ]` — every homogeneous
polynomial of positive degree lies in the ideal they generate, since
`MvPolynomial.homogeneousSubmodule` in degree one is their span. An immersion into the `i`-th chart
followed by the open immersion of that chart is an immersion, so locality concludes. This is the
source's appeal to [Stacks, Tag 02V0].

The chartwise condition asks for an *immersion*, not a closed immersion: step 2 of the source
produces a closed immersion into the affine open `Vᵢ ×_ℤ D₊(Tᵢ)` of the `i`-th chart, whose image
need not be closed in the whole chart. Asking for a closed immersion there would be a condition the
source's own argument does not supply.

## Main definitions

* `AlgebraicGeometry.projectiveSpaceOver.standardChart`: the `i`-th standard chart of `ℙⁿ_S`, the
  preimage of `D₊(Tᵢ)` along the projection to the integral model.

## Main results

* `DCAG.AmpleImmersionReduction.preimage_standardChart`: **the comparison of coordinates**,
  `p ⁻¹ᵁ (i-th chart) = X_{sᵢ}`.
* `DCAG.AmpleImmersionReduction.exists_isImmersion_standardChart_of_isClosedImmersion_le`: the
  chartwise condition from a closed immersion into an open part of the chart, which is the shape
  step 2 of the source delivers.

## Implementation notes

The chart restriction is presented as a *factorisation* — a morphism `X_{sᵢ} ⟶ (i-th chart)`
composing with the chart's inclusion to `(X_{sᵢ}).ι ≫ p` — rather than as
`AlgebraicGeometry.Scheme.Hom.resLE`. The two agree, the inclusion of an open being a
monomorphism, but the factorisation form carries no inequality of opens in its type and so needs no
transport along `DCAG.AmpleImmersionReduction.preimage_standardChart`.

The two `CategoryTheory.MorphismProperty` instances built inside the assembly are the ones instance
search does not find for `AlgebraicGeometry.IsImmersion` against
`AlgebraicGeometry.IsOpenImmersion`; only the `⊤`-flavoured
`CategoryTheory.MorphismProperty.HasOfPostcompProperty` is registered in Mathlib.

## References

* [Stacks Project, Tag 01VS](https://stacks.math.columbia.edu/tag/01VS)
* [Stacks Project, Tag 01NE](https://stacks.math.columbia.edu/tag/01NE)
* [Stacks Project, Tag 02V0](https://stacks.math.columbia.edu/tag/02V0)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open DCAG.Ample DCAG.ProjectiveFromSections DCAG.AmpleProjectiveImmersion
open DCAG.SectionsToProjectiveSpace

universe u

namespace AlgebraicGeometry.projectiveSpaceOver

attribute [local instance] MvPolynomial.gradedAlgebra

/-- **The `i`-th standard chart of `ℙⁿ_S`**: the preimage of the standard open `D₊(Tᵢ)` of the
integral model along the projection `ℙⁿ_S ⟶ ℙⁿ_ℤ`. These are the opens over which the source of
[Stacks, Tag 01VS] compares coordinates in step 4. -/
def standardChart (n : ℕ) (S : Scheme.{u}) (i : Fin (n + 1)) :
    (projectiveSpaceOver n S).Opens :=
  toIntegralAtUniverse n S ⁻¹ᵁ Proj.basicOpen (coordGrading.{u} n) (MvPolynomial.X i)

/-- **The variables span the irrelevant ideal of `ℤ[T₀, …, Tₙ]`.** A homogeneous polynomial of
positive degree has every member of its support of positive total degree, hence divisible by some
variable. -/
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
    by_contra! hcon
    rw [show m = 0 from Finsupp.ext hcon] at hsum
    simp only [map_zero] at hsum
    omega
  exact ⟨j, Set.mem_univ j, hj⟩

end AlgebraicGeometry.projectiveSpaceOver

namespace DCAG.AmpleImmersionReduction

attribute [local instance] MvPolynomial.gradedAlgebra

variable {X : Scheme.{u}} {L : X.Modules} [DCAG.Ample.IsInvertibleModule X L] {n : ℕ}

/-! ### The comparison of coordinates -/

/-- **The preimage of the `i`-th standard chart of `ℙⁿ_S` is `X_{sᵢ}`**, for the morphism of
[Stacks, Tag 01NE] attached to a generating family `s` of global sections of an invertible
`𝒪_X`-module. This is the first half of step 4 of the proof of [Stacks, Tag 01VS], and it is
unconditional: no ampleness and no finite type hypothesis occurs.

The hypothesis `hchart` is the pinning that
`DCAG.ProjGlobalSectionsAppTop.exists_hom_projectiveSpaceOver_of_generatesStalks` supplies, and
every one of its instances is used: on `X_{s_k}` the morphism is the one of the ratio family, whose
preimage of `D₊(Tᵢ)` is `X.basicOpen (sᵢ / s_k) = X_{sᵢ} ⊓ X_{s_k}`. -/
theorem preimage_standardChart {S : Scheme.{u}} (s : Fin (n + 1) → Γ(L, ⊤))
    (hs : GeneratesStalks s) (p : X ⟶ projectiveSpaceOver n S)
    (hchart : ∀ k, (nvCover s k).ι ≫ p ≫ projectiveSpaceOver.toIntegralAtUniverse n S =
      toProjectiveSpaceAtUniverse (chartRatio s k) (span_range_chartRatio s k))
    (i : Fin (n + 1)) :
    p ⁻¹ᵁ projectiveSpaceOver.standardChart n S i = nvCover s i := by
  have key : ∀ k, p ⁻¹ᵁ projectiveSpaceOver.standardChart n S i ⊓ nvCover s k =
      nvCover s i ⊓ nvCover s k := by
    intro k
    have h1 : (nvCover s k).ι ⁻¹ᵁ (p ⁻¹ᵁ projectiveSpaceOver.standardChart n S i) =
        (nvCover s k).toScheme.basicOpen (chartRatio s k i) := by
      have hc : (nvCover s k).ι ⁻¹ᵁ (p ⁻¹ᵁ projectiveSpaceOver.standardChart n S i) =
          ((nvCover s k).ι ≫ p ≫ projectiveSpaceOver.toIntegralAtUniverse n S) ⁻¹ᵁ
            Proj.basicOpen (coordGrading.{u} n) (MvPolynomial.X i) := rfl
      rw [hc, hchart k]
      exact DCAG.SectionsToProjectiveSpace.preimage_basicOpen (chartRatio s k)
        (span_range_chartRatio s k) i
    have h2 := congrArg (fun W => (nvCover s k).ι ''ᵁ W) h1
    rw [Scheme.Hom.image_preimage_eq_opensRange_inf, Scheme.Opens.opensRange_ι,
      chartRatio, Scheme.Opens.ι_image_basicOpen_topIso_inv, inf_comm] at h2
    rw [h2]
    exact (DCAG.SectionExtension.nonvanishingOpen_inf_eq_basicOpen (s k) (s i)
      le_rfl (ratio s k i) (ratio_smul s k i).symm).symm
  refine TopologicalSpace.Opens.ext (Set.ext fun x => ?_)
  obtain ⟨k, hk⟩ := exists_mem_nvCover_of_generatesStalks s hs x
  have h := SetLike.ext_iff.mp (key k) x
  exact ⟨fun hx => (h.mp ⟨hx, hk⟩).1, fun hx => (h.mpr ⟨hx, hk⟩).1⟩

/-! ### Step 4 of the proof of Stacks Tag 01VS -/

/-- **The chartwise condition from a closed immersion into an open part of the chart.** This is the
shape step 2 of the proof of [Stacks, Tag 01VS] delivers it in: the chart `X_{sᵢ}` maps into the
affine open `Vᵢ ×_ℤ D₊(Tᵢ)` of the `i`-th chart of `ℙⁿ_S`, where `Vᵢ` is the affine open of `S`
that `DCAG.AmpleChartsOverBase.exists_generating_family_over_of_isAmple` produces, and the ring
map is surjective there, not on the whole chart.

So the hypothesis of
`DCAG.AmpleImmersionReduction.isImmersion_of_isImmersion_standardChart` need only be met by a
closed immersion into *some* open subscheme of the chart, which is what this supplies. -/
theorem exists_isImmersion_standardChart_of_isClosedImmersion_le {S : Scheme.{u}}
    (s : Fin (n + 1) → Γ(L, ⊤)) (p : X ⟶ projectiveSpaceOver n S) (i : Fin (n + 1))
    (V : (projectiveSpaceOver n S).Opens)
    (hV : V ≤ projectiveSpaceOver.standardChart n S i)
    (g : (nvCover s i).toScheme ⟶ V.toScheme) [IsClosedImmersion g]
    (hfac : g ≫ V.ι = (nvCover s i).ι ≫ p) :
    ∃ g' : (nvCover s i).toScheme ⟶ (projectiveSpaceOver.standardChart n S i).toScheme,
      IsImmersion g' ∧
        g' ≫ (projectiveSpaceOver.standardChart n S i).ι = (nvCover s i).ι ≫ p :=
  ⟨g ≫ (projectiveSpaceOver n S).homOfLE hV, inferInstance, by
    rw [Category.assoc, Scheme.homOfLE_ι, hfac]⟩

end DCAG.AmpleImmersionReduction

end
