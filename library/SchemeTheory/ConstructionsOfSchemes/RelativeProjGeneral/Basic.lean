/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/RelativeProjGeneral/Basic.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs, and revised to its conventions.
-/
module

public import SchemeTheory.ConstructionsOfSchemes.RelativeProjGlue.Basic

/-!
# Relative Proj over an arbitrary inclusion of affine opens

For every inclusion of affine opens of `S` the square of the spectra `Proj Γ(U, 𝒜)` is cartesian,
and the charts of `Proj_S(𝒜)` are compatible with it ([Stacks, Tag 01NO], [Stacks, Tag 01NP]).

## Main results

* `DCAG.AlgebraicGeometry.RelativeProjGeneral.irrelevant_le_map_res_of_le_opens`: For every
  inclusion of affine opens, the irrelevant ideal of the target of the restriction map of a
  quasi-coherent graded algebra lies in the image of that of the source.
* `DCAG.AlgebraicGeometry.RelativeProjGeneral.mapDomain_res_eq_top_of_le_opens`: Tag 01NO, the
  everywhere-defined morphism, for an arbitrary inclusion of affine opens.
* `DCAG.AlgebraicGeometry.RelativeProjGeneral.transition_comp_chart_of_le_opens`: The charts are
  compatible with the transitions, for an arbitrary inclusion of affine opens.
* `DCAG.AlgebraicGeometry.RelativeProjGeneral.isPullback_transition_of_le_opens`: Tag 01NO: the
  square of a nested pair of affine opens is cartesian, for an arbitrary inclusion.
* `DCAG.AlgebraicGeometry.RelativeProjGeneral.isOpenImmersion_transition_of_le_opens`: The
  transition morphism of an arbitrary inclusion of affine opens is an open immersion, being the base
  change of the inclusion of the affine opens.

## References

* [Stacks Project, Tag 01N2](https://stacks.math.columbia.edu/tag/01N2)
* [Stacks Project, Tag 01NO](https://stacks.math.columbia.edu/tag/01NO)
* [Stacks Project, Tag 01NP](https://stacks.math.columbia.edu/tag/01NP)
* [Stacks Project, Tag 01NQ](https://stacks.math.columbia.edu/tag/01NQ)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits HomogeneousIdeal
open TopologicalSpace Opposite
open DCAG.AlgebraicGeometry.ProjShared DCAG.AlgebraicGeometry.RelativeProj
open DCAG.AlgebraicGeometry.RelativeProjGlue

namespace DCAG.AlgebraicGeometry.RelativeProjGeneral

universe u

section Base

variable {S : Scheme.{u}}

/-- Restricting a section of the bigger open does not change its basic open, provided that basic
open is already contained in the smaller one. -/
theorem basicOpen_res_of_le {U V : S.Opens} (h : U ≤ V) (f : Γ(S, V))
    (hf : S.basicOpen f ≤ U) :
    S.basicOpen (S.presheaf.map (homOfLE h).op f) = S.basicOpen f :=
  (S.basicOpen_res f (homOfLE h).op).trans (inf_eq_right.mpr hf)

/-- The restrictions to `U` of the sections over `V` whose basic open lies in `U` generate the unit
ideal of `Γ(S, U)`. -/
theorem span_res_sections_eq_top {U V : S.AffineZariskiSite}
    (h : U.toOpens ≤ V.toOpens) :
    Ideal.span {g : Γ(S, U.toOpens) | ∃ f : Γ(S, V.toOpens), S.basicOpen f ≤ U.toOpens ∧
      S.presheaf.map (homOfLE h).op f = g} = ⊤ := by
  rw [← U.2.self_le_iSup_basicOpen_iff]
  intro x hx
  obtain ⟨f, hfU, hxf⟩ := V.2.exists_basicOpen_le (V := U.toOpens) ⟨x, hx⟩ (h hx)
  refine TopologicalSpace.Opens.mem_iSup.mpr ⟨⟨_, ⟨f, hfU, rfl⟩⟩, ?_⟩
  rw [basicOpen_res_of_le h f hfU]
  exact hxf

end Base

section Relative

variable {S : Scheme.{u}} (𝒜 : GradedAlgebra S)

/-- Quasi-coherence read at an affine open presented as a basic open: if `W` *is* the basic open
of `f` in `U`, then the sections over `W` are the localization of the sections over `U` away from
the image of `f`. -/
theorem isLocalization_res_of_eq {U W : S.AffineZariskiSite} (f : Γ(S, U.toOpens))
    (hW : W = U.basicOpen f) (hWU : W.toOpens ≤ U.toOpens) :
    letI : Algebra (𝒜.ring U) (𝒜.ring W) := 𝒜.algebra hWU
    IsLocalization.Away (𝒜.str U f) (𝒜.ring W) := by
  subst hW
  exact 𝒜.isLocalization U f

/-- Let `U ⊆ V` be affine opens and let `W` be an affine open that is both the basic open of a
section `f` over `V` and that of a section `g` over `U`, compatibly with the structure morphisms. A
homogeneous element `b` of degree `d` over `U`, multiplied by a power of the image of `g`, is a
multiple of the restriction of a homogeneous element of degree `d` over `V`. -/
theorem exists_pow_mul_eq_res {U V W : S.AffineZariskiSite} (h : U.toOpens ≤ V.toOpens)
    (hWU : W.toOpens ≤ U.toOpens) (f : Γ(S, V.toOpens)) (g : Γ(S, U.toOpens))
    (hWf : W = V.basicOpen f) (hWg : W = U.basicOpen g)
    (hg : 𝒜.str U g = 𝒜.res h (𝒜.str V f))
    {d : ℕ} {b : 𝒜.ring U} (hb : b ∈ 𝒜.grading U d) :
    ∃ (N : ℕ) (c : 𝒜.ring U) (a : 𝒜.ring V), a ∈ 𝒜.grading V d ∧
      b * 𝒜.str U g ^ N = c * 𝒜.res h a := by
  let := 𝒜.algebra hWU
  let := 𝒜.algebra (hWU.trans h)
  have : IsLocalization.Away (𝒜.str U g) (𝒜.ring W) := isLocalization_res_of_eq 𝒜 g hWg hWU
  have : IsLocalization.Away (𝒜.str V f) (𝒜.ring W) :=
    isLocalization_res_of_eq 𝒜 f hWf (hWU.trans h)
  obtain ⟨a, k, ha, hak⟩ := exists_mem_graded_mul_pow (𝒜.grading V) (𝒜.grading W)
    (𝒜.res (hWU.trans h)) (𝒜.str_mem V f) (𝒜.algebraMap_eq (hWU.trans h))
    ((𝒜.res hWU).map_mem hb)
  have hcomp (x : 𝒜.ring V) : 𝒜.res (hWU.trans h) x = 𝒜.res hWU (𝒜.res h x) := by
    rw [𝒜.res_comp hWU h]; rfl
  have hstr : 𝒜.res (hWU.trans h) (𝒜.str V f) = 𝒜.res hWU (𝒜.str U g) := by
    rw [hg, hcomp]
  have hmap : ∀ x : 𝒜.ring U, algebraMap (𝒜.ring U) (𝒜.ring W) x = 𝒜.res hWU x := fun x ↦
    congrArg (fun φ : 𝒜.ring U →+* 𝒜.ring W ↦ φ x) (𝒜.algebraMap_eq hWU)
  have key : algebraMap (𝒜.ring U) (𝒜.ring W) (𝒜.res h a) =
      algebraMap (𝒜.ring U) (𝒜.ring W) (b * 𝒜.str U g ^ k) := by
    rw [hmap, hmap, map_mul, map_pow, ← hstr, ← hcomp]
    exact hak
  obtain ⟨⟨c, m, rfl⟩, hc⟩ := IsLocalization.exists_of_eq (M := Submonoid.powers (𝒜.str U g)) key
  exact ⟨m + k, 𝒜.str U g ^ m, a, ha, by linear_combination -hc⟩

/-- For every inclusion of affine opens, the irrelevant ideal of the target of the restriction map
of a quasi-coherent graded algebra lies in the image of that of the source. -/
theorem irrelevant_le_map_res_of_le_opens {U V : S.AffineZariskiSite}
    (h : U.toOpens ≤ V.toOpens) :
    irrelevant (𝒜.grading U) ≤ (irrelevant (𝒜.grading V)).map (𝒜.res h) := by
  refine irrelevant_le_map_of_mem_span (𝒜.grading V) (𝒜.grading U) (𝒜.res h) fun d hd b hb ↦ ?_
  have hs := congrArg (Ideal.map (𝒜.str U).hom) (span_res_sections_eq_top (S := S) h)
  rw [Ideal.map_span, Ideal.map_top] at hs
  refine Submodule.mem_of_span_eq_top_of_smul_pow_mem _ _ hs b ?_
  rintro ⟨_, _, ⟨f, hfU, rfl⟩, rfl⟩
  obtain ⟨N, c, a, ha, heq⟩ := exists_pow_mul_eq_res 𝒜 h
    (W := U.basicOpen (S.presheaf.map (homOfLE h).op f)) (S.basicOpen_le _) f _
    (Subtype.ext (basicOpen_res_of_le h f hfU)) rfl (𝒜.res_str h f).symm hb
  refine ⟨N, ?_⟩
  rw [smul_eq_mul, mul_comm, heq]
  exact Ideal.mul_mem_left _ c (Ideal.subset_span
    ⟨a, Set.mem_iUnion.mpr ⟨d, Set.mem_iUnion.mpr ⟨hd, ha⟩⟩, rfl⟩)

/-- Tag 01NO, the everywhere-defined morphism, for an arbitrary inclusion of affine opens. -/
theorem mapDomain_res_eq_top_of_le_opens {U V : S.AffineZariskiSite}
    (h : U.toOpens ≤ V.toOpens) :
    mapDomain (𝒜.grading V) (𝒜.grading U) (𝒜.res h) = ⊤ :=
  mapDomain_eq_top_of_irrelevant_le_map _ _ _ (irrelevant_le_map_res_of_le_opens 𝒜 h)

/-- The transition morphism of an inclusion of affine opens is `AlgebraicGeometry.Proj.map` of the
restriction map. -/
theorem transition_eq_map_of_le_opens {U V : S.AffineZariskiSite}
    (h : U.toOpens ≤ V.toOpens)
    (hdom : mapDomain (𝒜.grading V) (𝒜.grading U) (𝒜.res h) = ⊤) :
    𝒜.transition h hdom = Proj.map (𝒜.res h) (irrelevant_le_map_res_of_le_opens 𝒜 h) :=
  𝒜.transition_eq_map h hdom _

/-- The charts are compatible with the transitions, for an arbitrary inclusion of affine opens. -/
theorem transition_comp_chart_of_le_opens {U V : S.AffineZariskiSite}
    (h : U.toOpens ≤ V.toOpens)
    (hdom : mapDomain (𝒜.grading V) (𝒜.grading U) (𝒜.res h) = ⊤) :
    𝒜.transition h hdom ≫ chart 𝒜 V = chart 𝒜 U := by
  refine (Scheme.Cover.mkOfCovers
    {f : Γ(S, V.toOpens) // S.basicOpen f ≤ U.toOpens}
    (fun i ↦ 𝒜.projOver (U.basicOpen (S.presheaf.map (homOfLE h).op i.1)))
    (fun i ↦ 𝒜.resMap U (S.presheaf.map (homOfLE h).op i.1))
    (fun y ↦ by
      obtain ⟨f, hfU, hxf⟩ := V.2.exists_basicOpen_le (V := U.toOpens) (𝒜.toOpen U y)
        (h (𝒜.toOpen U y).2)
      have hy : y ∈ (𝒜.resMap U (S.presheaf.map (homOfLE h).op f)).opensRange := by
        rw [opensRange_resMap, basicOpen_res_of_le h f hfU]
        change 𝒜.toBase U y ∈ S.basicOpen f
        rw [← 𝒜.toOpen_ι U, Scheme.Hom.comp_apply]
        exact hxf
      obtain ⟨z, hz⟩ := hy
      exact ⟨⟨f, hfU⟩, z, hz⟩)).hom_ext _ _ fun i ↦ ?_
  obtain ⟨f, hfU⟩ := i
  set g := S.presheaf.map (homOfLE h).op f
  have hWU : (U.basicOpen g).toOpens ≤ U.toOpens := S.basicOpen_le g
  have hle : U.basicOpen g ≤ V := ⟨f, (basicOpen_res_of_le h f hfU).symm⟩
  have htc : 𝒜.resMap U g ≫ 𝒜.transition h hdom =
      𝒜.transition (hWU.trans h) (mapDomain_res_eq_top_of_le_opens 𝒜 (hWU.trans h)) :=
    𝒜.transition_comp hWU h (𝒜.irrelevant_le_map_res U g)
      (irrelevant_le_map_res_of_le_opens 𝒜 h) _ _ _
  have hR : 𝒜.resMap U g ≫ chart 𝒜 U = chart 𝒜 (U.basicOpen g) :=
    transition_comp_chart 𝒜 (homOfLE (U.basicOpen_le g))
  change 𝒜.resMap U g ≫ 𝒜.transition h hdom ≫ chart 𝒜 V = 𝒜.resMap U g ≫ chart 𝒜 U
  rw [← Category.assoc, htc, hR]
  exact transition_comp_chart 𝒜 (homOfLE hle)

/-- Tag 01NO: the square of a nested pair of affine opens is cartesian, for an arbitrary inclusion.
-/
theorem isPullback_transition_of_le_opens {U V : S.AffineZariskiSite}
    (h : U.toOpens ≤ V.toOpens)
    (hdom : mapDomain (𝒜.grading V) (𝒜.grading U) (𝒜.res h) = ⊤) :
    IsPullback (𝒜.transition h hdom) (𝒜.toOpen U) (𝒜.toOpen V) (S.homOfLE h) := by
  refine IsPullback.of_right (h₁₂ := chart 𝒜 V) ?_ (𝒜.transition_toOpen h hdom)
    (isPullback_chart 𝒜 V).flip
  rw [transition_comp_chart_of_le_opens 𝒜 h hdom, Scheme.homOfLE_ι]
  exact (isPullback_chart 𝒜 U).flip

/-- The transition morphism of an arbitrary inclusion of affine opens is an open immersion, being
the base change of the inclusion of the affine opens. -/
theorem isOpenImmersion_transition_of_le_opens {U V : S.AffineZariskiSite}
    (h : U.toOpens ≤ V.toOpens)
    (hdom : mapDomain (𝒜.grading V) (𝒜.grading U) (𝒜.res h) = ⊤) :
    IsOpenImmersion (𝒜.transition h hdom) :=
  MorphismProperty.of_isPullback (P := @IsOpenImmersion)
    (isPullback_transition_of_le_opens 𝒜 h hdom).flip inferInstance

end Relative

end DCAG.AlgebraicGeometry.RelativeProjGeneral
