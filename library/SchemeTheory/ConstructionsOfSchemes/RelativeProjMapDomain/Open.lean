/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/RelativeProjMapDomain/Open.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import SchemeTheory.ConstructionsOfSchemes.RelativeProjTwists.DegreeSection
public import Preliminaries.DifferentialGradedSheaves.Category.ModuleCat.Sheaf.GradedAlgebraBridge
public import SchemeTheory.ConstructionsOfSchemes.RelativeProjMapDomain.MapDomain
public import SchemeTheory.ConstructionsOfSchemes.RelativeProjTwistGlue.Basic
import Preliminaries.Tags.EgaSgaAttribute

/-!
# The open subscheme of the relative `Proj` on which a homomorphism induces a morphism

A homomorphism `ψ : A ⟶ B` of quasi-coherent graded `𝒪_S`-algebras defines an open subscheme `U(ψ)`
of `Proj_S(B)`. It is the only open whose inverse image in each `Proj B(V)`, for `V` affine, is the
domain of definition `U(ψ_V)` [Stacks, Tag 07ZG].

## Main definitions

* `relativeMapDomain`: the open subscheme `U(ψ)` of `Proj_S(B)`: the union of the images of the
  domains of definition `U(ψ_U)` for `U` affine.

## Main results

* `chart_preimage_relativeMapDomain`: the inverse image of `U(ψ)` in `Proj B(V)` is the domain of
  definition `U(ψ_V)`, for `V` affine.
* `relativeMapDomain_unique`: an open of `Proj_S(B)` whose inverse image in each `Proj B(V)` is
  `U(ψ_V)` is equal to `U(ψ)`.
* `opensRange_projInclusionMap`: for affine opens `U ⊆ V`, the image of `Proj B(U) ⟶ Proj B(V)` is
  the inverse image of `U`.

## References

* [Stacks Project, Tag 07ZG](https://stacks.math.columbia.edu/tag/07ZG)
* [Stacks Project, Tag 01NO](https://stacks.math.columbia.edu/tag/01NO)
* [Stacks Project, Tag 01NQ](https://stacks.math.columbia.edu/tag/01NQ)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open AlgebraicGeometry
open DCAG.AlgebraicGeometry.ProjShared
open DCAG.AlgebraicGeometry.RelativeProjBridge
open DCAG.AlgebraicGeometry.RelativeProj
open DCAG.AlgebraicGeometry.RelativeProjTwistGlue

namespace DCAG.AlgebraicGeometry.RelativeProjMapDomain

universe u

section Transitions

variable {S : Scheme.{u}} (B : SheafGradedAlgebra S)

/-- The affine opens of a scheme. -/
abbrev AffineOpen (S : Scheme.{u}) : Type u := {U : S.Opens // IsAffineOpen U}

/-- For an affine open `U` of the base, `Proj B(U) ⟶ Proj_S(B)` is an open immersion. -/
instance isOpenImmersion_chart_affineOpen (P : RelativeProjData B) (U : AffineOpen S) :
    IsOpenImmersion (P.chart U.1 U.2) :=
  isOpenImmersion_chart P U.1 U.2

/-- The inverse images of the affine opens of the base cover the relative `Proj`. -/
theorem iSup_toBase_preimage_eq_top' (P : RelativeProjData B) :
    (⨆ U : AffineOpen S, P.toBase ⁻¹ᵁ U.1) = ⊤ := by
  refine top_le_iff.mp fun x _ ↦ ?_
  obtain ⟨V, hxV⟩ := TopologicalSpace.Opens.mem_iSup.mp
    (show x ∈ ⨆ V : S.affineOpens, P.toBase ⁻¹ᵁ (V.1 : S.Opens) by
      rw [iSup_toBase_preimage_eq_top]; trivial)
  exact TopologicalSpace.Opens.mem_iSup.mpr ⟨⟨V.1, V.2⟩, hxV⟩

/-- For affine opens `U ⊆ V`, `Proj B(U) ⟶ Proj B(V)` is an open immersion. -/
@[ega "II 3.1.1" "Open-immersion clause"]
instance isOpenImmersion_projInclusionMap (U V : S.Opens) (h : U ≤ V)
    (hU : IsAffineOpen U) (hV : IsAffineOpen V) :
    IsOpenImmersion (projInclusionMap B U V h hU hV) :=
  MorphismProperty.of_isPullback (projInclusion_isPullback B U V h hU hV).flip inferInstance

/-- For affine opens `U ⊆ V`, the image of `Proj B(U) ⟶ Proj B(V)` is the inverse image of `U`. -/
theorem opensRange_projInclusionMap (U V : S.Opens) (h : U ≤ V)
    (hU : IsAffineOpen U) (hV : IsAffineOpen V) :
    (projInclusionMap B U V h hU hV).opensRange =
      projInclusionToOpen B V hV ⁻¹ᵁ (V.ι ⁻¹ᵁ U) := by
  have key := AlgebraicGeometry.IsOpenImmersion.image_preimage_eq_preimage_image_of_isPullback
    (projInclusion_isPullback B U V h hU hV).flip (⊤ : U.toScheme.Opens)
  rw [Scheme.Hom.preimage_top, Scheme.Hom.image_top_eq_opensRange,
    Scheme.Hom.image_top_eq_opensRange, Scheme.opensRange_homOfLE] at key
  exact key

/-- The square of `Proj B(V) ⟶ Proj_S(B)` and `V ⟶ S` commutes. -/
theorem chart_comp_toBase (V : S.Opens) (hV : IsAffineOpen V) :
    (relativeProj B).chart V hV ≫ (relativeProj B).toBase =
      projInclusionToOpen B V hV ≫ V.ι :=
  ((relativeProj B).chart_isPullback V hV).w

/-- The image in the base of a point of `Proj B(V)`. -/
theorem toBase_chart_apply (V : S.Opens) (hV : IsAffineOpen V)
    (z : AlgebraicGeometry.Proj (B.grading V)) :
    (relativeProj B).toBase ((relativeProj B).chart V hV z) =
      V.ι (projInclusionToOpen B V hV z) := by
  rw [← Scheme.Hom.comp_apply, chart_comp_toBase, Scheme.Hom.comp_apply]

/-- The image in the base of a point of `Proj B(V)` lies in `V`. -/
private theorem toBase_chart_mem (V : S.Opens) (hV : IsAffineOpen V)
    (z : AlgebraicGeometry.Proj (B.grading V)) :
    (relativeProj B).toBase ((relativeProj B).chart V hV z) ∈ V := by
  rw [toBase_chart_apply]
  exact (projInclusionToOpen B V hV z).2

/-- The morphisms from `Proj B(W)` and `Proj B(V)` to the relative `Proj` are compatible, on points.
-/
theorem chart_transition_apply (W V : S.Opens) (hWV : W ≤ V)
    (hW : IsAffineOpen W) (hV : IsAffineOpen V)
    (y : AlgebraicGeometry.Proj (B.grading W)) :
    (relativeProj B).chart V hV (projInclusionMap B W V hWV hW hV y) =
      (relativeProj B).chart W hW y := by
  rw [← Scheme.Hom.comp_apply, (relativeProj B).chart_transition W V hWV hW hV]

/-- A point of `Proj B(V)` whose image in the base lies in a smaller affine open `W` comes from
`Proj B(W)`. -/
private theorem exists_projInclusionMap_eq (W V : S.Opens) (hWV : W ≤ V)
    (hW : IsAffineOpen W) (hV : IsAffineOpen V) (z : AlgebraicGeometry.Proj (B.grading V))
    (hz : (relativeProj B).toBase ((relativeProj B).chart V hV z) ∈ W) :
    ∃ z', projInclusionMap B W V hWV hW hV z' = z := by
  have hmem : z ∈ (projInclusionMap B W V hWV hW hV).opensRange := by
    rw [opensRange_projInclusionMap]
    change V.ι (projInclusionToOpen B V hV z) ∈ W
    rw [← toBase_chart_apply]
    exact hz
  exact hmem

end Transitions

section Glue

variable {S : Scheme.{u}} {A B : SheafGradedAlgebra S}

namespace SheafGradedAlgebraHom

variable (ψ : SheafGradedAlgebraHom A B)

/-- [Stacks, Tag 07ZG] The open subscheme `U(ψ)` of `Proj_S(B)`: the union of the images of the
domains of definition `U(ψ_U)` for `U` affine. -/
@[ega "II 3.5.1" "the open G(φ)", ega "II 3.5.6" "partial"]
def relativeMapDomain : (relativeProj B).scheme.Opens :=
  ⨆ U : AffineOpen S, (relativeProj B).chart U.1 U.2 ''ᵁ ψ.chartDomain U.1

/-- For affine opens `W ⊆ V`, the image of `U(ψ_W)` in the relative `Proj` is contained in that of
`U(ψ_V)`. -/
theorem chart_image_chartDomain_mono (W V : S.Opens) (hWV : W ≤ V)
    (hW : IsAffineOpen W) (hV : IsAffineOpen V) :
    (relativeProj B).chart W hW ''ᵁ ψ.chartDomain W ≤
      (relativeProj B).chart V hV ''ᵁ ψ.chartDomain V := by
  intro x hx
  obtain ⟨y, hy, hyx⟩ := hx
  refine ⟨projInclusionMap B W V hWV hW hV y, ?_, ?_⟩
  · rw [← ψ.projInclusionMap_preimage_chartDomain W V hWV hW hV] at hy
    exact hy
  · exact (chart_transition_apply B W V hWV hW hV y).trans hyx

/-- Points of `Proj B(V)` and `Proj B(U)` with the same image in `Proj B` come from one point of
`Proj B(W)` for an affine open `W ⊆ U ⊓ V`. -/
private theorem exists_projInclusionMap_eq_of_chart_eq (B : SheafGradedAlgebra S) {U V : S.Opens}
    (hV : IsAffineOpen V) (hU : IsAffineOpen U) {z : AlgebraicGeometry.Proj (B.grading V)}
    {w : AlgebraicGeometry.Proj (B.grading U)}
    (hzw : (relativeProj B).chart V hV z = (relativeProj B).chart U hU w) :
    ∃ (W : S.Opens) (hW : IsAffineOpen W) (hWU : W ≤ U) (hWV : W ≤ V)
      (z' : AlgebraicGeometry.Proj (B.grading W)),
      projInclusionMap B W V hWV hW hV z' = z ∧ projInclusionMap B W U hWU hW hU z' = w := by
  have hbV := toBase_chart_mem B V hV z
  have hbU : (relativeProj B).toBase ((relativeProj B).chart V hV z) ∈ U := by
    rw [hzw]
    exact toBase_chart_mem B U hU w
  obtain ⟨-, ⟨W, hW, rfl⟩, hbW, hWUV⟩ :=
    S.isBasis_affineOpens.exists_subset_of_mem_open
      (show (relativeProj B).toBase ((relativeProj B).chart V hV z) ∈
        ((U ⊓ V : S.Opens) : Set S) from ⟨hbU, hbV⟩) (U ⊓ V).2
  have hWU : W ≤ U := fun x hx ↦ (hWUV hx).1
  have hWV : W ≤ V := fun x hx ↦ (hWUV hx).2
  obtain ⟨z', hz'⟩ := exists_projInclusionMap_eq B W V hWV hW hV z hbW
  refine ⟨W, hW, hWU, hWV, z', hz', ((relativeProj B).chart U hU).isOpenEmbedding.injective ?_⟩
  rw [chart_transition_apply B W U hWU hW hU z', ← chart_transition_apply B W V hWV hW hV z', hz',
    hzw]

/-- The inverse image of `U(ψ)` in `Proj B(V)` is the domain of definition `U(ψ_V)`, for `V` affine.
-/
@[ega "II 3.5.1" "G(φ)∩p⁻¹(U)=G(φ_U)"]
theorem chart_preimage_relativeMapDomain (V : S.Opens) (hV : IsAffineOpen V) :
    (relativeProj B).chart V hV ⁻¹ᵁ ψ.relativeMapDomain = ψ.chartDomain V := by
  refine le_antisymm (fun z hz ↦ ?_) (fun z hz ↦ ?_)
  · obtain ⟨U, hzU⟩ := TopologicalSpace.Opens.mem_iSup.mp hz
    obtain ⟨w, hw, hwz⟩ := hzU
    obtain ⟨W, hW, hWU, hWV, z', hz', hw'⟩ :=
      exists_projInclusionMap_eq_of_chart_eq B hV U.2 hwz.symm
    have hz'W : z' ∈ ψ.chartDomain W := by
      rw [← ψ.projInclusionMap_preimage_chartDomain W U.1 hWU hW U.2]
      change projInclusionMap B W U.1 hWU hW U.2 z' ∈ ψ.chartDomain U.1
      rwa [hw']
    rw [← ψ.projInclusionMap_preimage_chartDomain W V hWV hW hV] at hz'W
    exact hz' ▸ hz'W
  · exact TopologicalSpace.Opens.mem_iSup.mpr ⟨(⟨V, hV⟩ : AffineOpen S), ⟨z, hz, rfl⟩⟩

/-- An open of `Proj_S(B)` whose inverse image in each `Proj B(V)` is `U(ψ_V)` is equal to `U(ψ)`.
-/
@[ega "II 3.5.1" "uniqueness of G(φ)"]
theorem relativeMapDomain_unique (W : (relativeProj B).scheme.Opens)
    (hW : ∀ (V : S.Opens) (hV : IsAffineOpen V),
      (relativeProj B).chart V hV ⁻¹ᵁ W = ψ.chartDomain V) :
    W = ψ.relativeMapDomain := by
  have key : ∀ V : AffineOpen S,
      (relativeProj B).chart V.1 V.2 ⁻¹ᵁ W =
        (relativeProj B).chart V.1 V.2 ⁻¹ᵁ ψ.relativeMapDomain :=
    fun V ↦ (hW V.1 V.2).trans (ψ.chart_preimage_relativeMapDomain V.1 V.2).symm
  refine TopologicalSpace.Opens.ext (Set.ext fun x ↦ ?_)
  obtain ⟨V, hxV⟩ := TopologicalSpace.Opens.mem_iSup.mp
    (show x ∈ ⨆ V : AffineOpen S, (relativeProj B).toBase ⁻¹ᵁ V.1 by
      rw [iSup_toBase_preimage_eq_top' B (relativeProj B)]; trivial)
  rw [← chart_image_top (relativeProj B) V.1 V.2] at hxV
  obtain ⟨y, -, hyx⟩ := hxV
  subst hyx
  refine ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩
  · have h1 : y ∈ (relativeProj B).chart V.1 V.2 ⁻¹ᵁ W := hx
    rw [key V] at h1
    exact h1
  · have h1 : y ∈ (relativeProj B).chart V.1 V.2 ⁻¹ᵁ ψ.relativeMapDomain := hx
    rw [← key V] at h1
    exact h1

end SheafGradedAlgebraHom

end Glue

end DCAG.AlgebraicGeometry.RelativeProjMapDomain

end
