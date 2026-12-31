/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/RelativeProjQcohSheaf/DegreeOpenCover.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import Mathlib.AlgebraicGeometry.Sites.Representability
public import Preliminaries.Tags.StacksAttribute
public import SchemeTheory.ConstructionsOfSchemes.Constructions.ProjDegreeOpen
public import SchemeTheory.ConstructionsOfSchemes.RelativeProjQcohSheaf.ChartDegreeOpen
public import SchemeTheory.ConstructionsOfSchemes.RelativeProjQcohSheaf.GluedRepresents
public import SchemeTheory.ConstructionsOfSchemes.RelativeProjQcohSheaf.PowerTransitionPullback
public import SchemeTheory.ConstructionsOfSchemes.RelativeProjQcohSheaf.UnionRepresentable

/-!
# The opens `U_d` of a relative `Proj`

Let `𝒜` be a quasi-coherent graded algebra on a scheme `S` and `X` its relative `Proj`. The open
`U_d` of `X` is the union, over the affine opens `U` of `S`, of the images of the opens `⋃ D₊(f)`,
for `f ∈ 𝒜_d(U)`, of the charts `Proj 𝒜(U)`. The open `U_d` meets the chart over `U` in just that
open. The `U_d` with `d ≥ 1` cover `X`, and `U_d ⊆ U_e` if `d` divides `e`. If each `U_d` represents
the functor `F_d` of classes of quadruples, compatibly with the inclusions, then `X` represents the
functor `F`.

## Main definitions

* `DCAG.AlgebraicGeometry.RelativeProj.RelativeProjData.degreeOpen`: the open `U_d`.
* `DCAG.AlgebraicGeometry.RelativeProj.RelativeProjData.degreeOpenChartIso`: the part of `U_d` over
  `U` is the open of degree `d` of `Proj 𝒜(U)`.
* `DCAG.AlgebraicGeometry.RelativeProjQcohSheaf.ProjDegreeRepresentation`: representations of the
  functors `F_d` by the opens `U_d`.
* `DCAG.AlgebraicGeometry.RelativeProjQcohSheaf.F.representableByRelativeProj`: the representation
  of `F` they give.

## Main results

* `DCAG.AlgebraicGeometry.RelativeProj.RelativeProjData.chart_preimage_degreeOpen`: the inverse
  image of `U_d` in a chart.
* `DCAG.AlgebraicGeometry.RelativeProj.RelativeProjData.degreeOpen_le_of_dvd`: `U_d ⊆ U_e` if `d`
  divides `e`.
* `DCAG.AlgebraicGeometry.RelativeProj.RelativeProjData.iSup_degreeOpen_eq_top`: the opens `U_d`
  with `d ≥ 1` cover `X`.

## References

* [Stacks Project, Tag 01NY](https://stacks.math.columbia.edu/tag/01NY)
* [Stacks Project, Tag 01NU](https://stacks.math.columbia.edu/tag/01NU)
* [Stacks Project, Tag 01NQ](https://stacks.math.columbia.edu/tag/01NQ)
* [Stacks Project, Tag 01NX](https://stacks.math.columbia.edu/tag/01NX)
* [Stacks Project, Tag 01N5](https://stacks.math.columbia.edu/tag/01N5)
* [Stacks Project, Tag 01NS](https://stacks.math.columbia.edu/tag/01NS)
-/

@[expose] public noncomputable section

open CategoryTheory Opposite TopologicalSpace

open AlgebraicGeometry
open DCAG.AlgebraicGeometry.RelativeProjBridge
open DCAG.AlgebraicGeometry.RelativeProjTwistGlue

universe u

namespace DCAG.AlgebraicGeometry.RelativeProj

variable {S : Scheme.{u}} {A : SheafGradedAlgebra S}

namespace RelativeProjData

variable (P : RelativeProjData A)

/-! ### The relative degree-`d` open -/

/-- The open `U_d` of a relative `Proj`: the union, over the affine opens `U` of the base, of the
images of the opens `⋃ D₊(f)`, for `f` of degree `d`, of the charts. -/
def degreeOpen (d : ℕ) : P.scheme.Opens :=
  ⨆ U : S.Opens, ⨆ hU : IsAffineOpen U,
    P.chart U hU ''ᵁ AlgebraicGeometry.Proj.degreeOpen (A.grading U) d

/-- The image in `X` of the open of degree `d` of a chart is contained in `U_d`. -/
theorem chart_image_degreeOpen_le (U : S.Opens) (hU : IsAffineOpen U) (d : ℕ) :
    P.chart U hU ''ᵁ AlgebraicGeometry.Proj.degreeOpen (A.grading U) d ≤ P.degreeOpen d :=
  le_iSup₂ (f := fun (U : S.Opens) (hU : IsAffineOpen U) ↦
    P.chart U hU ''ᵁ AlgebraicGeometry.Proj.degreeOpen (A.grading U) d) U hU

/-- Let `x` and `y` be points of the charts over `U` and `V` with the same image in `X`. If `y` lies
in the open of degree `d`, then so does `x`. -/
private theorem mem_degreeOpen_of_chart_eq {U V : S.Opens} (hU : IsAffineOpen U)
    (hV : IsAffineOpen V) {d : ℕ} {x : AlgebraicGeometry.Proj (A.grading U)}
    {y : AlgebraicGeometry.Proj (A.grading V)}
    (hy : y ∈ AlgebraicGeometry.Proj.degreeOpen (A.grading V) d)
    (hyx : P.chart V hV y = P.chart U hU x) :
    x ∈ AlgebraicGeometry.Proj.degreeOpen (A.grading U) d := by
  have hb : ∀ (V : S.Opens) (hV : IsAffineOpen V) (y), P.toBase (P.chart V hV y) ∈ V := by
    intro V hV y
    rw [P.toBase_chart_apply V hV y]
    exact (projInclusionToOpen A V hV y).2
  obtain ⟨-, ⟨W, hWmem, rfl⟩, hbW, hWUV⟩ :=
    S.isBasis_affineOpens.exists_subset_of_mem_open
      (show P.toBase (P.chart U hU x) ∈ ((U ⊓ V : S.Opens) : Set S) from
        ⟨hb U hU x, hyx ▸ hb V hV y⟩) (U ⊓ V).2
  have hW : IsAffineOpen W := hWmem
  have hWU : W ≤ U := fun z hz ↦ (hWUV hz).1
  have hWV : W ≤ V := fun z hz ↦ (hWUV hz).2
  obtain ⟨z, hz⟩ := P.exists_projInclusionMap_eq hWU hW hU x hbW
  have hzy : projInclusionMap A W V hWV hW hV z = y := by
    refine (P.chart V hV).isOpenEmbedding.injective ?_
    rw [P.chart_transition_apply W V hWV hW hV z,
      ← P.chart_transition_apply W U hWU hW hU z, hz, hyx]
  have hzW : z ∈ AlgebraicGeometry.Proj.degreeOpen (A.grading W) d := by
    rw [← projInclusionMap_preimage_degreeOpen A W V hWV hW hV d]
    change projInclusionMap A W V hWV hW hV z ∈
      AlgebraicGeometry.Proj.degreeOpen (A.grading V) d
    rwa [hzy]
  exact hz ▸ (projInclusionMap_preimage_degreeOpen A W U hWU hW hU d).ge hzW

/-- The inverse image of `U_d` in the chart over `U` is the open of degree `d` of `Proj 𝒜(U)`. -/
theorem chart_preimage_degreeOpen (U : S.Opens) (hU : IsAffineOpen U) (d : ℕ) :
    P.chart U hU ⁻¹ᵁ P.degreeOpen d = AlgebraicGeometry.Proj.degreeOpen (A.grading U) d := by
  refine le_antisymm (fun x hx ↦ ?_) ?_
  · have hx' : P.chart U hU x ∈ ⨆ V : S.Opens, ⨆ hV : IsAffineOpen V,
        P.chart V hV ''ᵁ AlgebraicGeometry.Proj.degreeOpen (A.grading V) d := hx
    obtain ⟨V, hVmem⟩ := TopologicalSpace.Opens.mem_iSup.mp hx'
    obtain ⟨hV, y, hy, hyx⟩ := TopologicalSpace.Opens.mem_iSup.mp hVmem
    exact P.mem_degreeOpen_of_chart_eq hU hV hy hyx
  · exact (Scheme.Hom.preimage_image_eq (P.chart U hU) _).ge.trans
      ((P.chart U hU).preimage_mono (P.chart_image_degreeOpen_le U hU d))

/-! ### The relative `U_d` is covered by absolute `U_d`, one for each affine open of the base -/

/-- The image in `X` of the open of degree `d` of the chart over `U` is the part of `U_d` over
`U`. -/
theorem chart_image_degreeOpen (U : S.Opens) (hU : IsAffineOpen U) (d : ℕ) :
    P.chart U hU ''ᵁ AlgebraicGeometry.Proj.degreeOpen (A.grading U) d =
      P.toBase ⁻¹ᵁ U ⊓ P.degreeOpen d := by
  rw [← P.chart_preimage_degreeOpen U hU d, Scheme.Hom.image_preimage_eq_opensRange_inf,
    ← Scheme.Hom.image_top_eq_opensRange, chart_image_top P U hU]

/-- The range of the inclusion of the open of degree `d` of the chart over `U` into `X` is the part
of `U_d` over `U`. -/
theorem opensRange_ι_comp_chart (U : S.Opens) (hU : IsAffineOpen U) (d : ℕ) :
    ((AlgebraicGeometry.Proj.degreeOpen (A.grading U) d).ι ≫ P.chart U hU).opensRange =
      P.toBase ⁻¹ᵁ U ⊓ P.degreeOpen d := by
  rw [Scheme.Hom.opensRange_comp, Scheme.Opens.opensRange_ι, P.chart_image_degreeOpen U hU d]

/-- The isomorphism of the open of degree `d` of `Proj 𝒜(U)` with the part of `U_d` over `U`. -/
def degreeOpenChartIso (U : S.Opens) (hU : IsAffineOpen U) (d : ℕ) :
    (AlgebraicGeometry.Proj.degreeOpen (A.grading U) d).toScheme ≅
      (P.toBase ⁻¹ᵁ U ⊓ P.degreeOpen d).toScheme :=
  AlgebraicGeometry.IsOpenImmersion.isoOfRangeEq
    ((AlgebraicGeometry.Proj.degreeOpen (A.grading U) d).ι ≫ P.chart U hU)
    (P.toBase ⁻¹ᵁ U ⊓ P.degreeOpen d).ι
    (by
      have h := P.opensRange_ι_comp_chart U hU d
      rw [← Scheme.Opens.opensRange_ι (P.toBase ⁻¹ᵁ U ⊓ P.degreeOpen d)] at h
      exact congrArg (fun V : P.scheme.Opens ↦ (V : Set P.scheme)) h)

/-- This isomorphism is compatible with the morphisms to `X`. -/
theorem degreeOpenChartIso_hom_fac (U : S.Opens) (hU : IsAffineOpen U) (d : ℕ) :
    (P.degreeOpenChartIso U hU d).hom ≫ (P.toBase ⁻¹ᵁ U ⊓ P.degreeOpen d).ι =
      (AlgebraicGeometry.Proj.degreeOpen (A.grading U) d).ι ≫ P.chart U hU :=
  AlgebraicGeometry.IsOpenImmersion.isoOfRangeEq_hom_fac _ _ _

/-! ### The covering by the opens `U_d` -/

/-- If `d` divides `e` and `e > 0`, then `U_d ⊆ U_e`. -/
theorem degreeOpen_le_of_dvd {d e : ℕ} (hdvd : d ∣ e) (he : 0 < e) :
    P.degreeOpen d ≤ P.degreeOpen e :=
  iSup₂_le fun U hU ↦
    (Scheme.Hom.image_mono _
        (AlgebraicGeometry.Proj.degreeOpen_le_of_dvd (A.grading U) hdvd he)).trans
      (P.chart_image_degreeOpen_le U hU e)

/-- The opens `U_d` with `d > 0` cover `X`. -/
theorem iSup_degreeOpen_eq_top : (⨆ d : ℕ, ⨆ _ : 0 < d, P.degreeOpen d) = ⊤ := by
  have key : ∀ (U : S.Opens) (hU : IsAffineOpen U),
      P.toBase ⁻¹ᵁ U ≤ ⨆ d : ℕ, ⨆ _ : 0 < d, P.degreeOpen d := by
    intro U hU
    have h : P.chart U hU ''ᵁ (⊤ : (AlgebraicGeometry.Proj (A.grading U)).Opens) ≤
        ⨆ d : ℕ, ⨆ _ : 0 < d, P.degreeOpen d := by
      rw [← AlgebraicGeometry.Proj.iSup_degreeOpen_eq_top (A.grading U),
        Scheme.Hom.image_iSup₂]
      exact iSup₂_le fun d hd ↦
        le_iSup₂_of_le d hd (P.chart_image_degreeOpen_le U hU d)
    rwa [chart_image_top P U hU] at h
  refine top_le_iff.mp ?_
  rw [← iSup_toBase_preimage_eq_top P]
  exact iSup_le fun U ↦ key U.1 U.2

/-- If `d` divides `e`, then `U_d ⊆ U_e`, for positive integers. -/
theorem degreeOpen_toNat_le_of_dvd {d e : ℤ} (hd : 0 < d) (he : 0 < e) (hdvd : d ∣ e) :
    P.degreeOpen d.toNat ≤ P.degreeOpen e.toNat := by
  refine P.degreeOpen_le_of_dvd ?_ (by lia)
  rwa [← Int.natCast_dvd_natCast, Int.toNat_of_nonneg hd.le, Int.toNat_of_nonneg he.le]

/-- The opens `U_d`, for positive integers `d`, are an open cover of `X`. -/
theorem isOpenCover_degreeOpen :
    IsOpenCover fun d : {d : ℤ // 0 < d} ↦ P.degreeOpen d.1.toNat := by
  refine IsOpenCover.mk (top_le_iff.mp ?_)
  rw [← P.iSup_degreeOpen_eq_top]
  refine iSup₂_le fun d hd ↦ ?_
  refine le_iSup_of_le ⟨(d : ℤ), by exact_mod_cast hd⟩ ?_
  simp

end RelativeProjData

end DCAG.AlgebraicGeometry.RelativeProj

namespace DCAG.AlgebraicGeometry.RelativeProjQcohSheaf

open DCAG.AlgebraicGeometry.RelativeProj

variable {S : Scheme.{u}}

/-! ### Representability -/

/-- Representations of the functors `F_d`, for `d > 0`, by the opens `U_d` of a relative `Proj`:
natural bijections, for quasi-compact schemes `W` over the base, of `F_d(W)` with the morphisms from
`W` to `U_d`, compatible with the maps `F_d(W) ⟶ F_{ad}(W)` and the inclusions `U_d ⊆ U_{ad}`. -/
structure ProjDegreeRepresentation (A : SheafGradedAlgebra S) (P : RelativeProjData A) where
  /-- The bijection of `F_d(W)` with the morphisms from `W` to `U_d`. -/
  equiv : ∀ (d : ℤ), 0 < d → ∀ W : Scheme.{u}, CompactSpace W →
    Fd (situationAlgebra A) d W ≃ (W ⟶ (P.degreeOpen d.toNat).toScheme)
  /-- The bijections are natural in `W`. -/
  equiv_pullback : ∀ (d : ℤ) (hd : 0 < d) (W W' : Scheme.{u}) (hW : CompactSpace W)
    (hW' : CompactSpace W') (h : W' ⟶ W) (ξ : Fd (situationAlgebra A) d W),
    equiv d hd W' hW' (Fd.pullback h ξ) = h ≫ equiv d hd W hW ξ
  /-- The map `F_d(W) ⟶ F_{ad}(W)` corresponds to the inclusion `U_d ⊆ U_{ad}`. -/
  equiv_scale : ∀ (d a : ℤ) (hd : 0 < d) (ha : 0 < a) (W : Scheme.{u}) (hW : CompactSpace W)
    (ξ : Fd (situationAlgebra A) d W),
    equiv (a * d) (mul_pos ha hd) W hW (Fd.scale ha ξ)
      = equiv d hd W hW ξ ≫ P.scheme.homOfLE
          (P.degreeOpen_toNat_le_of_dvd hd (mul_pos ha hd) ⟨a, mul_comm a d⟩)

namespace ProjDegreeRepresentation

variable {A : SheafGradedAlgebra S} {P : RelativeProjData A}

/-- The covering of `X` by the opens `U_d` together with the representations of the functors
`F_d`. -/
def toDegreeRepresentation (R : ProjDegreeRepresentation A P) :
    DegreeRepresentation (situationAlgebra A) P.scheme where
  opens d := P.degreeOpen d.toNat
  isOpenCover := P.isOpenCover_degreeOpen
  monotone _ _ hd he hdvd := P.degreeOpen_toNat_le_of_dvd hd he hdvd
  equiv := R.equiv
  equiv_pullback := R.equiv_pullback
  equiv_scale := R.equiv_scale

end ProjDegreeRepresentation

/-- If the opens `U_d` of a relative `Proj` represent the functors `F_d`, compatibly with the
inclusions, then the relative `Proj` represents the functor `F`. -/
def F.representableByRelativeProj {A : SheafGradedAlgebra S} {P : RelativeProjData A}
    (R : ProjDegreeRepresentation A P) :
    (F.limFunctor (situationAlgebra A)).RepresentableBy P.scheme :=
  F.representableBy R.toDegreeRepresentation

end DCAG.AlgebraicGeometry.RelativeProjQcohSheaf

end
