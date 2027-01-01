/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Morphism/Glue.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs.
-/
module

public import SchemeTheory.ConstructionsOfSchemes.Morphism.Nested
public import SchemeTheory.ConstructionsOfSchemes.ProjBundleSurjection.Chart

/-!
# The morphism of relative `Proj`s induced by a homomorphism of graded algebras

Let `ψ : A ⟶ B` be a homomorphism of quasi-coherent graded algebras on `S`. For an affine open `U`
of `S`, the graded ring map `ψ_U : Γ(U, A) → Γ(U, B)` defines a morphism `U(ψ_U) ⟶ Proj Γ(U, A)` on
the union `U(ψ_U)` of the `D₊(ψ_U(f))`, `f` homogeneous of positive degree ([Stacks, Tag 01MY]).
These morphisms glue to a morphism `r_ψ : U(ψ) ⟶ Proj_S(A)` over `S`, on an open `U(ψ)` of
`Proj_S(B)`.

## Main definitions

* `DCAG.AlgebraicGeometry.RelativeProjMap.chartImage`: the part of `U(ψ)` over an affine open `U`,
  as the image of `U(ψ_U)`.
* `DCAG.AlgebraicGeometry.RelativeProjMap.relativeMapHom`: the morphism `r_ψ`.
* `DCAG.AlgebraicGeometry.RelativeProjMap.chartPieceIso`: the isomorphism of `U(ψ_U)` with the part
  of `U(ψ)` over `U`.

## Main results

* `DCAG.AlgebraicGeometry.RelativeProjMap.chart_comp_relativeMapHom`: over `U`, the morphism `r_ψ`
  is `U(ψ_U) ⟶ Proj Γ(U, A)`.
* `DCAG.AlgebraicGeometry.RelativeProjMap.relativeMapHom_comp_toBase`: `r_ψ` is a morphism over `S`.

## References

* [Stacks Project, Tag 07ZG](https://stacks.math.columbia.edu/tag/07ZG)
* [Stacks Project, Tag 01MY](https://stacks.math.columbia.edu/tag/01MY)
* [Stacks Project, Tag 01NO](https://stacks.math.columbia.edu/tag/01NO)
* [Stacks Project, Tag 01NQ](https://stacks.math.columbia.edu/tag/01NQ)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open DCAG.AlgebraicGeometry.ProjShared
open DCAG.AlgebraicGeometry.ProjTwistChain
open DCAG.AlgebraicGeometry.ProjTwistCompare
open DCAG.AlgebraicGeometry.RelativeProj
open DCAG.AlgebraicGeometry.RelativeProjBridge
open DCAG.AlgebraicGeometry.RelativeProjTwistGlue
open DCAG.AlgebraicGeometry.RelativeProjMapDomain

namespace DCAG.AlgebraicGeometry.RelativeProjMap

universe u

variable {S : Scheme.{u}} {A B : SheafGradedAlgebra S} (ψ : SheafGradedAlgebraHom A B)

/-- The morphism `U(ψ_U) ⟶ Proj Γ(U, A)` is compatible with the morphisms to the spectrum of
`Γ(S, U)`. -/
@[reassoc]
theorem mapHom_comp_toSpecZero_comp_strZeroSheaf (U : S.Opens) :
    mapHom (A.grading U) (B.grading U) (ψ.sectionHom U) ≫
        Proj.toSpecZero (A.grading U) ≫
          Spec.map (ProjBundleSurjection.strZeroSheaf A U) =
      (mapDomain (A.grading U) (B.grading U) (ψ.sectionHom U)).ι ≫
        Proj.toSpecZero (B.grading U) ≫
          Spec.map (ProjBundleSurjection.strZeroSheaf B U) := by
  rw [← Category.assoc, mapHom_toSpecZero (A.grading U) (B.grading U) (ψ.sectionHom U),
    Category.assoc, Category.assoc, ← Spec.map_comp,
    ProjBundleSurjection.strZeroSheaf_comp_zeroHom ψ U]

/-- The morphism `U(ψ_V) ⟶ Proj Γ(V, A)` is one over `V`, for `V` in the small affine Zariski site.
-/
@[reassoc]
theorem mapHom_comp_toOpen (V : S.AffineZariskiSite) :
    mapHom (A.grading V.toOpens) (B.grading V.toOpens) (ψ.sectionHom V.toOpens) ≫
        A.toGradedAlgebra.toOpen V =
      (mapDomain (A.grading V.toOpens) (B.grading V.toOpens)
          (ψ.sectionHom V.toOpens)).ι ≫ B.toGradedAlgebra.toOpen V :=
  mapHom_comp_toSpecZero_comp_strZeroSheaf_assoc ψ V.toOpens _

/-- The morphism `U(ψ_U) ⟶ Proj Γ(U, A)` is one over `U`, for an affine open `U`. -/
@[reassoc]
theorem mapHom_comp_projInclusionToOpen (U : S.Opens) (hU : IsAffineOpen U) :
    mapHom (A.grading U) (B.grading U) (ψ.sectionHom U) ≫ projInclusionToOpen A U hU =
      (mapDomain (A.grading U) (B.grading U) (ψ.sectionHom U)).ι ≫
        projInclusionToOpen B U hU :=
  mapHom_comp_toOpen ψ (⟨U, hU⟩ : S.AffineZariskiSite)

/-- The image of `U(ψ_U)` in `Proj_S(B)`, for an affine open `U` of `S`. -/
abbrev chartImage (U : AffineOpen S) : (relativeProj B).scheme.Opens :=
  (relativeProj B).chart U.1 U.2 ''ᵁ
    mapDomain (A.grading U.1) (B.grading U.1) (ψ.sectionHom U.1)

/-- The image of `U(ψ_U)` is the part of `U(ψ)` over `U`. -/
theorem chartImage_eq_inf (U : AffineOpen S) :
    chartImage ψ U = ψ.relativeMapDomain ⊓ ((relativeProj B).toBase ⁻¹ᵁ U.1) := by
  change (relativeProj B).chart U.1 U.2 ''ᵁ
      mapDomain (A.grading U.1) (B.grading U.1) (ψ.sectionHom U.1) = _
  rw [show mapDomain (A.grading U.1) (B.grading U.1) (ψ.sectionHom U.1) =
      (relativeProj B).chart U.1 U.2 ⁻¹ᵁ ψ.relativeMapDomain from
    (ψ.chart_preimage_relativeMapDomain U.1 U.2).symm,
    Scheme.Hom.image_preimage_eq_opensRange_inf, ← Scheme.Hom.image_top_eq_opensRange,
    chart_image_top (relativeProj B) U.1 U.2, inf_comm]

/-- The image of `U(ψ_U)` is contained in `U(ψ)`. -/
theorem chartImage_le (U : AffineOpen S) : chartImage ψ U ≤ ψ.relativeMapDomain :=
  le_iSup (chartImage ψ) U

/-- The image of `U(ψ_T)` is contained in that of `U(ψ_U)` for `T ≤ U`. -/
theorem chartImage_mono {T U : AffineOpen S} (h : T.1 ≤ U.1) :
    chartImage ψ T ≤ chartImage ψ U :=
  ψ.chart_image_chartDomain_mono T.1 U.1 h T.2 U.2

/-- The intersection of the images of `U(ψ_T)` and `U(ψ_U)` is the union of those of `U(ψ_W)`, for
the affine opens `W ≤ T ⊓ U`. -/
theorem chartImage_inf_eq_iSup (T U : AffineOpen S) :
    chartImage ψ T ⊓ chartImage ψ U =
      ⨆ W : {W : AffineOpen S // W.1 ≤ T.1 ⊓ U.1}, chartImage ψ W.1 := by
  refine le_antisymm (fun x hx ↦ ?_) (iSup_le fun W ↦ le_inf
    (chartImage_mono ψ (le_trans W.2 inf_le_left))
    (chartImage_mono ψ (le_trans W.2 inf_le_right)))
  rw [chartImage_eq_inf ψ T, chartImage_eq_inf ψ U] at hx
  obtain ⟨⟨hxD, hxT⟩, -, hxU⟩ := hx
  obtain ⟨-, ⟨W, hWmem, rfl⟩, hbW, hWTU⟩ :=
    S.isBasis_affineOpens.exists_subset_of_mem_open
      (show (relativeProj B).toBase x ∈ ((T.1 ⊓ U.1 : S.Opens) : Set S) from ⟨hxT, hxU⟩)
      (T.1 ⊓ U.1).2
  have hW : IsAffineOpen W := hWmem
  refine TopologicalSpace.Opens.mem_iSup.mpr
    ⟨⟨(⟨W, hW⟩ : AffineOpen S), fun y hy ↦ hWTU hy⟩, ?_⟩
  rw [chartImage_eq_inf ψ (⟨W, hW⟩ : AffineOpen S)]
  exact ⟨hxD, hbW⟩

/-- The morphism `r_ψ` on the image of `U(ψ_U)`: the morphism `U(ψ_U) ⟶ Proj Γ(U, A)` followed by
the chart of `Proj_S(A)`. -/
def localHom (U : AffineOpen S) :
    (chartImage ψ U).toScheme ⟶ (relativeProj A).scheme :=
  (((relativeProj B).chart U.1 U.2).isoImage
      (mapDomain (A.grading U.1) (B.grading U.1) (ψ.sectionHom U.1))).inv ≫
    mapHom (A.grading U.1) (B.grading U.1) (ψ.sectionHom U.1) ≫
      (relativeProj A).chart U.1 U.2

/-- For `T ≤ U`, the isomorphisms of `U(ψ_T)` and `U(ψ_U)` with their images are compatible with
`U(ψ_T) ⟶ U(ψ_U)`. -/
@[reassoc]
theorem isoImage_hom_comp_homOfLE {T U : AffineOpen S} (h : T.1 ≤ U.1) :
    (((relativeProj B).chart T.1 T.2).isoImage
          (mapDomain (A.grading T.1) (B.grading T.1) (ψ.sectionHom T.1))).hom ≫
        (relativeProj B).scheme.homOfLE (chartImage_mono ψ h) =
      chartDomainTrans ψ T.1 U.1 h T.2 U.2 ≫
        (((relativeProj B).chart U.1 U.2).isoImage
          (mapDomain (A.grading U.1) (B.grading U.1) (ψ.sectionHom U.1))).hom := by
  rw [← cancel_mono (chartImage ψ U).ι, Category.assoc, Scheme.homOfLE_ι,
    Scheme.Hom.isoImage_hom_ι, Category.assoc, Scheme.Hom.isoImage_hom_ι, ← Category.assoc,
    chartDomainTrans_ι, Category.assoc,
    (relativeProj B).chart_transition T.1 U.1 h T.2 U.2]

/-- For `T ≤ U`, the morphism `localHom ψ U` restricts to `localHom ψ T`. -/
theorem homOfLE_comp_localHom {T U : AffineOpen S} (h : T.1 ≤ U.1) :
    (relativeProj B).scheme.homOfLE (chartImage_mono ψ h) ≫ localHom ψ U = localHom ψ T := by
  rw [← cancel_epi (((relativeProj B).chart T.1 T.2).isoImage
      (mapDomain (A.grading T.1) (B.grading T.1) (ψ.sectionHom T.1))).hom, localHom, localHom,
    Iso.hom_inv_id_assoc, ← Category.assoc, isoImage_hom_comp_homOfLE ψ h, Category.assoc,
    Iso.hom_inv_id_assoc, chartDomainTrans_comp_mapHom_assoc ψ T.1 U.1 h T.2 U.2,
    (relativeProj A).chart_transition T.1 U.1 h T.2 U.2]

/-- The inclusion of the image of `U(ψ_W)`, for `W ≤ T ⊓ U`, in the image of `U(ψ_Z)` factors
through the intersection of the images of `U(ψ_T)` and `U(ψ_U)`. -/
theorem homOfLE_le_iSup_comp_isoOfEq_inv_homOfLE (T U : AffineOpen S)
    (W : {W : AffineOpen S // W.1 ≤ T.1 ⊓ U.1}) (Z : AffineOpen S)
    (hZ : chartImage ψ W.1 ≤ chartImage ψ Z)
    (hle : chartImage ψ T ⊓ chartImage ψ U ≤ chartImage ψ Z) :
    (relativeProj B).scheme.homOfLE
          (le_iSup (fun W' : {W' : AffineOpen S // W'.1 ≤ T.1 ⊓ U.1} ↦
            chartImage ψ W'.1) W) ≫
        ((relativeProj B).scheme.isoOfEq (chartImage_inf_eq_iSup ψ T U)).inv ≫
          (relativeProj B).scheme.homOfLE hle =
      (relativeProj B).scheme.homOfLE hZ := by
  rw [← cancel_mono (chartImage ψ Z).ι]
  simp

/-- The morphisms `localHom ψ T` and `localHom ψ U` agree on the image of `U(ψ_W)`, for `W ≤ T ⊓ U`.
-/
private theorem homOfLE_le_iSup_comp_localHom_eq (T U : AffineOpen S)
    (W : {W : AffineOpen S // W.1 ≤ T.1 ⊓ U.1}) :
    (relativeProj B).scheme.homOfLE
          (le_iSup (fun W' : {W' : AffineOpen S // W'.1 ≤ T.1 ⊓ U.1} ↦
            chartImage ψ W'.1) W) ≫
        ((relativeProj B).scheme.isoOfEq (chartImage_inf_eq_iSup ψ T U)).inv ≫
          (relativeProj B).scheme.homOfLE
              (inf_le_left : chartImage ψ T ⊓ chartImage ψ U ≤ _) ≫ localHom ψ T =
      (relativeProj B).scheme.homOfLE
          (le_iSup (fun W' : {W' : AffineOpen S // W'.1 ≤ T.1 ⊓ U.1} ↦
            chartImage ψ W'.1) W) ≫
        ((relativeProj B).scheme.isoOfEq (chartImage_inf_eq_iSup ψ T U)).inv ≫
          (relativeProj B).scheme.homOfLE
              (inf_le_right : chartImage ψ T ⊓ chartImage ψ U ≤ _) ≫ localHom ψ U := by
  rw [reassoc_of% (homOfLE_le_iSup_comp_isoOfEq_inv_homOfLE ψ T U W T
      (chartImage_mono ψ (le_trans W.2 inf_le_left)) inf_le_left),
    reassoc_of% (homOfLE_le_iSup_comp_isoOfEq_inv_homOfLE ψ T U W U
      (chartImage_mono ψ (le_trans W.2 inf_le_right)) inf_le_right),
    homOfLE_comp_localHom ψ (le_trans W.2 inf_le_left),
    homOfLE_comp_localHom ψ (le_trans W.2 inf_le_right)]

/-- The morphisms `localHom ψ T` and `localHom ψ U` agree on the intersection of the images of
`U(ψ_T)` and `U(ψ_U)`. -/
private theorem homOfLE_inf_comp_localHom (T U : AffineOpen S) :
    (relativeProj B).scheme.homOfLE (inf_le_left :
          chartImage ψ T ⊓ chartImage ψ U ≤ _) ≫ localHom ψ T =
      (relativeProj B).scheme.homOfLE (inf_le_right :
          chartImage ψ T ⊓ chartImage ψ U ≤ _) ≫ localHom ψ U := by
  rw [← cancel_epi ((relativeProj B).scheme.isoOfEq (chartImage_inf_eq_iSup ψ T U)).inv]
  exact (Scheme.Opens.iSupOpenCover
    (fun W' : {W' : AffineOpen S // W'.1 ≤ T.1 ⊓ U.1} ↦ chartImage ψ W'.1)).hom_ext _ _
      fun W ↦ homOfLE_le_iSup_comp_localHom_eq ψ T U W

/-- The morphism `r_ψ : U(ψ) ⟶ Proj_S(A)` induced by a homomorphism `ψ : A ⟶ B` of quasi-coherent
graded algebras ([Stacks, Tag 07ZG], assertion (2)). -/
@[stacks 07ZG "the morphism", ega "II 3.5.1"]
def relativeMapHom : ψ.relativeMapDomain.toScheme ⟶ (relativeProj A).scheme :=
  (Scheme.Opens.iSupOpenCover (chartImage ψ)).glueMorphisms (localHom ψ) fun T U ↦ by
    dsimp only [Scheme.Opens.iSupOpenCover]
    rw [← cancel_epi (AlgebraicGeometry.isPullback_opens_inf_le
        (le_iSup (chartImage ψ) T) (le_iSup (chartImage ψ) U)).isoPullback.hom,
      ← Category.assoc, CategoryTheory.IsPullback.isoPullback_hom_fst,
      ← Category.assoc, CategoryTheory.IsPullback.isoPullback_hom_snd]
    exact homOfLE_inf_comp_localHom ψ T U

/-- The morphism `r_ψ` restricts to `localHom ψ U` on the image of `U(ψ_U)`. -/
@[reassoc]
theorem homOfLE_comp_relativeMapHom (U : AffineOpen S) :
    (relativeProj B).scheme.homOfLE (chartImage_le ψ U) ≫ relativeMapHom ψ =
      localHom ψ U :=
  (Scheme.Opens.iSupOpenCover (chartImage ψ)).ι_glueMorphisms _ _ U

/-- On `U(ψ_U)`, the morphism `r_ψ` is `U(ψ_U) ⟶ Proj Γ(U, A)` followed by the chart of `Proj_S(A)`.
-/
theorem chart_comp_relativeMapHom (U : AffineOpen S) :
    (((relativeProj B).chart U.1 U.2).isoImage
          (mapDomain (A.grading U.1) (B.grading U.1) (ψ.sectionHom U.1))).hom ≫
        (relativeProj B).scheme.homOfLE (chartImage_le ψ U) ≫ relativeMapHom ψ =
      mapHom (A.grading U.1) (B.grading U.1) (ψ.sectionHom U.1) ≫
        (relativeProj A).chart U.1 U.2 := by
  rw [homOfLE_comp_relativeMapHom ψ U, localHom, Iso.hom_inv_id_assoc]

/-- Two morphisms out of `U(ψ)` are equal if they agree on the images of `U(ψ_U)` for all affine
opens `U`. -/
theorem relativeMapDomain_hom_ext {Y : Scheme.{u}}
    (p q : ψ.relativeMapDomain.toScheme ⟶ Y)
    (H : ∀ U : AffineOpen S,
      (relativeProj B).scheme.homOfLE (chartImage_le ψ U) ≫ p =
        (relativeProj B).scheme.homOfLE (chartImage_le ψ U) ≫ q) :
    p = q :=
  (Scheme.Opens.iSupOpenCover (chartImage ψ)).hom_ext p q H

/-- The morphism `r_ψ` is a morphism over `S`. -/
theorem relativeMapHom_comp_toBase :
    relativeMapHom ψ ≫ (relativeProj A).toBase =
      ψ.relativeMapDomain.ι ≫ (relativeProj B).toBase := by
  refine relativeMapDomain_hom_ext ψ _ _ fun U ↦ ?_
  rw [← Category.assoc, homOfLE_comp_relativeMapHom ψ U, ← Category.assoc, Scheme.homOfLE_ι,
    localHom]
  simp only [Category.assoc]
  rw [chart_comp_toBase A U.1 U.2, mapHom_comp_projInclusionToOpen_assoc ψ U.1 U.2,
    ← chart_comp_toBase B U.1 U.2, Scheme.Hom.isoImage_inv_ι_assoc]

/-- The isomorphism of `U(ψ_U)` with the part of `U(ψ)` over `U`. -/
def chartPieceIso (U : AffineOpen S) :
    (mapDomain (A.grading U.1) (B.grading U.1) (ψ.sectionHom U.1)).toScheme ≅
      (ψ.relativeMapDomain ⊓ ((relativeProj B).toBase ⁻¹ᵁ U.1)).toScheme :=
  ((relativeProj B).chart U.1 U.2).isoImage
      (mapDomain (A.grading U.1) (B.grading U.1) (ψ.sectionHom U.1)) ≪≫
    (relativeProj B).scheme.isoOfEq (chartImage_eq_inf ψ U)

/-- The two descriptions of the part of `U(ψ)` over `U` have the same inclusion into `U(ψ)`. -/
@[reassoc]
theorem isoOfEq_hom_comp_homOfLE_inf (U : AffineOpen S) :
    ((relativeProj B).scheme.isoOfEq (chartImage_eq_inf ψ U)).hom ≫
        (relativeProj B).scheme.homOfLE
          (inf_le_left : ψ.relativeMapDomain ⊓ ((relativeProj B).toBase ⁻¹ᵁ U.1) ≤ _) =
      (relativeProj B).scheme.homOfLE (chartImage_le ψ U) := by
  rw [← cancel_mono ψ.relativeMapDomain.ι, Category.assoc, Scheme.homOfLE_ι,
    Scheme.isoOfEq_hom_ι, Scheme.homOfLE_ι]

/-- The restriction of `r_ψ` to the part of `U(ψ)` over `U`, identified with `U(ψ_U)`, is
`U(ψ_U) ⟶ Proj Γ(U, A)` followed by the chart of `Proj_S(A)`. -/
theorem chartPieceIso_hom_comp_homOfLE_comp_relativeMapHom (U : AffineOpen S) :
    (chartPieceIso ψ U).hom ≫
        (relativeProj B).scheme.homOfLE
            (inf_le_left : ψ.relativeMapDomain ⊓ ((relativeProj B).toBase ⁻¹ᵁ U.1) ≤ _) ≫
          relativeMapHom ψ =
      mapHom (A.grading U.1) (B.grading U.1) (ψ.sectionHom U.1) ≫
        (relativeProj A).chart U.1 U.2 := by
  rw [chartPieceIso, Iso.trans_hom, Category.assoc,
    isoOfEq_hom_comp_homOfLE_inf_assoc ψ U (relativeMapHom ψ)]
  exact chart_comp_relativeMapHom ψ U

end DCAG.AlgebraicGeometry.RelativeProjMap
