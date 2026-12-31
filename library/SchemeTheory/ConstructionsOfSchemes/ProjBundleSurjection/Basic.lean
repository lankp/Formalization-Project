/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/ProjBundleSurjection/Basic.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Preliminaries.CommutativeAlgebra.HomogeneousLocalization.DegreeZero.AtPrime
public import SchemeTheory.ConstructionsOfSchemes.ProjBundleSurjection.Chart
public import SchemeTheory.ConstructionsOfSchemes.RelativeProjMapDomain.Open

/-!
# The closed immersion of relative `Proj`s induced by a surjection

Let `ψ : A ⟶ B` be a homomorphism of quasi-coherent graded `𝒪_S`-algebras which is surjective on
homogeneous sections over affine opens. It induces a closed immersion `Proj_S(B) ⟶ Proj_S(A)` over
`S` [Stacks, Tag 07ZI].

## Main definitions

* `map`: the morphism `Proj_S(B) ⟶ Proj_S(A)` induced by a surjection of graded algebras.

## Main results

* `chart_comp_map`: the restriction of `map` to `Proj B(U)` is the morphism through `Proj A(U)`.
* `map_comp_toBase`: the morphism `Proj_S(B) ⟶ Proj_S(A)` is a morphism over the base.
* `isPullback_chart`: `Proj B(U)` is the inverse image of `Proj A(U)`, for `U` affine.
* `isClosedImmersion_map`: the morphism `Proj_S(B) ⟶ Proj_S(A)` induced by a surjection is a closed
  immersion.

## References

* [Stacks Project, Tag 07ZG](https://stacks.math.columbia.edu/tag/07ZG)
* [Stacks Project, Tag 01N1](https://stacks.math.columbia.edu/tag/01N1)
* [Stacks Project, Tag 01NQ](https://stacks.math.columbia.edu/tag/01NQ)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open DCAG.AlgebraicGeometry.ProjShared
open DCAG.AlgebraicGeometry.RelativeProj
open DCAG.AlgebraicGeometry.RelativeProjBridge
open DCAG.AlgebraicGeometry.RelativeProjTwistGlue
open DCAG.AlgebraicGeometry.RelativeProjMapDomain

namespace DCAG.AlgebraicGeometry.ProjBundleSurjection

universe u

variable {S : Scheme.{u}} {A B : SheafGradedAlgebra S} {ψ : SheafGradedAlgebraHom A B}

/-- For affine opens `U ⊆ V`, the morphisms from `Proj B(U)` and `Proj B(V)` to `Proj_S(A)` are
compatible. -/
theorem projInclusionMap_comp_chartMap_comp_chart (hψ : SurjectiveOnAffineSections ψ)
    (U V : S.Opens) (h : U ≤ V) (hU : IsAffineOpen U) (hV : IsAffineOpen V) :
    projInclusionMap B U V h hU hV ≫ chartMap hψ V hV ≫ (relativeProj A).chart V hV =
      chartMap hψ U hU ≫ (relativeProj A).chart U hU := by
  rw [← Category.assoc, ← chartMap_comp_projInclusionMap hψ U V h hU hV, Category.assoc,
    (relativeProj A).chart_transition U V h hU hV]

/-- The morphism `Proj_S(B) ⟶ Proj_S(A)` induced by a surjection of graded algebras. -/
def map (hψ : SurjectiveOnAffineSections ψ) :
    (relativeProj B).scheme ⟶ (relativeProj A).scheme :=
  colimit.desc (RelativeProjGlue.relativeGluingData B.toGradedAlgebra).functor
    { pt := (relativeProj A).scheme
      ι :=
        { app := fun V ↦ chartMap hψ V.toOpens V.2 ≫ (relativeProj A).chart V.toOpens V.2
          naturality := fun {V W} f ↦ by
            refine Eq.trans ?_ (Category.comp_id _).symm
            exact projInclusionMap_comp_chartMap_comp_chart hψ _ _
              (Scheme.AffineZariskiSite.toOpens_mono f.le) _ _ } }

/-- The restriction of `map` to `Proj B(U)` is the morphism through `Proj A(U)`. -/
@[reassoc]
theorem chart_comp_map (hψ : SurjectiveOnAffineSections ψ) (U : S.Opens)
    (hU : IsAffineOpen U) :
    (relativeProj B).chart U hU ≫ map hψ =
      chartMap hψ U hU ≫ (relativeProj A).chart U hU := by
  rw [map]
  exact colimit.ι_desc _ _

/-- The restriction of `map` to `Proj B(U)` is a morphism over the base. -/
theorem chart_comp_map_comp_toBase (hψ : SurjectiveOnAffineSections ψ) (U : S.Opens)
    (hU : IsAffineOpen U) :
    (relativeProj B).chart U hU ≫ map hψ ≫ (relativeProj A).toBase =
      (relativeProj B).chart U hU ≫ (relativeProj B).toBase := by
  rw [chart_comp_map_assoc hψ U hU, chart_comp_toBase A U hU,
    chartMap_comp_projInclusionToOpen_assoc hψ U hU]
  exact (chart_comp_toBase B U hU).symm

/-- The morphism `Proj_S(B) ⟶ Proj_S(A)` is a morphism over the base. -/
@[reassoc]
theorem map_comp_toBase (hψ : SurjectiveOnAffineSections ψ) :
    map hψ ≫ (relativeProj A).toBase = (relativeProj B).toBase := by
  refine colimit.hom_ext
    (F := (RelativeProjGlue.relativeGluingData B.toGradedAlgebra).functor) fun V ↦ ?_
  exact chart_comp_map_comp_toBase hψ _ _

/-- `Proj B(U)` is the inverse image of `Proj A(U)`, for `U` affine. -/
theorem isPullback_chart (hψ : SurjectiveOnAffineSections ψ) (U : S.Opens)
    (hU : IsAffineOpen U) :
    IsPullback ((relativeProj B).chart U hU) (chartMap hψ U hU) (map hψ)
      ((relativeProj A).chart U hU) := by
  refine IsPullback.of_bot ?_ (chart_comp_map hψ U hU)
    ((relativeProj A).chart_isPullback U hU)
  rw [chartMap_comp_projInclusionToOpen hψ U hU, map_comp_toBase hψ]
  exact (relativeProj B).chart_isPullback U hU

/-- The images of the `Proj A(U)`, for `U` affine, cover the relative `Proj`. -/
theorem iSup_opensRange_chart_eq_top (P : RelativeProjData A) :
    (⨆ U : AffineOpen S, (P.chart U.1 U.2).opensRange) = ⊤ := by
  refine Eq.trans (iSup_congr fun U : AffineOpen S ↦ ?_)
    (iSup_toBase_preimage_eq_top' A P)
  rw [← Scheme.Hom.image_top_eq_opensRange, chart_image_top P U.1 U.2]

/-- The morphism `Proj_S(B) ⟶ Proj_S(A)` induced by a surjection is a closed immersion. -/
theorem isClosedImmersion_map (hψ : SurjectiveOnAffineSections ψ) :
    IsClosedImmersion (map hψ) := by
  refine IsZariskiLocalAtTarget.of_iSup_eq_top
    (fun U : AffineOpen S ↦ ((relativeProj A).chart U.1 U.2).opensRange)
    (iSup_opensRange_chart_eq_top (relativeProj A)) fun U ↦ ?_
  have h₂ := isPullback_chart hψ U.1 U.2
  have h₁ : IsPullback (pullback.fst (map hψ) ((relativeProj A).chart U.1 U.2))
      (pullback.snd (map hψ) ((relativeProj A).chart U.1 U.2)) (map hψ)
      ((relativeProj A).chart U.1 U.2) := IsPullback.of_hasPullback _ _
  have e₁ : Arrow.mk (chartMap hψ U.1 U.2) ≅
      Arrow.mk (pullback.snd (map hψ) ((relativeProj A).chart U.1 U.2)) :=
    Arrow.isoMk (h₂.isoIsPullback _ _ h₁) (Iso.refl _)
  have e₂ := morphismRestrictOpensRange (map hψ) ((relativeProj A).chart U.1 U.2)
  exact (MorphismProperty.arrow_mk_iso_iff (P := @IsClosedImmersion)
    (e₁.trans e₂.symm)).mp (isClosedImmersion_chartMap hψ U.1 U.2)

end DCAG.AlgebraicGeometry.ProjBundleSurjection

end
