/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Morphism/ChartPullback.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library.
-/
module

public import Aesop.Main
public import SchemeTheory.ConstructionsOfSchemes.Morphism.Glue
public import SchemeTheory.ConstructionsOfSchemes.ProjBundleSurjection.Basic

/-!
# The morphism of relative `Proj`s over the charts of the target

A homomorphism `ψ : A ⟶ B` of graded algebras on `S` induces `r_ψ : U(ψ) ⟶ Proj_S(A)` on an open
`U(ψ)` of `Proj_S(B)`. Over an affine open `U` of `S` it is the morphism `U(ψ_U) ⟶ Proj Γ(U, A)` of
the graded ring map `ψ_U : Γ(U, A) → Γ(U, B)`, defined on the union of the `D₊(ψ_U(f))`, `f`
homogeneous of positive degree ([Stacks, Tag 01MY]). So `r_ψ` has a property that is local on the
target if these morphisms have it.

## Main results

* `DCAG.AlgebraicGeometry.RelativeProjMap.isPullback_relativeMapDomain_inf`: `U(ψ_U)` is the inverse
  image of `U(ψ)` in `Proj Γ(U, B)`.
* `DCAG.AlgebraicGeometry.RelativeProjMap.isPullback_chart_relativeMapHom`: the morphism over `U` is
  the base change of `r_ψ` to the chart `Proj Γ(U, A)`.
* `DCAG.AlgebraicGeometry.RelativeProjMap.of_forall_chart`: the criterion for local properties.

## References

* [Stacks Project, Tag 07ZG](https://stacks.math.columbia.edu/tag/07ZG)
* [Stacks Project, Tag 01MY](https://stacks.math.columbia.edu/tag/01MY)
* [Stacks Project, Tag 01NQ](https://stacks.math.columbia.edu/tag/01NQ)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open DCAG.AlgebraicGeometry.ProjShared
open DCAG.AlgebraicGeometry.ProjTwistChain
open DCAG.AlgebraicGeometry.RelativeProj
open DCAG.AlgebraicGeometry.RelativeProjBridge
open DCAG.AlgebraicGeometry.RelativeProjTwistGlue
open DCAG.AlgebraicGeometry.RelativeProjMapDomain

namespace DCAG.AlgebraicGeometry.RelativeProjMap

universe u

variable {S : Scheme.{u}} {A B : SheafGradedAlgebra S} (ψ : SheafGradedAlgebraHom A B)

/-- The open `U(ψ_U)` of `Proj Γ(U, B)`, identified with the part of `U(ψ)` over `U`, is the inverse
image of `U(ψ)`. -/
theorem isPullback_relativeMapDomain_inf (U : AffineOpen S) :
    IsPullback
      ((chartPieceIso ψ U).hom ≫
        (relativeProj B).scheme.homOfLE
          (inf_le_left : ψ.relativeMapDomain ⊓ ((relativeProj B).toBase ⁻¹ᵁ U.1) ≤ _))
      (mapDomain (A.grading U.1) (B.grading U.1) (ψ.sectionHom U.1)).ι
      ψ.relativeMapDomain.ι ((relativeProj B).chart U.1 U.2) := by
  refine AlgebraicGeometry.IsOpenImmersion.isPullback _ _ _ _ ?_ ?_
  · rw [Category.assoc, Scheme.homOfLE_ι, chartPieceIso, Iso.trans_hom, Category.assoc,
      Scheme.isoOfEq_hom_ι, Scheme.Hom.isoImage_hom_ι]
  · rw [Scheme.Opens.opensRange_ι, Scheme.Opens.opensRange_ι]
    exact ψ.chart_preimage_relativeMapDomain U.1 U.2

/-- The open `U(ψ_U)`, identified with the part of `U(ψ)` over `U`, is the inverse image of `U` in
`U(ψ)`. -/
theorem isPullback_relativeMapHom_comp_toBase (U : AffineOpen S) :
    IsPullback
      ((chartPieceIso ψ U).hom ≫
        (relativeProj B).scheme.homOfLE
          (inf_le_left : ψ.relativeMapDomain ⊓ ((relativeProj B).toBase ⁻¹ᵁ U.1) ≤ _))
      (mapHom (A.grading U.1) (B.grading U.1) (ψ.sectionHom U.1) ≫
        projInclusionToOpen A U.1 U.2)
      (relativeMapHom ψ ≫ (relativeProj A).toBase) U.1.ι := by
  rw [mapHom_comp_projInclusionToOpen ψ U.1 U.2, relativeMapHom_comp_toBase ψ]
  exact (isPullback_relativeMapDomain_inf ψ U).paste_vert
    ((relativeProj B).chart_isPullback U.1 U.2)

/-- The morphism `U(ψ_U) ⟶ Proj Γ(U, A)` is the base change of `r_ψ` along the chart
`Proj Γ(U, A) ⟶ Proj_S(A)`. -/
theorem isPullback_chart_relativeMapHom (U : AffineOpen S) :
    IsPullback
      ((chartPieceIso ψ U).hom ≫
        (relativeProj B).scheme.homOfLE
          (inf_le_left : ψ.relativeMapDomain ⊓ ((relativeProj B).toBase ⁻¹ᵁ U.1) ≤ _))
      (mapHom (A.grading U.1) (B.grading U.1) (ψ.sectionHom U.1))
      (relativeMapHom ψ) ((relativeProj A).chart U.1 U.2) :=
  IsPullback.of_bot (isPullback_relativeMapHom_comp_toBase ψ U)
    ((Category.assoc _ _ _).trans (chartPieceIso_hom_comp_homOfLE_comp_relativeMapHom ψ U))
    ((relativeProj A).chart_isPullback U.1 U.2)

/-- A property of morphisms that is Zariski-local on the target holds for `r_ψ` if it holds for
`U(ψ_U) ⟶ Proj Γ(U, A)` for every affine open `U` of `S`. -/
theorem of_forall_chart {P : MorphismProperty Scheme.{u}} [IsZariskiLocalAtTarget P]
    (h : ∀ U : AffineOpen S,
      P (mapHom (A.grading U.1) (B.grading U.1) (ψ.sectionHom U.1))) :
    P (relativeMapHom ψ) := by
  refine IsZariskiLocalAtTarget.of_iSup_eq_top
    (fun U : AffineOpen S ↦ ((relativeProj A).chart U.1 U.2).opensRange)
    (ProjBundleSurjection.iSup_opensRange_chart_eq_top (relativeProj A)) fun U ↦ ?_
  have h₂ := isPullback_chart_relativeMapHom ψ U
  have h₁ : IsPullback (pullback.fst (relativeMapHom ψ) ((relativeProj A).chart U.1 U.2))
      (pullback.snd (relativeMapHom ψ) ((relativeProj A).chart U.1 U.2)) (relativeMapHom ψ)
      ((relativeProj A).chart U.1 U.2) := IsPullback.of_hasPullback _ _
  have e₁ : Arrow.mk (mapHom (A.grading U.1) (B.grading U.1) (ψ.sectionHom U.1)) ≅
      Arrow.mk (pullback.snd (relativeMapHom ψ) ((relativeProj A).chart U.1 U.2)) :=
    Arrow.isoMk (h₂.isoIsPullback _ _ h₁) (Iso.refl _)
  have e₂ := morphismRestrictOpensRange (relativeMapHom ψ) ((relativeProj A).chart U.1 U.2)
  exact (MorphismProperty.arrow_mk_iso_iff (P := P) (e₁.trans e₂.symm)).mp (h U)

end DCAG.AlgebraicGeometry.RelativeProjMap
