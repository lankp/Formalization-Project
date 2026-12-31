/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/RelativeProj/MappingInSheafGraded.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs.
-/
module

public import SchemeTheory.ConstructionsOfSchemes.RelativeProj.Assembled

/-!
# Morphisms into a chart of the relative `Proj`

Let `A` be a quasi-coherent graded algebra on `S` and `U` an affine open.  A morphism into
`Proj_S(A)` that lies over a morphism `w` to `U` is a morphism over `w` into the chart
`Proj Γ(U, A)`.  A ring map from `Γ(U, A)` that agrees with `w` in degree zero defines such a
morphism.

## Main definitions

* `DCAG.AlgebraicGeometry.RelativeProj.chartHomEquivOver`: the bijection between morphisms into the
  chart and into `Proj_S(A)`.

## Main results

* `DCAG.AlgebraicGeometry.RelativeProj.fromOfGlobalSections_comp_projInclusionToOpen`: the morphism
  attached to a ring map lies over `w`.

## References

* [Stacks Project, Tag 01NS](https://stacks.math.columbia.edu/tag/01NS)
* [Stacks Project, Tag 01NQ](https://stacks.math.columbia.edu/tag/01NQ)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open DCAG.AlgebraicGeometry.RelativeProjBridge

namespace DCAG.AlgebraicGeometry.RelativeProj

universe u

variable {S : Scheme.{u}} (A : SheafGradedAlgebra.{u} S) {U : S.Opens} (hU : IsAffineOpen U)
  {W : Scheme.{u}}

/-- If a ring map `ψ` on the graded ring of sections agrees with `w` on the functions on `U`, it
does so through the degree-zero part. -/
private theorem projZeroRingHom'_strHom_comp_ofHom (w : W ⟶ U.toScheme)
    (ψ : A.sectionRing U →+* Γ(W, ⊤))
    (hψ0 : ∀ x : Γ(S, U), ψ (A.strHom U x) = (U.topIso.inv ≫ w.appTop).hom x) :
    CommRingCat.ofHom ((GradedRing.projZeroRingHom' (A.grading U)).comp (A.strHom U)) ≫
        CommRingCat.ofHom
          (ψ.comp (algebraMap (↥(A.grading U 0)) (A.sectionRing U))) =
      U.topIso.inv ≫ w.appTop := by
  ext x
  have hcoe : ((GradedRing.projZeroRingHom' (A.grading U) (A.strHom U x) :
      ↥(A.grading U 0)) : A.sectionRing U) = A.strHom U x :=
    congrArg Subtype.val
      (GradedRing.projZeroRingHom'_apply_coe _ ⟨_, A.strHom_mem U x⟩)
  change ψ ((GradedRing.projZeroRingHom' (A.grading U) (A.strHom U x) :
    ↥(A.grading U 0)) : A.sectionRing U) = _
  rw [hcoe]
  exact hψ0 x

/-- Let `ψ : Γ(U, A) → Γ(W, ⊤)` be a ring map that sends the irrelevant ideal to generators of the
unit ideal and agrees with `w : W ⟶ U` on the functions on `U`.  Then the morphism
`W ⟶ Proj Γ(U, A)` attached to `ψ` lies over `w`. -/
theorem fromOfGlobalSections_comp_projInclusionToOpen (w : W ⟶ U.toScheme)
    (ψ : A.sectionRing U →+* Γ(W, ⊤))
    (hψtop : (HomogeneousIdeal.irrelevant (A.grading U)).toIdeal.map ψ = ⊤)
    (hψ0 : ∀ x : Γ(S, U), ψ (A.strHom U x) = (U.topIso.inv ≫ w.appTop).hom x) :
    AlgebraicGeometry.Proj.fromOfGlobalSections (A.grading U) ψ hψtop ≫
        projInclusionToOpen A U hU = w := by
  have hdef : projInclusionToOpen A U hU =
      AlgebraicGeometry.Proj.toSpecZero (A.grading U) ≫
        Spec.map (CommRingCat.ofHom
          ((GradedRing.projZeroRingHom' (A.grading U)).comp (A.strHom U))) ≫
            hU.isoSpec.inv := rfl
  rw [hdef, ← Category.assoc, AlgebraicGeometry.Proj.fromOfGlobalSections_toSpecZero,
    Category.assoc, ← Spec.map_comp_assoc,
    projZeroRingHom'_strHom_comp_ofHom A w ψ hψ0, Spec.map_comp_assoc, ← Category.assoc,
    ← Scheme.toSpecΓ_naturality, Category.assoc]
  have h2 : (U.toScheme).toSpecΓ ≫ Spec.map U.topIso.inv ≫ hU.isoSpec.inv = 𝟙 _ := by
    rw [← Category.assoc]
    exact hU.toSpecΓ_isoSpec_inv
  rw [h2, Category.comp_id]

/-- The bijection between morphisms `W ⟶ Proj Γ(U, A)` over `w : W ⟶ U` and morphisms
`W ⟶ Proj_S(A)` over `w`, given by composition with the chart. -/
def chartHomEquivOver (D : RelativeProjData A) (w : W ⟶ U.toScheme) :
    { h : W ⟶ AlgebraicGeometry.Proj (A.grading U) //
        h ≫ projInclusionToOpen A U hU = w } ≃
      { g : W ⟶ D.scheme // g ≫ D.toBase = w ≫ U.ι } where
  toFun h := ⟨h.1 ≫ D.chart U hU, by
    rw [Category.assoc, (D.chart_isPullback U hU).w, ← Category.assoc, h.2]⟩
  invFun g := ⟨(D.chart_isPullback U hU).lift g.1 w g.2,
    (D.chart_isPullback U hU).lift_snd g.1 w g.2⟩
  left_inv h := by
    refine Subtype.ext ((D.chart_isPullback U hU).hom_ext ?_ ?_)
    · exact (D.chart_isPullback U hU).lift_fst _ _ _
    · rw [(D.chart_isPullback U hU).lift_snd, h.2]
  right_inv g := Subtype.ext ((D.chart_isPullback U hU).lift_fst g.1 w g.2)

/-- The bijection `chartHomEquivOver` is composition with the chart over `U`. -/
@[simp]
theorem chartHomEquivOver_apply_coe (D : RelativeProjData A) (w : W ⟶ U.toScheme)
    (h : { h : W ⟶ AlgebraicGeometry.Proj (A.grading U) //
      h ≫ projInclusionToOpen A U hU = w }) :
    (chartHomEquivOver A hU D w h).1 = h.1 ≫ D.chart U hU :=
  rfl

/-- The morphism into the chart attached to `g`, followed by the chart, is `g`. -/
@[simp]
theorem chartHomEquivOver_symm_apply_comp_chart (D : RelativeProjData A)
    (w : W ⟶ U.toScheme) (g : { g : W ⟶ D.scheme // g ≫ D.toBase = w ≫ U.ι }) :
    ((chartHomEquivOver A hU D w).symm g).1 ≫ D.chart U hU = g.1 :=
  (D.chart_isPullback U hU).lift_fst g.1 w g.2

end DCAG.AlgebraicGeometry.RelativeProj
