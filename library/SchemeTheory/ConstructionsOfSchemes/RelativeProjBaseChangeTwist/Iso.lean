/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/RelativeProjBaseChangeTwist/Iso.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings.
-/
module

public import SchemeTheory.ConstructionsOfSchemes.RelativeProjBaseChangeTwist.Presentation
public import SchemeTheory.ConstructionsOfSchemes.RelativeProjSituation.BaseChangeFunctorial
public import SchemeTheory.ConstructionsOfSchemes.RelativeProjSituation.BaseChangeGluing

/-!
# The base-change morphism of a relative homogeneous spectrum

Let `S` be a scheme, `A` a quasi-coherent graded `𝒪_S`-algebra and `g : S' ⟶ S` a morphism of
schemes. The base-change morphism is a morphism `Proj_{S'}(g^*A) ⟶ Proj_S(A)`. On the chart over an
affine open `U'` of `S'` with `U' ⊆ g⁻¹(U)`, for an affine open `U` of `S`, it is the morphism of
`Γ(U, A) ⟶ Γ(U', g^*A)`.

## Main definitions

* `DCAG.AlgebraicGeometry.RelativeProjBaseChangeTwist.baseChangeHom`: the base-change morphism.
* `DCAG.AlgebraicGeometry.RelativeProjBaseChangeTwist.sectionBaseChange`: the graded ring map
  `Γ(U, A) ⟶ Γ(U', g^*A)` for affine opens `U' ⊆ g⁻¹U`.

## Main results

* `DCAG.AlgebraicGeometry.RelativeProjBaseChangeTwist.chart_baseChangeHom`: on the chart over `U'`
  the base-change morphism is `Proj.map` of `Γ(U, A) ⟶ Γ(U', g^*A)` followed by the chart over `U`.

## References

* [Stacks Project, Tag 01O3](https://stacks.math.columbia.edu/tag/01O3)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace
open DCAG.AlgebraicGeometry.RelativeProjBridge
open DCAG.AlgebraicGeometry.ProjPresentation

universe u

namespace DCAG.RelativeProj.Situation

/-- Let `p` be a pair of affine opens `W' ⊆ g⁻¹(W)`. The chart of the relative `Proj` over `W'`
followed by the base-change morphism is `Proj.map` of the base change of the graded rings of
sections followed by the chart over `W`. -/
theorem relativeProjChart_comp_relativeProjBaseChange_eq {s s' : Situation.{u}}
    (g : s'.base ⟶ s.base)
    (Φ : SheafOfModules.GradedAlgebra.UnitalHom
      (DCAG.Conormal.gradedPullback g s.algebra) s'.algebra)
    (hΦ : ∀ m : ℕ, IsIso (Φ.app (m : ℤ))) (p : (baseChangeCover g).I₀) :
    relativeProjChart s' p.1.1 ≫ relativeProjBaseChange g Φ hΦ
      = AlgebraicGeometry.Proj.map (gradedBaseChange g Φ p.1.2.1 p.1.1.1 p.2)
          (irrelevant_le_gradedBaseChange g Φ p.1.2 p.1.1 p.2 hΦ)
        ≫ relativeProjChart s p.1.2 :=
  relativeProjChart_comp_relativeProjBaseChange g Φ hΦ p

end DCAG.RelativeProj.Situation

namespace DCAG.AlgebraicGeometry.RelativeProjBaseChangeTwist

variable {S S' : Scheme.{u}} (A : SheafGradedAlgebra S) (g : S' ⟶ S)

/-- The identification of the graded algebra of the situation of `g^*A` with the pullback of the
graded algebra of the situation of `A`: the identity. -/
def pullbackHom :
    SheafOfModules.GradedAlgebra.UnitalHom
      (DCAG.Conormal.gradedPullback g (situation A).algebra) (situation (A.pullback g)).algebra :=
  SheafOfModules.GradedAlgebra.UnitalHom.id _

/-- Each graded component of `pullbackHom A g` is an isomorphism. -/
theorem isIso_pullbackHom_app (m : ℕ) : IsIso ((pullbackHom A g).app (m : ℤ)) :=
  inferInstanceAs (IsIso (𝟙 _))

/-- The base-change morphism for the situations of `g^*A` and `A`. -/
abbrev situationBaseChange :
    DCAG.RelativeProj.Situation.relativeProj (situation (A.pullback g)) ⟶
      DCAG.RelativeProj.Situation.relativeProj (situation A) :=
  DCAG.RelativeProj.Situation.relativeProjBaseChange g (pullbackHom A g)
    (isIso_pullbackHom_app A g)

/-- The base-change morphism `Proj_{S'}(g^*A) ⟶ Proj_S(A)`. -/
def baseChangeHom :
    (DCAG.AlgebraicGeometry.RelativeProj.relativeProj (A.pullback g)).scheme ⟶
      (DCAG.AlgebraicGeometry.RelativeProj.relativeProj A).scheme :=
  (presentationIso (A.pullback g)).hom ≫ situationBaseChange A g ≫ (presentationIso A).inv

/-! ### The base-change morphism on the charts -/

/-- For affine opens `U' ⊆ g⁻¹U`, the graded ring map `Γ(U, A) ⟶ Γ(U', g^*A)` that is the composite
of `chartHom`, the base change of section rings of the situation of `A`, and `chartInv`. -/
def sectionBaseChangeComp (U : S.AffineZariskiSite) (U' : S'.AffineZariskiSite)
    (h : U'.toOpens ≤ g ⁻¹ᵁ U.toOpens) :
    (A.toGradedAlgebra).grading U →+*ᵍ ((A.pullback g).toGradedAlgebra).grading U' :=
  (chartInv (A.pullback g) U').comp
    ((DCAG.RelativeProj.Situation.gradedBaseChange (s := situation A)
        (s' := situation (A.pullback g)) g (pullbackHom A g)
        U.toOpens U'.toOpens h).comp (chartHom A U))

/-- For affine opens `U` of `S` and `U'` of `S'` with `U' ⊆ g⁻¹U`, the graded ring map
`Γ(U, A) ⟶ Γ(U', g^*A)` that sends a homogeneous section to the restriction to `U'` of its inverse
image. -/
def sectionBaseChange (U : S.AffineZariskiSite) (U' : S'.AffineZariskiSite)
    (h : U'.toOpens ≤ g ⁻¹ᵁ U.toOpens) :
    A.grading U.toOpens →+*ᵍ (A.pullback g).grading U'.toOpens :=
  sectionBaseChangeComp A g U U' h

/-- The irrelevant ideal of `Γ(U', g^*A)` lies in the ideal generated by the image of the irrelevant
ideal of `Γ(U, A)`. -/
theorem irrelevant_le_map_sectionBaseChange (U : S.AffineZariskiSite)
    (U' : S'.AffineZariskiSite) (h : U'.toOpens ≤ g ⁻¹ᵁ U.toOpens) :
    HomogeneousIdeal.irrelevant (((A.pullback g).toGradedAlgebra).grading U') ≤
      (HomogeneousIdeal.irrelevant ((A.toGradedAlgebra).grading U)).map
        (sectionBaseChange A g U U' h) :=
  HomogeneousIdeal.irrelevant_le_map_comp
    (HomogeneousIdeal.irrelevant_le_map_comp (irrelevant_le_map_chartHom A U)
      (DCAG.RelativeProj.Situation.irrelevant_le_gradedBaseChange (s := situation A)
        (s' := situation (A.pullback g)) g (pullbackHom A g)
        (siteAffineOpen U) (siteAffineOpen U') h (isIso_pullbackHom_app A g)))
    (irrelevant_le_map_chartInv (A.pullback g) U')

/-- `Proj.map` of `sectionBaseChange A g U U' h` is the composite of `Proj.map` of the three graded
ring maps of which it is composed: `chartInv`, `gradedBaseChange` and `chartHom`. -/
theorem proj_map_sectionBaseChange (U : S.AffineZariskiSite) (U' : S'.AffineZariskiSite)
    (h : U'.toOpens ≤ g ⁻¹ᵁ U.toOpens) :
    AlgebraicGeometry.Proj.map (sectionBaseChange A g U U' h)
        (irrelevant_le_map_sectionBaseChange A g U U' h) =
      AlgebraicGeometry.Proj.map (chartInv (A.pullback g) U')
          (irrelevant_le_map_chartInv (A.pullback g) U') ≫
        AlgebraicGeometry.Proj.map (DCAG.RelativeProj.Situation.gradedBaseChange
          (s := situation A) (s' := situation (A.pullback g)) g (pullbackHom A g)
          U.toOpens U'.toOpens h)
          (DCAG.RelativeProj.Situation.irrelevant_le_gradedBaseChange (s := situation A)
            (s' := situation (A.pullback g)) g (pullbackHom A g)
            (siteAffineOpen U) (siteAffineOpen U') h (isIso_pullbackHom_app A g)) ≫
        AlgebraicGeometry.Proj.map (chartHom A U) (irrelevant_le_map_chartHom A U) := by
  exact (Proj.map_comp _ _ _ _).trans (congrArg _ (Proj.map_comp _ _ _ _))

/-- For affine opens `U' ⊆ g⁻¹U`, the chart of `Proj_{S'}(g^*A)` over `U'` followed by the
base-change morphism is the composite of `Proj.map` of `chartInv`, `gradedBaseChange` and
`chartHom`, followed by the chart of `Proj_S(A)` over `U`. -/
theorem chart_baseChangeHom_aux (U : S.AffineZariskiSite) (U' : S'.AffineZariskiSite)
    (h : U'.toOpens ≤ g ⁻¹ᵁ U.toOpens) :
    (DCAG.AlgebraicGeometry.RelativeProj.relativeProj (A.pullback g)).chart U'.toOpens
        (isAffineOpen_toOpens U') ≫ baseChangeHom A g =
      AlgebraicGeometry.Proj.map (chartInv (A.pullback g) U')
          (irrelevant_le_map_chartInv (A.pullback g) U') ≫
        AlgebraicGeometry.Proj.map (DCAG.RelativeProj.Situation.gradedBaseChange
          (s := situation A) (s' := situation (A.pullback g)) g (pullbackHom A g)
          U.toOpens U'.toOpens h)
          (DCAG.RelativeProj.Situation.irrelevant_le_gradedBaseChange (s := situation A)
            (s' := situation (A.pullback g)) g (pullbackHom A g)
            (siteAffineOpen U) (siteAffineOpen U') h (isIso_pullbackHom_app A g)) ≫
        AlgebraicGeometry.Proj.map (chartHom A U) (irrelevant_le_map_chartHom A U) ≫
        (DCAG.AlgebraicGeometry.RelativeProj.relativeProj A).chart U.toOpens
          (isAffineOpen_toOpens U) := by
  have h2 := DCAG.RelativeProj.Situation.relativeProjChart_comp_relativeProjBaseChange_eq
    (s := situation A) (s' := situation (A.pullback g)) g (pullbackHom A g)
    (isIso_pullbackHom_app A g)
    (⟨(siteAffineOpen U', siteAffineOpen U), h⟩ :
      DCAG.RelativeProj.Situation.BaseChangeIndex (s := situation A)
        (s' := situation (A.pullback g)) g)
  rw [baseChangeHom, ← Category.assoc, chart_presentationIso_hom]
  refine (Category.assoc _ _ _).trans (congrArg _ ?_)
  rw [reassoc_of% h2, relativeProjChart_presentationIso_inv]

/-- For affine opens `U' ⊆ g⁻¹U`, the chart of
`Proj_{S'}(g^*A)` over `U'` followed by the base-change morphism is `Proj.map` of the graded ring
map of sections `Γ(U, A) ⟶ Γ(U', g^*A)` followed by the chart of `Proj_S(A)` over `U`. -/
theorem chart_baseChangeHom (U : S.AffineZariskiSite) (U' : S'.AffineZariskiSite)
    (h : U'.toOpens ≤ g ⁻¹ᵁ U.toOpens) :
    (DCAG.AlgebraicGeometry.RelativeProj.relativeProj (A.pullback g)).chart U'.toOpens
        (isAffineOpen_toOpens U') ≫ baseChangeHom A g =
      AlgebraicGeometry.Proj.map (sectionBaseChange A g U U' h)
          (irrelevant_le_map_sectionBaseChange A g U U' h) ≫
        (DCAG.AlgebraicGeometry.RelativeProj.relativeProj A).chart U.toOpens
          (isAffineOpen_toOpens U) := by
  rw [chart_baseChangeHom_aux A g U U' h, proj_map_sectionBaseChange A g U U' h]
  exact ((Category.assoc _ _ _).trans
    (congrArg (fun z ↦ AlgebraicGeometry.Proj.map (chartInv (A.pullback g) U')
      (irrelevant_le_map_chartInv (A.pullback g) U') ≫ z) (Category.assoc _ _ _))).symm

end DCAG.AlgebraicGeometry.RelativeProjBaseChangeTwist

end
