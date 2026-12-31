/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Limits/GluedEtaleQuotientLimit.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names, documentation, imports and
proofs revised to the conventions of this library.
-/
module

public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.GluedEtaleQuotientSystem
public import Preliminaries.Categories.Limits.CartesianTransformationLimit

/-!
# The limit of an inverse system of glued étale quotients

Let `Xⱼ = Vⱼ/Rⱼ` be an inverse system of glued étale quotients, and let the `Vⱼ` have the limit `V`
in presheaves. Then `V = Vⱼ ×_{Xⱼ} lim Xⱼ` for every `j`, the morphism `V ⟶ lim Xⱼ` is surjective
and étale, and its kernel pair is the glued relation of the limits.

## Main results

* `AlgebraicGeometry.Space.GluedEtaleQuotient.System.isPullback_limitChart`: the square
  `Vinf = Vⱼ ×_{Xⱼ} X'` is cartesian.
* `AlgebraicGeometry.Space.GluedEtaleQuotient.System.isPullback_limitChart_kernel`: the kernel pair
  of the limit chart `V∞ ⟶ lim Xⱼ` is the glued relation of the limit data.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite

universe u

namespace AlgebraicGeometry.Space.GluedEtaleQuotient.System

variable {B : BigFppfSite.{u}} {J : Type u} [Category.{u} J]
  [IsCofiltered J] (D : System B J)
  (cV : Cone (D.ambient ⋙ yoneda)) (hcV : IsLimit cV)

/-- The quotient maps, as a natural transformation into the system of quotients. -/
def chartNat : D.ambient ⋙ yoneda ⟶ D.quotients where
  app := D.chartMap
  naturality _ _ g := (D.chartMap_transition g).symm

/-- The chart `Vinf ⟶ X' = lim Xⱼ` of the limit. -/
abbrev limitChart : cV.pt ⟶ limit D.quotients :=
  limit.lift D.quotients ((Cone.postcompose D.chartNat).obj cV)

omit [IsCofiltered J] in
/-- The limit chart followed by the projection to `Xⱼ` is the projection to `Vⱼ` followed by the
quotient map `Vⱼ ⟶ Xⱼ`. -/
@[reassoc (attr := simp)]
theorem limitChart_π (j : J) :
    D.limitChart cV ≫ limit.π D.quotients j = cV.π.app j ≫ D.chartMap j :=
  limit.lift_π _ _

include hcV in
/-- The square `Vinf = Vⱼ ×_{Xⱼ} X'` is cartesian. -/
theorem isPullback_limitChart (j : J) :
    IsPullback (cV.π.app j) (D.limitChart cV) (D.chartMap j) (limit.π D.quotients j) :=
  isPullback_of_isLimit_of_cartesian D.chartNat (fun g ↦ (D.isPullback_chartMap g).flip) hcV
    (limit.isLimit D.quotients) (D.limitChart cV) (fun j ↦ (limitChart_π D cV j).symm) j

/-! ### The kernel pair of the limit chart -/

section KernelPair

variable {Uinf : (BigFppfOver B (⊤_ Scheme.{u}) B.contains_terminal)ᵒᵖ ⥤ Type u}
  {Winf Vinf : BigFppfOver B (⊤_ Scheme.{u}) B.contains_terminal}
  (winf : yoneda.obj Winf ⟶ Uinf)
  (hwinf : (MorphismProperty.inverseImage (@Etale.{u} : MorphismProperty Scheme.{u})
    (BigFppfOver.toScheme B (⊤_ Scheme.{u}) B.contains_terminal)).presheaf winf)
  (ιinf : Winf ⟶ Vinf)
  [AlgebraicGeometry.IsOpenImmersion
    ((BigFppfOver.toScheme B (⊤_ Scheme.{u}) B.contains_terminal).map ιinf)]
  (πU : (Functor.const J).obj Uinf ⟶ D.base) (πW : (Functor.const J).obj Winf ⟶ D.chart)
  (πV : (Functor.const J).obj Vinf ⟶ D.ambient)
  (hwU : ∀ j, winf ≫ πU.app j = yoneda.map (πW.app j) ≫ D.toBase.app j)
  (hιV : ∀ j, ιinf ≫ πV.app j = πW.app j ≫ D.incl.app j)
  (hWU : ∀ j, IsPullback (yoneda.map (πW.app j)) winf (D.toBase.app j) (πU.app j))
  (hWV : ∀ j, IsPullback
    ((BigFppfOver.toScheme B (⊤_ Scheme.{u}) B.contains_terminal).map (πW.app j))
    ((BigFppfOver.toScheme B (⊤_ Scheme.{u}) B.contains_terminal).map ιinf)
    ((BigFppfOver.toScheme B (⊤_ Scheme.{u}) B.contains_terminal).map (D.incl.app j))
    ((BigFppfOver.toScheme B (⊤_ Scheme.{u}) B.contains_terminal).map (πV.app j)))
  (hVinf : IsLimit (yoneda.mapCone (Cone.mk Vinf πV)))

/-- The relation map from the limit data to a stage. -/
abbrev relProj (j : J) :
    relationObj winf hwinf ιinf ⟶ relationObj (D.toBase.app j) (D.etale j) (D.incl.app j) :=
  relationMap (D.toBase.app j) (D.etale j) (D.incl.app j) winf hwinf ιinf (πU.app j) (πW.app j)
    (πV.app j) (hwU j) (hιV j)

/-- A cartesian square of schemes between objects of the site is cartesian in the site. -/
theorem isPullback_of_toScheme {P X Y Z : BigFppfOver B (⊤_ Scheme.{u}) B.contains_terminal}
    {fst : P ⟶ X} {snd : P ⟶ Y} {f : X ⟶ Z} {g : Y ⟶ Z} (w : fst ≫ f = snd ≫ g)
    (h : IsPullback ((BigFppfOver.toScheme B (⊤_ Scheme.{u}) B.contains_terminal).map fst)
      ((BigFppfOver.toScheme B (⊤_ Scheme.{u}) B.contains_terminal).map snd)
      ((BigFppfOver.toScheme B (⊤_ Scheme.{u}) B.contains_terminal).map f)
      ((BigFppfOver.toScheme B (⊤_ Scheme.{u}) B.contains_terminal).map g)) :
    IsPullback fst snd f g :=
  IsPullback.of_map (BigFppfOver.toScheme B (⊤_ Scheme.{u}) B.contains_terminal) w h

omit [IsCofiltered J] in
include hwU hιV in
/-- The relation map to stage `j` is compatible with the source maps of the relations. -/
theorem relProj_src (j : J) :
    D.relProj winf hwinf ιinf πU πW πV hwU hιV j ≫ src (D.toBase.app j) (D.etale j) (D.incl.app j) =
      src winf hwinf ιinf ≫ πV.app j :=
  relationMap_src _ _ _ _ _ _ _ _ _ _ _

omit [IsCofiltered J] in
include hwU hιV in
/-- The relation map to stage `j` is compatible with the target maps of the relations. -/
theorem relProj_tgt (j : J) :
    D.relProj winf hwinf ιinf πU πW πV hwU hιV j ≫ tgt (D.toBase.app j) (D.etale j) (D.incl.app j) =
      tgt winf hwinf ιinf ≫ πV.app j :=
  relationMap_tgt _ _ _ _ _ _ _ _ _ _ _

include hwU hιV hWU hWV hVinf in
/-- The kernel pair of the limit chart `V∞ ⟶ lim Xⱼ` is the glued relation of the limit data. -/
theorem isPullback_limitChart_kernel :
    IsPullback (yoneda.map (tgt winf hwinf ιinf)) (yoneda.map (src winf hwinf ιinf))
      (D.limitChart (yoneda.mapCone (Cone.mk Vinf πV)))
      (D.limitChart (yoneda.mapCone (Cone.mk Vinf πV))) := by
  let cV := yoneda.mapCone (Cone.mk Vinf πV)
  have hcart j : IsPullback (yoneda.map (D.relProj winf hwinf ιinf πU πW πV hwU hιV j) ≫
      yoneda.map (tgt (D.toBase.app j) (D.etale j) (D.incl.app j)))
      (yoneda.map (src winf hwinf ιinf)) (D.chartMap j) (yoneda.map (πV.app j) ≫ D.chartMap j) :=
    ((isPullback_of_toScheme (D.relProj_src winf hwinf ιinf πU πW πV hwU hιV j)
      (isPullback_relationMap _ _ _ _ _ _ _ _ _ (hwU j) (hιV j) (hWU j) (hWV j))).map
        yoneda).paste_horiz (isPullback_qmap _ _ _)
  have htgt j : yoneda.map (D.relProj winf hwinf ιinf πU πW πV hwU hιV j) ≫
      yoneda.map (tgt (D.toBase.app j) (D.etale j) (D.incl.app j)) =
        yoneda.map (tgt winf hwinf ιinf) ≫ yoneda.map (πV.app j) := by
    rw [← yoneda.map_comp, relProj_tgt, yoneda.map_comp]
  simp only [htgt] at hcart
  have hw : yoneda.map (tgt winf hwinf ιinf) ≫ D.limitChart cV =
      yoneda.map (src winf hwinf ιinf) ≫ D.limitChart cV := limit.hom_ext fun j ↦ by
    rw [Category.assoc, Category.assoc, limitChart_π]
    exact (Category.assoc _ _ _).symm.trans (hcart j).w
  obtain ⟨j⟩ := IsCofiltered.nonempty (C := J)
  refine IsPullback.of_right ?_ hw (D.isPullback_limitChart cV hVinf j)
  rw [limitChart_π]
  exact hcart j

end KernelPair

end AlgebraicGeometry.Space.GluedEtaleQuotient.System

end
