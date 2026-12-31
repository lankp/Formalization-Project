/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Limits/GluedEtaleQuotientSystem.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.GluedEtaleQuotientTransition

/-!
# The inverse system of glued étale quotients

An inverse system of algebraic spaces `Uⱼ`, étale charts `Wⱼ ⟶ Uⱼ` and open immersions `Wⱼ ⊆ Vⱼ`
with cartesian transition squares induces an inverse system of algebraic spaces `Xⱼ = Vⱼ/Rⱼ` with
affine transition morphisms, and `V_{j'} = Vⱼ ×_{Xⱼ} X_{j'}`.

## Main definitions

* `AlgebraicGeometry.Space.GluedEtaleQuotient.System`: an inverse system of glued étale data over a
  category `J`.
* `AlgebraicGeometry.Space.GluedEtaleQuotient.System.quotients`: the inverse system of quotients
  `Xⱼ = Vⱼ/Rⱼ`.

## References

* [Stacks Project, Tag 07SU](https://stacks.math.columbia.edu/tag/07SU)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite

universe u

namespace AlgebraicGeometry.Space.GluedEtaleQuotient

variable (B : BigFppfSite.{u})

/-- An inverse system of glued étale data over a category `J`. -/
structure System (J : Type u) [Category.{u} J] where
  /-- The bases `Uⱼ`. -/
  base : J ⥤ (BigFppfOver B (⊤_ Scheme.{u}) B.contains_terminal)ᵒᵖ ⥤ Type u
  /-- The charts `Wⱼ`. -/
  chart : J ⥤ BigFppfOver B (⊤_ Scheme.{u}) B.contains_terminal
  /-- The ambient objects `Vⱼ`. -/
  ambient : J ⥤ BigFppfOver B (⊤_ Scheme.{u}) B.contains_terminal
  /-- The étale maps `Wⱼ ⟶ Uⱼ`. -/
  toBase : chart ⋙ yoneda ⟶ base
  /-- The open immersions `Wⱼ ⟶ Vⱼ`. -/
  incl : chart ⟶ ambient
  /-- The maps `Wⱼ ⟶ Uⱼ` are étale. -/
  etale (j : J) : (MorphismProperty.inverseImage (@Etale.{u} : MorphismProperty Scheme.{u})
    (BigFppfOver.toScheme B (⊤_ Scheme.{u}) B.contains_terminal)).presheaf (toBase.app j)
  /-- The maps `Wⱼ ⟶ Vⱼ` are open immersions. -/
  isOpenImmersion (j : J) : AlgebraicGeometry.IsOpenImmersion
    ((BigFppfOver.toScheme B (⊤_ Scheme.{u}) B.contains_terminal).map (incl.app j))
  /-- `W_{j'} = Wⱼ ×_{Uⱼ} U_{j'}`. -/
  isPullback_base {a b : J} (g : a ⟶ b) :
    IsPullback (yoneda.map (chart.map g)) (toBase.app a) (toBase.app b) (base.map g)
  /-- `W_{j'} = Wⱼ ×_{Vⱼ} V_{j'}`, as schemes. -/
  isPullback_ambient {a b : J} (g : a ⟶ b) :
    IsPullback ((BigFppfOver.toScheme B (⊤_ Scheme.{u}) B.contains_terminal).map (chart.map g))
      ((BigFppfOver.toScheme B (⊤_ Scheme.{u}) B.contains_terminal).map (incl.app a))
      ((BigFppfOver.toScheme B (⊤_ Scheme.{u}) B.contains_terminal).map (incl.app b))
      ((BigFppfOver.toScheme B (⊤_ Scheme.{u}) B.contains_terminal).map (ambient.map g))
  /-- The transition morphisms of the ambient objects are affine. -/
  isAffineHom_ambient {a b : J} (g : a ⟶ b) : _root_.AlgebraicGeometry.IsAffineHom
    ((BigFppfOver.toScheme B (⊤_ Scheme.{u}) B.contains_terminal).map (ambient.map g))

namespace System

variable {B} {J : Type u} [Category.{u} J] (D : System B J)

attribute [instance] System.isOpenImmersion

/-- Naturality of the étale maps `Wⱼ ⟶ Uⱼ` along a morphism `a ⟶ b` of `J`. -/
theorem toBase_naturality {a b : J} (g : a ⟶ b) :
    D.toBase.app a ≫ D.base.map g = yoneda.map (D.chart.map g) ≫ D.toBase.app b :=
  (D.toBase.naturality g).symm

/-- Naturality of the open immersions `Wⱼ ⟶ Vⱼ` along a morphism `a ⟶ b` of `J`. -/
theorem incl_naturality {a b : J} (g : a ⟶ b) :
    D.incl.app a ≫ D.ambient.map g = D.chart.map g ≫ D.incl.app b :=
  (D.incl.naturality g).symm

/-- The quotient at a stage. -/
abbrev stage (j : J) : (BigFppfOver B (⊤_ Scheme.{u}) B.contains_terminal)ᵒᵖ ⥤ Type u :=
  quotient (D.toBase.app j) (D.etale j) (D.incl.app j)

/-- The quotient map at a stage. -/
abbrev stageMap (j : J) : yoneda.obj (D.ambient.obj j) ⟶ D.stage j :=
  qmap (D.toBase.app j) (D.etale j) (D.incl.app j)

/-- The transition morphism of quotients. -/
abbrev transition {a b : J} (g : a ⟶ b) : D.stage a ⟶ D.stage b :=
  quotientHom (D.toBase.app b) (D.etale b) (D.incl.app b) (D.toBase.app a) (D.etale a)
    (D.incl.app a) (D.base.map g) (D.chart.map g) (D.ambient.map g)
    (D.toBase_naturality g) (D.incl_naturality g)

/-- The transition morphism of quotients is compatible with the quotient maps `Vⱼ ⟶ Xⱼ`. -/
@[reassoc]
theorem stageMap_transition {a b : J} (g : a ⟶ b) :
    D.stageMap a ≫ D.transition g = yoneda.map (D.ambient.map g) ≫ D.stageMap b :=
  qmap_quotientHom _ _ _ _ _ _ _ _ _ _ _

/-- Two morphisms from a stage into a sheaf are equal if they agree after composition with the
quotient map. -/
theorem stage_hom_ext (j : J) {Z : (BigFppfOver B (⊤_ Scheme.{u}) B.contains_terminal)ᵒᵖ ⥤ Type u}
    (hZs : Presheaf.IsSheaf (BigFppfOver.topology B (⊤_ Scheme.{u}) B.contains_terminal) Z)
    {a b : D.stage j ⟶ Z} (h : D.stageMap j ≫ a = D.stageMap j ≫ b) : a = b :=
  hom_ext_of_surjectiveEtale _ _ _ (isPullback_qmap _ _ _) (isAlgebraicSpace_quotient _ _ _)
    (qmap_surjective _ _ _) (qmap_etale _ _ _) hZs h

/-- The inverse system of quotients `Xⱼ = Vⱼ/Rⱼ`. -/
def quotients : J ⥤ (BigFppfOver B (⊤_ Scheme.{u}) B.contains_terminal)ᵒᵖ ⥤ Type u where
  obj := D.stage
  map := D.transition
  map_id j := by
    refine D.stage_hom_ext j (isAlgebraicSpace_quotient _ _ _).isSheaf ?_
    rw [stageMap_transition, Category.comp_id, CategoryTheory.Functor.map_id,
      CategoryTheory.Functor.map_id, Category.id_comp]
  map_comp {a b c} g h := by
    refine D.stage_hom_ext a (isAlgebraicSpace_quotient _ _ _).isSheaf ?_
    rw [stageMap_transition, stageMap_transition_assoc, CategoryTheory.Functor.map_comp,
      CategoryTheory.Functor.map_comp, Category.assoc, stageMap_transition]

/-- Each quotient `Xⱼ = Vⱼ/Rⱼ` is an algebraic space. -/
theorem isAlgebraicSpace_quotients (j : J) :
    IsAlgebraicSpace B (⊤_ Scheme.{u}) B.contains_terminal (D.quotients.obj j) :=
  isAlgebraicSpace_quotient _ _ _

/-- The stage charts form cartesian squares `V_a = V_b ×_{X_b} X_a`. -/
theorem isPullback_stageMap {a b : J} (g : a ⟶ b) :
    IsPullback (D.stageMap a) (yoneda.map (D.ambient.map g)) (D.quotients.map g)
      (D.stageMap b) :=
  isPullback_qmap_quotientHom _ _ _ _ _ _ _ _ _ _ _
    (isPullback_relationMap _ _ _ _ _ _ _ _ _ _ _ (D.isPullback_base g)
      (D.isPullback_ambient g))

/-- The quotient map at a stage, with target in the system of quotients. -/
abbrev chartMap (j : J) : yoneda.obj (D.ambient.obj j) ⟶ D.quotients.obj j := D.stageMap j

/-- The transition morphisms of the system of quotients are compatible with the quotient maps
`Vⱼ ⟶ Xⱼ`. -/
@[reassoc]
theorem chartMap_transition {a b : J} (g : a ⟶ b) :
    D.chartMap a ≫ D.quotients.map g = yoneda.map (D.ambient.map g) ≫ D.chartMap b :=
  D.stageMap_transition g

/-- The square `V_a = V_b ×_{X_b} X_a` formed by the quotient maps and the transition morphisms is
cartesian. -/
theorem isPullback_chartMap {a b : J} (g : a ⟶ b) :
    IsPullback (D.chartMap a) (yoneda.map (D.ambient.map g)) (D.quotients.map g)
      (D.chartMap b) :=
  D.isPullback_stageMap g

/-- The transition morphisms of the system of quotients are affine. -/
theorem isAffineHom_quotients {a b : J} (g : a ⟶ b) :
    IsAffineHom B (⊤_ Scheme.{u}) B.contains_terminal (D.quotients.map g) :=
  have := D.isAffineHom_ambient g
  isAffineHom_quotientHom _ _ _ _ _ _ _ _ _ _ _ (D.isPullback_base g) (D.isPullback_ambient g)

/-! ### The inverse system of relations -/

/-- The relation map of a transition. -/
abbrev relTransition {a b : J} (g : a ⟶ b) :
    relationObj (D.toBase.app a) (D.etale a) (D.incl.app a) ⟶
      relationObj (D.toBase.app b) (D.etale b) (D.incl.app b) :=
  relationMap (D.toBase.app b) (D.etale b) (D.incl.app b) (D.toBase.app a) (D.etale a)
    (D.incl.app a) (D.base.map g) (D.chart.map g) (D.ambient.map g)
    (D.toBase_naturality g) (D.incl_naturality g)

/-- The inverse system of relations `Rⱼ`. -/
def relations : J ⥤ BigFppfOver B (⊤_ Scheme.{u}) B.contains_terminal where
  obj j := relationObj (D.toBase.app j) (D.etale j) (D.incl.app j)
  map := D.relTransition
  map_id j := by
    apply relation_hom_ext
    · rw [inlV_relationMap, Category.comp_id, CategoryTheory.Functor.map_id, Category.id_comp]
    · rw [inrQ_relationMap, Category.comp_id]
      conv_rhs => rw [← Category.id_comp (inrQ _ _ _)]
      congr 1
      apply (D.etale j).rep.hom_ext'
      · simp
      · simp
  map_comp {a b c} g h := by
    apply relation_hom_ext
    · rw [inlV_relationMap, inlV_relationMap_assoc, inlV_relationMap,
        CategoryTheory.Functor.map_comp, Category.assoc]
    · rw [inrQ_relationMap, inrQ_relationMap_assoc, inrQ_relationMap, ← Category.assoc]
      congr 1
      apply (D.etale c).rep.hom_ext'
      · simp [CategoryTheory.Functor.map_comp]
      · simp [CategoryTheory.Functor.map_comp]

/-- The source maps of the relations, as a natural transformation. -/
def srcNat : D.relations ⟶ D.ambient where
  app j := src (D.toBase.app j) (D.etale j) (D.incl.app j)
  naturality _ _ g := relationMap_src _ _ _ _ _ _ _ _ _ (D.toBase_naturality g)
    (D.incl_naturality g)

/-- The square `R_a = R_b ×_{V_b} V_a` formed by the transition morphisms and the source maps of the
relations is cartesian, as schemes. -/
theorem isPullback_relations {a b : J} (g : a ⟶ b) :
    IsPullback ((BigFppfOver.toScheme B (⊤_ Scheme.{u}) B.contains_terminal).map
      (D.relations.map g))
      ((BigFppfOver.toScheme B (⊤_ Scheme.{u}) B.contains_terminal).map (D.srcNat.app a))
      ((BigFppfOver.toScheme B (⊤_ Scheme.{u}) B.contains_terminal).map (D.srcNat.app b))
      ((BigFppfOver.toScheme B (⊤_ Scheme.{u}) B.contains_terminal).map (D.ambient.map g)) :=
  isPullback_relationMap _ _ _ _ _ _ _ _ _ (D.toBase_naturality g) (D.incl_naturality g)
    (D.isPullback_base g) (D.isPullback_ambient g)

end System

end AlgebraicGeometry.Space.GluedEtaleQuotient

end
