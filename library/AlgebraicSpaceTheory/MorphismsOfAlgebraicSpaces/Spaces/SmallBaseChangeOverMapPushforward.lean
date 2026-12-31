/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/SmallBaseChangeOverMapPushforward.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names, statements and docstrings
revised.
-/
module

public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Descent.EtaleLocal.EtaleLocalAtSource
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Immersions
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.QuasiFinite
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.UnramifiedDiagonal
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.UniversallyInjective.Basic
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.DirectImageAlgebraMap
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.DirectImageRepresentableComp
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.OpenSubspaceGeneralizations
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallBaseChangeOverMap
public import SchemeTheory.EtaleMorphismsOfSchemes.Morphisms.EtaleLocalHom
public import SchemeTheory.MoreOnMorphisms.LocusOpen

/-!
# The direct-image map over a chart is pullback along the base-changed morphism

Let `X` be an algebraic space, `f : Y ⟶ Z` a morphism of algebraic spaces over `X` whose two
structure morphisms are representable, and `V` an étale scheme chart of `X`.  The sections over `V`
of the direct images of the structure sheaves are the regular functions on the schemes `Y ×_X V` and
`Z ×_X V`.  This file proves that the map of direct images induced by `f` is over `V` the pullback
of functions along the base change `Y ×_X V ⟶ Z ×_X V` of `f`.

## Main results

* `AlgebraicGeometry.Space.smallBaseChangeComp_hom_app_snd` and
  `AlgebraicGeometry.Space.smallBaseChangeComp_hom_app_left_comp`: the comparison
  `X ×_Y (Y ×_Z W) ⟶ X ×_Z W` commutes with the projections to `W` and to `Y ×_Z W`.
* `AlgebraicGeometry.Space.pushforwardRingMap_app_eq`: the direct-image map over a chart.

## Implementation notes

The auxiliary form of the last result takes the structure morphism of the source as a variable with
an equation, so that the equation can be eliminated.

## References

* [Stacks Project, Tag 081V](https://stacks.math.columbia.edu/tag/081V)
* [Stacks Project, Tag 03G8](https://stacks.math.columbia.edu/tag/03G8)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite
open DCAG.Sheaves.ToposPullback DCAG.Sheaves.ToposPushforward

universe v u

namespace AlgebraicGeometry.Space

/-! ### The composition law of chart base change, over the base -/

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
  {X Y Z : AlgebraicSpaces B S hS}

/-- **The comparison of an iterated base change of a chart commutes with the projections to the
chart.** For representable `f : X ⟶ Y` and `g : Y ⟶ Z` with `f ≫ g` representable and `W` an étale
scheme chart of `Z`, the comparison `X ×_Y (Y ×_Z W) ⟶ X ×_Z W` followed by the projection to `W` is
the composite of the two projections `X ×_Y (Y ×_Z W) ⟶ Y ×_Z W ⟶ W`. -/
theorem smallBaseChangeComp_hom_app_snd (f : X ⟶ Y) (g : Y ⟶ Z)
    (hf : yoneda.relativelyRepresentable f.hom)
    (hg : yoneda.relativelyRepresentable g.hom)
    (hfg : yoneda.relativelyRepresentable (f ≫ g).hom) (W : SmallEtale B S hS Z.1) :
    ((smallBaseChangeComp B S hS f g hf hg hfg).hom.app W).hom.left ≫ hfg.snd W.1.hom =
      hf.snd ((smallBaseChange B S hS g hg).obj W).1.hom ≫ hg.snd W.1.hom := by
  have hnat :
      ((spacesBaseChange B S hS f).functor.map
            (smallBaseChangeComparisonIso B S hS g hg W).hom).hom.left ≫
          (spacesBaseChange B S hS f).projection.app
            ((spacesBaseChange B S hS g).functor.obj ((comparisonFunctor B S hS Z).obj W)) =
        (spacesBaseChange B S hS f).projection.app
            ((comparisonFunctor B S hS Y).obj ((smallBaseChange B S hS g hg).obj W)) ≫
          (smallBaseChangeComparisonIso B S hS g hg W).hom.hom.left :=
    (spacesBaseChange B S hS f).projection.naturality _
  have main :
      ((comparisonFunctor B S hS X).map
            ((smallBaseChangeComp B S hS f g hf hg hfg).hom.app W)).hom.left ≫
          (smallBaseChangeSpacesProjection B S hS (f ≫ g) hfg).app W =
        (smallBaseChangeSpacesProjection B S hS f hf).app ((smallBaseChange B S hS g hg).obj W) ≫
          (smallBaseChangeSpacesProjection B S hS g hg).app W := by
    rw [← smallBaseChangeComparisonIso_hom_projection B S hS (f ≫ g) hfg W,
      ← smallBaseChangeComparisonIso_hom_projection B S hS f hf
        ((smallBaseChange B S hS g hg).obj W),
      ← smallBaseChangeComparisonIso_hom_projection B S hS g hg W,
      ← Category.assoc, ← Over.comp_left, ← ObjectProperty.FullSubcategory.comp_hom,
      smallBaseChangeComp_comparison B S hS f g hf hg hfg W]
    simp only [ObjectProperty.FullSubcategory.comp_hom, Over.comp_left, Category.assoc]
    rw [spacesBaseChange_comp_projection B S hS f g ((comparisonFunctor B S hS Z).obj W),
      ← Category.assoc (((spacesBaseChange B S hS f).functor.map
        (smallBaseChangeComparisonIso B S hS g hg W).hom).hom.left), hnat, Category.assoc]
  exact yoneda.map_injective ((yoneda.map_comp _ _).trans
    ((congrArg (·.hom) main).trans (yoneda.map_comp _ _).symm))

/-- **The projection of an iterated base change factors through the base-changed morphism.** For
representable `f : X ⟶ Y` and `g : Y ⟶ Z` with `f ≫ g` representable and `W` an étale scheme chart
of `Z`, the projection `X ×_Y (Y ×_Z W) ⟶ Y ×_Z W` is the comparison `X ×_Y (Y ×_Z W) ⟶ X ×_Z W`
followed by the base change `m : X ×_Z W ⟶ Y ×_Z W` of `f`. -/
theorem smallBaseChangeComp_hom_app_left_comp (f : X ⟶ Y) (g : Y ⟶ Z)
    (hf : yoneda.relativelyRepresentable f.hom)
    (hg : yoneda.relativelyRepresentable g.hom)
    (hfg : yoneda.relativelyRepresentable (f ≫ g).hom) (W : SmallEtale B S hS Z.1)
    (m : hfg.pullback W.1.hom ⟶ hg.pullback W.1.hom)
    (hfst : yoneda.map m ≫ hg.fst W.1.hom = hfg.fst W.1.hom ≫ f.hom)
    (hsnd : m ≫ hg.snd W.1.hom = hfg.snd W.1.hom) :
    ((smallBaseChangeComp B S hS f g hf hg hfg).hom.app W).hom.left ≫ m =
      hf.snd ((smallBaseChange B S hS g hg).obj W).1.hom := by
  have hw : yoneda.map ((smallBaseChangeComp B S hS f g hf hg hfg).hom.app W).hom.left ≫
        hfg.fst W.1.hom =
      hf.fst ((smallBaseChange B S hS g hg).obj W).1.hom :=
    CostructuredArrow.w ((smallBaseChangeComp B S hS f g hf hg hfg).hom.app W).hom
  have hww : hf.fst ((smallBaseChange B S hS g hg).obj W).1.hom ≫ f.hom =
      yoneda.map (hf.snd ((smallBaseChange B S hS g hg).obj W).1.hom) ≫ hg.fst W.1.hom :=
    hf.w ((smallBaseChange B S hS g hg).obj W).1.hom
  refine hg.hom_ext ?_ ?_
  · refine (congrArg (· ≫ hg.fst W.1.hom) (yoneda.map_comp _ _)).trans ?_
    exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) hfst).trans
      ((reassoc_of% hw) _ |>.trans hww))
  · exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) hsnd).trans
      (smallBaseChangeComp_hom_app_snd B S hS f g hf hg hfg W))

/-! ### The direct-image map over a chart -/

/-- The formal step of `AlgebraicGeometry.Space.pushforwardRingMap_app_eq`: in a diagram in which
`ρ` is split by `ρ'`, the four identities `h₁`, …, `h₄` give the last one. -/
private theorem comp_eq_of_comp_chain {C : Type u} [Category.{v} C]
    {A A' A'' A₃ A₄ A₅ G H : C} (φ₁ : A ⟶ A') (φ₂ : A' ⟶ A'') (φ₃ : A'' ⟶ A₃) (ψ : A₃ ⟶ A₄)
    (ρ : A₄ ⟶ A₅) (ρ' : A₅ ⟶ A₄) (σ : A' ⟶ G) (τ : G ⟶ A₅) (ζ : A ⟶ H) (θ : H ⟶ G)
    (μ : H ⟶ A₄) (ν : H ⟶ A₅) (hr : ρ ≫ ρ' = 𝟙 A₄)
    (h₁ : φ₂ ≫ φ₃ ≫ ψ ≫ ρ = σ ≫ τ) (h₂ : φ₁ ≫ σ = ζ ≫ θ) (h₃ : θ ≫ τ = ν)
    (h₄ : μ ≫ ρ = ν) :
    (φ₁ ≫ φ₂ ≫ φ₃) ≫ ψ = ζ ≫ μ := by
  have : IsSplitMono ρ := .mk' ⟨ρ', hr⟩
  rw [← cancel_mono ρ]
  simp only [Category.assoc]
  rw [h₁, ← Category.assoc, h₂, Category.assoc, h₃, h₄]

/-- On functions, the comparison `Y ×_Z (Z ×_X V) ⟶ Y ×_X V` followed by the base change `m` of `f`
is the projection `Y ×_Z (Z ×_X V) ⟶ Z ×_X V`. -/
private theorem appTop_comp_map_smallBaseChangeComp (f : X ⟶ Y) (g : Y ⟶ Z)
    (hf : yoneda.relativelyRepresentable f.hom) (hg : yoneda.relativelyRepresentable g.hom)
    (hfg : yoneda.relativelyRepresentable (f ≫ g).hom) (V : SmallEtale B S hS Z.1)
    (m : hfg.pullback V.1.hom ⟶ hg.pullback V.1.hom)
    (hfst : yoneda.map m ≫ hg.fst V.1.hom = hfg.fst V.1.hom ≫ f.hom)
    (hsnd : m ≫ hg.snd V.1.hom = hfg.snd V.1.hom) :
    ((BigFppfOver.toScheme B S hS).map m).appTop ≫
        ((smallEtaleRingedTopos B S hS X).O).obj.map
          ((smallBaseChangeComp B S hS f g hf hg hfg).hom.app V).op =
      ((BigFppfOver.toScheme B S hS).map
        (hf.snd ((smallBaseChange B S hS g hg).obj V).1.hom)).appTop :=
  (Scheme.Hom.comp_appTop ((BigFppfOver.toScheme B S hS).map
      ((smallBaseChangeComp B S hS f g hf hg hfg).hom.app V).hom.left)
    ((BigFppfOver.toScheme B S hS).map m)).symm.trans <| congrArg Scheme.Hom.appTop <|
      ((BigFppfOver.toScheme B S hS).map_comp _ _).symm.trans <|
        congrArg (BigFppfOver.toScheme B S hS).map
          (smallBaseChangeComp_hom_app_left_comp B S hS f g hf hg hfg V m hfst hsnd)

/-- The comparison `Y ×_Z (Z ×_X V) ⟶ Y ×_X V` is invertible on functions. -/
private theorem map_smallBaseChangeComp_hom_inv (f : X ⟶ Y) (g : Y ⟶ Z)
    (hf : yoneda.relativelyRepresentable f.hom) (hg : yoneda.relativelyRepresentable g.hom)
    (hfg : yoneda.relativelyRepresentable (f ≫ g).hom) (V : SmallEtale B S hS Z.1) :
    ((smallEtaleRingedTopos B S hS X).O).obj.map
        ((smallBaseChangeComp B S hS f g hf hg hfg).hom.app V).op ≫
      ((smallEtaleRingedTopos B S hS X).O).obj.map
        ((smallBaseChangeComp B S hS f g hf hg hfg).inv.app V).op = 𝟙 _ := by
  rw [← Functor.map_comp, ← op_comp, Iso.inv_hom_id_app, op_id, CategoryTheory.Functor.map_id]

/-- The direct image along `g` of the structure map of `f`, over a chart `V`, is the structure map
of `f` over the base change of `V`. -/
private theorem map_fSharp_app_comp_representableRing (f : X ⟶ Y) (g : Y ⟶ Z)
    (hg : yoneda.relativelyRepresentable g.hom) (V : SmallEtale B S hS Z.1) :
    ((pushforwardCommRingFunctor (smallEtaleRingedToposHom B S hS g).toToposHom).map
          (smallEtaleRingedToposHom B S hS f).fSharp).hom.app (op V) ≫
        ((smallEtaleRingedToposHomRepresentableRingIso B S hS g hg).hom.app
          ((pushforwardCommRingFunctor (smallEtaleRingedToposHom B S hS f).toToposHom).obj
            (smallEtaleRingedTopos B S hS X).O)).hom.app (op V) =
      ((smallEtaleRingedToposHomRepresentableRingIso B S hS g hg).hom.app
          (smallEtaleRingedTopos B S hS Y).O).hom.app (op V) ≫
        ((smallEtaleRingedToposHom B S hS f).fSharp).hom.app
          (op ((smallBaseChange B S hS g hg).obj V)) :=
  congrArg (fun t ↦ t.hom.app (op V))
    ((smallEtaleRingedToposHomRepresentableRingIso B S hS g hg).hom.naturality
      (smallEtaleRingedToposHom B S hS f).fSharp)

/-- `AlgebraicGeometry.Space.pushforwardRingMap_app_eq` for the composite of `fl : Yl ⟶ Zl` and
`zh : Zl ⟶ Xx`, with the base change `m` of `fl` given by its universal property. -/
private theorem pushforwardRingMap_app_eq_aux {Xx Yl Zl : AlgebraicSpaces B S hS}
    (fl : Yl ⟶ Zl) (zh : Zl ⟶ Xx) (yh : Yl ⟶ Xx) (hw : fl ≫ zh = yh)
    (hY : yoneda.relativelyRepresentable yh.hom)
    (hZ : yoneda.relativelyRepresentable zh.hom)
    (V : SmallEtale B S hS Xx.1)
    (m : hY.pullback V.1.hom ⟶ hZ.pullback V.1.hom)
    (hfst : yoneda.map m ≫ hZ.fst V.1.hom = hY.fst V.1.hom ≫ fl.hom)
    (hsnd : m ≫ hZ.snd V.1.hom = hY.snd V.1.hom) :
    (pushforwardAlgebraSectionsIso B S hS (Over.mk zh) hZ V).inv ≫
        ((pushforwardCommRingFunctor
                (smallEtaleRingedToposHom B S hS zh).toToposHom).map
              (smallEtaleRingedToposHom B S hS fl).fSharp ≫
            (pushforwardCommRingCompIso (smallEtaleRingedToposHom B S hS fl).toToposHom
                (smallEtaleRingedToposHom B S hS zh).toToposHom
                (smallEtaleRingedTopos B S hS Yl).O).hom ≫
            (smallEtaleRingedToposHomCompRingIso B S hS fl zh).hom.app
              (smallEtaleRingedTopos B S hS Yl).O ≫
            eqToHom (congrArg
              (fun q : Yl ⟶ Xx ↦
                (pushforwardCommRingFunctor
                  (smallEtaleRingedToposHom B S hS q).toToposHom).obj
                    (smallEtaleRingedTopos B S hS Yl).O)
              hw)).hom.app (op V) ≫
        (pushforwardAlgebraSectionsIso B S hS (Over.mk yh) hY V).hom =
      ((BigFppfOver.toScheme B S hS).map m).appTop := by
  rcases hw with rfl
  have hfl : yoneda.relativelyRepresentable fl.hom :=
    relativelyRepresentable_of_comp B S hS Zl.2.diagonal_representable fl.hom zh.hom hY
  have hfinal :
      (((pushforwardCommRingFunctor (smallEtaleRingedToposHom B S hS zh).toToposHom).map
                (smallEtaleRingedToposHom B S hS fl).fSharp).hom.app (op V) ≫
            (pushforwardCommRingCompIso (smallEtaleRingedToposHom B S hS fl).toToposHom
                (smallEtaleRingedToposHom B S hS zh).toToposHom
                (smallEtaleRingedTopos B S hS Yl).O).hom.hom.app (op V) ≫
              ((smallEtaleRingedToposHomCompRingIso B S hS fl zh).hom.app
                (smallEtaleRingedTopos B S hS Yl).O).hom.app (op V)) ≫
          ((smallEtaleRingedToposHomRepresentableRingIso B S hS (fl ≫ zh) hY).hom.app
            (smallEtaleRingedTopos B S hS Yl).O).hom.app (op V) =
        ((smallEtaleRingedToposHomRepresentableRingIso B S hS zh hZ).hom.app
            (smallEtaleRingedTopos B S hS Zl).O).hom.app (op V) ≫
          ((BigFppfOver.toScheme B S hS).map m).appTop :=
    comp_eq_of_comp_chain _ _ _ _ _ _ _ _ _ _ _ _
      (map_smallBaseChangeComp_hom_inv B S hS fl zh hfl hZ hY V)
      (smallBaseChangeComp_smallEtaleRingedToposHom_compRingIso B S hS fl zh hfl hZ hY _ V)
      (map_fSharp_app_comp_representableRing B S hS fl zh hZ V)
      (fSharp_app_comp_pushforwardAlgebraSectionsIso B S hS (Over.mk fl) hfl _)
      (appTop_comp_map_smallBaseChangeComp B S hS fl zh hfl hZ hY V m hfst hsnd)
  simp only [eqToHom_refl]
  exact (Iso.inv_comp_eq _).mpr hfinal

/-- **The direct-image map of a morphism over `X` is over a chart the pullback of regular functions
along the base-changed morphism.** Let `f : Y ⟶ Z` be a morphism of algebraic spaces over `X` whose
two structure morphisms are representable, and let `V` be an étale scheme chart of `X`. Under the
identifications of the sections of the direct images over `V` with regular functions, the component
at `V` of the direct-image map is the map `Γ(Z ×_X V) ⟶ Γ(Y ×_X V)` induced by the base change of
`f`. -/
theorem pushforwardRingMap_app_eq {Xx : AlgebraicSpaces B S hS} {Yy Zz : Over Xx} (f : Yy ⟶ Zz)
    (hY : yoneda.relativelyRepresentable Yy.hom.hom)
    (hZ : yoneda.relativelyRepresentable Zz.hom.hom) (V : SmallEtale B S hS Xx.1) :
    (pushforwardAlgebraSectionsIso B S hS Zz hZ V).inv ≫
        (pushforwardRingMap B S hS f).hom.app (op V) ≫
        (pushforwardAlgebraSectionsIso B S hS Yy hY V).hom =
      ((BigFppfOver.toScheme B S hS).map (smallBaseChangeOverMap B S hS f hY hZ V)).appTop :=
  pushforwardRingMap_app_eq_aux B S hS f.left Zz.hom Yy.hom (Over.w f) hY hZ V
    (smallBaseChangeOverMap B S hS f hY hZ V)
    (yoneda_map_smallBaseChangeOverMap_fst B S hS f hY hZ V)
    (smallBaseChangeOverMap_snd B S hS f hY hZ V)

end AlgebraicGeometry.Space

end
