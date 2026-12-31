/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/Localization/RelocalizeCostructuredArrow.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Preliminaries.SitesAndSheaves.Localization.RelocalizeRepresentable
public import Preliminaries.SitesAndSheaves.Localization.RelocalizeRestrict

/-!
# Morphisms from representable presheaves to an extension

Let `f : V ⟶ U` be a morphism of a category `C`, `G` a presheaf of sets on `C/V` and `Λ G` its
extension to `C/U`. A chart of a presheaf is a morphism to it from a representable presheaf. The
categories of charts of `G` and of `Λ G` are equivalent, and the equivalence does not change the
underlying objects of `C`.

## Main definitions

* `CategoryTheory.OverShriek.relocalizeChart`, `CategoryTheory.OverShriek.relocalizeChartInv`: the
  functors between the categories of charts.
* `CategoryTheory.OverShriek.relocalizeChartEquivalence`: they are an equivalence.

## Main results

* `CategoryTheory.OverShriek.relocalizeChart_hom`: the chart of `Λ G` of a chart `x : h_W ⟶ G` is
  the isomorphism `h_{W → U} ≅ Λ h_W` followed by `Λ x`.
-/

@[expose] public section

open CategoryTheory Opposite

universe v u

namespace CategoryTheory.OverShriek

variable {C : Type u} [Category.{v} C] {U V : C} (f : V ⟶ U) (G : (Over V)ᵒᵖ ⥤ Type v)

/-- If sections `t` and `t'` of `G` give the same section of the coproduct presheaf, then `t'` is
the restriction of `t` along a morphism over the identity. -/
lemma map_eq_of_sigmaMk_eq {W : C} {ψ ψ' : W ⟶ V} {t : G.obj (op (Over.mk ψ))}
    {t' : G.obj (op (Over.mk ψ'))}
    (h : (⟨ψ, t⟩ : Σ χ : W ⟶ V, G.obj (op (Over.mk χ))) = ⟨ψ', t'⟩)
    (e : Over.mk ψ' ⟶ Over.mk ψ) (he : e.left = 𝟙 W) : G.map e.op t = t' := by
  obtain ⟨rfl, h'⟩ := Sigma.mk.inj_iff.mp h
  obtain rfl : e = 𝟙 _ := Over.OverMorphism.ext he
  rw [op_id, G.map_id]
  exact eq_of_heq h'

/-- The restriction of a section along an endomorphism over the identity is the section. -/
lemma map_eq_self {W : C} {ψ : W ⟶ V} (e : Over.mk ψ ⟶ Over.mk ψ) (he : e.left = 𝟙 W)
    (t : G.obj (op (Over.mk ψ))) : G.map e.op t = t := by
  obtain rfl : e = 𝟙 _ := Over.OverMorphism.ext he
  exact G.map_id_apply _ t

/-- The section of `Λ G` over `W → V → U` of a chart `h_W ⟶ G`. -/
def relocalizeChartSection (A : CostructuredArrow yoneda G) :
    ((relocalizePresheafFunctor f).obj G).obj (op ((Over.map f).obj A.left)) :=
  relocalizeMk f G (W := op ((Over.map f).obj A.left)) A.left.hom (yonedaEquiv A.hom) rfl

/-- The section of a chart is the restriction of the section of the target of a morphism of charts.
-/
private theorem yonedaEquiv_hom_eq_map {F : (Over V)ᵒᵖ ⥤ Type v}
    {A B : CostructuredArrow yoneda F} (k : A ⟶ B) :
    yonedaEquiv A.hom = F.map k.left.op (yonedaEquiv B.hom) := by
  rw [yonedaEquiv_naturality, CostructuredArrow.w k]

/-- A morphism of charts of `G` gives a morphism of charts of `Λ G`. -/
lemma relocalizeChart_w {A B : CostructuredArrow yoneda G} (k : A ⟶ B) :
    yoneda.map ((Over.map f).map k.left) ≫ yonedaEquiv.symm (relocalizeChartSection f G B) =
      yonedaEquiv.symm (relocalizeChartSection f G A) := by
  rw [yonedaEquiv_symm_naturality_left]
  congr 1
  refine Subtype.ext ?_
  have hA := yonedaEquiv_hom_eq_map k
  change (⟨k.left.left ≫ B.left.hom, G.map (Over.homMk k.left.left rfl :
      Over.mk (k.left.left ≫ B.left.hom) ⟶ Over.mk B.left.hom).op (yonedaEquiv B.hom)⟩ :
      Σ χ : A.left.left ⟶ V, G.obj (op (Over.mk χ))) = ⟨A.left.hom, yonedaEquiv A.hom⟩
  rw [hA]
  exact sigmaMk_eq G (yonedaEquiv B.hom) _ k.left rfl

/-- The functor from the charts of `G` to the charts of `Λ G`. -/
@[simps]
def relocalizeChart :
    CostructuredArrow yoneda G ⥤
      CostructuredArrow yoneda ((relocalizePresheafFunctor f).obj G) where
  obj A := CostructuredArrow.mk (yonedaEquiv.symm (relocalizeChartSection f G A))
  map {A B} k := CostructuredArrow.homMk ((Over.map f).map k.left) (relocalizeChart_w f G k)
  map_id _ := CostructuredArrow.hom_ext _ _ (Over.OverMorphism.ext (by simp))
  map_comp _ _ := CostructuredArrow.hom_ext _ _ (Over.OverMorphism.ext (by simp))

/-- The morphism to `V` of a chart of `Λ G`. It is an abbreviation, so that lemmas on the section of
the chart apply to it. -/
abbrev chartFactor (A : CostructuredArrow yoneda ((relocalizePresheafFunctor f).obj G)) :
    A.left.left ⟶ V :=
  (yonedaEquiv A.hom).1.1

/-- The section of `G` of a chart of `Λ G`. It is an abbreviation, so that lemmas on the section of
the chart apply to it. -/
abbrev chartSection (A : CostructuredArrow yoneda ((relocalizePresheafFunctor f).obj G)) :
    G.obj (op (Over.mk (chartFactor f G A))) :=
  (yonedaEquiv A.hom).1.2

/-- The section of a chart of `Λ G` is the restriction of the section of the target of a morphism of
charts. -/
lemma yonedaEquiv_hom_of_hom {A B : CostructuredArrow yoneda ((relocalizePresheafFunctor f).obj G)}
    (k : A ⟶ B) :
    yonedaEquiv A.hom =
      ((relocalizePresheafFunctor f).obj G).map k.left.op (yonedaEquiv B.hom) :=
  yonedaEquiv_hom_eq_map k

/-- A morphism of charts of `Λ G` is compatible with the morphisms to `V`. -/
lemma chartFactor_comp {A B : CostructuredArrow yoneda ((relocalizePresheafFunctor f).obj G)}
    (k : A ⟶ B) : k.left.left ≫ chartFactor f G B = chartFactor f G A :=
  (congrArg (fun x ↦ x.1.1) (yonedaEquiv_hom_of_hom f G k)).symm

/-- A morphism of charts of `Λ G` is compatible with the sections of `G`. -/
lemma chartSection_map {A B : CostructuredArrow yoneda ((relocalizePresheafFunctor f).obj G)}
    (k : A ⟶ B) :
    G.map (Over.homMk k.left.left (chartFactor_comp f G k) :
        Over.mk (chartFactor f G A) ⟶ Over.mk (chartFactor f G B)).op (chartSection f G B) =
      chartSection f G A := by
  have h := congrArg Subtype.val (yonedaEquiv_hom_of_hom f G k)
  change (⟨chartFactor f G A, chartSection f G A⟩ :
      Σ χ : A.left.left ⟶ V, G.obj (op (Over.mk χ))) =
    ⟨k.left.left ≫ chartFactor f G B, G.map (Over.homMk k.left.left rfl :
      Over.mk (k.left.left ≫ chartFactor f G B) ⟶ Over.mk (chartFactor f G B)).op
        (chartSection f G B)⟩ at h
  have h' := map_eq_of_sigmaMk_eq G h.symm
    (Over.homMk (𝟙 _) (by simpa using chartFactor_comp f G k)) rfl
  rw [map_op_comp] at h'
  rw [← h']
  exact congrArg (fun e : Over.mk (chartFactor f G A) ⟶ Over.mk (chartFactor f G B) ↦
    G.map e.op (chartSection f G B)) (Over.OverMorphism.ext (Category.id_comp _).symm)

/-- The functor from the charts of `Λ G` to the charts of `G`. -/
@[simps]
def relocalizeChartInv :
    CostructuredArrow yoneda ((relocalizePresheafFunctor f).obj G) ⥤
      CostructuredArrow yoneda G where
  obj A := CostructuredArrow.mk (yonedaEquiv.symm (chartSection f G A))
  map {A B} k := CostructuredArrow.homMk (Over.homMk k.left.left (chartFactor_comp f G k)) (by
    change yoneda.map _ ≫ yonedaEquiv.symm _ = yonedaEquiv.symm _
    rw [yonedaEquiv_symm_naturality_left]
    exact congrArg yonedaEquiv.symm (chartSection_map f G k))
  map_id _ := CostructuredArrow.hom_ext _ _ (Over.OverMorphism.ext (by simp))
  map_comp _ _ := CostructuredArrow.hom_ext _ _ (Over.OverMorphism.ext (by simp))

/-- The unit of the equivalence of the categories of charts. -/
def relocalizeChartUnitIso :
    𝟭 (CostructuredArrow yoneda G) ≅ relocalizeChart f G ⋙ relocalizeChartInv f G :=
  NatIso.ofComponents (fun A ↦ CostructuredArrow.isoMk
    (Over.isoMk (Iso.refl _) (by
      change 𝟙 _ ≫ (𝟙 _ ≫ A.left.hom) = _
      simp)) (by
      refine yonedaEquiv.injective ?_
      exact (map_op_comp G _ _ _).trans
        (map_eq_self G _ ((Category.comp_id _).trans (Category.comp_id _)) _)))
    (by
      intro X Y k
      exact CostructuredArrow.hom_ext _ _ (Over.OverMorphism.ext
        ((Category.comp_id _).trans (Category.id_comp _).symm)))

/-- The counit of the equivalence of the categories of charts. -/
def relocalizeChartCounitIso :
    relocalizeChartInv f G ⋙ relocalizeChart f G ≅
      𝟭 (CostructuredArrow yoneda ((relocalizePresheafFunctor f).obj G)) :=
  NatIso.ofComponents (fun A ↦ CostructuredArrow.isoMk
    (Over.isoMk (Iso.refl _) (by
      change 𝟙 _ ≫ A.left.hom = chartFactor f G A ≫ f
      rw [Category.id_comp]
      exact (yonedaEquiv A.hom).2.symm)) (by
      refine yonedaEquiv.injective ?_
      refine (yonedaEquiv_naturality _ _).symm.trans ?_
      have h1 : yonedaEquiv ((relocalizeChart f G).obj ((relocalizeChartInv f G).obj A)).hom =
          relocalizeChartSection f G ((relocalizeChartInv f G).obj A) :=
        Equiv.apply_symm_apply _ _
      have h2 : yonedaEquiv ((relocalizeChartInv f G).obj A).hom = chartSection f G A :=
        Equiv.apply_symm_apply _ _
      refine Eq.trans ?_ h1.symm
      refine Subtype.ext ?_
      refine (sigmaMk_eq_self G _ _ rfl).trans ?_
      change _ = (⟨chartFactor f G A, yonedaEquiv ((relocalizeChartInv f G).obj A).hom⟩ :
        Σ χ : A.left.left ⟶ V, G.obj (op (Over.mk χ)))
      exact congrArg (Sigma.mk _) h2.symm))
    (by
      intro X Y k
      exact CostructuredArrow.hom_ext _ _ (Over.OverMorphism.ext
        ((Category.comp_id _).trans (Category.id_comp _).symm)))

/-- The categories of charts of `G` and of `Λ G` are equivalent. -/
def relocalizeChartEquivalence :
    CostructuredArrow yoneda G ≌ CostructuredArrow yoneda ((relocalizePresheafFunctor f).obj G)
    where
  functor := relocalizeChart f G
  inverse := relocalizeChartInv f G
  unitIso := relocalizeChartUnitIso f G
  counitIso := relocalizeChartCounitIso f G
  functor_unitIso_comp _ :=
    CostructuredArrow.hom_ext _ _ (Over.OverMorphism.ext (Category.comp_id _))

/-- The chart of `Λ G` of a chart `x : h_W ⟶ G` is the isomorphism `h_{W → U} ≅ Λ h_W` followed by
`Λ x`. -/
lemma relocalizeChart_hom (A : CostructuredArrow yoneda G) :
    yonedaEquiv.symm (relocalizeChartSection f G A) =
      relocalizeYonedaFactorHom f (W := (Over.map f).obj A.left) (ψ := A.left.hom) rfl ≫
        (relocalizePresheafFunctor f).map A.hom := by
  refine yonedaEquiv.injective ?_
  rw [Equiv.apply_symm_apply, yonedaEquiv_comp]
  have h : yonedaEquiv (relocalizeYonedaFactorHom f (W := (Over.map f).obj A.left)
      (ψ := A.left.hom) rfl) = ⟨⟨A.left.hom, 𝟙 (Over.mk A.left.hom)⟩, rfl⟩ :=
    yonedaEquiv.apply_symm_apply _
  exact (congrArg (((relocalizePresheafFunctor f).map A.hom).app
    (op ((Over.map f).obj A.left))) h).symm

end CategoryTheory.OverShriek
