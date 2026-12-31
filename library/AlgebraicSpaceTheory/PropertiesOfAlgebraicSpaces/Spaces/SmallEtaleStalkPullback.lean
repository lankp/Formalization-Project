/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/SmallEtaleStalkPullback.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.Topology.Dimension.CatenaryOfDimensionFunction
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.GeometricPoints
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleBaseChange

/-!
# Geometric points of a base change of charts

## Main definitions

* `AlgebraicGeometry.Space.smallBaseChangeFiberMap`: the map from the lifts of a geometric point `z`
  of `Z` to `U ×_X Z` to the lifts of its image to `U`.

## Main results

* `AlgebraicGeometry.Space.smallBaseChangeFiberMap_bijective`: the lifts of `z` to `U ×_X Z` are the
  lifts of its image to `U`.

## References

* [Stacks Project, Tag 03G2](https://stacks.math.columbia.edu/tag/03G2)
* [Stacks Project, Tag 04K2](https://stacks.math.columbia.edu/tag/04K2)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    {Z X : AlgebraicSpaces B S hS}

/-- The map from the lifts of a geometric point `z` of `Z` to `U ×_X Z` to the lifts of its image to
`U`. -/
def smallBaseChangeFiberMap (i : Z ⟶ X) (hi : yoneda.relativelyRepresentable i.hom)
    (z : GeometricPoint B S hS Z.1) :
    smallBaseChange B S hS i hi ⋙ geometricFiber B S hS Z.1 z ⟶
      geometricFiber B S hS X.1 (geometricPointMap i.hom z) where
  app U := TypeCat.ofHom fun p ↦ ⟨p.1 ≫ hi.snd U.1.hom, by
    have hw : U.1.hom.app (Opposite.op z.val.siteObject) (p.1 ≫ hi.snd U.1.hom) =
        i.hom.app (Opposite.op z.val.siteObject)
          ((hi.fst U.1.hom).app (Opposite.op z.val.siteObject) p.1) :=
      (congrArg (fun α : yoneda.obj (hi.pullback U.1.hom) ⟶ X.1 ↦
        α.app (Opposite.op z.val.siteObject) p.1) (hi.w U.1.hom)).symm
    have hp : (hi.fst U.1.hom).app (Opposite.op z.val.siteObject) p.1 = z.val.value := p.2
    change U.1.hom.app (Opposite.op z.val.siteObject) (p.1 ≫ hi.snd U.1.hom) =
      i.hom.app (Opposite.op z.val.siteObject) z.val.value
    rw [hw, hp]⟩
  naturality {U V} f := by
    ext p
    refine Subtype.ext ?_
    obtain ⟨p, hp⟩ := p
    dsimp only
    have h₁ : (p ≫ ((smallBaseChange B S hS i hi).map f).hom.left) ≫ hi.snd V.1.hom =
        p ≫ (((smallBaseChange B S hS i hi).map f).hom.left ≫ hi.snd V.1.hom) :=
      Category.assoc _ _ _
    have h₂ : (p ≫ hi.snd U.1.hom) ≫ f.hom.left =
        p ≫ (hi.snd U.1.hom ≫ f.hom.left) := Category.assoc _ _ _
    change (p ≫ ((smallBaseChange B S hS i hi).map f).hom.left) ≫ hi.snd V.1.hom =
      (p ≫ hi.snd U.1.hom) ≫ f.hom.left
    exact h₁.trans ((congrArg (p ≫ ·) (smallBaseChange_map_snd B S hS i hi f)).trans h₂.symm)

/-- The element of `yoneda.map p ≫ f` is `f(p)`. -/
private theorem yonedaEquiv_yoneda_map_comp {C : Type*} [Category C] {F : Cᵒᵖ ⥤ Type _}
    {X Y : C} (p : X ⟶ Y) (f : yoneda.obj Y ⟶ F) :
    yonedaEquiv (yoneda.map p ≫ f) = f.app (Opposite.op X) p := by
  rw [yonedaEquiv_comp, yonedaEquiv_yoneda_map]

/-- The lifts of `z` to `U ×_X Z` are the lifts of its image to `U`. -/
theorem smallBaseChangeFiberMap_bijective (i : Z ⟶ X)
    (hi : yoneda.relativelyRepresentable i.hom) (z : GeometricPoint B S hS Z.1)
    (U : SmallEtale B S hS X.1) :
    Function.Bijective ((smallBaseChangeFiberMap B S hS i hi z).app U) := by
  refine ⟨?_, ?_⟩
  · rintro ⟨p, hp⟩ ⟨p', hp'⟩ h
    refine Subtype.ext (hi.hom_ext (yonedaEquiv.injective ?_) (congrArg Subtype.val h))
    change yonedaEquiv (yoneda.map p ≫ hi.fst U.1.hom) =
      yonedaEquiv (yoneda.map p' ≫ hi.fst U.1.hom)
    exact (yonedaEquiv_yoneda_map_comp p _).trans
      (hp.trans (hp'.symm.trans (yonedaEquiv_yoneda_map_comp p' _).symm))
  · rintro ⟨q, hq⟩
    have hw : (yonedaEquiv.symm z.val.value) ≫ i.hom = yoneda.map q ≫ U.1.hom :=
      yonedaEquiv.injective
        (((yonedaEquiv_comp _ _).trans
            (congrArg (i.hom.app _) (yonedaEquiv.apply_symm_apply _))).trans
          (hq.symm.trans (yonedaEquiv_yoneda_map_comp q _).symm))
    refine ⟨⟨hi.lift (yonedaEquiv.symm z.val.value) q hw, ?_⟩, Subtype.ext ?_⟩
    · exact (yonedaEquiv_yoneda_map_comp _ _).symm.trans
        ((congrArg yonedaEquiv (hi.lift_fst _ q hw)).trans (yonedaEquiv.apply_symm_apply _))
    · exact hi.lift_snd _ _ _

end AlgebraicGeometry.Space

end
