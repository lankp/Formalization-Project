/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Limits/SmallApproximationOverBase.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import AlgebraicSpaceTheory.AlgebraicSpaces.Size.BigFppfSite
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.EtaleChartSmallerBase
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.FieldExtensionDescent.StructureMorphismBaseChange
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.SmallerBaseEquivalence
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.OpenSubobject
public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.FinitePresentationLimit
public import AlgebraicSpaceTheory.MoreOnMorphismsOfSpaces.CoproductSummands
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Affine
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.FinitePresentationArrowIso
public import SchemeTheory.TopologiesOnSchemes.Fppf.Sheafification

/-!
# Affine morphisms after extension of the base

Let `W ⟶ S` be a morphism of the site. A morphism of presheaves over `W` is affine if its
lower-shriek extension to presheaves over `S` is affine.

## Main results

* `AlgebraicGeometry.Space.isAffineHom_of_isAffineHom_relocalizeMap`: a morphism of presheaves over
  `W` is affine if its lower-shriek extension along `W ⟶ S` ([Stacks Project, Tag 03I5] (2)) is
  affine.

## References

* [Stacks Project, Tag 04SG](https://stacks.math.columbia.edu/tag/04SG)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite

universe u

namespace AlgebraicGeometry

variable (B : BigFppfSite.{u}) (W S : Scheme.{u}) (hW : B.Contains W) (hS : B.Contains S)
  (h : B.obj hW ⟶ B.obj hS)

/-- Let `V'` be a scheme over `S` with a factorization `ψ` of its structure morphism through `W`.
If a square of charts of the extensions of `F` and `G` along `W ⟶ S` commutes, then `ψ` is the
structure morphism induced by `V' ⟶ Z`. -/
private theorem eq_left_comp_hom_of_comp_relocalizeChart_eq {F G : (BigFppfOver B W hW)ᵒᵖ ⥤ Type u}
    (f : F ⟶ G) {Z : BigFppfOver B W hW} (g : yoneda.obj Z ⟶ G) {V' : BigFppfOver B S hS}
    (q : V' ⟶ (Over.map h).obj Z) {ψ : V'.left ⟶ B.obj hW} (hψ : ψ ≫ h = V'.hom)
    (σ : yoneda.obj (Over.mk ψ) ⟶ F)
    (hsq : (yoneda.map (relocalizeBaseHom B W S hW hS h hψ) ≫ relocalizeChart B W S hW hS h σ) ≫
      (OverShriek.relocalizePresheafFunctor h).map f =
        yoneda.map q ≫ relocalizeChart B W S hW hS h g) : ψ = q.left ≫ Z.hom := by
  have key : yoneda.map (relocalizeBaseHom B W S hW hS h hψ ≫
        relocalizeOverHom B W S hW hS h (Over.mk ψ)) =
      yoneda.map (q ≫ relocalizeOverHom B W S hW hS h Z) := by
    rw [yoneda.map_comp, yoneda.map_comp, ← relocalizeChart_comp_relocalizeToYoneda B W S hW hS h σ,
      ← relocalizeChart_comp_relocalizeToYoneda B W S hW hS h g, ← Category.assoc (yoneda.map q),
      ← hsq]
    simp only [Category.assoc, relocalizeToYoneda_naturality]
  simpa [relocalizeBaseHom, relocalizeOverHom] using
    congrArg Over.Hom.left (yoneda.map_injective key)

/-- A square of charts over `W` is cartesian if its extension along `W ⟶ S` is. -/
private theorem isPullback_of_isPullback_relocalizePresheafFunctor_map
  {F G : (BigFppfOver B W hW)ᵒᵖ ⥤ Type u}
    (f : F ⟶ G) {V Z : BigFppfOver B W hW} (σ : yoneda.obj V ⟶ F) (r : V ⟶ Z)
    (g : yoneda.obj Z ⟶ G) {V' : BigFppfOver B S hS} (ι : V' ⟶ (Over.map h).obj V) [IsIso ι]
    (hpb : IsPullback (yoneda.map ι ≫ relocalizeChart B W S hW hS h σ)
      (yoneda.map (ι ≫ (Over.map h).map r)) ((OverShriek.relocalizePresheafFunctor h).map f)
      (relocalizeChart B W S hW hS h g)) : IsPullback σ (yoneda.map r) f g := by
  let L := OverShriek.relocalizePresheafFunctor h
  have _ : ReflectsLimitsOfShape WalkingCospan L :=
    reflectsLimitsOfShape_of_reflectsIsomorphisms
  have _ : L.Faithful := relocalizePresheaf_faithful h
  let ρV := relocalizedYonedaIso B (B.obj hW) (B.obj hS) h V
  let ρZ := relocalizedYonedaIso B (B.obj hW) (B.obj hS) h Z
  have hnat : ρV.inv ≫ L.map (yoneda.map r) = yoneda.map ((Over.map h).map r) ≫ ρZ.inv := by
    rw [Iso.inv_comp_eq, ← Category.assoc, Iso.eq_comp_inv]
    exact relocalizedYonedaIso_naturality B (B.obj hW) (B.obj hS) h r
  have hL : IsPullback (L.map σ) (L.map (yoneda.map r)) (L.map f) (L.map g) := by
    refine hpb.of_iso (yoneda.mapIso (asIso ι) ≪≫ ρV.symm) (Iso.refl _) ρZ.symm (Iso.refl _)
      ((Category.comp_id _).trans (Category.assoc _ _ _).symm) ?_
      ((Category.comp_id _).trans (Category.id_comp _).symm)
      (Category.comp_id (relocalizeChart B W S hW hS h g))
    refine Eq.trans ?_ (Category.assoc _ _ _).symm
    exact (congrArg (· ≫ ρZ.inv) (yoneda.map_comp _ _)).trans
      ((Category.assoc _ _ _).trans (congrArg (yoneda.map ι ≫ ·) hnat.symm))
  refine IsPullback.of_map L (L.map_injective ?_) hL
  rw [L.map_comp, L.map_comp]
  exact hL.w

/-- A morphism of presheaves over `W` is affine if its lower-shriek extension along `W ⟶ S` ([Stacks
Project, Tag 03I5] (2)) is affine. -/
theorem Space.isAffineHom_of_isAffineHom_relocalizeMap {F G : (BigFppfOver B W hW)ᵒᵖ ⥤ Type u}
    (f : F ⟶ G)
    (hf : Space.IsAffineHom B S hS ((OverShriek.relocalizePresheafFunctor h).map f)) :
    Space.IsAffineHom B W hW f := by
  intro Z g
  let Zi := (BigAffineFppf.inclusion B W hW).obj Z
  obtain ⟨W', p', q', hpb⟩ := hf ⟨(Over.map h).obj Zi, Z.property⟩
    (relocalizeChart B W S hW hS h g)
  obtain ⟨ψ, hψ, σ, rfl⟩ := exists_relocalizeChart B W S hW hS h _ p'
  obtain rfl := eq_left_comp_hom_of_comp_relocalizeChart_eq B W S hW hS h f (Z := Zi) g q' hψ σ
    hpb.w
  let V : BigFppfOver B W hW := Over.mk (q'.left ≫ Zi.hom)
  let r : V ⟶ Zi := Over.homMk q'.left rfl
  have hr : relocalizeBaseHom B W S hW hS h hψ ≫ (Over.map h).map r = q' :=
    Over.OverMorphism.ext (Category.id_comp q'.left)
  exact ⟨⟨V, W'.property⟩, σ, r, isPullback_of_isPullback_relocalizePresheafFunctor_map B W S hW hS
    h f σ r g
    (relocalizeBaseHom B W S hW hS h hψ) (hr.symm ▸ hpb)⟩

end AlgebraicGeometry

end
