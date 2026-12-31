/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Groupoids/FiniteFlatAffine/CoproductDecomposition.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.AlgebraicGeometry.Limits
public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import Mathlib.Combinatorics.Quiver.ReflQuiver

/-!
# Global functions on a disjoint union of two schemes

Global functions on a scheme that is the coproduct of two others are the product of the global
functions on the two pieces.

## Main results

* `AlgebraicGeometry.bijective_prod_appTop`: global functions on a scheme presented as the
  disjoint union of two others are the product of the global functions on the two pieces.

## References

* [Stacks Project, Tag 03BK](https://stacks.math.columbia.edu/tag/03BK)
* [Stacks Project, Tag 0DT9](https://stacks.math.columbia.edu/tag/0DT9)
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

noncomputable section

universe u

namespace AlgebraicGeometry

/-! ### Global functions on a disjoint union of two schemes -/

private theorem isIso_appTop {X Z : Scheme.{u}} (f : X ⟶ Z) [IsIso f] : IsIso f.appTop :=
  ⟨(inv f).appTop,
    by rw [← Scheme.Hom.comp_appTop, IsIso.inv_hom_id, Scheme.Hom.id_appTop],
    by rw [← Scheme.Hom.comp_appTop, IsIso.hom_inv_id, Scheme.Hom.id_appTop]⟩

/-- The global functions on a binary coproduct of schemes, with the two pullback maps, are a
product of the global functions on the two summands. -/
private def coprodSectionsFanIsLimit (X Y : Scheme.{u}) :
    IsLimit (BinaryFan.mk ((coprod.inl : X ⟶ X ⨿ Y).appTop)
      ((coprod.inr : Y ⟶ X ⨿ Y).appTop)) :=
  IsLimit.ofIsoLimit (limit.isLimit (pair Γ(X, ⊤) Γ(Y, ⊤)))
    (Cone.ext (Scheme.coprodPresheafObjIso (X := X) (Y := Y) ⊤).symm (by
      rintro ⟨⟨⟩⟩
      · exact ((Iso.inv_comp_eq _).2 (Scheme.coprodPresheafObjIso_hom_fst ⊤).symm).symm
      · exact ((Iso.inv_comp_eq _).2 (Scheme.coprodPresheafObjIso_hom_snd ⊤).symm).symm))

private theorem bijective_coprodSectionsProd (X Y : Scheme.{u}) :
    Function.Bijective (RingHom.prod (coprod.inl : X ⟶ X ⨿ Y).appTop.hom
      (coprod.inr : Y ⟶ X ⨿ Y).appTop.hom) := by
  have h1 := (coprodSectionsFanIsLimit X Y).conePointUniqueUpToIso_hom_comp
    (CommRingCat.prodFanIsLimit Γ(X, ⊤) Γ(Y, ⊤)) ⟨WalkingPair.left⟩
  have h2 := (coprodSectionsFanIsLimit X Y).conePointUniqueUpToIso_hom_comp
    (CommRingCat.prodFanIsLimit Γ(X, ⊤) Γ(Y, ⊤)) ⟨WalkingPair.right⟩
  have key : RingHom.prod (coprod.inl : X ⟶ X ⨿ Y).appTop.hom
      (coprod.inr : Y ⟶ X ⨿ Y).appTop.hom =
      ((coprodSectionsFanIsLimit X Y).conePointUniqueUpToIso
        (CommRingCat.prodFanIsLimit Γ(X, ⊤) Γ(Y, ⊤))).hom.hom := by
    ext a
    · exact (ConcreteCategory.congr_hom h1 a).symm
    · exact (ConcreteCategory.congr_hom h2 a).symm
  rw [key]
  exact ConcreteCategory.bijective_of_isIso _

/-- If the morphism out of the binary coproduct of two schemes over a third is an isomorphism,
then the global functions on the target are the product of the global functions on the two
pieces, by pullback along the two morphisms. -/
theorem bijective_prod_appTop {X Y Z : Scheme.{u}} (f : X ⟶ Z) (g : Y ⟶ Z)
    [IsIso (coprod.desc f g)] :
    Function.Bijective (RingHom.prod f.appTop.hom g.appTop.hom) := by
  have hf : f.appTop = (coprod.desc f g).appTop ≫ (coprod.inl : X ⟶ X ⨿ Y).appTop := by
    rw [← Scheme.Hom.comp_appTop, coprod.inl_desc]
  have hg : g.appTop = (coprod.desc f g).appTop ≫ (coprod.inr : Y ⟶ X ⨿ Y).appTop := by
    rw [← Scheme.Hom.comp_appTop, coprod.inr_desc]
  have key : RingHom.prod f.appTop.hom g.appTop.hom =
      (RingHom.prod (coprod.inl : X ⟶ X ⨿ Y).appTop.hom
        (coprod.inr : Y ⟶ X ⨿ Y).appTop.hom).comp (coprod.desc f g).appTop.hom := by
    ext a
    · exact congrArg (fun k : Γ(Z, ⊤) ⟶ Γ(X, ⊤) ↦ k.hom a) hf
    · exact congrArg (fun k : Γ(Z, ⊤) ⟶ Γ(Y, ⊤) ↦ k.hom a) hg
  rw [key, RingHom.coe_comp]
  have := isIso_appTop (coprod.desc f g)
  exact (bijective_coprodSectionsProd X Y).comp (ConcreteCategory.bijective_of_isIso _)

end AlgebraicGeometry

end

end
