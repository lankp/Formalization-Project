/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Limits.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs.
-/
module

public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.Category

/-!
# Products and fibre products in the category of algebraic spaces

The algebraic spaces over a scheme `S` are closed under isomorphisms, fibre products and binary
products of presheaves.  So the category of algebraic spaces over `S` has binary products, and so
has the category of algebraic spaces over a fixed algebraic space.

## Main definitions

* `AlgebraicGeometry.Space.algebraicSpaceProperty`: the property of presheaves of being an
  algebraic space.
* `AlgebraicGeometry.AlgebraicSpaces.product`: the product of two algebraic spaces.

## Main results

* `AlgebraicGeometry.isAlgebraicSpace_prod`: the presheaf product of two algebraic spaces is one.
* `AlgebraicGeometry.AlgebraicSpaces.isLimitBinaryFanProduct`: it is a product in the category of
  algebraic spaces.

## References

* [Stacks Project, Tag 02X0](https://stacks.math.columbia.edu/tag/02X0)
* [Stacks Project, Tag 043C](https://stacks.math.columbia.edu/tag/043C)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- The property of presheaves on the big fppf site of `S` of being an algebraic space over `S`. -/
abbrev algebraicSpaceProperty : ObjectProperty ((BigFppfOver B S hS)ᵒᵖ ⥤ Type u) :=
  fun F ↦ IsAlgebraicSpace B S hS F

/-- A presheaf isomorphic to an algebraic space is an algebraic space. -/
instance algebraicSpaceProperty_isClosedUnderIsomorphisms :
    (algebraicSpaceProperty B S hS).IsClosedUnderIsomorphisms :=
  ⟨fun e h ↦ isAlgebraicSpace_of_iso B S hS e.symm h⟩

/-- Fibre products of algebraic spaces in presheaves are algebraic spaces. -/
instance algebraicSpaceProperty_isClosedUnderLimitsOfShape_walkingCospan :
    (algebraicSpaceProperty B S hS).IsClosedUnderLimitsOfShape WalkingCospan := by
  refine ObjectProperty.IsClosedUnderLimitsOfShape.mk' ?_
  rintro _ ⟨F, hF⟩
  refine (algebraicSpaceProperty B S hS).prop_of_iso
    (HasLimit.isoOfNatIso (diagramIsoCospan F)).symm ?_
  simpa using isAlgebraicSpace_pullback B S hS
    (F.map WalkingCospan.Hom.inl) (F.map WalkingCospan.Hom.inr)
    (hF WalkingCospan.left) (hF WalkingCospan.right) (hF WalkingCospan.one)

/-- The category of algebraic spaces over an algebraic space `Z` has binary products, the fibre
products over `Z`. -/
@[stacks 043C "products over a base algebraic space"]
noncomputable instance hasBinaryProducts_over_algebraicSpace
    (Z : AlgebraicSpaces B S hS) : HasBinaryProducts (Over Z) :=
  Over.ConstructProducts.over_binaryProduct_of_pullback

end AlgebraicGeometry.Space

namespace AlgebraicGeometry

/-! ### Products of algebraic spaces -/

/-- **Part of [Stacks, Tag 02X0].** The presheaf product of two algebraic spaces over `S` is an
algebraic space over `S`. -/
@[stacks 02X0 "the product is an algebraic space"]
theorem isAlgebraicSpace_prod (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    {F G : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    (hF : IsAlgebraicSpace B S hS F) (hG : IsAlgebraicSpace B S hS G) :
    IsAlgebraicSpace B S hS (F ⨯ G) := by
  have hT : IsTerminal (yoneda.obj (Over.mk (𝟙 (B.obj hS)) : BigFppfOver B S hS)) :=
    Over.mkIdTerminal.isTerminalObj yoneda _
  have : IsIso (diag (yoneda.obj (Over.mk (𝟙 (B.obj hS)) : BigFppfOver B S hS))) :=
    ⟨prod.fst, by simp, prod.hom_ext (hT.hom_ext _ _) (hT.hom_ext _ _)⟩
  exact isAlgebraicSpace_of_isPullback hF hG (BigFppfOver.isSheaf_yoneda_obj B S hS _)
    (Functor.relativelyRepresentable.of_isIso _ _) (IsPullback.of_is_product (prodIsProd F G) hT)

namespace AlgebraicSpaces

/-- The product of two algebraic spaces over `S`, formed in presheaves. -/
noncomputable def product (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    (F G : AlgebraicSpaces B S hS) : AlgebraicSpaces B S hS :=
  ⟨F.obj ⨯ G.obj, isAlgebraicSpace_prod B S hS F.property G.property⟩

/-- **Part of [Stacks, Tag 02X0].** The presheaf product of two algebraic spaces over `S` is their
product in the category of algebraic spaces over `S`. -/
@[stacks 02X0 "the universal property"]
noncomputable def isLimitBinaryFanProduct (B : BigFppfSite.{u}) (S : Scheme.{u})
    (hS : B.Contains S) (F G : AlgebraicSpaces B S hS) :
    IsLimit (BinaryFan.mk
      (ObjectProperty.homMk (prod.fst : F.obj ⨯ G.obj ⟶ F.obj) : product B S hS F G ⟶ F)
      (ObjectProperty.homMk (prod.snd : F.obj ⨯ G.obj ⟶ G.obj) :
        product B S hS F G ⟶ G)) := by
  refine BinaryFan.isLimitMk
    (fun s ↦ ObjectProperty.homMk (prod.lift s.fst.hom s.snd.hom))
    (fun s ↦ ?_) (fun s ↦ ?_) (fun s m h₁ h₂ ↦ ?_)
  · exact ObjectProperty.hom_ext _
      (show prod.lift s.fst.hom s.snd.hom ≫ prod.fst = s.fst.hom from prod.lift_fst _ _)
  · exact ObjectProperty.hom_ext _
      (show prod.lift s.fst.hom s.snd.hom ≫ prod.snd = s.snd.hom from prod.lift_snd _ _)
  · have hm₁ : m.hom ≫ prod.fst = s.fst.hom := congrArg (fun k : s.pt ⟶ F ↦ k.hom) h₁
    have hm₂ : m.hom ≫ prod.snd = s.snd.hom := congrArg (fun k : s.pt ⟶ G ↦ k.hom) h₂
    exact ObjectProperty.hom_ext _ (prod.hom_ext
      (hm₁.trans (show prod.lift s.fst.hom s.snd.hom ≫ prod.fst = s.fst.hom from
        prod.lift_fst _ _).symm)
      (hm₂.trans (show prod.lift s.fst.hom s.snd.hom ≫ prod.snd = s.snd.hom from
        prod.lift_snd _ _).symm))

/-- The category of algebraic spaces over `S` has binary products. -/
noncomputable instance hasBinaryProducts (B : BigFppfSite.{u}) (S : Scheme.{u})
    (hS : B.Contains S) : HasBinaryProducts (AlgebraicSpaces B S hS) := by
  have _ : ∀ F G : AlgebraicSpaces B S hS, HasLimit (pair F G) := fun F G ↦
    HasLimit.mk ⟨_, isLimitBinaryFanProduct B S hS F G⟩
  exact hasBinaryProducts_of_hasLimit_pair _

end AlgebraicSpaces

end AlgebraicGeometry
