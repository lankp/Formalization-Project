/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Limits/ProductLimitSituation.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.RepresentableAtlasTest
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.SchemeAsSpace
public import AlgebraicSpaceTheory.Bootstrap.Spaces.CoveringAlgebraic
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.Spaces.FlatFieldCover
public import Mathlib.CategoryTheory.ObjectProperty.SiteLocal
import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.Category

/-!
# The products of an algebraic space with schemes

For an algebraic space `X₀` and a scheme `V` over `S`, the product `X₀ ×_S V` is the algebraic
space `h_V ⨯ X₀`.  It is a functor of `V`.

## Main definitions

* `AlgebraicGeometry.Space.productSpace`: the algebraic space `X₀ ×_S V`.
* `AlgebraicGeometry.Space.productSpaceMap`: the morphism `X₀ ×_S V ⟶ X₀ ×_S V'` of `V ⟶ V'`.
* `AlgebraicGeometry.Space.productSpaceFst`, `AlgebraicGeometry.Space.productSpaceSnd`: the
  projections to `V` and to `X₀`.

## Main results

* `AlgebraicGeometry.Space.isPullback_productSpaceMap`
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Space

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S} (X₀ : AlgebraicSpaces B S hS)

/-- The product `X₀ ×_S V = h_V ⨯ X₀` of an algebraic space and a scheme over `S`. -/
noncomputable def productSpace (V : BigFppfOver B S hS) : AlgebraicSpaces B S hS :=
  ⟨yoneda.obj V ⨯ X₀.1, isAlgebraicSpace_prod_yoneda_obj V X₀.2⟩

/-- The morphism `X₀ ×_S V ⟶ X₀ ×_S V'` of a morphism `V ⟶ V'` of schemes over `S`. -/
noncomputable def productSpaceMap {V V' : BigFppfOver B S hS} (k : V ⟶ V') :
    productSpace X₀ V ⟶ productSpace X₀ V' :=
  ObjectProperty.homMk (prod.map (yoneda.map k) (𝟙 X₀.1))

/-- The morphism of presheaves of `productSpaceMap X₀ k` is the product of `yoneda.map k` with the
identity. -/
theorem productSpaceMap_hom {V V' : BigFppfOver B S hS} (k : V ⟶ V') :
    (productSpaceMap X₀ k).hom = prod.map (yoneda.map k) (𝟙 X₀.1) :=
  rfl

/-- The morphism `productSpaceMap X₀` of a composite is the composite. -/
@[reassoc]
theorem productSpaceMap_comp {V V' V'' : BigFppfOver B S hS} (k : V ⟶ V') (k' : V' ⟶ V'') :
    productSpaceMap X₀ (k ≫ k') = productSpaceMap X₀ k ≫ productSpaceMap X₀ k' :=
  ObjectProperty.hom_ext _ (by simpa [productSpaceMap_hom] using! prod.map_comp_id _ _)

/-- The projection of `X₀ ×_S V` to `V`. -/
noncomputable def productSpaceFst (V : BigFppfOver B S hS) :
    productSpace X₀ V ⟶ schemeSpace V :=
  ObjectProperty.homMk prod.fst

/-- The projection of `X₀ ×_S V` to `X₀`. -/
noncomputable def productSpaceSnd (V : BigFppfOver B S hS) : productSpace X₀ V ⟶ X₀ :=
  ObjectProperty.homMk prod.snd

/-- For `V ⟶ V'` the base change `h_V ⨯ X₀` is the fibre product of `h_{V'} ⨯ X₀` and `h_V`. -/
theorem isPullback_productSpaceMap {V V' : BigFppfOver B S hS} (k : V ⟶ V') :
    IsPullback (prod.map (yoneda.map k) (𝟙 X₀.1)) (prod.fst : yoneda.obj V ⨯ X₀.1 ⟶ _)
      (prod.fst : yoneda.obj V' ⨯ X₀.1 ⟶ _) (yoneda.map k) := by
  refine IsPullback.of_isLimit' ⟨prod.map_fst _ _⟩ ?_
  refine PullbackCone.IsLimit.mk _
    (fun s ↦ prod.lift (PullbackCone.snd s) (PullbackCone.fst s ≫ prod.snd)) ?_ ?_ ?_
  · intro s
    apply prod.hom_ext
    · rw [Category.assoc, prod.map_fst, prod.lift_fst_assoc]
      exact (PullbackCone.condition s).symm
    · rw [Category.assoc, prod.map_snd, Category.comp_id, prod.lift_snd]
  · exact fun s ↦ prod.lift_fst _ _
  · intro s m h₁ h₂
    apply prod.hom_ext
    · rwa [prod.lift_fst]
    · rw [prod.lift_snd, ← h₁, Category.assoc, prod.map_snd, Category.comp_id]

end AlgebraicGeometry.Space
