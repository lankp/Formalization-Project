/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Topology/Sheaves/RingedSpace/RestrictMorphism.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.Geometry.RingedSpace.Basic
public import Mathlib.Topology.LocalAtTarget

/-!
# The restriction of a morphism of ringed spaces to an open subspace of the target

Let `i : Z ⟶ X` be a morphism of ringed spaces and `U` an open subset of `X`.

## Main definitions

* `AlgebraicGeometry.RingedSpace.restrictHom`: the morphism `i⁻¹(U) ⟶ U` of open subspaces.
* `AlgebraicGeometry.RingedSpace.restrictOpensIso`: the image in `Z` of the preimage of an open
  subset of `U` is the preimage of its image in `X`.

## Main results

* `AlgebraicGeometry.RingedSpace.isClosedEmbedding_restrictHom`: if `i` is a closed embedding of
  spaces, so is its restriction.
-/

@[expose] public noncomputable section

open CategoryTheory TopologicalSpace Opposite

namespace AlgebraicGeometry.RingedSpace

universe u

variable {Z X : RingedSpace.{u, u}} (i : Z ⟶ X) (U : Opens X.carrier)

/-- The continuous map `i⁻¹(U) ⟶ U` given by `i`. -/
def restrictHomBase :
    (Z.restrict ((Opens.map i.hom.base).obj U).isOpenEmbedding).carrier ⟶
      (X.restrict U.isOpenEmbedding).carrier :=
  TopCat.ofHom ⟨fun x ↦ ⟨i.hom.base x.1, x.2⟩, by fun_prop⟩

/-- For an open subset `W` of `U`, the preimage of `W` in `i⁻¹(U)`, as an open subset of `Z`, is the
preimage of `W` under `i`. -/
theorem functor_map_restrictHomBase
    (W : Opens (X.restrict U.isOpenEmbedding).carrier) :
    ((Opens.map i.hom.base).obj U).isOpenEmbedding.functor.obj
        ((Opens.map (restrictHomBase i U)).obj W) =
      (Opens.map i.hom.base).obj (U.isOpenEmbedding.functor.obj W) := by
  refine le_antisymm ?_ ?_
  · rintro z ⟨⟨z, hz⟩, hw, rfl⟩
    exact ⟨⟨i.hom.base z, hz⟩, hw, rfl⟩
  · rintro z ⟨⟨x, hx⟩, hw, he⟩
    replace he : x = i.hom.base z := he
    subst he
    exact ⟨⟨z, hx⟩, hw, rfl⟩

/-- The functors that send an open subset `W` of `U` to its preimage in `i⁻¹(U)`, as an open subset
of `Z`, and to its preimage under `i` are isomorphic. -/
def restrictOpensIsoOfBase :
    Opens.map (restrictHomBase i U) ⋙
        ((Opens.map i.hom.base).obj U).isOpenEmbedding.functor ≅
      U.isOpenEmbedding.functor ⋙ Opens.map i.hom.base :=
  NatIso.ofComponents (fun W ↦ eqToIso (functor_map_restrictHomBase i U W))
    (fun _ ↦ Subsingleton.elim _ _)

/-- The morphism of presheafed spaces `i⁻¹(U) ⟶ U` given by `i`. -/
def restrictPresheafedSpaceHom :
    Z.toPresheafedSpace.restrict ((Opens.map i.hom.base).obj U).isOpenEmbedding ⟶
      X.toPresheafedSpace.restrict U.isOpenEmbedding where
  base := restrictHomBase i U
  c := Functor.whiskerLeft U.isOpenEmbedding.functor.op i.hom.c ≫
    Functor.whiskerRight (NatTrans.op (restrictOpensIsoOfBase i U).hom) Z.presheaf

/-- The morphism of ringed spaces `i⁻¹(U) ⟶ U` given by `i`. -/
def restrictHom :
    Z.restrict ((Opens.map i.hom.base).obj U).isOpenEmbedding ⟶
      X.restrict U.isOpenEmbedding :=
  SheafedSpace.fullyFaithfulForgetToPresheafedSpace.preimage (restrictPresheafedSpaceHom i U)

/-- The restriction of `i` to `i⁻¹(U)` has the values of `i`. -/
@[simp]
theorem restrictHom_base_coe
    (x : (Z.restrict ((Opens.map i.hom.base).obj U).isOpenEmbedding).carrier) :
    ((restrictHom i U).hom.base x).1 = i.hom.base x.1 := rfl

/-- The functors that send an open subset `W` of `U` to its preimage in `i⁻¹(U)`, as an open subset
of `Z`, and to its preimage under `i` are isomorphic. -/
def restrictOpensIso :
    Opens.map (restrictHom i U).hom.base ⋙
        ((Opens.map i.hom.base).obj U).isOpenEmbedding.functor ≅
      U.isOpenEmbedding.functor ⋙ Opens.map i.hom.base :=
  restrictOpensIsoOfBase i U

/-- If `i` is a closed embedding of spaces, then so is its restriction `i⁻¹(U) ⟶ U`. -/
theorem isClosedEmbedding_restrictHom (hi : Topology.IsClosedEmbedding i.hom.base) :
    Topology.IsClosedEmbedding (restrictHom i U).hom.base :=
  Set.restrictPreimage_isClosedEmbedding (↑U : Set X.carrier) hi

end AlgebraicGeometry.RingedSpace
