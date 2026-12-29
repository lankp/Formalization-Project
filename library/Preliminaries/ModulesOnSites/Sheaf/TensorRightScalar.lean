/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/TensorRightScalar.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.ModulesOnSites.Sheaf.GlobalSectionSmul
public import Preliminaries.ModulesOnSites.Sheaf.SheafificationTensor
public import Preliminaries.ModulesOnSites.Sheaf.TensorExactness

/-!
# Tensoring commutes with multiplication by a global section

Let `O` be a sheaf of commutative rings on a site and `F` a sheaf of `O`-modules. Multiplying
by a compatible family `a` of local sections of `O` is an endomorphism of the identity functor
of the category of sheaves of modules, `DCAG.SheafOfModules.globalSectionToEnd`. This file
proves that the endofunctor `G ↦ G ⊗_O F`, the tensor bifunctor
`DCAG.SheafOfModules.Tensor.sheafTensor` with its right factor fixed, carries that
endomorphism to itself: tensoring the multiplication-by-`a` map of `G` is the
multiplication-by-`a` map of `G ⊗_O F`.

That statement is the scalar half of the `R`-linearity of a tensor functor: an additive
functor between `R`-linear categories is `R`-linear as soon as it carries `r · 1` to `r · 1`
(`CategoryTheory.Functor.linear_iff`), and for the categories of sheaves of modules the scalar
action is by these multiplication endomorphisms.

## Main definitions

* `CategoryTheory.Adjunction.map_endOfId`: a left adjoint carries an endomorphism `a` of the
  identity functor of its source to an endomorphism `b` of the identity functor of its target,
  as soon as the right adjoint carries `b` back to `a`.

## Implementation notes

`CategoryTheory.Adjunction.map_endOfId` is the mechanism behind the sheafification step and,
in the applications, behind pullback: for a left adjoint there is no formula for the value on
a morphism, but the adjunction determines it, and the naturality of the unit turns the
hypothesis about the right adjoint into the conclusion about the left one.

The tensor step is a computation on pure tensors, `TensorProduct.smul_tmul'`; the scalar has
to be re-ascribed to the ring of sections, because `(R ⋙ forget RingCat).sections` records it
in the forgetful image of the ring and the scalar action is not found there.

The sheafification step is stated for Mathlib's `PresheafOfModules.sheafification (𝟙 R.obj)`
and for the sealed `DCAG.SheafOfModules.Tensor.sheafification`, the functor
`DCAG.SheafOfModules.Tensor.sheafTensor` is built from, through its adjunction
`DCAG.SheafOfModules.Tensor.sheafificationForgetAdjunction` with the plain forgetful functor.
In both cases the hypothesis of `CategoryTheory.Adjunction.map_endOfId` holds by definition,
because both multiplication endomorphisms are given by the same formula on sections and the
right adjoint of sheafification only forgets structure.

Fixing the right factor of the tensor bifunctor is `Functor.flip`, so the value of
`G ↦ G ⊗_O F` on a morphism `φ` is `((sheafTensor O).map φ).app F`, which
`DCAG.SheafOfModules.Tensor.sheafTensor_map_app` identifies with the sealed sheafification
of `PresheafOfModules.tensorHom φ.val (𝟙 F.val)`. The presheaf step is therefore stated for that
canonical objectwise tensor of morphisms, and the two steps compose with no comparison in
between.

## References

* [Stacks Project, Tag 03ER](https://stacks.math.columbia.edu/tag/03ER)
-/

@[expose] public noncomputable section

open CategoryTheory Opposite
open scoped TensorProduct IsMulCommutative

universe v u w m

namespace CategoryTheory.Adjunction

/-- **A left adjoint transports endomorphisms of the identity functor**, provided the right
adjoint transports them back: if `U.map (b.asHom.app N) = a.asHom.app (U.obj N)` for every `N`, then
`L.map (a.asHom.app X) = b.asHom.app (L.obj X)` for every `X`. Both sides correspond, under the
adjunction,
to `a.asHom.app X ≫ unit.app X`, by the naturality of the unit and of `a`. -/
theorem map_endOfId {C D : Type*} [Category C] [Category D] {L : C ⥤ D} {U : D ⥤ C}
    (adj : L ⊣ U) {a : End (𝟭 C)} {b : End (𝟭 D)}
    (h : ∀ N : D, U.map (b.asHom.app N) = a.asHom.app (U.obj N)) (X : C) :
    L.map (a.asHom.app X) = b.asHom.app (L.obj X) := by
  apply (adj.homEquiv X (L.obj X)).injective
  rw [Adjunction.homEquiv_unit, Adjunction.homEquiv_unit, h]
  have h1 := adj.unit.naturality (a.asHom.app X)
  have h2 := a.asHom.naturality (adj.unit.app X)
  simp only [Functor.id_obj, Functor.id_map, Functor.comp_map] at h1 h2
  rw [← h1, ← h2]
  rfl

end CategoryTheory.Adjunction

namespace DCAG

section Presheaf

variable {C : Type u} [Category.{v} C] (R₀ : Cᵒᵖ ⥤ RingCat.{w})
  [∀ U, IsMulCommutative (R₀.obj U)]

/-- The rings of sections of the presheaf of rings underlying a presheaf of commutative rings
are commutative, in the unbundled form the multiplication endomorphisms ask for. -/
instance ringPresheaf_isMulCommutative (O : Cᵒᵖ ⥤ CommRingCat.{w}) (U : Cᵒᵖ) :
    IsMulCommutative ((ringPresheaf O).obj U) :=
  ⟨⟨mul_comm⟩⟩

end Presheaf

end DCAG

end
