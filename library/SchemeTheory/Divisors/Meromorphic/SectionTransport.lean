/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Divisors/Meromorphic/SectionTransport.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import SchemeTheory.ChowHomologyAndChernClasses.ChernComponent.Trivialization
public import SchemeTheory.Divisors.Meromorphic.Denominators
public import SchemeTheory.Divisors.MeromorphicSectionsConstant
public import SchemeTheory.Divisors.ZeroSchemeData
public import Preliminaries.Tags.StacksAttribute
public import Mathlib.AlgebraicGeometry.FunctionField
public import Mathlib.AlgebraicGeometry.IdealSheaf.Subscheme
public import Mathlib.Topology.LocallyFinite
public import SchemeTheory.ChowHomologyAndChernClasses.GysinConstruction.IntegralComponent
public import Preliminaries.Topology.Dimension.Codimension
public import Preliminaries.Topology.Dimension.SpecializingSurjection
public import SchemeTheory.ChowHomologyAndChernClasses.MeromorphicOrder.Stalk
public import SchemeTheory.Divisors.Chow.Vocabulary.PrincipalCycle
public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
public import Mathlib.AlgebraicGeometry.Noetherian
public import SchemeTheory.PropertiesOfSchemes.AlgebraicGeometry.Properties.Noetherian
public import Mathlib.AlgebraicGeometry.OrderOfVanishing
public import SchemeTheory.Divisors.ConstantGenericStalk
public import Preliminaries.SheavesOfModules.NonvanishingTrivialization.Basic
public import SchemeTheory.PropertiesOfSchemes.InvertibleClasses.Basic
public import Mathlib.AlgebraicGeometry.ResidueField
public import Mathlib.AlgebraicGeometry.AffineSpace
public import Mathlib.AlgebraicGeometry.Birational.RationalMap
public import Mathlib.AlgebraicGeometry.Limits

/-!
# Transport of meromorphic sections along a morphism of modules

Let `X` be an integral scheme and `f : L ⟶ N` a morphism of sheaves of `𝒪_X`-modules.
Extension of scalars to the sheaf of meromorphic functions carries `f` to a morphism of the
sheaves of meromorphic sections, hence a meromorphic section of `L` to one of `N`. When `f` is
an isomorphism this transport preserves regularity, and — on a locally Noetherian integral
scheme, for `L` and `N` invertible — it preserves the order of vanishing along every prime
divisor. Consequently the Weil divisor of a regular meromorphic section, and the Weil divisor
class of an invertible module, depend only on the isomorphism class of the module.

## Main definitions

* `AlgebraicGeometry.stalkLinearMap`, `AlgebraicGeometry.stalkLinearEquiv`: the induced map on
  stalks, as a linear map over the local ring, and as a linear equivalence when the morphism is
  an isomorphism.

## Implementation notes

The comparison isomorphism `AlgebraicGeometry.meromorphicSectionSheafIsoConstant` of Tag 01X5
part (2) is a *choice*, so it is not natural by construction. Its naturality is proved from the
characterization it is packaged with, which describes it only on sections of the form
`η_L(m)` for `η` the unit of extension of scalars: two morphisms out of a value of the left
adjoint agree as soon as their images under the unit do
(`CategoryTheory.Adjunction.hom_ext_of_unit`), and on those sections both sides are read off the
characterization. Over an open set missing the generic point the sections vanish, by
`TopologicalSpace.Opens.eq_bot_of_genericPoint_notMem` and
`CategoryTheory.SheafOfModules.subsingleton_obj_bot`.

The invariance of the order of vanishing is the coordinate description of Tag 02SF: the stalk
map of an isomorphism at the generic point of a prime divisor carries a generator of `L_ξ` to a
generator of `N_ξ` and commutes with specialization from the generic point of `X`, so the
coordinate of the transported section is the coordinate of the original one, and the two orders
are the order of the same element of the function field.

The adjunction unit and the chosen comparison isomorphism are spelled out at every use rather
than abbreviated by a local hypothesis: introducing them with `set` makes the definitional
comparisons against the characterization of the chosen isomorphism run away, where the same
proofs with the terms written out elaborate at once.

## References

* [Stacks Project, Tag 01X4](https://stacks.math.columbia.edu/tag/01X4)
* [Stacks Project, Tag 01X5](https://stacks.math.columbia.edu/tag/01X5)
* [Stacks Project, Tag 02OX](https://stacks.math.columbia.edu/tag/02OX)
* [Stacks Project, Tag 02SF](https://stacks.math.columbia.edu/tag/02SF)
* [Stacks Project, Tag 0BE6](https://stacks.math.columbia.edu/tag/0BE6)
-/
@[expose] public noncomputable section

open CategoryTheory Opposite TopologicalSpace

universe u

namespace AlgebraicGeometry

variable {X : Scheme.{u}}

/-- The map on stalks induced by a morphism of sheaves of modules, as a linear map over the
local ring. It is the stalk functor applied to the underlying morphism of presheaves of abelian
groups; linearity is the compatibility of the morphism with the action on sections. -/
def stalkLinearMap (L N : X.Modules) (f : L ⟶ N) (x : X) :
    L.presheaf.stalk x →ₗ[X.presheaf.stalk x] N.presheaf.stalk x := by
  refine { toFun := fun m => ((TopCat.Presheaf.stalkFunctor Ab x).map
      (Scheme.Modules.Hom.mapPresheaf f)).hom m, map_add' := map_add _, map_smul' := ?_ }
  intro a m
  set g : L.presheaf.stalk x →+ N.presheaf.stalk x :=
    ((TopCat.Presheaf.stalkFunctor Ab x).map (Scheme.Modules.Hom.mapPresheaf f)).hom
  obtain ⟨U, hxU, r, hr⟩ := X.presheaf.exists_germ_eq a
  obtain ⟨V, hxV, m0, hm⟩ := L.presheaf.exists_germ_eq m
  let W : X.Opens := U ⊓ V
  have hxW : x ∈ W := ⟨hxU, hxV⟩
  let iWU : W ⟶ U := homOfLE inf_le_left
  let iWV : W ⟶ V := homOfLE inf_le_right
  let rW : ↑(X.ringCatSheaf.obj.obj (op W)) := X.presheaf.map iWU.op r
  let mW : ↑(L.val.obj (op W)) := L.presheaf.map iWV.op m0
  have hra : ConcreteCategory.hom (X.presheaf.germ W x hxW) rW = a :=
    (X.presheaf.germ_res_apply iWU x hxW r).trans hr
  have hrm : ConcreteCategory.hom (L.presheaf.germ W x hxW) mW = m :=
    (L.presheaf.germ_res_apply iWV x hxW m0).trans hm
  have hsmulL : ConcreteCategory.hom (L.presheaf.germ W x hxW) (rW • mW) =
      ConcreteCategory.hom (X.presheaf.germ W x hxW) rW •
        ConcreteCategory.hom (L.presheaf.germ W x hxW) mW :=
    PresheafOfModules.germ_smul (M := L.val) x W hxW rW mW
  have hsmulN : ConcreteCategory.hom (N.presheaf.germ W x hxW)
      (rW • ConcreteCategory.hom (f.val.app (op W)) mW) =
      ConcreteCategory.hom (X.presheaf.germ W x hxW) rW •
        ConcreteCategory.hom (N.presheaf.germ W x hxW)
          (ConcreteCategory.hom (f.val.app (op W)) mW) :=
    PresheafOfModules.germ_smul (M := N.val) x W hxW rW
      (ConcreteCategory.hom (f.val.app (op W)) mW)
  have hmap : ∀ z : L.presheaf.obj (op W),
      g (L.presheaf.germ W x hxW z) =
        N.presheaf.germ W x hxW (ConcreteCategory.hom (f.val.app (op W)) z) := by
    intro z
    change ConcreteCategory.hom ((TopCat.Presheaf.stalkFunctor Ab x).map
      (Scheme.Modules.Hom.mapPresheaf f))
      (ConcreteCategory.hom (L.presheaf.germ W x hxW) z) = _
    rw [TopCat.Presheaf.stalkFunctor_map_germ_apply]
    rfl
  change g (a • m) = a • g m
  calc
    g (a • m) = g (ConcreteCategory.hom (L.presheaf.germ W x hxW) (rW • mW)) := by
      rw [hsmulL, hra, hrm]
    _ = N.presheaf.germ W x hxW
        (ConcreteCategory.hom (f.val.app (op W)) (rW • mW)) := hmap _
    _ = N.presheaf.germ W x hxW
        (rW • ConcreteCategory.hom (f.val.app (op W)) mW) := by
      congr 1
      exact f.app_smul rW mW
    _ = a • g m := by rw [hsmulN, hra, ← hmap, hrm]

/-- The stalk map of an isomorphism of sheaves of modules is bijective. -/
theorem bijective_stalkLinearMap (L N : X.Modules) (f : L ⟶ N) [IsIso f] (x : X) :
    Function.Bijective (stalkLinearMap L N f x) := by
  change Function.Bijective (ConcreteCategory.hom
    ((TopCat.Presheaf.stalkFunctor Ab x).map (Scheme.Modules.Hom.mapPresheaf f)))
  have : IsIso (Scheme.Modules.Hom.mapPresheaf f) := by
    change IsIso ((Scheme.Modules.toPresheaf X).map f)
    exact Functor.map_isIso (Scheme.Modules.toPresheaf X) f
  exact ConcreteCategory.bijective_of_isIso _

/-- The stalk map of a morphism of modules on a germ is the germ of the image. -/
theorem stalkLinearMap_germ (L N : X.Modules) (f : L ⟶ N) (U : X.Opens) (x : X) (hx : x ∈ U)
    (m : L.presheaf.obj (op U)) :
    stalkLinearMap L N f x (L.presheaf.germ U x hx m) =
      N.presheaf.germ U x hx (f.val.app (op U) m) := by
  change ConcreteCategory.hom ((TopCat.Presheaf.stalkFunctor Ab x).map
      (Scheme.Modules.Hom.mapPresheaf f))
    (ConcreteCategory.hom (L.presheaf.germ U x hx) m) = _
  rw [TopCat.Presheaf.stalkFunctor_map_germ_apply]
  rfl

end AlgebraicGeometry

end
