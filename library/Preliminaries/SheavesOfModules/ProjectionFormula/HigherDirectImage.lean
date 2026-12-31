/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/ProjectionFormula/HigherDirectImage.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.DerivedCategories.Shift.TensorRightOfShiftedUnit
public import Preliminaries.ModulesOnSites.Sheaf.SheafFlatCover
public import SchemeTheory.Divisors.TwistedSheaf.PushforwardTwist
public import SchemeTheory.PropertiesOfSchemes.InvertiblePullback.Basic

/-!
# Invertibility of inverse images and tensor powers

## Main results

* `DCAG.ProjectionFormula.isInvertible_structureRingSheaf`: an invertible module on a scheme is
  invertible over `DCAG.RingedSpace.structureRingSheaf`.
* `DCAG.ProjectionFormula.isInvertible_schemeModulesPullback`: the inverse image of an invertible
  module is invertible.
* `DCAG.ProjectionFormula.isInvertible_tensorPowerOfFamily`: the tensor powers of the members of a
  family of invertible modules are invertible.

## References

* [Stacks Project, Tag 0B8L](https://stacks.math.columbia.edu/tag/0B8L)
* [Stacks Project, Tag 01CU](https://stacks.math.columbia.edu/tag/01CU)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open DCAG.SheafOfModules.TensorStalkRingedSpace
open DCAG.RingedSpace
open scoped CategoryTheory.Prod

universe u

namespace DCAG.ProjectionFormula

section Zero

variable {X Y : Scheme.{u}} (f : X ⟶ Y) (G : Y.Modules)
  [hG : DCAG.SheafOfModules.IsInvertible Y.presheaf Y.ringCatSheaf.2 G]

/-! ### Tensoring on the right by an invertible module on a scheme -/

/-- **Tensoring an `𝒪_Z`-module on the right by `H`**, as an endofunctor of `Z.Modules`. This is
`DCAG.ProjectionFormula.tensorRightOf` for the tensor-product bifunctor of a ringed space,
with its type ascribed at the scheme spelling of the category of modules. -/
def tensorRightInvertible (Z : Scheme.{u}) (H : Z.Modules) : Z.Modules ⥤ Z.Modules :=
  tensorRightOf ((Functor.uncurry.obj (DCAG.SheafOfModules.Tensor.sheafTensor
    ⟨((Z.toRingedSpace)).presheaf, ((Z.toRingedSpace)).IsSheaf⟩))) H

section Invertible

variable (Z : Scheme.{u}) (H : Z.Modules)
  [h : DCAG.SheafOfModules.IsInvertible Z.presheaf Z.ringCatSheaf.2 H]

/-- **Tensoring on the right by an invertible module is an equivalence**, [Stacks, Tag 01CS].
This is `DCAG.SheafOfModules.TensorPower.isEquivalence_tensorRightFunctor` for
`(Tensor.sheafTensor _).flip.obj H`, with the invertibility hypothesis respelled at `Z.sheaf.obj`
rather than at `Z.presheaf`, transported to the uncurried bifunctor along
`CategoryTheory.Functor.tensorRightOfUncurryIso`. -/
instance isEquivalence_tensorRightInvertible : (tensorRightInvertible Z H).IsEquivalence :=
  haveI : DCAG.SheafOfModules.IsInvertible Z.toRingedSpace.sheaf.obj
      (structureRingSheaf Z.toRingedSpace).property H := h
  @Functor.isEquivalence_of_iso _ _ _ _ _ _
    (Functor.tensorRightOfUncurryIso
      (DCAG.SheafOfModules.Tensor.sheafTensor
        ⟨Z.toRingedSpace.presheaf, Z.toRingedSpace.IsSheaf⟩) H).symm
    (DCAG.SheafOfModules.TensorPower.isEquivalence_tensorRightFunctor
      Z.toRingedSpace.sheaf.obj (structureRingSheaf Z.toRingedSpace).property H)

/-- Tensoring on the right by an invertible module preserves finite limits, being an
equivalence. -/
instance preservesFiniteLimits_tensorRightInvertible :
    PreservesFiniteLimits (tensorRightInvertible Z H) :=
  inferInstance

/-- Tensoring on the right by an invertible module preserves finite colimits, being an
equivalence. -/
instance preservesFiniteColimits_tensorRightInvertible :
    PreservesFiniteColimits (tensorRightInvertible Z H) :=
  inferInstance

/-- Tensoring on the right by an invertible module is additive, preserving binary products and
the zero object. -/
instance additive_tensorRightInvertible : (tensorRightInvertible Z H).Additive :=
  (tensorRightInvertible Z H).additive_of_preserves_binary_products

/-- Tensoring on the right by an invertible module carries injective modules to injective
modules, being an equivalence. -/
instance preservesInjectiveObjects_tensorRightInvertible :
    (tensorRightInvertible Z H).PreservesInjectiveObjects :=
  inferInstance

end Invertible

/-- An invertible module on a scheme is invertible over `DCAG.RingedSpace.structureRingSheaf`. -/
theorem isInvertible_structureRingSheaf :
    DCAG.SheafOfModules.IsInvertible Y.toRingedSpace.sheaf.obj
      (structureRingSheaf Y.toRingedSpace).property G :=
  hG

attribute [local instance] isInvertible_structureRingSheaf

/-- The inverse image of an invertible module is invertible. -/
instance isInvertible_schemeModulesPullback :
    DCAG.SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2
      ((Scheme.Modules.pullback f).obj G) :=
  DCAG.InvertiblePullback.isInvertible_pullback_ringCatSheaf f G

/-- **The projection formula morphism of [Stacks, Tag 0FZE] as a natural transformation**
`f_*(-) ⊗_{𝒪_Y} 𝒢 ⟶ f_*((-) ⊗_{𝒪_X} f^*𝒢)`, with no hypothesis on `𝒢`. -/
def pushforwardTensorRightNatTrans :
    Scheme.Modules.pushforward f ⋙ tensorRightInvertible Y G ⟶
      tensorRightInvertible X ((Scheme.Modules.pullback f).obj G) ⋙
        Scheme.Modules.pushforward f where
  app A := projectionFormulaMap' f.toLRSHom.toShHom A G
  naturality A B g := by
    have h := projectionFormulaMap'_natural f.toLRSHom.toShHom g (𝟙 G)
    have hid : (pullbackFunctor f.toLRSHom.toShHom).map (𝟙 G) = 𝟙 _ :=
      (pullbackFunctor f.toLRSHom.toShHom).map_id G
    rw [hid] at h
    exact h

end Zero

section Fold

attribute [local instance] AlgebraicGeometry.SheafOfModules.isInvertible_pullback

variable {X Y : Scheme.{u}} {r : ℕ} (f : X ⟶ Y) (L : Fin r → Y.Modules)
  [∀ j, DCAG.SheafOfModules.IsInvertible Y.presheaf Y.ringCatSheaf.2 (L j)]

/-- The tensor powers of the members of a family of invertible modules are invertible. -/
instance isInvertible_tensorPowerOfFamily (j : Fin r) (d : ℤ) :
    DCAG.SheafOfModules.IsInvertible Y.presheaf Y.ringCatSheaf.2
      (DCAG.SheafOfModules.TensorPower.tensorPower Y.presheaf Y.ringCatSheaf.2 (L j) d) :=
  haveI : DCAG.SheafOfModules.IsInvertible Y.presheaf Y.ringCatSheaf.2 (L j) := inferInstance
  DCAG.SheafOfModules.TensorPower.isInvertible_tensorPower Y.presheaf Y.ringCatSheaf.2 (L j) d

end Fold

end DCAG.ProjectionFormula

end
