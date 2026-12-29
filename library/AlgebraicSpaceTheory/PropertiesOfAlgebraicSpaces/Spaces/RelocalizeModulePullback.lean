/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/RelocalizeModulePullback.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.RelocalizeModules
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.RepresentedModulePullbackBaseChange

/-!
# Inverse images of modules across the relocalization of algebraic spaces

Let `g : T ⟶ S` be a morphism of a big fppf site and `φ : Y ⟶ Z` a representable morphism of
algebraic spaces over `T`. Viewing everything over `S` gives the morphism `Λ φ : Λ Y ⟶ Λ Z` of
lower-shriek extensions. Base change of étale charts along `φ` and along `Λ φ` correspond under
the equivalences of small étale sites of `AlgebraicGeometry.Space.SmallEtale.relocalize`, because
`Λ` preserves fibre products; hence the inverse images of modules along `φ` and along `Λ φ`
correspond under the equivalences `Mod(𝒪_Y) ≌ Mod(𝒪_{Λ Y})` and `Mod(𝒪_Z) ≌ Mod(𝒪_{Λ Z})`.

## Main definitions

* `AlgebraicGeometry.Space.relocalizeSpace`, `AlgebraicGeometry.Space.relocalizeHom`: the
  lower-shriek extension as a functor on algebraic spaces.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

attribute [local instance] AlgebraicGeometry.Space.isContinuous_smallBaseChange

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) {T S : Scheme.{u}} (hT : B.Contains T) (hS : B.Contains S)
  (g : B.obj hT ⟶ B.obj hS)

/-- The lower-shriek extension of an algebraic space over `T` to `S`. -/
noncomputable abbrev relocalizeSpace (Y : AlgebraicSpaces B T hT) : AlgebraicSpaces B S hS :=
  ⟨(OverShriek.relocalizePresheafFunctor g).obj Y.1, isAlgebraicSpace_relocalize' B hT hS g Y.1 Y.2⟩

/-- The lower-shriek extension of a morphism of algebraic spaces over `T` to `S`. -/
noncomputable abbrev relocalizeHom {Y Z : AlgebraicSpaces B T hT} (φ : Y ⟶ Z) :
    relocalizeSpace B hT hS g Y ⟶ relocalizeSpace B hT hS g Z :=
  ObjectProperty.homMk ((OverShriek.relocalizePresheafFunctor g).map φ.hom)

/-- The chart of `Λ X` attached to a chart of `X` is `Λ` of the chart read through
`h_{j U} ≅ Λ h_U`. -/
theorem relocalizeChart_hom_eq (X : (BigFppfOver B T hT)ᵒᵖ ⥤ Type u)
    (A : CostructuredArrow yoneda X) :
    yonedaEquiv.symm (OverShriek.relocalizeChartSection g X A) =
      (OverShriek.relocalizeYonedaIso g).inv.app A.left ≫
        (OverShriek.relocalizePresheafFunctor g).map A.hom := by
  rw [OverShriek.relocalizeChart_hom, ← OverShriek.relocalizeYonedaFactorIso_hom]
  congr 1

end AlgebraicGeometry.Space

end
