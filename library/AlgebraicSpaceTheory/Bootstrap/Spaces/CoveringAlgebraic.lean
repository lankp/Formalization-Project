/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/CoveringAlgebraic.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.Representable
public import AlgebraicSpaceTheory.TopologiesOnAlgebraicSpaces.Spaces.Topologies.SpacesEtaleSite

/-!
# The restriction of a presheaf to a scheme over the base

Let `F` be a presheaf on the big fppf site of a scheme `S`, and `a` a scheme over `S` in this site.
The restriction of `F` to `a`, as a presheaf over `S`, is the product `h_a × F`, which is the base
change of `a ⟶ S` along `F ⟶ S` ([Stacks, Tag 04SK]).

## Main results

* `CategoryTheory.IsPullback.of_is_product`: a product is the fibre product over a terminal
  object.
* `AlgebraicGeometry.Space.isPullback_prod_fst_snd_yoneda_obj`: `h_a × F` is the base change of
  `a ⟶ S`.
* `AlgebraicGeometry.Space.relativelyRepresentable_prod_snd`: the projection `h_a × F ⟶ F` is
  representable.
* `AlgebraicGeometry.Space.isAlgebraicSpace_prod_yoneda_obj`: if `F` is an algebraic space, so is
  `h_a × F`.

## References

* [Stacks Project](https://stacks.math.columbia.edu), Tag 04SK
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite

universe v₁ u₁ u

namespace AlgebraicGeometry.Space

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

/-- The product `h_a × F` is the base change of `a ⟶ S` along `F ⟶ S`. -/
theorem isPullback_prod_fst_snd_yoneda_obj (a : BigFppfOver B S hS)
    (F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u) :
    IsPullback (prod.fst : yoneda.obj a ⨯ F ⟶ yoneda.obj a) prod.snd
      (yoneda.map (Over.mkIdTerminal.from a))
      ((isTerminalYonedaTerminalObj B S hS).from F) := by
  have he : (isTerminalYonedaTerminalObj B S hS).from (yoneda.obj a) =
      yoneda.map (Over.mkIdTerminal.from a) :=
    (isTerminalYonedaTerminalObj B S hS).hom_ext _ _
  rw [← he]
  exact .of_is_product (prodIsProd _ _) (isTerminalYonedaTerminalObj B S hS)

/-- The projection `h_a × F ⟶ F` is representable. -/
theorem relativelyRepresentable_prod_snd (a : BigFppfOver B S hS)
    (F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u) :
    yoneda.relativelyRepresentable (prod.snd : yoneda.obj a ⨯ F ⟶ F) :=
  (Functor.relativelyRepresentable.isStableUnderBaseChange yoneda).of_isPullback
    (isPullback_prod_fst_snd_yoneda_obj a F)
    (Functor.relativelyRepresentable.map yoneda (Over.mkIdTerminal.from a))

/-- If `F` is an algebraic space, then so is `h_a × F`. -/
theorem isAlgebraicSpace_prod_yoneda_obj (a : BigFppfOver B S hS)
    {F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (hF : IsAlgebraicSpace B S hS F) :
    IsAlgebraicSpace B S hS (yoneda.obj a ⨯ F) :=
  isAlgebraicSpace_of_relativelyRepresentable B S hS _
    (relativelyRepresentable_prod_snd a F) hF

end AlgebraicGeometry.Space

end
