/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/EtaleChartSeparated.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.SeparatedTfae

/-!
# Étale charts that are separated schemes

## Main results

* `AlgebraicGeometry.Space.isSeparatedOver_yoneda_obj`: a separated scheme over `S` is separated
  over `S` as an algebraic space.
* `AlgebraicGeometry.Space.isSeparated_of_isEtale_of_scheme_isSeparated`: an étale morphism from a
  separated scheme to an algebraic space is separated.
* `AlgebraicGeometry.Space.isSeparated_scheme_pullback`: the fibre product `U ×_X U` is a separated
  scheme if `U` is.

## References

* [Stacks Project, Tag 03FZ](https://stacks.math.columbia.edu/tag/03FZ)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Space

open DCAG.SeparationLocal

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/- The big fppf category over `S` has binary products: a binary product in a slice is a fibre
product over the base, and the big fppf category has fibre products by Stacks 021U.
`CategoryTheory.Over.ConstructProducts.over_binaryProduct_of_pullback` is deliberately a
theorem and not an instance in Mathlib, so it is registered as a local instance here, where it
is needed to form the absolute diagonal of a presheaf on the site. -/
attribute [local instance] Over.ConstructProducts.over_binaryProduct_of_pullback

/-- A separated scheme over `S` is separated over `S` as an algebraic space. -/
theorem isSeparatedOver_yoneda_obj (U : BigFppfOver B S hS)
    (hU : Scheme.IsSeparated ((BigFppfOver.toScheme B S hS).obj U)) :
    IsSeparatedOver B S hS (yoneda.obj U) := by
  have hterminal : IsTerminal (yoneda.obj (Over.mk (𝟙 (B.obj hS)))) :=
    IsTerminal.isTerminalObj yoneda _ Over.mkIdTerminal
  refine (isSeparatedOver_iff_isSeparated_of_isTerminal B S hS hterminal
    (yoneda.map (Over.homMk U.hom (by simp) : U ⟶ Over.mk (𝟙 (B.obj hS))))).2 ?_
  refine (isSeparated_yoneda_map_iff B S hS _).2 ?_
  have : Scheme.IsSeparated ((BigFppfOver.toScheme B S hS).obj U) := hU
  infer_instance

/-- An étale morphism from a separated scheme to an algebraic space is separated. -/
@[stacks 03FZ "the étale morphism is separated"]
theorem isSeparated_of_isEtale_of_scheme_isSeparated
    (X : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u)
    (_hX : IsAlgebraicSpace B S hS X)
    (U : BigFppfOver B S hS)
    (hU : Scheme.IsSeparated ((BigFppfOver.toScheme B S hS).obj U))
    (f : yoneda.obj U ⟶ X) (_hf : IsEtale B S hS f) :
    IsSeparated B S hS f :=
  isSeparated_of_isSeparatedOver B S hS (isSeparatedOver_yoneda_obj B S hS U hU) f

/-- The fibre product `U ×_X U` is a separated scheme if `U` is. -/
@[stacks 03FZ "the self-fibre product is a separated scheme"]
theorem isSeparated_scheme_pullback
    (X : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u)
    (hX : IsAlgebraicSpace B S hS X)
    (U : BigFppfOver B S hS)
    (hU : Scheme.IsSeparated ((BigFppfOver.toScheme B S hS).obj U))
    (f : yoneda.obj U ⟶ X) (_hf : IsEtale B S hS f) :
    Scheme.IsSeparated ((BigFppfOver.toScheme B S hS).obj
      ((hX.diagonal_representable.of_diag f).pullback f)) := by
  set hrep := hX.diagonal_representable.of_diag f
  have hstable : ((MorphismProperty.inverseImage
      (@_root_.AlgebraicGeometry.IsClosedImmersion.{u} : MorphismProperty Scheme.{u})
      (BigFppfOver.toScheme B S hS)).presheaf).IsStableUnderBaseChange :=
    MorphismProperty.relative_isStableUnderBaseChange _
  have hbase : IsSeparated B S hS (yoneda.map (hrep.snd f)) :=
    MorphismProperty.IsStableUnderBaseChange.of_isPullback
      (P := (MorphismProperty.inverseImage
        (@_root_.AlgebraicGeometry.IsClosedImmersion.{u} : MorphismProperty Scheme.{u})
        (BigFppfOver.toScheme B S hS)).presheaf.diagonal)
      (hrep.isPullback f)
      (isSeparated_of_isEtale_of_scheme_isSeparated B S hS X hX U hU f _hf)
  have hproj : _root_.AlgebraicGeometry.IsSeparated
      ((BigFppfOver.toScheme B S hS).map (hrep.snd f)) :=
    (isSeparated_yoneda_map_iff B S hS _).1 hbase
  have : Scheme.IsSeparated ((BigFppfOver.toScheme B S hS).obj U) := hU
  exact ⟨by
    rw [← terminal.comp_from ((BigFppfOver.toScheme B S hS).map (hrep.snd f))]
    infer_instance⟩

end AlgebraicGeometry.Space

end
