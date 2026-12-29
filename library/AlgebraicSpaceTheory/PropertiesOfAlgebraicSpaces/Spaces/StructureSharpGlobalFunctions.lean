/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/StructureSharpGlobalFunctions.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.RelativeAmple
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.GlobalSectionsAlgebra
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.StructureMapSharp

/-!
# Global functions across a morphism whose structure map is an isomorphism

Let `f : X ⟶ Y` be a morphism of algebraic spaces over a scheme `S` of a big fppf site `B` whose
structure map `f♯ : 𝒪_Y ⟶ f_*𝒪_X` of Stacks 03G8 is an isomorphism.  On an étale chart `V` of `Y`
the structure map is the comparison

`𝒪_Y(V) ⟶ lim_{V'} 𝒪_X(V')`

of `AlgebraicGeometry.Space.structureMapApp`, the limit being over the étale charts `V'` of `X`
above the algebraic space `X ×_Y V`, and so its invertibility says exactly that a regular function
on `V` is the same datum as a compatible family of regular functions on those charts.

This file reads that at a chart `V` whose associated algebraic space over `Y` is *the identity* —
for instance the identity chart of the algebraic space represented by a scheme.  Then `X ×_Y V`
is a terminal object of the spaces-étale site of `X`, so the index category of the limit is the
whole small étale site of `X` and the limit is the ring `AlgebraicGeometry.Space.globalFunctions`
of global regular functions of `X`:

`𝒪_Y(V) ≃+* H⁰(X, 𝒪_X)`.

## Main definitions

* `AlgebraicGeometry.Space.terminalChartIndex`: the arrow from an étale chart of `X` into the
  cartesian base change `X ×_Y V`, which is unique because that base change is terminal.
* `AlgebraicGeometry.Space.terminalChartPullback`: **the comparison itself**, the ring
  homomorphism `𝒪_Y(V) ⟶ H⁰(X, 𝒪_X)` which on each étale chart of `X` is pullback of regular
  functions along the induced morphism of schemes.

## Main results

* `AlgebraicGeometry.Space.isTerminal_chartBaseChange_of_isIso`: the cartesian base change of a
  chart of `Y` whose associated algebraic space over `Y` is an isomorphism is a terminal object of
  the spaces-étale site of `X`.

## Implementation notes

The comparison is built chartwise from `AlgebraicGeometry.Space.chartPullbackRingHom`, the form
that `AlgebraicGeometry.Space.chartProjection_structureMapApp` compares with the structure map,
and not as `AlgebraicGeometry.Space.globalFunctionsMap`. The two are compatible, but that is not
proved here.

## References

* [Stacks Project, Tag 03G8](https://stacks.math.columbia.edu/tag/03G8)
* [Stacks Project, Tag 03G1](https://stacks.math.columbia.edu/tag/03G1)
* [Stacks Project, Tag 03G2](https://stacks.math.columbia.edu/tag/03G2)
* [Stacks Project, Tag 03G6](https://stacks.math.columbia.edu/tag/03G6)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    {X Y : AlgebraicSpaces B S hS} (f : X ⟶ Y) (V : SmallEtale B S hS Y.1)

/-! ### A chart of `Y` which is the identity -/

variable (hV : IsIso ((comparisonFunctor B S hS Y).obj V).1.hom)

/-- **The cartesian base change of an identity chart is terminal.**  If the algebraic space over
`Y` attached to the étale chart `V` by Stacks 03G1 has an invertible structure morphism, then its
base change along `f` is a terminal object of the spaces-étale site of `X`. -/
noncomputable def isTerminal_chartBaseChange_of_isIso :
    IsTerminal (chartBaseChange B S hS f V) :=
  haveI := hV
  SpacesEtale.isTerminal_of_isIso B S hS _
    (((spacesBaseChange B S hS f).isPullback
      ((comparisonFunctor B S hS Y).obj V)).isIso_snd_of_isIso)

/-- The index of the limit computing the sections of the direct image over `V` attached to an
étale chart `U` of `X`: the unique arrow from `U` into the terminal object `X ×_Y V` of the
spaces-étale site of `X`. -/
noncomputable def terminalChartIndex (U : SmallEtale B S hS X.1) :
    StructuredArrow (op (chartBaseChange B S hS f V)) (comparisonFunctor B S hS X).op :=
  StructuredArrow.mk ((isTerminal_chartBaseChange_of_isIso B S hS f V hV).from
    ((comparisonFunctor B S hS X).obj U)).op

/-- **The morphism of schemes attached to an index of the limit depends only on its chart**: it
is the one attached to the index `AlgebraicGeometry.Space.terminalChartIndex` of that chart. -/
theorem chartBaseChangeMap_terminalChartIndex
    (j : StructuredArrow (op (chartBaseChange B S hS f V)) (comparisonFunctor B S hS X).op) :
    chartBaseChangeMap B S hS f V j =
      chartBaseChangeMap B S hS f V (terminalChartIndex B S hS f V hV j.right.unop) := by
  have h : j.hom.unop = (terminalChartIndex B S hS f V hV j.right.unop).hom.unop :=
    (isTerminal_chartBaseChange_of_isIso B S hS f V hV).hom_ext _ _
  simp only [chartBaseChangeMap]
  rw [h]
  rfl

/-- Pullback of regular functions to an étale chart of `X` does not depend on the index of the
limit, only on the chart. -/
theorem chartPullback_terminalChartIndex
    (j : StructuredArrow (op (chartBaseChange B S hS f V)) (comparisonFunctor B S hS X).op)
    (a : ToType ((structureRingSheaf B S hS Y).obj.obj (op V))) :
    chartPullback B S hS f V j a =
      chartPullbackRingHom B S hS f V (terminalChartIndex B S hS f V hV j.right.unop) a :=
  congrArg (fun m ↦ (Scheme.Γ.map ((BigFppfOver.toScheme B S hS).map m).op).hom a)
    (chartBaseChangeMap_terminalChartIndex B S hS f V hV j)

/-! ### The regular functions on the chart as the global functions of `X` -/

/-- **Pullback of the regular functions on an identity chart `V` of `Y` to the global regular
functions of `X`**: a function on `V` goes to the family of its pullbacks along the morphisms of
schemes `U ⟶ V` induced by the étale charts `U` of `X`. -/
noncomputable def terminalChartPullback :
    ToType ((structureRingSheaf B S hS Y).obj.obj (op V)) →+* globalFunctions B S hS X.1 where
  toFun a := ⟨fun U ↦ chartPullbackRingHom B S hS f V
      (terminalChartIndex B S hS f V hV U.unop) a, by
    intro U W h
    exact (congrArg (fun φ ↦ φ a) (chartPullback_comp B S hS f V
      (j₁ := terminalChartIndex B S hS f V hV U.unop)
      (j₂ := terminalChartIndex B S hS f V hV W.unop)
      (StructuredArrow.homMk h (Quiver.Hom.unop_inj
        ((isTerminal_chartBaseChange_of_isIso B S hS f V hV).hom_ext _ _))))).symm⟩
  map_one' := Subtype.ext (funext fun _ ↦ map_one _)
  map_mul' a b := Subtype.ext (funext fun _ ↦ map_mul _ a b)
  map_zero' := Subtype.ext (funext fun _ ↦ map_zero _)
  map_add' a b := Subtype.ext (funext fun _ ↦ map_add _ a b)

end AlgebraicGeometry.Space

end
