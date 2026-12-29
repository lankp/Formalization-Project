/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Quot/StructureModuleEndomorphisms.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.RelativeAmple
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Quot.CoherentStack
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Quot.PicardFunctor
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Quot.PicardStackSection
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ChartDiagramBaseChangeComparison
public import Preliminaries.Categories.Comma.CostructuredArrowIsoTerminal
public import Preliminaries.ModulesOnSites.Sheaf.RingedToposPullbackUnit
public import Preliminaries.Tags.StacksAttribute
public import SchemeTheory.Descent.BigSiteColimits.PresentationLifting

/-!
# Endomorphisms of the structure module of a scheme regarded as an algebraic space

Let `V` be a scheme of the big fppf site over `S`, regarded as the algebraic space
`schemeSpace V`.  The endomorphisms of the structure module `𝒪_V` on the small étale site of
that algebraic space are the global regular functions `Γ(V, 𝒪_V)`, the endomorphism `f`
corresponding to its value `f(1)` over the identity chart.  This identification turns composition
into multiplication, identifies the automorphisms of `𝒪_V` with the units of `Γ(V, 𝒪_V)`, and is
compatible with inverse image along a morphism `g : V' ⟶ V` of schemes, which acts on global
functions by `g^♯ : Γ(V, 𝒪_V) ⟶ Γ(V', 𝒪_{V'})`.

## Main definitions

* `AlgebraicGeometry.Space.idEtaleChartIsTerminal`: the identity chart of a scheme is a terminal
  object of the small étale site of the algebraic space it represents.
* `AlgebraicGeometry.Space.structureModuleHomEquiv`: morphisms `𝒪_V ⟶ M` are the sections of
  `M` over the identity chart.

## Implementation notes

The identification of morphisms out of `𝒪_V` with sections over the identity chart is Mathlib's
`SheafOfModules.unitHomEquiv` (morphisms out of the free module of rank one are global
sections) followed by `PresheafOfModules.sectionsEquivObjOfIsTerminal`: the identity chart
`CostructuredArrow.mk (𝟙 (yoneda.obj V))` is terminal, so a global section is its value there.
The structure ring over the identity chart is `Γ(V, ⊤)` by definition, so
`AlgebraicGeometry.Space.structureModuleEndEquiv` lands in `Γ(V, ⊤)` with no transport.

The compatibility with inverse image is computed at the diagram
`AlgebraicGeometry.Space.idEtaleChartDiagram` of the two identity charts with vertical morphism
`g`, where restriction of functions is `g^♯` by definition.

## References

* [Stacks Project, Tag 03LU](https://stacks.math.columbia.edu/tag/03LU)
* [Stacks Project, Tag 0D2A](https://stacks.math.columbia.edu/tag/0D2A)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite

universe u

namespace AlgebraicGeometry.Space

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

variable (B S hS) in
/-- The identity chart of a scheme is terminal in the small étale site of the algebraic space it
represents. -/
def idEtaleChartIsTerminal (V : BigFppfOver B S hS) : IsTerminal (idEtaleChart B S hS V) :=
  ObjectProperty.isTerminal_of_isTerminal_obj _
    (CostructuredArrow.mkIdTerminal (S := yoneda) (Y := V))

/-- **Morphisms out of the structure module of a scheme are the sections over the identity
chart**: a morphism `f : 𝒪_V ⟶ M` corresponds to `f(1)` over the identity chart. -/
def structureModuleHomEquiv (V : BigFppfOver B S hS)
    (M : Modules.{u, u} B S hS ((schemeSpaceFunctor B S hS).obj V).1
      ((schemeSpaceFunctor B S hS).obj V).2) :
    (structureModule ((schemeSpaceFunctor B S hS).obj V) ⟶ M) ≃
      M.val.obj (op (idEtaleChart B S hS V)) :=
  (SheafOfModules.unitHomEquiv M).trans
    (PresheafOfModules.sectionsEquivObjOfIsTerminal M.val (idEtaleChartIsTerminal B S hS V))

/-- The morphisms out of the structure module of a scheme form a `u`-small type. -/
instance small_structureModule_hom (V : BigFppfOver B S hS)
    (M : Modules.{u, u} B S hS ((schemeSpaceFunctor B S hS).obj V).1
      ((schemeSpaceFunctor B S hS).obj V).2) :
    Small.{u} (structureModule ((schemeSpaceFunctor B S hS).obj V) ⟶ M) :=
  small_of_injective (structureModuleHomEquiv V M).injective

/-- The isomorphisms out of the structure module of a scheme form a `u`-small type. -/
instance small_structureModule_iso (V : BigFppfOver B S hS)
    (M : Modules.{u, u} B S hS ((schemeSpaceFunctor B S hS).obj V).1
      ((schemeSpaceFunctor B S hS).obj V).2) :
    Small.{u} (structureModule ((schemeSpaceFunctor B S hS).obj V) ≅ M) :=
  small_of_injective (f := fun e : structureModule ((schemeSpaceFunctor B S hS).obj V) ≅ M ↦ e.hom)
    fun _ _ h ↦ Iso.ext h

end AlgebraicGeometry.Space

end
