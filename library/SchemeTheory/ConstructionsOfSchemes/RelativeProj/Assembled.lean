/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/RelativeProj/Assembled.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library.
-/
module

public import Preliminaries.Tags.EgaSgaAttribute
public import SchemeTheory.ConstructionsOfSchemes.RelativeProjBridge.Basic
public import SchemeTheory.ConstructionsOfSchemes.RelativeProjGeneral.Basic

/-!
# The relative `Proj` of a quasi-coherent graded algebra

Let `A` be a quasi-coherent graded algebra on `S`.  The schemes `Proj Γ(U, A)`, for the
affine opens `U` of `S`, glue to a scheme `Proj_S(A)` over `S` whose part over `U` is
`Proj Γ(U, A)`.

## Main definitions

* `DCAG.AlgebraicGeometry.RelativeProj.projInclusionToOpen`: the morphism `Proj Γ(U, A) ⟶ U`.
* `DCAG.AlgebraicGeometry.RelativeProj.projInclusionMap`: the morphism `Proj Γ(U, A) ⟶ Proj Γ(V, A)`
  for affine opens `U ⊆ V`.
* `DCAG.AlgebraicGeometry.RelativeProj.RelativeProjData`: a scheme over `S` with such charts.
* `DCAG.AlgebraicGeometry.RelativeProj.relativeProj`: the scheme `Proj_S(A)`, with its charts.

## Main results

* `DCAG.AlgebraicGeometry.RelativeProj.projInclusionDomain_eq_top`: the restriction map
  `Γ(V, A) → Γ(U, A)` induces a morphism on all of `Proj Γ(U, A)`.
* `DCAG.AlgebraicGeometry.RelativeProj.projInclusion_isPullback`: `Proj Γ(U, A)` is the part of
  `Proj Γ(V, A)` over `U`.

## References

* [Stacks Project, Tag 01NN](https://stacks.math.columbia.edu/tag/01NN)
* [Stacks Project, Tag 01NO](https://stacks.math.columbia.edu/tag/01NO)
* [Stacks Project, Tag 01NQ](https://stacks.math.columbia.edu/tag/01NQ)

-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open DCAG.AlgebraicGeometry.ProjShared DCAG.AlgebraicGeometry.RelativeProj
open DCAG.AlgebraicGeometry.RelativeProjBridge

namespace DCAG.AlgebraicGeometry.RelativeProj

universe u

variable {S : Scheme.{u}} (A : SheafGradedAlgebra S)

/-- For affine opens `U ⊆ V`, the restriction map `Γ(V, A) → Γ(U, A)` induces a morphism on all of
`Proj Γ(U, A)`. -/
@[stacks 01NO "the everywhere-defined morphism"]
theorem projInclusionDomain_eq_top (U V : S.Opens) (h : U ≤ V)
    (hU : IsAffineOpen U) (hV : IsAffineOpen V) :
    mapDomain (A.grading V) (A.grading U) (A.res h) = ⊤ :=
  RelativeProjGeneral.mapDomain_res_eq_top_of_le_opens A.toGradedAlgebra
    (U := ⟨U, hU⟩) (V := ⟨V, hV⟩) h

/-- The morphism `Proj Γ(U, A) ⟶ U` for an affine open `U`. -/
def projInclusionToOpen (U : S.Opens) (hU : IsAffineOpen U) :
    AlgebraicGeometry.Proj (A.grading U) ⟶ U.toScheme :=
  A.toGradedAlgebra.toOpen ⟨U, hU⟩

/-- The morphism `Proj Γ(U, A) ⟶ Proj Γ(V, A)` for affine opens `U ⊆ V`. -/
def projInclusionMap (U V : S.Opens) (h : U ≤ V) (hU : IsAffineOpen U)
    (hV : IsAffineOpen V) :
    AlgebraicGeometry.Proj (A.grading U) ⟶ AlgebraicGeometry.Proj (A.grading V) :=
  A.toGradedAlgebra.transition (U := ⟨U, hU⟩) (V := ⟨V, hV⟩) h
    (projInclusionDomain_eq_top A U V h hU hV)

/-- For affine opens `U ⊆ V`, the scheme `Proj Γ(U, A)` is the inverse image of `U` in
`Proj Γ(V, A)`. -/
@[stacks 01NO "the cartesian square"]
theorem projInclusion_isPullback (U V : S.Opens) (h : U ≤ V)
    (hU : IsAffineOpen U) (hV : IsAffineOpen V) :
    IsPullback (projInclusionMap A U V h hU hV) (projInclusionToOpen A U hU)
      (projInclusionToOpen A V hV) (S.homOfLE h) :=
  RelativeProjGeneral.isPullback_transition_of_le_opens A.toGradedAlgebra
    (U := ⟨U, hU⟩) (V := ⟨V, hV⟩) h _

/-- A scheme over `S` with charts `Proj Γ(U, A)` for the affine opens `U` of `S`, each the inverse
image of `U`, that are compatible with `Proj Γ(U, A) ⟶ Proj Γ(V, A)` for `U ⊆ V`. -/
structure RelativeProjData where
  /-- The relative `Proj`. -/
  scheme : Scheme.{u}
  /-- Its structure morphism to the base. -/
  toBase : scheme ⟶ S
  /-- The chart over an affine open of the base. -/
  chart (U : S.Opens) (hU : IsAffineOpen U) :
    AlgebraicGeometry.Proj (A.grading U) ⟶ scheme
  /-- Each chart is the inverse image of its affine open. -/
  chart_isPullback (U : S.Opens) (hU : IsAffineOpen U) :
    IsPullback (chart U hU) (projInclusionToOpen A U hU) toBase U.ι
  /-- The charts are compatible with the morphisms induced by restriction. -/
  chart_transition (U V : S.Opens) (h : U ≤ V) (hU : IsAffineOpen U) (hV : IsAffineOpen V) :
    projInclusionMap A U V h hU hV ≫ chart V hV = chart U hU

/-- The relative `Proj` of a quasi-coherent graded algebra `A` on `S`, with its charts. -/
@[stacks 01NQ, ega "II 3.1.2" "existence", ega "II 8.3.1"]
def relativeProj : RelativeProjData A where
  scheme := RelativeProjGlue.relativeProj A.toGradedAlgebra
  toBase := RelativeProjGlue.relativeProjToBase A.toGradedAlgebra
  chart U hU := RelativeProjGlue.chart A.toGradedAlgebra ⟨U, hU⟩
  chart_isPullback U hU := (RelativeProjGlue.isPullback_chart A.toGradedAlgebra ⟨U, hU⟩).flip
  chart_transition U V h hU hV :=
    RelativeProjGeneral.transition_comp_chart_of_le_opens A.toGradedAlgebra
      (U := ⟨U, hU⟩) (V := ⟨V, hV⟩) h _

end DCAG.AlgebraicGeometry.RelativeProj
