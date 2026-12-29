/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/ChartTransNonNested/TwistCocycleSections.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import SchemeTheory.ConstructionsOfSchemes.ChartTransNonNested.RelativeProj
public import SchemeTheory.ConstructionsOfSchemes.ChartTransNonNested.TwistSectionOn

/-!
# The nested twist cocycle on homogeneous sections

For a sheaf of graded algebras `A` on a scheme `S` and affine opens `W ≤ U`, the comparison
morphism `cmpNested` between the direct images of the twisting sheaves along the relative-Proj
charts of `W` and of `U` is computed on the homogeneous sections: it carries the restriction of
`degreeSection (A.grading U) k c` to the restriction of
`degreeSection (A.grading W) k (A.res h c)`. The comparison morphisms for a nested triple then
compose on those sections.

## Implementation notes

Every junction here is stated at the level of variables and applied afterwards. That is not a
stylistic choice: each of `push_app_apply`, `push_app_apply_of`, `push_app_apply_top` and
`push_app_apply_cmp` exhausts the elaborator's recursion limit when stated at the
concrete instance, even as an unascribed `have`, and costs nothing at variables. There is
exactly one match against a written type in the file.

Two further measurements are recorded because they cost real time. The unit factor of
`pushNested` must be identified with the plain restriction map it is
(`pushNestedUnit_app_apply`) rather than with the unit of `restrictAdjunction`: the latter is
built by a tactic block, so a single delta of the definition exceeds the kernel's deterministic
timeout. And statements must write `((Scheme.Modules.pushforward f).obj M).val.map` rather than
the reducibly equal abbreviation `(pushforwardVal f M).map`, which sends the final match past
`maxRecDepth`.

## References

* [Stacks Project, Tag 01MZ](https://stacks.math.columbia.edu/tag/01MZ)
* [Stacks Project, Tag 01NO](https://stacks.math.columbia.edu/tag/01NO)
-/

open CategoryTheory TopologicalSpace Opposite AlgebraicGeometry
open AlgebraicGeometry.ProjectiveSpectrum.Proj
open DCAG.AlgebraicGeometry.RelativeProjBridge
open DCAG.AlgebraicGeometry.RelativeProj
open DCAG.AlgebraicGeometry.ProjTwistSections
open DCAG.AlgebraicGeometry.ChartTransNonNested
open DCAG.AlgebraicGeometry.ChartTransRelativeProj

namespace DCAG.AlgebraicGeometry.ChartTransRelativeProj

attribute [local implicit_reducible] TopCat.Sheaf sheafCompose AlgebraicGeometry.Proj
attribute [local instance_reducible] ProjectiveSpectrum.top

universe u

/-! ### The comparison for a nested pair of affine opens, on a homogeneous global section -/

section Concrete

open DCAG.AlgebraicGeometry.ProjInclusionTwist
open DCAG.AlgebraicGeometry.PullbackUnit

variable {S : Scheme.{u}} (A : SheafGradedAlgebra S) (W U : S.Opens) (h : W ≤ U)
  (hW : IsAffineOpen W) (hU : IsAffineOpen U)

/-- The unit factor of the comparison is a restriction map on sections: over `V`, the restriction
from the preimage of `V` in the chart of `U` to the image of its preimage in the chart of `W`.

This is the only form of that identification the kernel will check. Identifying
`pushNestedUnit` with the pushforward of `(restrictAdjunction _).unit.app _` — which is its
definition — exceeds the kernel's deterministic timeout; identifying it with the restriction map
that unit *is* costs three seconds. See `restrictUnit_app'`. -/
public theorem pushNestedUnit_app_apply (n : ℤ) (V : (relativeProj A).scheme.Opens)
    (i₀ : (projInclusionMap A W U h hW hU ''ᵁ
        (projInclusionMap A W U h hW hU ⁻¹ᵁ ((relativeProj A).chart U hU ⁻¹ᵁ V))) ⟶
      ((relativeProj A).chart U hU ⁻¹ᵁ V))
    (s : (pushforwardVal ((relativeProj A).chart U hU)
      (twistingSheaf (A.grading U) n)).obj (op V)) :
    (pushNestedUnit A W U h hW hU n).val.app (op V) s =
      (twistingSheaf (A.grading U) n).val.map i₀.op s :=
  rfl

/-- The three tail factors of the comparison, spelled out. -/
public theorem pushNestedTail_eq (n : ℤ) :
    pushNestedTail A W U h hW hU n =
      (Scheme.Modules.pushforwardComp (projInclusionMap A W U h hW hU)
            ((relativeProj A).chart U hU)).app
          ((Scheme.Modules.restrictFunctor (projInclusionMap A W U h hW hU)).obj
            (twistingSheaf (A.grading U) n)) ≪≫
        (Scheme.Modules.pushforwardCongr
              ((relativeProj A).chart_transition W U h hW hU)).app
            ((Scheme.Modules.restrictFunctor (projInclusionMap A W U h hW hU)).obj
              (twistingSheaf (A.grading U) n)) ≪≫
          (Scheme.Modules.pushforward ((relativeProj A).chart W hW)).mapIso
            ((Scheme.Modules.restrictFunctorIsoPullback
                  (projInclusionMap A W U h hW hU)).app
                (twistingSheaf (A.grading U) n) ≪≫
              projInclusionTwistIso A W U h hW hU n) :=
  rfl

end Concrete

end DCAG.AlgebraicGeometry.ChartTransRelativeProj
