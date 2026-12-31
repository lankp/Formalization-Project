/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/DescendingProperties/AffineMorphismDescent.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.AffineMorphism
public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.BaseChangeLimitsConvention

/-!
# The site convention for the base change of a system of bases

The convention of [Stacks Project, Tag 07SD], that every ring considered has its spectrum in the big
fppf site, passes from a system `(B_i)` of algebraic spaces to the system `(B_i ×_{B₀} T)` for a
morphism `T ⟶ B₀` to a stage.

## Main results

* `Space.MorphismDescentSituation.siteContainsBaseChangeLimits_stagesBaseChangeSystem`: if the
  system of bases satisfies the site convention, then so does the system `B_i ×_{B₀} T` for a
  morphism `t : T ⟶ B₀`.

## References

* [Stacks Project, Tag 084W](https://stacks.math.columbia.edu/tag/084W)
* [Stacks Project, Tag 07SD](https://stacks.math.columbia.edu/tag/07SD)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite

universe u

namespace AlgebraicGeometry.Space.MorphismDescentSituation

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}
  {I : Type u} [Preorder I] [IsDirected I (· ≤ ·)]
  (D : MorphismDescentSituation B S hS I)

/-- If the system of bases satisfies the site convention, then so does the system `B_i ×_{B₀} T` for
a morphism `t : T ⟶ B₀`. -/
theorem siteContainsBaseChangeLimits_stagesBaseChangeSystem
    (hconv : SiteContainsBaseChangeLimits B S hS D.base)
    {T : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (t : T ⟶ D.base.obj (op D.initial)) :
    SiteContainsBaseChangeLimits B S hS (D.stagesBaseChangeSystem t) :=
  (hconv.comp_subtypeGe D.initial).baseChangeOverSystem (stagesBaseToInitial D) t

end AlgebraicGeometry.Space.MorphismDescentSituation
