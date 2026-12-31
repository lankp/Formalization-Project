/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Flatness/FlatteningInjective.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import SchemeTheory.MoreOnFlatness.FlatteningInjectiveCriterion
public import SchemeTheory.MoreOnFlatness.FlatteningInjectiveTensorUnit
public import SchemeTheory.MoreOnFlatness.WeaklyAssociatedTensorPullbackFibre

/-!
# The unit of a flat morphism through the relative assassin

Let $X$ be locally of finite type over a scheme $S$, let $g : X' → X$ be flat and let $F$ be a
quasi-coherent $\mathcal O_X$-module of finite type that is flat over $S$. If the image of $g$
contains the relative assassin of $F$ over $S$, then $F → g_* g^* F$ is injective.

## Main results

* `AlgebraicGeometry.weaklyAssociatedPoints_subset_relativeAssassin`: the weakly associated points
  of $F$ are in the relative assassin
* `AlgebraicGeometry.mono_pullbackPushforwardUnit_of_relativeAssassin_subset_range`: the statement
  above

## References

* [Stacks Project, Tag 05IJ](https://stacks.math.columbia.edu/tag/05IJ)
* [Stacks Project, Tag 05PD](https://stacks.math.columbia.edu/tag/05PD)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open DCAG.RingedSpace

universe u

namespace AlgebraicGeometry

/-- Let `f : X ⟶ S` be locally of finite type and let `F` be a quasi-coherent module of finite type
that is flat over `S`. Every weakly associated point of `F` is in the relative assassin of `F` over
`S`. -/
theorem weaklyAssociatedPoints_subset_relativeAssassin {X S : Scheme.{u}} (f : X ⟶ S)
    [LocallyOfFiniteType f] (F : X.Modules) [F.IsQuasicoherent] [F.IsFiniteType]
    (hF : IsFlatOver f.toLRSHom.toShHom F) :
    DCAG.Divisors.weaklyAssociatedPoints F ⊆ DCAG.Divisors.relativeAssassin f F := fun x hx =>
  DCAG.Divisors.mem_relativeAssassin_of_isWeaklyAssociatedPoint_tensorPullback_of_finiteType
    f F (structureSheafModule S) x (hF x)
    ((isWeaklyAssociatedPoint_tensorPullback_structureSheaf_iff f F x).mpr hx)

/-- Let `f : X ⟶ S` be locally of finite type, let `g : X' ⟶ X` be flat and let `F` be a
quasi-coherent module of finite type that is flat over `S`. If the image of `g` contains the
relative assassin of `F` over `S`, then `F ⟶ g_* g^* F` is a monomorphism. -/
@[stacks 05PD "injectivity"]
theorem mono_pullbackPushforwardUnit_of_relativeAssassin_subset_range
    {X' X S : Scheme.{u}} (f : X ⟶ S) (g : X' ⟶ X)
    [LocallyOfFiniteType f] [Flat g]
    (F : X.Modules) [F.IsQuasicoherent] [F.IsFiniteType]
    (hF : IsFlatOver f.toLRSHom.toShHom F)
    (hAss : DCAG.Divisors.relativeAssassin f F ⊆ Set.range g.base) :
    Mono ((Scheme.Modules.pullbackPushforwardAdjunction g).unit.app F) :=
  mono_pullbackPushforwardUnit_of_weaklyAssociatedPoints_subset_range g F
    fun _ hx => hAss (weaklyAssociatedPoints_subset_relativeAssassin f F hF hx)

end AlgebraicGeometry

end
