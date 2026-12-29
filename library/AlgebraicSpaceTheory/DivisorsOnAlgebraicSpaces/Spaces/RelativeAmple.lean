/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/RelativeAmple.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.SheavesOfModules.Ample.DescentStep
public import SchemeTheory.MorphismsOfSchemes.RelativeAmple.Basic
public import SchemeTheory.MorphismsOfSchemes.QuasiAffineSource.Basic
public import SchemeTheory.PropertiesOfSchemes.AmpleAndExtension.Separated
public import SchemeTheory.PropertiesOfSchemes.AmpleBridge.Basic
public import SchemeTheory.MorphismsOfSchemes.RelativeVeryAmple.TensorPower
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ChartModuleRestriction
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.EtaleLocalRingFibreProduct
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.QuasiAffine
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.QuasiCompact
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.QuasiAffineTfaeComplete
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.SeparatedCriteria
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleModulePullbackComp
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.StructureSheafChartRestriction
import Preliminaries.Tags.EgaSgaAttribute

/-!
# Relatively ample invertible modules on an algebraic space

An invertible module on an algebraic space `X` is ample relative to `f : X ⟶ Y` when `f` is
representable and, for every scheme `Z` over `Y`, the pullback of the module to the scheme
`X ×_Y Z` is ample relative to `X ×_Y Z ⟶ Z` in the sense of Stacks 01VH.

## Main definitions

* `AlgebraicGeometry.Space.idEtaleChart`: a scheme over the base, read as the identity étale
  chart of the algebraic space it represents.

## Implementation notes

**Base changes are quantified as cartesian squares.** A morphism `Z ⟶ Y` from a scheme need
not come with a chosen fibre product `X ×_Y Z`, and when `f` is representable that fibre
product is a scheme only up to isomorphism. The condition is therefore stated for every
cartesian square whose two left-hand corners are representable: for schemes `T` and `U` over
the base, a morphism `yoneda.obj T ⟶ Y`, and a cartesian square identifying `yoneda.obj U`
with the fibre product, the pullback of the module to `U` is ample relative to `U ⟶ T`.
Representability of `f` guarantees that such a square exists over every `Z ⟶ Y`, and any two
of them are isomorphic, so this is the source's condition.

**The module on the base change.** The pullback of a module on `X` along a morphism of
algebraic spaces is `AlgebraicGeometry.Space.modulePullback` of Stacks 03LU, which produces a
module on the small étale site of the source. Since the source here is the algebraic space
represented by a scheme `U`, the module is then read on the Zariski site of `U` by
`AlgebraicGeometry.Space.restrictToChartScheme` at the identity étale chart of `yoneda.obj U`,
which is what makes the scheme-level relative ampleness of Stacks 01VH apply to it.

**Invertibility of the base change is asserted, not assumed.** Relative ampleness of a module
on a scheme is only defined for an invertible module, so the condition on a base change has to
produce that invertibility. It is stated existentially rather than taken as a hypothesis on the
module upstairs: invertibility is a `Prop`, so by proof irrelevance `∃ h, P h` is `P h₀` for any
proof `h₀`, and the clause is exactly the source's "the pullback is ample". The definition
consequently does not assume `L` invertible — on an invertible `L` it is Stacks 0D31 verbatim,
and on a general `L` it is the same condition, which forces each base change to be invertible.

## References

* [Stacks Project, Tag 0D31](https://stacks.math.columbia.edu/tag/0D31)
* [Stacks Project, Tag 0D33](https://stacks.math.columbia.edu/tag/0D33)
* [Stacks Project, Tag 0D34](https://stacks.math.columbia.edu/tag/0D34)
* [Stacks Project, Tag 0GUQ](https://stacks.math.columbia.edu/tag/0GUQ)
* [Stacks Project, Tag 03HD](https://stacks.math.columbia.edu/tag/03HD)
* [Stacks Project, Tag 01VH](https://stacks.math.columbia.edu/tag/01VH)
* [Stacks Project, Tag 03LU](https://stacks.math.columbia.edu/tag/03LU)
* [Stacks Project, Tag 03G6](https://stacks.math.columbia.edu/tag/03G6)
* [Stacks Project, Tag 03WL](https://stacks.math.columbia.edu/tag/03WL)
* [Stacks Project, Tag 0891](https://stacks.math.columbia.edu/tag/0891)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-! ### A scheme as the identity chart of the algebraic space it represents -/

/-- The identity morphism of the algebraic space represented by a scheme `U` over the base,
read as an étale chart of that algebraic space: the identity of a representable presheaf is a
representable étale morphism. -/
def idEtaleChart (U : BigFppfOver B S hS) : SmallEtale B S hS (yoneda.obj U) :=
  ⟨CostructuredArrow.mk (𝟙 (yoneda.obj U)), by
    apply presheaf_id_of_iso B S hS
    intro V W f hf
    have : IsIso f := hf
    change Etale ((BigFppfOver.toScheme B S hS).map f)
    infer_instance⟩

end AlgebraicGeometry.Space

end
