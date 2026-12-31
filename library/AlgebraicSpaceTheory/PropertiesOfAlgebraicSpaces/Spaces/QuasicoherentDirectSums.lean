/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/QuasicoherentDirectSums.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs.
-/
module

public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.QuasicoherentColimits
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.QuasicoherentGrothendieck
public import AlgebraicSpaceTheory.DescentAndAlgebraicSpaces.Spaces.QuasicoherentCartesianOnAffineCharts
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.CoproductCartesian

/-!
# Direct sums of quasi-coherent modules

A direct sum of quasi-coherent `𝒪_F`-modules on an algebraic space `F` is quasi-coherent (Stacks
03M1, part (1)), for modules in any universe and any index type.

## Main results

* `AlgebraicGeometry.Space.isQuasicoherentOnSite_of_isColimit_cofan`: for a colimit cofan.
* `AlgebraicGeometry.Space.isQuasicoherentOnSite_sigmaObj`: for the chosen coproduct.

## References

* [Stacks Project, Tag 03M1](https://stacks.math.columbia.edu/tag/03M1)
* [Stacks Project, Tag 03DX](https://stacks.math.columbia.edu/tag/03DX)
* [Stacks Project, Tag 0935](https://stacks.math.columbia.edu/tag/0935)
* [Stacks Project, Tag 0GNB](https://stacks.math.columbia.edu/tag/0GNB)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe w m u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    (F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u) (hF : IsAlgebraicSpace B S hS F)

/-- The point of a colimit cofan on quasi-coherent `𝒪_F`-modules is quasi-coherent (Stacks 03M1,
part (1)). -/
@[stacks 03M1 "(1) any direct sum of quasi-coherent 𝒪_X-modules is quasi-coherent"]
theorem isQuasicoherentOnSite_of_isColimit_cofan {ι : Type w} {G : ι → Modules.{u, m} B S hS F hF}
    (c : Cofan G) (hc : IsColimit c) (hG : ∀ i, (G i).IsQuasicoherentOnSite) :
    c.pt.IsQuasicoherentOnSite :=
  isQuasicoherentOnSite_of_isCartesianOnAffineCharts _
    (isCartesianOnAffineCharts_coproduct B S hS F hF c hc fun i ↦
      isCartesianOnAffineCharts_of_isQuasicoherentOnSite B S hS F hF _ (hG i))

/-- A direct sum of quasi-coherent `𝒪_F`-modules is quasi-coherent (Stacks 03M1, part (1)). -/
theorem isQuasicoherentOnSite_sigmaObj {ι : Type w} (G : ι → Modules.{u, m} B S hS F hF)
    [HasCoproduct G] (hG : ∀ i, (G i).IsQuasicoherentOnSite) : (∐ G).IsQuasicoherentOnSite :=
  isQuasicoherentOnSite_of_isColimit_cofan B S hS F hF _ (coproductIsCoproduct G) hG

end AlgebraicGeometry.Space
