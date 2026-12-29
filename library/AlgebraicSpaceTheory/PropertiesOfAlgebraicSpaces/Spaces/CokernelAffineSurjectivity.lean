/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/CokernelAffineSurjectivity.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.QuasicoherentCokernelsOnSite

/-!
# Surjectivity on affine-chart sections from a uniform hypothesis

Let `F` be an algebraic space over a scheme `S` contained in a big fppf site `B`, and let
`Modules.{u, u} B S hS F hF` be its `𝒪_F`-modules. The statements of this file take a hypothesis
`h03DW`: every epimorphism of `𝒪_F`-modules whose kernel is cartesian on affine charts
(`AlgebraicGeometry.Space.IsCartesianOnAffineCharts`) is surjective on the sections over every
affine étale chart. From it they derive the surjectivity hypotheses `hpi` and `him` of
`AlgebraicGeometry.Space.isQuasicoherentOnSite_cokernel_of_isCartesian` and `h03DW` of
`AlgebraicGeometry.Space.isQuasicoherent_middle_of_shortExact` and
`AlgebraicGeometry.Space.isQuasicoherent_right_of_shortExact`.

## Main results

* `AlgebraicGeometry.Space.isCartesianOnAffineCharts_kernel_factorThruImage`: the kernel of the
  canonical epimorphism of `f` onto its image is cartesian on affine charts as soon as the source
  and target of `f` are.
* `AlgebraicGeometry.Space.surjective_g_val_app_of_shortExact`: the right-hand map of a
  short exact sequence is surjective on the sections over affine charts.

## References

* [Stacks Project, Tag 03DW](https://stacks.math.columbia.edu/tag/03DW)
* [Stacks Project, Tag 03DX](https://stacks.math.columbia.edu/tag/03DX)
* [Stacks Project, Tag 03M1](https://stacks.math.columbia.edu/tag/03M1)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite

universe u m

namespace AlgebraicGeometry.Space

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}
    {F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} {hF : IsAlgebraicSpace B S hS F}

/-! ### The kernel of the canonical epimorphism onto the image -/

/-- The kernel of the canonical epimorphism of `f` onto its image is cartesian on affine charts
as soon as the source and the target of `f` are. -/
theorem isCartesianOnAffineCharts_kernel_factorThruImage
    {M N : Modules.{u, u} B S hS F hF} (f : M ⟶ N)
    (hM : IsCartesianOnAffineCharts M) (hN : IsCartesianOnAffineCharts N) :
    IsCartesianOnAffineCharts (kernel (Abelian.factorThruImage f)) :=
  IsCartesianOnAffineCharts.of_iso
    (kernelIsoOfEq (Abelian.image.fac f).symm ≪≫
      kernelCompMono (Abelian.factorThruImage f) (Abelian.image.ι f))
    (isCartesianOnAffineCharts_kernel f hM hN)

/-! ### Surjectivity on affine-chart sections -/

/-- If every epimorphism of `𝒪_F`-modules whose kernel is cartesian on affine charts is
surjective on the sections over affine étale charts, then so is the right-hand map of a short
exact sequence whose left-hand term is cartesian on affine charts. -/
theorem surjective_g_val_app_of_shortExact
    (T : ShortComplex (Modules.{u, u} B S hS F hF)) (hT : T.ShortExact)
    (h03DW : ∀ {P Q : Modules.{u, u} B S hS F hF} (q : P ⟶ Q), Epi q →
      IsCartesianOnAffineCharts (kernel q) → ∀ W : SmallEtale B S hS F,
        IsAffine ((SmallEtale.toOver B S hS F ⋙ BigFppfOver.toScheme B S hS).obj W) →
          Function.Surjective (q.val.app (op W)))
    (h₁ : IsCartesianOnAffineCharts T.X₁) (U : SmallEtale B S hS F)
    (hU : IsAffine ((SmallEtale.toOver B S hS F ⋙ BigFppfOver.toScheme B S hS).obj U)) :
    Function.Surjective (T.g.val.app (op U)) := by
  obtain ⟨e, -⟩ := SheafOfModules.exists_isKernelIso_of_shortExact hT
  exact h03DW T.g hT.epi_g (IsCartesianOnAffineCharts.of_iso e h₁) U hU

end AlgebraicGeometry.Space

end
