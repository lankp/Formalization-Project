/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/RelativeProjGradedIdeal/IsoClause.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import SchemeTheory.Divisors.Morphism.KerChart
public import SchemeTheory.Divisors.RelativeProjGradedIdeal.DegreeDefs
public import SchemeTheory.Divisors.RelativeProjGradedIdeal.Kernel

/-!
# A closed subscheme of a relative `Proj` as `Proj` of a quotient, on charts

Let `𝒜` be a quasi-coherent graded algebra over a scheme `S`, let `ℐ` be a graded ideal with
quasi-coherent pieces and let `i : Z ⟶ Proj_S(𝒜)` be a closed immersion. If `i` and `Proj_S(𝒜/ℐ) ⟶
Proj_S(𝒜)` have the same kernel ideal sheaf, then `Z` is `Proj_S(𝒜/ℐ)` over `Proj_S(𝒜)`. The
equality of the kernels may be checked on the charts over affine opens of `S`.

## Main definitions

* `…RelativeProjGradedIdeal.gradedQuotientPresentationOfKerEq`: a closed subscheme of `Proj_S(𝒜)`
  with the same kernel ideal sheaf as `Proj_S(𝒜/ℐ) ⟶ Proj_S(𝒜)` is presented by the quotient `𝒜/ℐ`

## Main results

* `…RelativeProjGradedIdeal.ker_eq_quotAmbientHom_of_forall_chart`: a closed subscheme of
  `Proj_S(𝒜)` has the same kernel ideal sheaf as `Proj_S(𝒜/ℐ) ⟶ Proj_S(𝒜)` if over every affine open
  of the base the two have the same kernel on the chart
* `…RelativeProjGradedIdeal.gradedQuotientPresentationKernelOfForallChart`

## References

* [Stacks Project, Tag 01NN](https://stacks.math.columbia.edu/tag/01NN)
* [Stacks Project, Tag 0801](https://stacks.math.columbia.edu/tag/0801)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace Opposite
open DCAG.AlgebraicGeometry.RelativeProj
open DCAG.AlgebraicGeometry.RelativeProjBridge
open DCAG.AlgebraicGeometry.RelativeProjMapDomain

namespace DCAG.AlgebraicGeometry.RelativeProjGradedIdeal

universe u

variable {S : Scheme.{u}} (𝒜 : SheafGradedAlgebra S)

/-! ### Presentations from the equality of kernel ideal sheaves -/

variable (ℐ : GradedIdeal 𝒜) (hqc : IsQuasicoherentQuotPieces 𝒜 ℐ)
  (hℐ : ∀ n : ℤ, ((ℐ.piece n).toSheafOfModules : S.Modules).IsQuasicoherent)

/-- A closed subscheme of `Proj_S(𝒜)` with the same kernel ideal sheaf as `Proj_S(𝒜/ℐ) ⟶ Proj_S(𝒜)`
is presented by the quotient `𝒜/ℐ` ([Stacks, Tag 0801]). -/
public def gradedQuotientPresentationOfKerEq {Z : Scheme.{u}}
    (i : Z ⟶ (relativeProj 𝒜).scheme) [IsClosedImmersion i]
    (h : i.ker = (quotAmbientHom 𝒜 ℐ hqc hℐ).ker) :
    GradedQuotientPresentation 𝒜 i :=
  haveI : IsClosedImmersion (quotAmbientHom 𝒜 ℐ hqc hℐ) :=
    isClosedImmersion_quotAmbientHom 𝒜 ℐ hqc hℐ
  { target := quotSheafGradedAlgebra 𝒜 ℐ hqc
    hom := quotMk 𝒜 ℐ hqc
    surjective := surjectiveOnAffineSections_quotMk 𝒜 ℐ hqc hℐ
    iso := KerChart.isoOfKerEq (quotAmbientHom 𝒜 ℐ hqc hℐ) i h.symm
    iso_comp := KerChart.isoOfKerEq_hom_comp _ _ _ }

/-- A closed subscheme of `Proj_S(𝒜)` has the same kernel ideal sheaf as `Proj_S(𝒜/ℐ) ⟶ Proj_S(𝒜)`
if over every affine open of the base the two have the same kernel on the chart. -/
public theorem ker_eq_quotAmbientHom_of_forall_chart {Z : Scheme.{u}}
    (i : Z ⟶ (relativeProj 𝒜).scheme) [IsClosedImmersion i]
    (h : ∀ U : AffineOpen S,
      (pullback.snd i ((relativeProj 𝒜).chart U.1 U.2)).ker =
        (ProjBundleSurjection.chartMap
          (surjectiveOnAffineSections_quotMk 𝒜 ℐ hqc hℐ) U.1 U.2).ker) :
    i.ker = (quotAmbientHom 𝒜 ℐ hqc hℐ).ker := by
  have : IsClosedImmersion (quotAmbientHom 𝒜 ℐ hqc hℐ) :=
    isClosedImmersion_quotAmbientHom 𝒜 ℐ hqc hℐ
  exact KerChart.ker_eq_of_forall_chart i (quotAmbientHom 𝒜 ℐ hqc hℐ)
    (fun U : AffineOpen S => (relativeProj 𝒜).chart U.1 U.2)
    (fun _ => pullback.snd _ _) (fun _ => pullback.fst _ _)
    (fun _ => (IsPullback.of_hasPullback _ _).flip)
    (fun U => ProjBundleSurjection.chartMap
      (surjectiveOnAffineSections_quotMk 𝒜 ℐ hqc hℐ) U.1 U.2)
    (fun U => (relativeProj (quotSheafGradedAlgebra 𝒜 ℐ hqc)).chart U.1 U.2)
    (fun U => (ProjBundleSurjection.isPullback_chart
      (surjectiveOnAffineSections_quotMk 𝒜 ℐ hqc hℐ) U.1 U.2).flip)
    (ProjBundleSurjection.iSup_opensRange_chart_eq_top (relativeProj 𝒜)) h

/-- A closed subscheme of `Proj_S(𝒜)` which on the chart over every affine open of the base has the
same kernel ideal sheaf as the chart map of `𝒜 ⟶ 𝒜/ℐ` is presented by the quotient `𝒜/ℐ` ([Stacks,
Tag 0801]). -/
public def gradedQuotientPresentationOfForallChart {Z : Scheme.{u}}
    (i : Z ⟶ (relativeProj 𝒜).scheme) [IsClosedImmersion i]
    (h : ∀ U : AffineOpen S,
      (pullback.snd i ((relativeProj 𝒜).chart U.1 U.2)).ker =
        (ProjBundleSurjection.chartMap
          (surjectiveOnAffineSections_quotMk 𝒜 ℐ hqc hℐ) U.1 U.2).ker) :
    GradedQuotientPresentation 𝒜 i :=
  gradedQuotientPresentationOfKerEq 𝒜 ℐ hqc hℐ i
    (ker_eq_quotAmbientHom_of_forall_chart 𝒜 ℐ hqc hℐ i h)

/-! ### The same at the quotient by the kernel of a homomorphism -/

/-- A closed subscheme of `Proj_S(𝒜)` which on the chart over every affine open of the base has the
same kernel ideal sheaf as the chart map of `𝒜 ⟶ 𝒜/ker ψ` is presented by the quotient `𝒜/ker ψ`
([Stacks, Tag 0801]). -/
public def gradedQuotientPresentationKernelOfForallChart {ℬ : SheafGradedAlgebra S}
    (ψ : SheafGradedAlgebraHom 𝒜 ℬ) {Z : Scheme.{u}} (i : Z ⟶ (relativeProj 𝒜).scheme)
    [IsClosedImmersion i]
    (h : ∀ U : AffineOpen S,
      (pullback.snd i ((relativeProj 𝒜).chart U.1 U.2)).ker =
        (ProjBundleSurjection.chartMap
          (surjectiveOnAffineSections_quotMkKernel ψ) U.1 U.2).ker) :
    GradedQuotientPresentation 𝒜 i :=
  gradedQuotientPresentationOfForallChart 𝒜 (kernelGradedIdeal ψ)
    (isQuasicoherentQuotPieces_kernelGradedIdeal ψ)
    (isQuasicoherent_kernelGradedIdeal_piece ψ) i h

end DCAG.AlgebraicGeometry.RelativeProjGradedIdeal

end
