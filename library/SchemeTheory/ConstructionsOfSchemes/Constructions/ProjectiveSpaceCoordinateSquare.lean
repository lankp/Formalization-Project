/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Constructions/ProjectiveSpaceCoordinateSquare.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import SchemeTheory.MorphismsOfSchemes.AmpleImmersionReduction.Charts
public import SchemeTheory.ConstructionsOfSchemes.AmpleImmersionReduction.Generation
public import SchemeTheory.ConstructionsOfSchemes.Constructions.ProjChartCocycle
public import SchemeTheory.ConstructionsOfSchemes.Constructions.ProjectiveSpaceCoordinates
public import SchemeTheory.ConstructionsOfSchemes.Constructions.ProjectiveSpaceGeneratingSections
public import SchemeTheory.ConstructionsOfSchemes.ProjPolyChart.MapDomain
public import SchemeTheory.ConstructionsOfSchemes.ProjectiveChart.Basic
public import SchemeTheory.ConstructionsOfSchemes.ProjectiveFromSections.Morphism
public import Preliminaries.CommutativeAlgebra.SymmetricFree.Basic
public import SchemeTheory.ConstructionsOfSchemes.TwistPullbackRatio.Basic
import SchemeTheory.ConstructionsOfSchemes.AffineAlgebraEquivalence2.RelativeSpec
import SchemeTheory.Schemes.AffinePreimageGluing
import SchemeTheory.ConstructionsOfSchemes.RelativeSpecEssSurj.Basic
import SchemeTheory.ConstructionsOfSchemes.RelativeSpecRepresentability.Basic

/-!
# Coordinates for the morphism defined by generating sections

Let `k` be a commutative ring, `V` a `k`-module with a basis `v₀, …, vₙ`, `X` a scheme over `k`,
`ℒ` an invertible `𝒪_X`-module and `ψ : V → Γ(X, ℒ)` a `k`-linear map whose image generates `ℒ`.
Two morphisms out of `X` are attached to this datum.

* `φ_{ℒ,ψ} : X ⟶ 𝐏(V) = Proj(Sym_k V)`, the morphism of [Stacks, Tag 0FCY] built from the
  universal property of `Proj` of a graded ring generated in degree one,
  `DCAG.AlgebraicGeometry.ProjectiveSpaceGeneratingSections.morphismOfGeneratingSections`.
* `φ_{(ℒ,(s₀,…,sₙ))} : X ⟶ ℙⁿ`, the morphism of [Stacks, Tag 01ND] built by glueing the chart
  morphisms of the ratio families `sₖ/sᵢ`, for `sᵢ = ψ(vᵢ)`,
  `DCAG.ProjectiveFromSections.toProjectiveSpaceOver`.

The two are pinned by *different* chart constructions: the first by the dehomogenization
`a / vᵢ ^ m ↦ ψ(a) / ψ(vᵢ) ^ m` of [Stacks, Tag 01N8], the second by Mathlib's
`AlgebraicGeometry.Proj.fromOfGlobalSections` of the ring map `Tₖ ↦ sₖ/sᵢ`. This file computes
both chart ring maps, identifies them in degree one, and concludes that the coordinate
isomorphism `𝐏(V) ≅ ℙⁿ_k` of the basis carries the first morphism to the second.

**On the numbering.** Tag 0FCY is an unnumbered example and has no numbered clauses; "clause (5)"
and "clause (6)" below are this library's own labels for the assertions about `φ_{ℒ,ψ}` and for
the coordinate square. The convention is set out in
`StacksFrontier.AlgebraicGeometry.Constructions.ProjectiveSpaceOfModuleBundle`; the numbers do not
occur in the source.

## Main results

* `…CoordinateSquare.preimage_basicOpen_toProjectiveSpaceAtUniverse`: the preimage of the
  standard open `D₊(Tᵢ)` under `φ_{(ℒ,(sᵢ))}` is `X_{sᵢ}`.

## Implementation notes

**The `k`-module structure on `Γ(X, ℒ)`** is restriction of scalars along the ring map
`k → Γ(X, 𝒪_X)` of the structure morphism, reintroduced here as a local instance; this is the
convention of
`library/SchemeTheory/ConstructionsOfSchemes/Constructions/ProjectiveSpaceGeneratingSections.lean`.

**The two chart ring maps are compared on `A_{(Tᵢ)}` for the integral coordinate ring**, not for
`Sym_k V`: the target `ℙⁿ` of [Stacks, Tag 01ND] is `Proj ℤ[T₀, …, Tₙ]` base changed, so the
comparison crosses the coefficient map `ℤ → k`. That is what `coordHom` is for, and
`AlgebraicGeometry.Proj.awayToSection_comp_appLE` is what transports the first chart ring map
along it.

**The preimage identification is imported, not reproved.**
`DCAG.AmpleImmersionReduction.preimage_standardChart` already computes the preimage of a
standard chart of `ℙⁿ_S` under the pinned morphism; reading it on the integral model is the
lift over the identity of `X`.

**The morphism over the base is checked one chart at a time.** The target `ℙⁿ_k` of
[Stacks, Tag 0FCY] is the fibre product `ℙⁿ_{Spec k}`, so the square is an equality of two
morphisms into a pullback and needs both projections. The projection to `Spec k` is an equality
of morphisms into an affine scheme, hence an equality of two ring maps `k ⟶ Γ(X, 𝒪_X)`
(`AlgebraicGeometry.ext_to_Spec`), and that is checked on the nonvanishing opens of the
degree-one sections of the graded map attached to `ψ`, which cover `X`. On one of them the
structure morphism of `𝐏(V)` is `AlgebraicGeometry.Proj.awayι_toSpecZero`, read on `D₊(f)`
itself rather than on its affine model, and `φ_{ℒ,ψ}` induces the dehomogenization of `ψ` by
clause (c) of `DCAG.AlgebraicGeometry.ProjDegreeOneRepresents.Classifies`; the degree-zero
value is then a scalar multiple of the trivializing section by
`DCAG.SectionRingGeometric.globalSection_unitComp`, and the scalar is the function the element
of `k` names on `X`.

## References

* [Stacks Project, Tag 0FCY](https://stacks.math.columbia.edu/tag/0FCY)
* [Stacks Project, Tag 01ND](https://stacks.math.columbia.edu/tag/01ND)
* [Stacks Project, Tag 01N8](https://stacks.math.columbia.edu/tag/01N8)
* [Stacks Project, Tag 01NA](https://stacks.math.columbia.edu/tag/01NA)
-/

@[expose] public noncomputable section

open CategoryTheory Category Opposite
open AlgebraicGeometry HomogeneousLocalization
open DCAG.AlgebraicGeometry.ProjChartFromRatios
open DCAG.AlgebraicGeometry.ProjDegreeOneRepresents
open DCAG.NonvanishingOpen (nonvanishingOpen)
open DCAG.TensorPowers (natTensorPow)

universe u

namespace DCAG.AlgebraicGeometry.ProjectiveSpaceCoordinateSquare

attribute [local instance] MvPolynomial.gradedAlgebra

attribute [local instance] DCAG.SheafOfModules.monoidalCategoryPresheafOfModules
  DCAG.SheafOfModules.symmetricCategoryPresheafOfModules
  DCAG.SheafInternalHom.isMonoidal_localIso
  DCAG.SheafInternalHom.isLocalization_sheafify DCAG.SheafInternalHom.monoidalCategory
  DCAG.SheafInternalHom.sheafifyMonoidal DCAG.SheafInternalHom.braidedCategory
  DCAG.SheafInternalHom.schemeMonoidalCategory
  DCAG.SectionRingGeometric.schemeBraidedCategory
  DCAG.SectionRingGeometric.schemePreadditive
  DCAG.SectionRingGeometric.schemeTensorRightAdditive

variable {k V : Type u} [CommRing k] [AddCommGroup V] [Module k V] {n : ℕ}
  (b : Module.Basis (Fin (n + 1)) k V)

/-! ### The sections attached to a basis generate -/

section Generation

attribute [local instance]
  DCAG.AlgebraicGeometry.ProjectiveSpaceGeneratingSections.globalSectionsModule

variable {X : Scheme.{u}} [X.Over (Spec (CommRingCat.of k))] {L : X.Modules}
  [DCAG.Ample.IsInvertibleModule X L]

/-! ### The preimages of the standard opens -/

/-- **The preimage of the standard open `D₊(Tᵢ)` under the glued morphism of [Stacks, Tag 01ND]
is the nonvanishing open `X_{sᵢ}`.** This is
`DCAG.AmpleImmersionReduction.preimage_standardChart` read on the integral model, through the
lift over the identity of `X`. -/
theorem preimage_basicOpen_toProjectiveSpaceAtUniverse
    (s : Fin (n + 1) → Γ(L, ⊤)) (hs : DCAG.ProjectiveFromSections.GeneratesStalks s)
    (i : Fin (n + 1)) :
    DCAG.ProjectiveFromSections.toProjectiveSpaceAtUniverse s hs ⁻¹ᵁ
        Proj.basicOpen (DCAG.SectionsToProjectiveSpace.coordGrading.{u} n)
          (MvPolynomial.X i) =
      DCAG.ProjectiveFromSections.nvCover s i := by
  calc DCAG.ProjectiveFromSections.toProjectiveSpaceAtUniverse s hs ⁻¹ᵁ
        Proj.basicOpen (DCAG.SectionsToProjectiveSpace.coordGrading.{u} n) (MvPolynomial.X i)
      = (DCAG.ProjectiveFromSections.toProjectiveSpaceOver s hs (𝟙 X) ≫
            projectiveSpaceOver.toIntegralAtUniverse n X) ⁻¹ᵁ
          Proj.basicOpen (DCAG.SectionsToProjectiveSpace.coordGrading.{u} n)
            (MvPolynomial.X i) := by
          rw [DCAG.ProjectiveFromSections.toProjectiveSpaceOver_snd]
    _ = DCAG.ProjectiveFromSections.toProjectiveSpaceOver s hs (𝟙 X) ⁻¹ᵁ
          projectiveSpaceOver.standardChart n X i := rfl
    _ = DCAG.ProjectiveFromSections.nvCover s i :=
          DCAG.AmpleImmersionReduction.preimage_standardChart s hs _
            (fun j => DCAG.ProjectiveFromSections.ι_toProjectiveSpaceOver s hs (𝟙 X) j) i

end Generation

end DCAG.AlgebraicGeometry.ProjectiveSpaceCoordinateSquare

end
