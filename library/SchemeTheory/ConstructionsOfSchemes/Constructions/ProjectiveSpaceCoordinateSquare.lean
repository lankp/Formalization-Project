/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Constructions/ProjectiveSpaceCoordinateSquare.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs.
-/
module

public import Preliminaries.CommutativeAlgebra.SymmetricFree.Basic
public import Preliminaries.ModulesOnSites.Sheaf.Abelian
public import Preliminaries.ModulesOnSites.Sheaf.SectionwiseExteriorSymmetricAlgebra
public import Preliminaries.SheavesOfModules.Constructions.GradedSectionRingMap
public import Preliminaries.SheavesOfModules.ProjTwistMono.Trivialized
public import SchemeTheory.ConstructionsOfSchemes.Constructions.MorphismToProjUniversal
public import SchemeTheory.ConstructionsOfSchemes.Constructions.ProjDegreeOneRepresents
public import SchemeTheory.ConstructionsOfSchemes.Constructions.ProjectiveSpaceCoordinates
public import SchemeTheory.ConstructionsOfSchemes.ProjRepresentsF1.Basic
public import SchemeTheory.ConstructionsOfSchemes.ProjectiveChart.Basic
public import SchemeTheory.ConstructionsOfSchemes.ProjectiveFromSections.Morphism
public import SchemeTheory.ConstructionsOfSchemes.ProjectiveSpace.Dimension.Basic
public import SchemeTheory.ConstructionsOfSchemes.TwistMapsInvertible.Basic
public import SchemeTheory.ConstructionsOfSchemes.TwistPullbackRatio.Basic
public import SchemeTheory.MorphismsOfSchemes.AmpleImmersionReduction.Charts
import SchemeTheory.ConstructionsOfSchemes.RelativeSpecEssSurj.Basic
import SchemeTheory.Schemes.AffinePreimageGluing

/-!
# The standard opens under the morphism defined by generating sections

Let `s₀, …, sₙ` be global sections generating an invertible module on `X`.  The morphism
`X ⟶ ℙⁿ` they define pulls the standard open `D₊(Tᵢ)` back to the nonvanishing open `X_{sᵢ}`.

## Main results

* `preimage_basicOpen_toProjectiveSpaceAtUniverse`

## References

* [Stacks Project, Tag 01ND](https://stacks.math.columbia.edu/tag/01ND)
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry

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

variable {n : ℕ} {X : Scheme.{u}} {L : X.Modules} [DCAG.Ample.IsInvertibleModule X L]

/-- The preimage of `D₊(Tᵢ)` under the morphism `X ⟶ ℙⁿ` that generating global sections `s₀, …, sₙ`
of `L` define ([Stacks, Tag 01ND]) is the nonvanishing open `X_{sᵢ}`. -/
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
          ProjectiveSpace.standardOpen n X i := rfl
    _ = DCAG.ProjectiveFromSections.nvCover s i :=
          DCAG.AmpleImmersionReduction.preimage_standardOpen s hs _
            (fun j ↦ DCAG.ProjectiveFromSections.ι_toProjectiveSpaceOver s hs (𝟙 X) j) i

end DCAG.AlgebraicGeometry.ProjectiveSpaceCoordinateSquare
