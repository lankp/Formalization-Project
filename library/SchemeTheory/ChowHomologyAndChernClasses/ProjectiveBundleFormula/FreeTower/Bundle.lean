/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Chow/ProjectiveBundleFormula/FreeTower/Bundle.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import Preliminaries.DifferentialGradedSheaves.DeRham.Complex.ExteriorAlgebraComparison
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.ExteriorAlgebraPullbackIso
public import Preliminaries.SheavesOfModules.DeRham.Complex.DifferentialForms
public import SchemeTheory.ChowHomologyAndChernClasses.ClopenDecomposition
public import SchemeTheory.ChowHomologyAndChernClasses.CohenMacaulay
public import SchemeTheory.ChowHomologyAndChernClasses.DominantMorphisms
public import SchemeTheory.ChowHomologyAndChernClasses.FieldSituation
public import SchemeTheory.ChowHomologyAndChernClasses.GenericFibre
public import SchemeTheory.ChowHomologyAndChernClasses.JacobsonDimension
public import SchemeTheory.ChowHomologyAndChernClasses.Modules.PullbackStalk
public import SchemeTheory.ChowHomologyAndChernClasses.OrderOfVanishing
public import SchemeTheory.ChowHomologyAndChernClasses.ProjectiveBundleFormula.FreeTower.ChartSection
public import SchemeTheory.ChowHomologyAndChernClasses.ProjectiveBundleFormula.FreeTower.IntegralModel
public import SchemeTheory.ChowHomologyAndChernClasses.SchemeTheoreticImage
public import SchemeTheory.ChowHomologyAndChernClasses.StalkMaps
public import SchemeTheory.CohomologyOfSchemes.HypersurfaceCohomology
public import SchemeTheory.CohomologyOfSchemes.ResolutionsAndBounds.IdealSheafResolution
public import SchemeTheory.ConstructionsOfSchemes.Constructions.ProjectiveSpaceZero
public import SchemeTheory.ConstructionsOfSchemes.ProjInvertibleLocus.Locality
public import SchemeTheory.ConstructionsOfSchemes.ProjectiveBundleSplitting.TautologicalMap
public import SchemeTheory.ConstructionsOfSchemes.SheafSymmetricAlgebra.ProjectiveSpaceTwist
public import SchemeTheory.ConstructionsOfSchemes.SymGenDegreeOne.Basic
public import SchemeTheory.DeRhamCohomology.DeRham.ProjectiveSpaceZero
public import SchemeTheory.Divisors.CartierCentre
public import SchemeTheory.Divisors.EffectiveCartier.UFDExtensionInvertibleGlobal
public import SchemeTheory.Divisors.ProjectiveBundle.Proper
public import SchemeTheory.Divisors.ProjectiveBundle.TautologicalRankTwo
public import SchemeTheory.EtaleMorphismsOfSchemes.NeighborhoodStalkFiber
public import SchemeTheory.MoreOnMorphisms.BaseChangeFiberMap
public import SchemeTheory.MoreOnMorphisms.FiniteOverSmooth.ResidueFieldMap
public import SchemeTheory.MoreOnMorphisms.Smooth.LiftTorsor
public import SchemeTheory.MorphismsOfSchemes.ConstructibleAssociatedPointsLocus
public import SchemeTheory.MorphismsOfSchemes.Differentials.BaseChange
public import SchemeTheory.MorphismsOfSchemes.Differentials.FormallyUnramified
public import SchemeTheory.MorphismsOfSchemes.FibreDimension.QuasiFinite
public import SchemeTheory.MorphismsOfSchemes.FibreDimension.ResidueFieldDegree
public import SchemeTheory.MorphismsOfSchemes.NagataNormalization.Basic
public import SchemeTheory.MorphismsOfSchemes.Projective.BaseChange
public import SchemeTheory.MorphismsOfSchemes.RecoveryCatenary.Local
public import SchemeTheory.MorphismsOfSchemes.Smooth.CotangentSheafQuasicoherent
public import SchemeTheory.MorphismsOfSchemes.UniversalHomeomorphism.Defs.Integral
public import SchemeTheory.MorphismsOfSchemes.Valuative.GermInjective
public import SchemeTheory.PropertiesOfSchemes.TensorStalkGenerators
public import SchemeTheory.Schemes.Glueing.ProjectiveLinePoints
public import SchemeTheory.Varieties.Curve.SectionDegree

/-!
# The projective bundle of a free module

The projective bundle of `𝒪_U^{n+1}` is the base change of `ℙⁿ_ℤ`, and its twist `𝒪(1)` with the
coordinates is the pullback of `𝒪(1)` on `ℙⁿ_ℤ`.

## Main definitions

* `DCAG.Chow.FreeTower.coordPiece`: the `i`-th coordinate of `𝒪_U^{n+1}`, as a section of
  `Sym¹(𝒪_U^{n+1})` over an open.
* `DCAG.Chow.FreeTower.bundleCoord`: the homogeneous coordinates of the projective bundle of
  `𝒪_U^{n+1}`: the images of the coordinates of `𝒪_U^{n+1}` under the degree-one homogeneous-section
  map of the canonical twist datum, global sections of `𝒪(1)`.

## Main results

* `DCAG.Chow.FreeTower.isInvertibleModule_tautologicalTwist`: the twist of the bundle is invertible,
  in the spelling of the ampleness theory.
* `DCAG.Chow.FreeTower.isTautologicalOn_chart`: on a chart, the twist of the bundle is the pullback
  of the integral `𝒪(1)`, compatibly with the coordinates: the chart identification of the canonical
  twist datum carries the coordinates to the sections attached to the homogeneous coordinates, and
  so does the twist comparison of `Proj.map` of those coordinates.
* `DCAG.Chow.FreeTower.isPullback_projectiveBundleToIntegralModel`: the projective bundle of
  `𝒪_U^{n+1}` is the base change of the integral model of `ℙⁿ`.
* `DCAG.Chow.FreeTower.exists_tautologicalTwist_iso_pullback`: the twist of the projective bundle of
  `𝒪_U^{n+1}` is the pullback of the integral `𝒪(1)`, with the coordinates going to the coordinates.

## References

* [Stacks Project, Tag 01OE](https://stacks.math.columbia.edu/tag/01OE)
* [Stacks Project, Tag 01NE](https://stacks.math.columbia.edu/tag/01NE)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open DCAG.AlgebraicGeometry.RelativeProjBridge DCAG.AlgebraicGeometry.RelativeProj
open DCAG.SymGraded DCAG.AmpleProjectiveImmersion DCAG.TwistPullbackPinned
open Opposite

universe u

namespace DCAG.Chow.FreeTower

variable (U : Scheme.{u}) (n : ℕ)

/-- The `i`-th coordinate of `𝒪_U^{n+1}`, as a section of `Sym¹(𝒪_U^{n+1})` over an open. -/
def coordPiece (W : U.Opens) (i : Fin (n + 1)) :
    (freeSymGradedAlgebra (X := U) (coordIndex.{u} n)).sectionPieces W 1 :=
  chartPieceEquiv n W 1 ⟨MvPolynomial.X (ULift.up i),
    (MvPolynomial.mem_homogeneousSubmodule _ _).2 (MvPolynomial.isHomogeneous_X _ _)⟩

/-- The coordinate piece is the image of the variable under the chart ring isomorphism. -/
theorem of_coordPiece' (W : U.Opens) (i : Fin (n + 1)) :
    DirectSum.of _ 1 (coordPiece U n W i) =
      chartSectionsRingEquiv n W (MvPolynomial.X (ULift.up i)) :=
  (chartSectionsRingEquiv_coe n W 1 _).symm

/-- The coordinate piece is the image of the integral coordinate `Tᵢ`. -/
theorem of_coordPiece (W : U.Opens) (i : Fin (n + 1)) :
    DirectSum.of _ 1 (coordPiece U n W i) = chartCoordHom n W (MvPolynomial.X i) := by
  rw [of_coordPiece', chartCoordHom_apply, coordGradedHom_apply, MvPolynomial.map_X,
    MvPolynomial.rename_X]

/-- The coordinate pieces are compatible with restriction. -/
theorem resPiece_coordPiece {W V : U.Opens} (h : W ≤ V) (i : Fin (n + 1)) :
    (freeSymGradedAlgebra (X := U) (coordIndex.{u} n)).resPiece h 1 (coordPiece U n V i) =
      coordPiece U n W i := by
  apply DirectSum.of_injective (β := fun k ↦
    (freeSymGradedAlgebra (X := U) (coordIndex.{u} n)).sectionPieces W k) 1
  rw [← SheafGradedAlgebra.resRingHom_of, of_coordPiece', of_coordPiece',
    resRingHom_chartSectionsRingEquiv_X]

/-- The homogeneous coordinates of the projective bundle of `𝒪_U^{n+1}`: the images of the
coordinates of `𝒪_U^{n+1}` under the degree-one homogeneous-section map of the canonical twist
datum, global sections of `𝒪(1)`. -/
def bundleCoord (i : Fin (n + 1)) :
    Γ(DCAG.ProjectiveBundleSplitting.tautologicalTwist (freeModule (X := U) (coordIndex.{u} n))
      (isQuasicoherentPieces_free (X := U) (coordIndex.{u} n)), ⊤) :=
  ((projectiveBundleTwistData (freeModule (X := U) (coordIndex.{u} n))
    (isQuasicoherentPieces_free (X := U) (coordIndex.{u} n))).ψ 1).val.app (op ⊤)
      (coordPiece U n ⊤ i)

/-- The degree-one twist of a chart of the bundle is invertible. -/
theorem isInvertible_twistingSheaf_chart (W : U.Opens) (hW : IsAffineOpen W) :
    DCAG.SheafOfModules.IsInvertible
      (AlgebraicGeometry.Proj
        ((freeSymGradedAlgebra (X := U) (coordIndex.{u} n)).grading W)).presheaf
      (AlgebraicGeometry.Proj
        ((freeSymGradedAlgebra (X := U) (coordIndex.{u} n)).grading W)).ringCatSheaf.2
      (AlgebraicGeometry.ProjectiveSpectrum.Proj.twistingSheaf
        ((freeSymGradedAlgebra (X := U) (coordIndex.{u} n)).grading W) ((1 : ℕ) : ℤ)) :=
  DCAG.AlgebraicGeometry.ProjInvertibleLocus.isInvertible_twistingSheaf_of_adjoin_degree_one _
    (by
      have h := adjoin_grading_one_eq_top (freeModule (X := U) (coordIndex.{u} n)) W
        (isQuasicoherentPieces_free (X := U) (coordIndex.{u} n)) hW
      have hs : (Set.range fun f : (freeSymGradedAlgebra (X := U) (coordIndex.{u} n)).grading W 1
          ↦ (f : (freeSymGradedAlgebra (X := U) (coordIndex.{u} n)).sectionRing W)) =
          ((freeSymGradedAlgebra (X := U) (coordIndex.{u} n)).grading W 1 : Set _) :=
        Subtype.range_coe
      rw [hs]
      exact h) _

/-- The twist of the bundle is invertible, in the spelling of the ampleness theory. -/
instance isInvertibleModule_tautologicalTwist :
    DCAG.Ample.IsInvertibleModule _
      (DCAG.ProjectiveBundleSplitting.tautologicalTwist (freeModule (X := U) (coordIndex.{u} n))
        (isQuasicoherentPieces_free (X := U) (coordIndex.{u} n))) :=
  DCAG.ProjectiveBundleSplitting.isInvertible_tautologicalTwist _ _

/-- On a chart, the twist of the bundle is the pullback of the integral `𝒪(1)`, compatibly with the
coordinates: the chart identification of the canonical twist datum carries the coordinates to the
sections attached to the homogeneous coordinates, and so does the twist comparison of `Proj.map` of
those coordinates. -/
theorem isTautologicalOn_chart (W : U.Opens) (hW : IsAffineOpen W) :
    letI := (projectiveBundleTwistData (freeModule (X := U) (coordIndex.{u} n))
      (isQuasicoherentPieces_free (X := U) (coordIndex.{u} n))).chartData.chart_isOpenImmersion
        W hW
    IsTautologicalOn
      (DCAG.ProjectiveBundleSplitting.tautologicalTwist (freeModule (X := U) (coordIndex.{u} n))
        (isQuasicoherentPieces_free (X := U) (coordIndex.{u} n)))
      (bundleCoord U n) (projectiveBundleToIntegralModel (X := U) n)
      ((relativeProj (schemeSheafGradedAlgebra (freeModule (X := U) (coordIndex.{u} n))
        (isQuasicoherentPieces_free (X := U) (coordIndex.{u} n)))).chart W hW) := by
  have := isInvertible_twistingSheaf_chart U n W hW
  exact isTautologicalOn_chart_of_map _ W hW (chartCoordHom n W)
    (irrelevant_le_map_chartCoordHom n W) (projectiveBundleToIntegralModel (X := U) n)
    (chart_comp_projectiveBundleToIntegralModel n W hW).symm (coordPiece U n ⊤)
    (fun i ↦ by rw [resPiece_coordPiece, of_coordPiece])

/-- The projective bundle of `𝒪_U^{n+1}` is the base change of the integral model of `ℙⁿ`. -/
theorem isPullback_projectiveBundleToIntegralModel :
    IsPullback (projectiveBundleToIntegralModel (X := U) n)
      (relativeProj (schemeSheafGradedAlgebra (freeModule (X := U) (coordIndex.{u} n))
        (isQuasicoherentPieces_free (X := U) (coordIndex.{u} n)))).toBase
      (terminal.from (AlgebraicGeometry.projectiveSpaceAtUniverse.{u} n)) (terminal.from U) := by
  refine (IsPullback.of_iso (IsPullback.of_hasPullback (terminal.from U)
    (terminal.from (AlgebraicGeometry.projectiveSpaceAtUniverse.{u} n))).flip
    (projectiveBundleIsoProjectiveSpace (X := U) n).symm (Iso.refl _) (Iso.refl _) (Iso.refl _)
    ?_ ?_ ?_ ?_) <;>
    simp [Iso.eq_inv_comp, projectiveBundleIsoProjectiveSpace_hom_comp_toIntegralAtUniverse,
      projectiveBundleIsoProjectiveSpace_hom_comp_fst]

/-- The twist of the projective bundle of `𝒪_U^{n+1}` is the pullback of the integral `𝒪(1)`, with
the coordinates going to the coordinates. -/
theorem exists_tautologicalTwist_iso_pullback :
    ∃ β : DCAG.ProjectiveBundleSplitting.tautologicalTwist
        (freeModule (X := U) (coordIndex.{u} n))
        (isQuasicoherentPieces_free (X := U) (coordIndex.{u} n)) ≅
      (Scheme.Modules.pullback (projectiveBundleToIntegralModel (X := U) n)).obj
        (twistingSheafAtUniverse.{u} n),
      ∀ i, Scheme.Modules.Hom.app β.hom ⊤ (bundleCoord U n i) =
        pullbackCoordSection (projectiveBundleToIntegralModel (X := U) n) i := by
  refine exists_iso_pullback_of_isTautologicalOn fun x ↦ ?_
  obtain ⟨W, hW, hxW, -⟩ := AlgebraicGeometry.exists_isAffineOpen_mem_and_subset
    (X := U) (x := (relativeProj (schemeSheafGradedAlgebra (freeModule (X := U)
      (coordIndex.{u} n)) (isQuasicoherentPieces_free (X := U) (coordIndex.{u} n)))).toBase.base x)
    (U := ⊤) trivial
  let := (projectiveBundleTwistData (freeModule (X := U) (coordIndex.{u} n))
    (isQuasicoherentPieces_free (X := U) (coordIndex.{u} n))).chartData.chart_isOpenImmersion
      W hW
  refine ⟨_, _, inferInstance, ?_, isTautologicalOn_chart U n W hW⟩
  have hx : x ∈ (relativeProj (schemeSheafGradedAlgebra (freeModule (X := U)
      (coordIndex.{u} n)) (isQuasicoherentPieces_free (X := U) (coordIndex.{u} n)))).toBase ⁻¹ᵁ W :=
    hxW
  rw [← (projectiveBundleTwistData (freeModule (X := U) (coordIndex.{u} n))
    (isQuasicoherentPieces_free (X := U) (coordIndex.{u} n))).chartData.chart_range W hW] at hx
  obtain ⟨y, -, hy⟩ := hx
  exact ⟨y, hy⟩

end DCAG.Chow.FreeTower
