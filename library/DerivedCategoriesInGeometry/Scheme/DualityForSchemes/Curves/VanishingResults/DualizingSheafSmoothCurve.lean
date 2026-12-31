/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Curves/VanishingResults/DualizingSheafSmoothCurve.lean
Changed: reduced to the declarations that this library needs, and revised to its conventions.
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.QuasicoherentColimits
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.DerivedTensorSingle
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.PullbackPushforwardTensor
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.Curves.VanishingResults.DualizingSheafDuality
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.KoszulRegularConstantRank
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.KoszulRegularRightAdjoint
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.SmoothProperDiagonalTensor
public import DerivedCategoriesInGeometry.Scheme.DualizingComplexes.LocalCohomology.Basic
public import Preliminaries.CohomologyOfSheaves.Leray.BaseVanishingCollapse
public import Preliminaries.CohomologyOnSites.DerivedLimit.TruncationConvergenceWeakSerre
public import Preliminaries.CommutativeAlgebra.DeRham.PolynomialHomotopy
public import Preliminaries.CommutativeAlgebra.DeRham.PolynomialQuasiIso
public import Preliminaries.CommutativeAlgebra.MvPolynomial.AwayMonomialBasis
public import Preliminaries.CommutativeAlgebra.SymmetricAlgebra.FinitePresentation
public import Preliminaries.DerivedCategories.DerivedCategory.BoundedCohomologicalDimensionPlus
public import Preliminaries.DerivedCategories.RightDerivedLinear
public import Preliminaries.ModulesOnSites.Constructions.DirectSumQuasiCompactSections
public import Preliminaries.ModulesOnSites.ExtensionByZeroExactnessEssentiallySmall
public import Preliminaries.ModulesOnSites.Localization.FlatRestriction
public import Preliminaries.ModulesOnSites.Sheaf.ExteriorPowerPresheafModel
public import Preliminaries.ModulesOnSites.Sheaf.InvertibleRankOne.SiteConverse
public import Preliminaries.ModulesOnSites.Sheaf.LargeModuleUniverse
public import SchemeTheory.AlgebraicCurves.F6Rank136.SmoothIsNodal
public import SchemeTheory.AlgebraicCurves.VanishingResults.DualizingSheafClauseFive
public import SchemeTheory.CohomologyOfSchemes.CohomologyFinitenessResolution.Basic
public import SchemeTheory.CohomologyOfSchemes.TwistCohomologyFiniteness.Basic
public import SchemeTheory.ConstructionsOfSchemes.Constructions.GradedAlgebraSheafQuasicoherent
public import SchemeTheory.ConstructionsOfSchemes.Constructions.SymmetricAlgebraAffinePieces
public import SchemeTheory.ConstructionsOfSchemes.DerivedGlobalSectionsLinear
public import SchemeTheory.ConstructionsOfSchemes.FPAlgebraSheaf.Locality
public import SchemeTheory.ConstructionsOfSchemes.TwistPullbackChart.Chart
public import SchemeTheory.DeRhamCohomology.DeRham.ExteriorPowerPullback
public import SchemeTheory.DeRhamCohomology.DeRham.LineBundle.TrivializingAffineCover
public import SchemeTheory.Divisors.MeromorphicGenericPointDecomposition.Basic
public import SchemeTheory.Divisors.Reflexive.FiberRankIsomorphismInvariant
public import SchemeTheory.Divisors.TwistedSheaf.StepAssembly
public import SchemeTheory.LimitsOfSchemes.ModuleDescent.InvertibleInput
public import SchemeTheory.LocalCohomology.LowDegree.ExactSequence
public import SchemeTheory.MorphismsOfSchemes.Conormal.RelativeDifferentials
public import SchemeTheory.MorphismsOfSchemes.Differentials.ExteriorPowerOne
public import SchemeTheory.PropertiesOfSchemes.FiniteTypeDominating.Basic

/-!
# The dualizing sheaf of a curve: duality and the smooth case

Let `f : X ⟶ Spec k` be a proper morphism to the spectrum of a field and
`ω_X = H^{-1}(f^×(𝒪_{Spec k}))` its dualizing sheaf.

* For `X` of dimension at most one there are isomorphisms `Hom(ℱ, ω_X) = Hom_k(H¹(X, ℱ), k)` of
`k`-vector spaces, functorial in the quasi-coherent module `ℱ` ([Stacks, Tag 0BS2] (5)).

* If `f` is smooth of relative dimension one, then `ω_X ≅ Ω_{X/k}` ([Stacks, Tag 0BS2] (6)).

## References

* [Stacks Project, Tag 0BRT](https://stacks.math.columbia.edu/tag/0BRT)
* [Stacks Project, Tag 0BS2](https://stacks.math.columbia.edu/tag/0BS2)
-/

@[expose] public noncomputable section

attribute [local instance] ModuleCat.hasDerivedCategory
attribute [local instance] SheafOfModules.hasDerivedCategory
attribute [local instance] AlgebraicGeometry.Scheme.Modules.hasDerivedCategory

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory

universe u

namespace DCAG.Duality

open DCAG.AlgebraicGeometry.RegularIdealSheaf AlgebraicGeometry.Scheme.Modules KoszulRegular

/-- The normal sheaf of the diagonal of a morphism smooth of relative dimension one has rank
one. -/
theorem normalRank_diagonal_eq_one {X S : Scheme.{u}} (f : X ⟶ S) [SmoothOfRelativeDimension 1 f]
    (hi : IsKoszulRegularImmersion (pullback.diagonal f)) (x : X) :
    normalRank (pullback.diagonal f) hi x = 1 := by
  have := Scheme.Hom.isFiniteLocallyFreeOfRank_one_relativeDifferentials f
  calc normalRank (pullback.diagonal f) hi x =
        fiberRank (DCAG.Divisors.normalSheaf (pullback.diagonal f)) x :=
        (@DCAG.Chow.fiberRank_eq_moduleRank X (DCAG.Divisors.normalSheaf (pullback.diagonal f))
          (isFiniteLocallyFree_normalSheaf _ hi) x).symm
    _ = fiberRank (DCAG.Conormal.conormalSheaf (pullback.diagonal f)) x :=
        fiberRank_dualSheaf _
          (isFiniteLocallyFree_conormalSheaf_of_isQuasiRegularImmersion _
            (isQuasiRegularImmersion_of_isH1RegularImmersion _
              (isH1RegularImmersion_of_isKoszulRegularImmersion _ hi))) x
    _ = fiberRank (Scheme.Hom.relativeDifferentials f) x :=
        fiberRank_eq_of_iso
          (DCAG.DifferentialsDiagonalConormal.relativeDifferentialsIsoDiagonalConormal f).symm x
    _ = 1 := fiberRank_eq_rank_of_isFiniteLocallyFreeOfRank _ 1 x

/-- For a morphism smooth of relative dimension one, the normal sheaf of the diagonal pairs with
the relative differentials to the structure sheaf: `𝒩 ⊗ Ω_{X/S} ≅ 𝒪_X`. -/
theorem nonempty_normalSheaf_tensor_relativeDifferentials_iso_unit {X S : Scheme.{u}} (f : X ⟶ S)
    [SmoothOfRelativeDimension 1 f] :
    Nonempty (((DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u} X.toRingedSpace.sheaf).obj
      (DCAG.Divisors.normalSheaf (pullback.diagonal f))).obj
        (Scheme.Hom.relativeDifferentials f) ≅ SheafOfModules.unit X.ringCatSheaf) := by
  let C : X.Modules := DCAG.Conormal.conormalSheaf (pullback.diagonal f)
  have hC : AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFreeOfRank.{u, u, u} C 1 :=
    AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFreeOfRank.of_iso
      (DCAG.DifferentialsDiagonalConormal.relativeDifferentialsIsoDiagonalConormal f)
      (Scheme.Hom.isFiniteLocallyFreeOfRank_one_relativeDifferentials f)
  have := DCAG.RingedSpace.isInvertible_of_isFiniteLocallyFreeOfRank_one X.toRingedSpace C
  exact ⟨((DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u}
      X.toRingedSpace.sheaf).obj _).mapIso
        (DCAG.DifferentialsDiagonalConormal.relativeDifferentialsIsoDiagonalConormal f) ≪≫
      DCAG.SheafOfModules.Scheme.evaluationIso X C⟩

/-- In the derived category, `H^{-1}(K) ≅ H⁰(K[-1])`. -/
theorem nonempty_homologyFunctor_neg_one_iso_shift {C : Type*} [Category C] [Abelian C]
    [HasDerivedCategory C] (K : DerivedCategory C) :
    Nonempty ((DerivedCategory.homologyFunctor C (-1)).obj K ≅
      (DerivedCategory.homologyFunctor C 0).obj (K⟦(-1 : ℤ)⟧)) := by
  have h := (((DerivedCategory.homologyFunctor C 0).shiftIso (-1) 0 (-1)
    (by norm_num)).app K).symm
  rw [DerivedCategory.shift_homologyFunctor, Functor.comp_obj,
    DerivedCategory.shift_homologyFunctor] at h
  exact ⟨h⟩

variable {k : Type u} [Field k] {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of k))

/-- For `f : X ⟶ Spec k` proper and smooth of relative dimension one, the twisted inverse image
of the structure sheaf along the diagonal is the normal sheaf in degree one: `c(𝒪) ≅ 𝒩[-1]`. -/
theorem nonempty_twistedInverseImage_diagonal_iso_normalSheaf [IsProper f]
    [SmoothOfRelativeDimension 1 f] :
    haveI : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace f
    haveI : QuasiSeparatedSpace X := quasiSeparatedSpace_of_quasiSeparated f
    haveI := QuasiCompact.compactSpace_of_compactSpace (pullback.snd f f)
    haveI := quasiSeparatedSpace_of_quasiSeparated (pullback.snd f f)
    Nonempty (((twistedInverseImage (pullback.diagonal f)
      (isQuasicoherent_homology_derivedPushforward_of_qcqs (pullback.diagonal f))).obj
        (DerivedPushforward.derivedStructureSheaf (pullback f f))).obj ≅
      (DerivedCategory.singleFunctor X.Modules 1).obj
        (DCAG.Divisors.normalSheaf (pullback.diagonal f))) := by
  have := SmoothOfRelativeDimension.smooth 1 f
  have := QuasiCompact.compactSpace_of_compactSpace f
  have := quasiSeparatedSpace_of_quasiSeparated f
  have := QuasiCompact.compactSpace_of_compactSpace (pullback.snd f f)
  have := quasiSeparatedSpace_of_quasiSeparated (pullback.snd f f)
  have hi := isKoszulRegularImmersion_diagonal_of_smooth f
  obtain ⟨β₀⟩ := nonempty_normalExteriorComplex_iso_rightAdjoint_structureSheaf
    (pullback.diagonal f) hi _
    (twistedInverseImageAdjunction (pullback.diagonal f)
      (isQuasicoherent_homology_derivedPushforward_of_qcqs (pullback.diagonal f)))
  exact ⟨β₀.symm ≪≫ DerivedCategory.Q.mapIso
      (normalExteriorComplexIsoSingle (pullback.diagonal f) hi 1
        (normalRank_diagonal_eq_one f hi)) ≪≫
      ((DerivedCategory.singleFunctorIsoCompQ X.Modules 1).app _).symm ≪≫
      (DerivedCategory.singleFunctor X.Modules 1).mapIso (exteriorGeneratorIsoSelf _).symm⟩

/-- Let `N` and `Ω` be `𝒪_X`-modules with `Ω` finite locally free and `N ⊗ Ω ≅ 𝒪_X`. If `E` is
isomorphic to `N[-1]` in `D(𝒪_X)`, then `E ⊗ᴸ Ω ≅ 𝒪_X[-1]`. -/
private theorem nonempty_derivedTensor_iso_shift_unit {X : Scheme.{u}} {N Ω : X.Modules}
    [DCAG.FiniteLocallyFree.IsFiniteLocallyFree.{u, u, u} (R := X.ringCatSheaf) Ω]
    (pairing : ((DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u}
      X.toRingedSpace.sheaf).obj N).obj Ω ≅ SheafOfModules.unit X.ringCatSheaf)
    {E : DerivedCategory X.Modules}
    (β : E ≅ (DerivedCategory.singleFunctor X.Modules 1).obj N) :
    Nonempty (((derivedTensor X).obj E).obj ((DerivedCategory.singleFunctor X.Modules 0).obj Ω) ≅
      ((DerivedCategory.singleFunctor X.Modules 0).obj
        (SheafOfModules.unit X.ringCatSheaf))⟦(-1 : ℤ)⟧) := by
  let G := (DerivedCategory.singleFunctor X.Modules 0).obj Ω
  let := commShiftDerivedTensorFlipObj X G
  exact ⟨((derivedTensor X).mapIso (β ≪≫ (((DerivedCategory.singleFunctors X.Modules).shiftIso
      (-1) 1 0 (by norm_num)).app N).symm)).app G ≪≫
    (((derivedTensor X).flip.obj G).commShiftIso (-1 : ℤ)).app _ ≪≫
    (shiftFunctor _ (-1 : ℤ)).mapIso
      (derivedTensorSingleSingleIsoOfFlat N Ω (isFlat_of_isFiniteLocallyFree Ω) 0 ≪≫
        (DerivedCategory.singleFunctor X.Modules 0).mapIso pairing)⟩

/-- If `ω ⊗ᴸ E ≅ 𝒪_X` and `E ⊗ᴸ G ≅ 𝒪_X[-1]` in `D(𝒪_X)`, then `ω[-1] ≅ G`. -/
private theorem nonempty_shift_iso_of_derivedTensor_iso {X : Scheme.{u}}
    {ω E G : DerivedCategory X.Modules}
    (α : ((derivedTensor X).obj ω).obj E ≅ (DerivedCategory.singleFunctor X.Modules 0).obj
      (SheafOfModules.unit X.ringCatSheaf))
    (γ : ((derivedTensor X).obj E).obj G ≅ ((DerivedCategory.singleFunctor X.Modules 0).obj
      (SheafOfModules.unit X.ringCatSheaf))⟦(-1 : ℤ)⟧) :
    Nonempty (ω⟦(-1 : ℤ)⟧ ≅ G) := by
  let T := derivedTensor X
  let U := (DerivedCategory.singleFunctor X.Modules 0).obj (SheafOfModules.unit X.ringCatSheaf)
  let M : MonoidalCategory (DerivedCategory X.Modules) := Scheme.Modules.canonicalDerivedMonoidal X
  have hT (A B : DerivedCategory X.Modules) : A ⊗ B = (T.obj A).obj B := by
    change _ = ((derivedTensor X).obj A).obj B
    exact congrArg (fun F ↦ (F.obj A).obj B) (curriedTensor_canonicalDerivedMonoidal_eq X)
  have hU : 𝟙_ (DerivedCategory X.Modules) = U := tensorUnit_canonicalDerivedMonoidal_eq X
  let hcs : (T.obj ω).CommShift ℤ :=
    (DCAG.Cohomology.TorAmplitude.derTensor X.toRingedSpace).commShift_right ω
  have sh : (T.obj ω).obj (U⟦(-1 : ℤ)⟧) ≅ ω⟦(-1 : ℤ)⟧ :=
    (Functor.commShiftIso (self := hcs) (T.obj ω) (-1 : ℤ)).app U ≪≫
      (shiftFunctor _ (-1 : ℤ)).mapIso (eqToIso (by rw [← hT, ← hU]) ≪≫ ρ_ ω)
  exact ⟨sh.symm ≪≫ (T.obj ω).mapIso γ.symm ≪≫ eqToIso (by rw [← hT, ← hT]) ≪≫
    (α_ ω E G).symm ≪≫ eqToIso (by rw [hT ω E]; exact hT _ _) ≪≫
    (T.flip.obj G).mapIso α ≪≫ eqToIso (by
      change (T.obj U).obj G = 𝟙_ (DerivedCategory X.Modules) ⊗ G
      rw [hU, hT]) ≪≫ λ_ G⟩

/-- If `f : X ⟶ Spec k` is proper and smooth of relative dimension one, the dualizing sheaf
`ω_X = H^{-1}(f^×(𝒪_{Spec k}))` is isomorphic to the sheaf of relative differentials `Ω_{X/k}`. -/
@[stacks 0BS2 "clause (6)"]
theorem nonempty_dualizingSheafOverField_iso_relativeDifferentials [IsProper f]
    [SmoothOfRelativeDimension 1 f] :
    Nonempty (dualizingSheafOverField f ≅ Scheme.Hom.relativeDifferentials f) := by
  have := SmoothOfRelativeDimension.smooth 1 f
  have := QuasiCompact.compactSpace_of_compactSpace f
  have := quasiSeparatedSpace_of_quasiSeparated f
  have := QuasiCompact.compactSpace_of_compactSpace (pullback.snd f f)
  have := quasiSeparatedSpace_of_quasiSeparated (pullback.snd f f)
  obtain ⟨α⟩ := nonempty_tensor_twistedInverseImage_diagonal_iso f
  obtain ⟨β⟩ := nonempty_twistedInverseImage_diagonal_iso_normalSheaf f
  obtain ⟨pairing⟩ := nonempty_normalSheaf_tensor_relativeDifferentials_iso_unit f
  let Ω : X.Modules := Scheme.Hom.relativeDifferentials f
  have : DCAG.FiniteLocallyFree.IsFiniteLocallyFree.{u, u, u} (R := X.ringCatSheaf) Ω :=
    ⟨(Scheme.Hom.isFiniteLocallyFree_relativeDifferentials f).exists_isFiniteLocallyFreeData⟩
  obtain ⟨γ⟩ := nonempty_derivedTensor_iso_shift_unit pairing β
  obtain ⟨e⟩ := nonempty_shift_iso_of_derivedTensor_iso ((ObjectProperty.ι _).mapIso α) γ
  obtain ⟨h1⟩ := nonempty_homologyFunctor_neg_one_iso_shift (dualizingComplexOverField f).obj
  exact ⟨h1 ≪≫ (DerivedCategory.homologyFunctor X.Modules 0).mapIso e ≪≫
    (DerivedCategory.singleFunctorCompHomologyFunctorIso X.Modules 0).app Ω⟩

end DCAG.Duality
