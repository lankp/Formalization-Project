/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Quot/RelativelyPerfectHomWindow.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.ModulesOnSites.Sheaf.StalkwiseAcyclic
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Quot.ComplexesStack
public import Preliminaries.CohomologyOnSites.EtaleCohomology.ConstructibleComplexes.StalkwiseFiniteTor
public import Preliminaries.Categories.FiberedInGroupoids
public import Preliminaries.Tags.StacksAttribute
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Quot.CoherentStack
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.FiniteTypeProperties
public import Mathlib.CategoryTheory.Comma.StructuredArrow.Basic
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.FlatDimensionStagePresentation
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.Perfect.PseudoCoherentPullbackRepresentable
public import AlgebraicSpaceTheory.MoreOnMorphismsOfSpaces.Spaces.Perfect.RelativeOverField
public import Preliminaries.ModulesOnSites.Sheaf.StalkBaseChangeMate
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.EtaleLocalRingFibreProduct
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.GeometricModuleStalkBaseChange
public import AlgebraicSpaceTheory.MoreOnMorphismsOfSpaces.Spaces.Perfect.Relative
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ModulePullbackGeometricFibre
public import Preliminaries.SitesAndSheaves.Point.ModuleStalkDerived
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Spaces.RepresentedDerivedPullbackQuasicoherent
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleStalkPullbackEtaleLocalRing
public import Preliminaries.CohomologyOnSites.Sites.Point.ModuleStalkOverTorAmplitude
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ModulePullbackFlatExact
public import Preliminaries.MoreOnAlgebra.Perfect.BaseChangeTorAmplitude
public import DerivedCategoriesInGeometry.Scheme.DualizingComplexes.UpperShriek.FlatAlgebraBaseChange
public import Preliminaries.SitesAndSheaves.CoversTopRefinement
public import Preliminaries.ModulesOnSites.Sheaf.SitePointStalkColimits
public import Preliminaries.ModulesOnSites.Sheaf.StalkTensor
public import Preliminaries.MoreOnAlgebra.KFlat.Flat
public import Preliminaries.MoreOnAlgebra.KFlat.Iso
public import Mathlib.Algebra.Homology.HomologicalComplexAbelian
public import Mathlib.Algebra.Homology.Embedding.CochainComplex
public import Preliminaries.ModulesOnSites.Flat
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Quot.DerivedPullbackPseudofunctor
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Quot.RelativeHom
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.FinitePresentation
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Affine
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Spaces.SpaceDerivedCategory
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.AffineDerivedQuasicoherentPushforward
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.Perfect.RestrictExtensionByZero
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.QuasicoherentDerivedEtaleLocal
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Spaces.QuasicoherentDerivedEtalePullback
public import Preliminaries.DerivedCategories.HomotopyCategory.Adjunction
public import Preliminaries.Injectives.KInjective.RightAdjointOfExact
public import Preliminaries.DerivedCategories.AdmissibleSubcategories
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.LocallyFree
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleDerivedModulePullback
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.SmallZariskiSite
public import Preliminaries.SheavesOfModules.LocallyFree
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Spaces.SmallEtaleDerivedSheafHom
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.AffineOverFromAffineChartsAlgebraic
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.FinitePresentation
public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.DescendingFiniteTypeLimitImage
public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.ImageSystemProperties
public import SchemeTheory.Descent.SectionsPullbackComparison.Comparison
public import AlgebraicSpaceTheory.TopologiesOnAlgebraicSpaces.Spaces.CoveringComparison
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.PushforwardPresentationExact
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleDerivedModuleAdjunction
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleModulePullback
public import Preliminaries.CohomologyOnSites.DerivedPullback.DerivedPullbackStructureSheaf
public import Preliminaries.CohomologyOnSites.InternalHom.InvertibleDerivedSheafHomCounitOnASite
public import Preliminaries.CohomologyOnSites.UnboundedDerivedFunctor.LeftTExactness
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.AffineChartModelBaseChange
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleDerivedIsoLocal
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.QuasicoherentEtaleChart
public import Preliminaries.DerivedCategories.PseudoCoherentNakayamaModels
public import Preliminaries.DerivedCategories.Resolution.NatIntBridge
public import Preliminaries.MoreOnAlgebra.TorAmplitude.CanonicalCertificate
public import Preliminaries.MoreOnAlgebra.Tor.DerivedTensorProductIsLE
public import Preliminaries.MoreOnAlgebra.Tor.ExtremalDegrees
public import AlgebraicSpaceTheory.MoreOnMorphismsOfSpaces.DerivedPullbackCompositionCanonical
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleStalkAsPullback
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleDerivedModulePullbackBounded
public import Preliminaries.DerivedCategories.DerivedCategory.LeftDerivedOfExactFunctor
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.EtalePermanence
public import Mathlib.CategoryTheory.Limits.Constructions.Over.Basic
public import Mathlib.CategoryTheory.MorphismProperty.Limits
public import Mathlib.AlgebraicTopology.SimplexCategory.Truncated
public import Mathlib.AlgebraicTopology.SimplicialObject.Basic
public import Mathlib.Basic.Finite.Sigma
public import Mathlib.CategoryTheory.Limits.Constructions.FiniteProductsOfBinaryProducts
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.Spaces.FibreDegreeStratification
public import AlgebraicSpaceTheory.DescentAndAlgebraicSpaces.Spaces.QuasiCompactFpqcLocalAtTarget
public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.Spaces.FiniteTypeQuasicoherentSubobjectExtensionAffine
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleDerivedTensor
public import AlgebraicSpaceTheory.MoreOnMorphismsOfSpaces.Spaces.Perfect.RelativeSubcategory
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.SmallEtaleStructureSheafPerfect
public import Preliminaries.CohomologyOnSites.DerivedTensor.Existence
public import Preliminaries.CohomologyOnSites.TorAmplitude.IndependenceOfDerivedTensor
public import Preliminaries.SitesAndSheaves.Point.LocalizedPoint
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.RelativeTorDimensionStalkBridge
public import Preliminaries.CohomologyOnSites.TorAmplitude.LocallyFiniteTorDimension
public import Preliminaries.SitesAndSheaves.QuasiCompact
public import Preliminaries.CohomologyOnSites.TorAmplitude.Stalks
public import Preliminaries.SitesAndSheaves.QuasiCompact.ModuleFilteredColimitSections
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.SmallEtaleModelCoveringSet
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.FreeModuleSections
public import Preliminaries.CohomologyOnSites.InternalHom.DerivedHomBoundedBelow
public import Preliminaries.CohomologyOnSites.InternalHom.DerivedHomTriangulated
public import Preliminaries.CohomologyOnSites.InternalHom.PseudoCoherentHomComparison
public import Preliminaries.CohomologyOfSheaves.DerivedPushforward.InternalHomPullbackPseudoCoherent

/-!
# The window of the proof of Stacks 0DKY

Let `f : X ⟶ Y` be a proper, flat, finitely presented morphism of algebraic spaces with `Y`
quasi-compact, and let `E` be a `Y`-perfect object of `D(𝒪_X)`.  This file proves
`AlgebraicGeometry.Space.RelativelyPerfectHomWindow`: there is an integer `a` such that, for every
cartesian square `X' = X ×_Y Y'` with projections `g' : X' ⟶ X` and `f' : X' ⟶ Y'`, and every
morphism `φ : A ⟶ A'` of perfect objects of `D(𝒪_X)` which is an isomorphism on cohomology in
degrees `≥ k`, the map
`Rf'_* R𝓗om(L(g')^*A', L(g')^*E) ⟶ Rf'_* R𝓗om(L(g')^*A, L(g')^*E)`
is an isomorphism on cohomology in degrees `≤ a - k`.

The proof is the source's.  `X` is quasi-compact, so `E` has Tor amplitude in one interval
`[a₀, b₀]` over `f⁻¹𝒪_Y` at all of its geometric stalks
(`AlgebraicGeometry.Space.exists_stalkBound_of_locallyHasFiniteTorDimension`).  Stacks 0DKD, read
at the stalks, carries that bound to `L(g')^*E` over `f'⁻¹𝒪_{Y'}` for every cartesian square, so
`L(g')^*E` has no cohomology below `a₀`, uniformly in the square.  The cone `C` of `φ` has no
cohomology in degrees `≥ k`; `L(g')^*` is right t-exact, `R𝓗om(D^{≤ k-1}, D^{≥ a₀})` lies in
`D^{≥ a₀-k+1}` and `Rf'_*` is left t-exact, so the long exact cohomology sequence of the image of
the triangle of `φ` gives the window with `a = a₀ - 1`.

## Main results

* `AlgebraicGeometry.Space.exists_distinguished_smallEtaleDerivedSheafHom`: Stacks 08JC in the
  contravariant variable on an algebraic space.
* `AlgebraicGeometry.Space.isGE_smallEtaleDerivedSheafHom_of_isLE_of_isGE`:
  `R𝓗om(D^{≤ m}, D^{≥ n}) ⊆ D^{≥ n - m}` on an algebraic space.

## Implementation notes

*The cartesian input of Stacks 0DKD.*  Read at the étale local rings, the cartesian input of
Stacks 0DKD is `AlgebraicGeometry.Space.IsEtaleStalkTensorFlat`, which holds at every geometric
point of every cartesian square (`AlgebraicGeometry.Space.cartesian_etaleStalk_tensor_flat`).
The argument below reads the stalks at the points of the small étale sites rather than at the
étale local rings, where the
same transfer is `AlgebraicGeometry.Space.hasTorAmplitudeCanonical_structureStalk_of_cartesian`,
whose flatness input `AlgebraicGeometry.Space.cartesian_stalkRing_tensor_flat` is proved, so
nothing is carried.  The derived pullback along `g'` is computed on a K-flat representative of
`E` whose stalks are K-flat, as in
`AlgebraicGeometry.Space.ComplexesSituation.locallyHasFiniteTorDimension_pull`.

*The derived internal Hom.*  `AlgebraicGeometry.Space.smallEtaleDerivedSheafHom` is the derived
internal Hom of the equi-universe model of the small étale site read through the derived
equivalence `AlgebraicGeometry.Space.smallEtaleModelDerivedEquivalence`, whose two functors are
`CategoryTheory.Functor.mapDerivedCategory` of an equivalence of abelian categories; both the
triangle and the bound are therefore those of the model, transported along exact functors.

## References

* [Stacks Project, Tag 0DKY](https://stacks.math.columbia.edu/tag/0DKY)
* [Stacks Project, Tag 0DKD](https://stacks.math.columbia.edu/tag/0DKD)
* [Stacks Project, Tag 08JC](https://stacks.math.columbia.edu/tag/08JC)
* [Stacks Project, Tag 0DJJ](https://stacks.math.columbia.edu/tag/0DJJ)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated Opposite
open DCAG.TorAmplitude

attribute [-instance] DCAG.Cohomology.SiteModules.moduleSheavesAbelian

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-! ### The derived internal Hom on an algebraic space -/

section SheafHom

-- The standard model is forced: `AlgebraicGeometry.Space.smallEtaleDerivedSheafHom` is defined at
-- it, and at plain priority the derived category of the modules of the equi-universe model is
-- found at another model, so that the internal Hom of the model does not typecheck against it.
attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance] hasMapBifunctor_sheafTensor_smallEtaleModel

variable (X : AlgebraicSpaces B S hS)

/-- **Stacks 08JC in the contravariant variable, on an algebraic space.**  For a distinguished
triangle `T` of `D(𝒪_X)` and an object `E`, the two morphisms
`R𝓗om(T₃, E) ⟶ R𝓗om(T₂, E) ⟶ R𝓗om(T₁, E)` extend to a distinguished triangle.

This is `AlgebraicGeometry.RingedSite.exists_distinguished_derivedSheafHom` on the equi-universe
model, transported along the two exact functors of the derived equivalence with the model. -/
theorem exists_distinguished_smallEtaleDerivedSheafHom
    (E : DerivedCategory (SheafOfModules.{u} (ringedToposStructureRingSheaf B S hS X)))
    (T : Triangle (DerivedCategory (SheafOfModules.{u} (ringedToposStructureRingSheaf B S hS X))))
    (hT : T ∈ distTriang
      (DerivedCategory (SheafOfModules.{u} (ringedToposStructureRingSheaf B S hS X)))) :
    ∃ δ : ((smallEtaleDerivedSheafHom B S hS X).flip.obj E).obj (op T.obj₁) ⟶
        (((smallEtaleDerivedSheafHom B S hS X).flip.obj E).obj (op T.obj₃))⟦(1 : ℤ)⟧,
      Triangle.mk (((smallEtaleDerivedSheafHom B S hS X).flip.obj E).map T.mor₂.op)
        (((smallEtaleDerivedSheafHom B S hS X).flip.obj E).map T.mor₁.op) δ ∈
        distTriang
          (DerivedCategory (SheafOfModules.{u} (ringedToposStructureRingSheaf B S hS X))) := by
  let F := (smallEtaleModelModulesEquivalence B S hS X).functor.mapDerivedCategory
  let G := (smallEtaleModelModulesEquivalence B S hS X).inverse.mapDerivedCategory
  obtain ⟨δ₀, h₀⟩ := RingedSite.exists_distinguished_derivedSheafHom
    (smallEtaleModelRingedSite B S hS X.1 X.2) (F.obj E) (F.mapTriangle.obj T)
    (F.map_distinguished T hT)
  exact ⟨G.map δ₀ ≫ (G.commShiftIso (1 : ℤ)).hom.app _, G.map_distinguished _ h₀⟩

/-- **The derived internal Hom of a bounded-above object into a bounded-below one, on an
algebraic space.**  If `P` has no cohomology above degree `m` and `Q` none below degree `n`, then
`R𝓗om(P, Q)` has none below degree `n - m`. -/
theorem isGE_smallEtaleDerivedSheafHom_of_isLE_of_isGE
    (P Q : DerivedCategory (SheafOfModules.{u} (ringedToposStructureRingSheaf B S hS X)))
    (m n : ℤ) (hP : P.IsLE m) (hQ : Q.IsGE n) :
    (((smallEtaleDerivedSheafHom B S hS X).obj (op P)).obj Q).IsGE (n - m) := by
  let Φ := smallEtaleModelModulesEquivalence B S hS X
  rw [smallEtaleDerivedSheafHom_obj_obj]
  exact Φ.inverse.isGE_mapDerivedCategory_obj _ (n - m)
    (RingedSite.isGE_derivedSheafHom (smallEtaleModelRingedSite B S hS X.1 X.2) _ _ m n
      (Φ.functor.isLE_mapDerivedCategory_obj P m hP)
      (Φ.functor.isGE_mapDerivedCategory_obj Q n hQ))

end SheafHom

end AlgebraicGeometry.Space

end
