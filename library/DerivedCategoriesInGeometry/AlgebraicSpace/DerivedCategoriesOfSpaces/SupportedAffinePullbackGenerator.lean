/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Perfect/SupportedAffinePullbackGenerator.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.SupportedPerfectClassicalGenerator
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.SupportedPerfectGenerator
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.ApproximationSquareGeometry
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.DerivedPullbackPerfect
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.DerivedPullbackSupport
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ModulePushforwardSupport
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.AffineDerivedPushforwardReflectsIsomorphisms
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Spaces.QuasicoherentDerivedPushforwardAffineConservative
public import AlgebraicSpaceTheory.MoreOnMorphismsOfSpaces.DerivedPullbackTriangulated
public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.ImageSystemProperties
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.OpenSubspaceQuasiCompactOperations
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Spaces.QuasicoherentDerivedAdjunction

/-!
# Pulling back a supported perfect generator along an affine morphism

Let `g : X ⟶ X₀` be an affine morphism of algebraic spaces and `T₀ ⊆ |X₀|` a closed subset. If
`G₀` is a generator of `D_{QCoh,T₀}(𝒪_{X₀})` in the sense of Stacks 0AEC, then `Lg^*G₀` is a
generator of `D_{QCoh,g⁻¹T₀}(𝒪_X)`: for `E` in `D_QCoh(𝒪_X)` supported on `g⁻¹T₀`, the derived
direct image `Rg_*E` is supported on `T₀` (its cohomology sheaves are the direct images of those
of `E`), `Hom(Lg^*G₀[n], E) = Hom(G₀[n], Rg_*E)`, and `Rg_*` is conservative on `D_QCoh` for `g`
affine.

Combined with Stacks 0AEC on `X₀` and Stacks 0GFD on `X`, this gives the generation step of the
Noetherian approximation argument: when `X` and `X₀` are quasi-compact and quasi-separated and
`|X₀| ∖ T₀` is quasi-compact, a thick property of objects of `D(𝒪_X)` which holds for the
derived pullbacks of the perfect objects of `D(𝒪_{X₀})` supported on `T₀` holds for every perfect
object of `D(𝒪_X)` supported on `g⁻¹T₀`.

## References

* [Stacks Project, Tag 0AEC](https://stacks.math.columbia.edu/tag/0AEC)
* [Stacks Project, Tag 0GFD](https://stacks.math.columbia.edu/tag/0GFD)
* [Stacks Project, Tag 08II](https://stacks.math.columbia.edu/tag/08II)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated ZeroObject

attribute [local instance 5000] SheafOfModules.instAbelian
attribute [-instance] DCAG.Cohomology.SiteModules.moduleSheavesAbelian
  DCAG.Cohomology.SiteModules.moduleSheavesGrothendieck

universe u

namespace AlgebraicGeometry.Space

attribute [local instance] HasDerivedCategory.standard smallEtaleRingedSite_hasSheafify
  smallEtaleRingedSite_wEqualsLocallyBijective

attribute [local instance] pointTopology

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

/-- The complement of the inverse image of a closed subset with quasi-compact complement along a
quasi-compact morphism into a quasi-separated space, inside a quasi-compact space, is
quasi-compact. -/
theorem isCompact_compl_preimage_of_isQuasiCompact {X X₀ : AlgebraicSpaces B S hS} (g : X ⟶ X₀)
    (hXqc : IsQuasiCompactSpace B S hS X.1)
    (hX₀qs : IsAbsolutelyQuasiSeparated B S hS B.contains_terminal X₀.1)
    (T₀ : Set (points B S hS X₀.1)) (hT₀ : IsClosed T₀) (hT₀c : IsCompact T₀ᶜ) :
    IsCompact (pointsMap B S hS X.1 g.hom ⁻¹' T₀)ᶜ := by
  have hT : IsClosed (pointsMap B S hS X.1 g.hom ⁻¹' T₀) :=
    hT₀.preimage (continuous_pointsMap B S hS g.hom)
  let G₀ := (openSubspacesOrderIso B S hS X₀.1 X₀.2).symm ⟨T₀ᶜ, hT₀.isOpen_compl⟩
  have hG₀qc : IsQuasiCompactSpace B S hS G₀.1.toFunctor :=
    isQuasiCompactSpace_of_isCompact_range B S hS X₀.2 G₀.2 (by
      rw [range_openSubspacesOrderIso_symm B S hS X₀.1 X₀.2 T₀ hT₀]
      exact hT₀c)
  have hι₀ : IsQuasiCompact B S hS G₀.1.ι :=
    isQuasiCompact_of_isQuasiCompactSpace B S hS B.contains_terminal X₀.2 hX₀qs hG₀qc G₀.1.ι
  have hι := isQuasiCompact_openSubspacesOrderIso_symm_preimage B S hS X₀.2 X.2 g.hom T₀ hT₀ hι₀
    hT
  let G := (openSubspacesOrderIso B S hS X.1 X.2).symm
    ⟨(pointsMap B S hS X.1 g.hom ⁻¹' T₀)ᶜ, hT.isOpen_compl⟩
  have hGqc : IsQuasiCompactSpace B S hS G.1.toFunctor :=
    isQuasiCompactSpace_source_of_isQuasiCompact B S hS X.2 hXqc hι
  have := isCompact_range_of_isQuasiCompactSpace B S hS G.2 hGqc
  rwa [range_openSubspacesOrderIso_symm B S hS X.1 X.2 _ hT] at this

end AlgebraicGeometry.Space

end
