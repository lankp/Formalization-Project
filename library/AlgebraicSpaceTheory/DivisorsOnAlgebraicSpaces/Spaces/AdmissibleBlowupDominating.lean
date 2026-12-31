/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/AdmissibleBlowupDominating.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; split in two; reduced to the
declarations that this library needs; names of modules.
-/
module

public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ClosedSubspacePoints
public import AlgebraicSpaceTheory.DescentAndAlgebraicSpaces.Spaces.FpqcOpenSubspaceDescent
public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.BlowupDivisorPullback
public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.BlowupIsomorphismOffCentre
public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.EffectiveCartierDivisorSummands
public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.ReesProjBaseChangeComposition
public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.SupportChartKer
public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.WeaklyAssociatedReduced
public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.Spaces.SupportedSectionsSubsheaf
public import AlgebraicSpaceTheory.MoreOnMorphismsOfSpaces.EtaleLocalRingMap
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.SchemeTheoreticImagePoints
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.ChartIdealSheafPreimage
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.FlatModuleGeometricPointCriterion
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.SurjectiveFpqcLocalAtTarget
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Descent.Germ.LocalRingProperty
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.EtaleChartSchemePoints
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.GeometricModuleStalkBaseChange
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleLocallyRinged
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.StalkIndependenceOfGeometricPoint
public import Preliminaries.CommutativeAlgebra.Ideal.AssociatedPrime.WeaklyAssociatedFieldExtension
public import Preliminaries.CommutativeAlgebra.Ideal.WeaklyAssociatedPrime.Functoriality
public import Preliminaries.CommutativeAlgebra.TensorProduct.LocalAlgebra
public import Preliminaries.ModulesOnSites.Sheaf.FinitePresentationSections
public import Preliminaries.ModulesOnSites.Sheaf.LocalOnCover.LocalGeneration
public import Preliminaries.SheavesOfModules.Sites.Modules.InvertibleRankOneEssentiallySmall
public import Preliminaries.SitesAndSheaves.Localization.RingedSiteLocalization
public import SchemeTheory.Divisors.AdmissibleDominating
public import SchemeTheory.Divisors.AssociatedPoints.AffineComparison
public import SchemeTheory.Divisors.AssociatedPoints.StructureSheafStalk
public import SchemeTheory.Divisors.AssociatedPoints.WeaklyAssociated
public import SchemeTheory.Divisors.ReesSituationComparison
public import SchemeTheory.GroupoidSchemes.InvariantSubobject
public import SchemeTheory.Schemes.IdealSheafComapMul
import AlgebraicSpaceTheory.ChowGroupsOfSpaces.Spaces.Chow.PreimagePointSet
import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.BlowupComposite
import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.BlowupFlatBaseChange
import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.ClosedImmersionFinitePresentation
import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.UniversallyInjective.Basic
import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleRepresentableBaseChange
import Preliminaries.ModulesOnSites.RingedToposHom
import Preliminaries.ModulesOnSites.Sheaf.LocalOnCover.FiniteType
import Preliminaries.ModulesOnSites.Sheaf.SiteCoherenceKernels
import Preliminaries.SitesAndSheaves.Topos.MorphismOfTopoiRing
import SchemeTheory.EtaleCohomology.RecoveringMorphisms.RingedSiteHom
import SchemeTheory.MoreOnFlatness.BlowingUp.FiniteTypeIdealSheaf
import SchemeTheory.TopologiesOnSchemes.BigSites.ZariskiPrecoverage
import SchemeTheory.TopologiesOnSchemes.SiteStructureSheaf
import SchemeTheory.TopologiesOnSchemes.Smooth.StandardRefinement
import SchemeTheory.TopologiesOnSchemes.Zariski.StandardCovering

/-!
# Sums of closed subspaces and admissible blowups

The sum of closed subspaces of an algebraic space is again finitely presented if the summands are,
and its points are the union of theirs. With it one finds an admissible blowup which dominates
finitely many given ones.

## Main definitions

* `AlgebraicGeometry.Space.sumClosedSubspacesList` is the sum of a finite list of closed subspaces.

## Main results

* `AlgebraicGeometry.Space.isFinitePresentation_ι_sumClosedSubspaces`: a sum of finitely presented
  closed subspaces is finitely presented.
* `AlgebraicGeometry.Space.subspacePointSet_sumClosedSubspaces`: the points of a sum are the union
  of the points.
* `AlgebraicGeometry.Space.IsBlowupAlong.of_iso_over`: a space isomorphic to a blowup over `X` is a
  blowup.

## References

* [Stacks Project, Tag 086C](https://stacks.math.columbia.edu/tag/086C)
* [Stacks Project, Tag 083U](https://stacks.math.columbia.edu/tag/083U)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u v

namespace AlgebraicGeometry.Space

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

/-- A closed subspace is finitely presented if and only if its ideal sheaf on the atlas is finitely
generated on affine opens. -/
theorem isFinitePresentation_ι_iff_fg_chartKer (X : AlgebraicSpaces B S hS)
    (Z : ClosedSubspaces B S hS X.1) :
    IsFinitePresentation B S hS Z.1.ι ↔
      ∀ A : ((BigFppfOver.toScheme B S hS).obj (atlasObj B S hS X)).affineOpens,
        ((chartKer B S hS X Z (atlasHom B S hS X)).ideal A).FG :=
  isFinitePresentation_iff_fg_ker_of_surjectiveEtaleChart B S hS
    (Z := ⟨Z.1.toFunctor, Z.2.1⟩) (X := X) (ObjectProperty.homMk Z.1.ι) Z.2.2
    (atlasHom_etale B S hS X) (atlasHom_surjective B S hS X)

/-- The sum of two finitely presented closed subspaces is finitely presented. -/
theorem isFinitePresentation_ι_sumClosedSubspaces (X : AlgebraicSpaces B S hS)
    (D₁ D₂ : ClosedSubspaces B S hS X.1)
    (h₁ : IsFinitePresentation B S hS D₁.1.ι)
    (h₂ : IsFinitePresentation B S hS D₂.1.ι) :
    IsFinitePresentation B S hS (sumClosedSubspaces B S hS X D₁ D₂).1.ι := by
  rw [isFinitePresentation_ι_iff_fg_chartKer, chartKer_sumClosedSubspaces]
  exact Scheme.IdealSheafData.IsFiniteType.mul
    ((isFinitePresentation_ι_iff_fg_chartKer X D₁).1 h₁)
    ((isFinitePresentation_ι_iff_fg_chartKer X D₂).1 h₂)

/-- The set of points of a sum of two closed subspaces is the union of their sets of points. -/
theorem subspacePointSet_sumClosedSubspaces (X : AlgebraicSpaces B S hS)
    (D₁ D₂ : ClosedSubspaces B S hS X.1) :
    subspacePointSet B S hS X.1 (sumClosedSubspaces B S hS X D₁ D₂).1 =
      subspacePointSet B S hS X.1 D₁.1 ∪ subspacePointSet B S hS X.1 D₂.1 := by
  have hsurj : Function.Surjective
      (pointsMap B S hS (yoneda.obj (atlasObj B S hS X)) (atlasHom B S hS X)) :=
    (presheafSurjective_iff_isSurjective_yoneda B S hS X.1 X.2 (atlasObj B S hS X)
      (atlasHom B S hS X)).1 (atlasHom_surjective B S hS X)
  ext p
  obtain ⟨w, rfl⟩ := hsurj p
  rw [Set.mem_union, mem_range_pointsMap_ι_iff, mem_range_pointsMap_ι_iff,
    mem_range_pointsMap_ι_iff, range_rep_snd_eq_support_chartKer,
    range_rep_snd_eq_support_chartKer, range_rep_snd_eq_support_chartKer,
    chartKer_sumClosedSubspaces, Scheme.IdealSheafData.support_mul,
    TopologicalSpace.Closeds.coe_sup, Set.mem_union]

/-- If the inverse image of `D₁ + D₂` is an effective Cartier divisor, so is that of `D₁`. -/
theorem isPullbackDefined_left_of_sumClosedSubspaces {X Y : AlgebraicSpaces B S hS} (f : Y ⟶ X)
    (D₁ D₂ : ClosedSubspaces B S hS X.1)
    (h : IsPullbackDefined B S hS f (sumClosedSubspaces B S hS X D₁ D₂)) :
    IsPullbackDefined B S hS f D₁ :=
  isEffectiveCartierDivisor_left_of_sumClosedSubspaces B S hS Y _ _
    (isEffectiveCartierDivisor_of_subfunctor_eq
      (congrArg Subtype.val (preimage_sumClosedSubspaces B S hS f D₁ D₂)).symm h)

/-- If the inverse image of `D₁ + D₂` is an effective Cartier divisor, so is that of `D₂`. -/
theorem isPullbackDefined_right_of_sumClosedSubspaces {X Y : AlgebraicSpaces B S hS} (f : Y ⟶ X)
    (D₁ D₂ : ClosedSubspaces B S hS X.1)
    (h : IsPullbackDefined B S hS f (sumClosedSubspaces B S hS X D₁ D₂)) :
    IsPullbackDefined B S hS f D₂ :=
  isEffectiveCartierDivisor_right_of_sumClosedSubspaces B S hS Y _ _
    (isEffectiveCartierDivisor_of_subfunctor_eq
      (congrArg Subtype.val (preimage_sumClosedSubspaces B S hS f D₁ D₂)).symm h)

/-! ### The sum of a finite family of closed subspaces -/

/-- The sum of `Z₀` and the closed subspaces indexed by a list. -/
def sumClosedSubspacesList (X : AlgebraicSpaces B S hS) {ι : Type v}
    (Z : ι → ClosedSubspaces B S hS X.1) (Z₀ : ClosedSubspaces B S hS X.1) :
    List ι → ClosedSubspaces B S hS X.1
  | [] => Z₀
  | i :: l => sumClosedSubspaces B S hS X (Z i) (sumClosedSubspacesList X Z Z₀ l)

/-- A set of points disjoint from `Z₀` and every `Z i` is disjoint from their sum along a list. -/
theorem disjoint_subspacePointSet_sumClosedSubspacesList (X : AlgebraicSpaces B S hS)
    {ι : Type v} (Z : ι → ClosedSubspaces B S hS X.1) (Z₀ : ClosedSubspaces B S hS X.1)
    (W : Set (points B S hS X.1))
    (hZ₀ : Disjoint W (subspacePointSet B S hS X.1 Z₀.1))
    (hZ : ∀ i, Disjoint W (subspacePointSet B S hS X.1 (Z i).1)) :
    ∀ l : List ι, Disjoint W (subspacePointSet B S hS X.1 (sumClosedSubspacesList X Z Z₀ l).1)
  | [] => hZ₀
  | i :: l => by
    rw [sumClosedSubspacesList, subspacePointSet_sumClosedSubspaces]
    exact (hZ i).union_right
      (disjoint_subspacePointSet_sumClosedSubspacesList X Z Z₀ W hZ₀ hZ l)

/-! ### Commutativity of the sum -/

/-- The sum of two closed subspaces is the descent of the closed subscheme of the atlas defined by
the product of their ideal sheaves. -/
theorem sumClosedSubspaces_val (X : AlgebraicSpaces B S hS)
    (D₁ D₂ : ClosedSubspaces B S hS X.1) :
    (sumClosedSubspaces B S hS X D₁ D₂).1 =
      invariantSubspace B S hS (atlasHom B S hS X)
        (Subobject.mk (chartKer B S hS X D₁ (atlasHom B S hS X) *
          chartKer B S hS X D₂ (atlasHom B S hS X)).subschemeι) :=
  rfl

/-- The sum of two closed subspaces is commutative. -/
theorem sumClosedSubspaces_comm (X : AlgebraicSpaces B S hS)
    (D₁ D₂ : ClosedSubspaces B S hS X.1) :
    sumClosedSubspaces B S hS X D₁ D₂ = sumClosedSubspaces B S hS X D₂ D₁ :=
  Subtype.ext (by
    rw [sumClosedSubspaces_val, sumClosedSubspaces_val,
      mul_comm (chartKer B S hS X D₂ (atlasHom B S hS X))
        (chartKer B S hS X D₁ (atlasHom B S hS X))])

/-! ### Inverse images and isomorphisms -/

/-- The inverse image of a finitely presented closed subspace is finitely presented. -/
theorem isFinitePresentation_ι_preimage {X Y : AlgebraicSpaces B S hS} (f : Y ⟶ X)
    (Z : ClosedSubspaces B S hS X.1) (hfp : IsFinitePresentation B S hS Z.1.ι) :
    IsFinitePresentation B S hS (Z.1.preimage f.hom).ι := by
  have hcs : IsClosedSubspace B S hS (Z.1.preimage f.hom) :=
    isClosedSubspace_preimage B S hS f.hom Z.1 X.2 Y.2 Z.2
  have hsqA : IsPullback
      (ObjectProperty.homMk (Z.1.fromPreimage f.hom) :
        (⟨(Z.1.preimage f.hom).toFunctor, hcs.1⟩ : AlgebraicSpaces B S hS) ⟶
          (⟨Z.1.toFunctor, Z.2.1⟩ : AlgebraicSpaces B S hS))
      (ObjectProperty.homMk (Z.1.preimage f.hom).ι :
        (⟨(Z.1.preimage f.hom).toFunctor, hcs.1⟩ : AlgebraicSpaces B S hS) ⟶ Y)
      (ObjectProperty.homMk Z.1.ι : (⟨Z.1.toFunctor, Z.2.1⟩ : AlgebraicSpaces B S hS) ⟶ X) f :=
    IsPullback.of_map_of_faithful
      (F := ObjectProperty.ι (fun T : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u ↦
        IsAlgebraicSpace B S hS T)) (Subfunctor.isPullback_preimage f.hom Z.1)
  exact MorphismProperty.IsStableUnderBaseChange.of_isPullback
    (P := fun ⦃F G : AlgebraicSpaces B S hS⦄ (g : F ⟶ G) ↦ IsFinitePresentation B S hS g.hom)
    hsqA hfp

/-- Let `f : X' ⟶ X` be a blowup of `X` in `Z` and `e : X'' ≅ X'` an isomorphism. Then `e.hom ≫ f`
is a blowup of `X` in `Z`. -/
theorem IsBlowupAlong.of_iso_over {X X' X'' : AlgebraicSpaces B S hS}
    {Z : ClosedSubspaces B S hS X.1} {f : X' ⟶ X} (hf : IsBlowupAlong B S hS Z f)
    (e : X'' ≅ X') : IsBlowupAlong B S hS Z (e.hom ≫ f) := by
  refine isBlowupAlong_of_existsUnique_lift
    (isPullbackDefined_of_iso_over e rfl Z hf.isPullbackDefined) fun W w hw ↦ ?_
  obtain ⟨l, hl, hlu⟩ := hf.existsUnique_lift w hw
  refine ⟨l ≫ e.inv, ?_, fun m hm ↦ ?_⟩
  · change (l ≫ e.inv) ≫ e.hom ≫ f = w
    rw [Category.assoc, Iso.inv_hom_id_assoc]
    exact hl
  · have hm' : m ≫ e.hom ≫ f = w := hm
    have h1 : m ≫ e.hom = l := hlu (m ≫ e.hom)
      (show (m ≫ e.hom) ≫ f = w by rw [Category.assoc]; exact hm')
    rw [← h1, Category.assoc, Iso.hom_inv_id, Category.comp_id]

end AlgebraicGeometry.Space

end
