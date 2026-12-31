/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/FiniteSchemeClosedInFiniteFinitePresentation.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.CoproductDecomposition
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.PresentationFromQuotient
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.QuotientSheafPresentation
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.RelocalizeModules
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.CoherentChartSectionsFinite
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.IdealPushforwardAffine
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.DecentOpenSubspace
public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.DescendingFiniteTypeCartesian
public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.FiniteAlgebraSurjectiveSystemOfSymmetricAlgebra
public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.FinitePresentationQuotientQcqs
public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.QuasiAffineClosedInFinitePresentationAssembly
public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.Spaces.FiniteSchemeCoverChartSquares
public import AlgebraicSpaceTheory.MoreOnMorphismsOfSpaces.ClosedSubspaceStructureSheaf
public import AlgebraicSpaceTheory.MoreOnMorphismsOfSpaces.DefiningIdealEtaleRestriction
public import AlgebraicSpaceTheory.MoreOnMorphismsOfSpaces.QuasiFiniteNormalization
public import AlgebraicSpaceTheory.MoreOnMorphismsOfSpaces.QuotientByFiniteRelation
public import AlgebraicSpaceTheory.MoreOnMorphismsOfSpaces.RelativeDimensionDenseOpen
public import AlgebraicSpaceTheory.MoreOnMorphismsOfSpaces.Thickening
public import AlgebraicSpaceTheory.MoreOnMorphismsOfSpaces.UnramifiedMonomorphism
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.IsoInvariance
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.QuasiCompactYoneda
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.DirectImageChartProjection
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.IntegralAffine
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.IntegralDirectImageAlgebra
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.QuasiCompactSchemeTheoreticImage
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.AlgebraSheafRingSheaf
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ChartBaseChangeOpenChartCovering
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ChartRestrictionCoherent
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.DirectImageRestrictionRan
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.DirectImageRestrictionRing
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.FiniteDirectImageChartFiniteness
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.PushforwardAlgebraChartIntegral
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SchemePointsNaturality
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SiteObjectOver
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SupportChartZariski
public import Preliminaries.CommutativeAlgebra.Ideal.WeaklyAssociatedPrime.FlatFibre
public import Preliminaries.CommutativeAlgebra.Matrix.DeterminantalRank.ComplexRank
public import Preliminaries.CommutativeAlgebra.Matrix.DeterminantalRank.ExteriorRank
public import Preliminaries.CommutativeAlgebra.TensorProduct.BaseRingAddEquiv
public import Preliminaries.DerivedCategories.ComponentIso
public import Preliminaries.MoreOnAlgebra.Localization.Glueing.ExtendScalarsComp
public import SchemeTheory.Divisors.AssociatedPoints.PullbackStalk
public import SchemeTheory.GroupoidSchemes.QuotientSheaf.BigSitePullbackSquare
public import SchemeTheory.MoreOnFlatness.WeaklyAssociatedTensorPullback
public import SchemeTheory.MorphismsOfSchemes.Affine.QuasiAffineStability
public import SchemeTheory.MorphismsOfSchemes.Affine.RelativeSpecCriterion
public import SchemeTheory.Schemes.PullbackSections.Stalk
public import SchemeTheory.TopologiesOnSchemes.Etale.SiteAxioms
public import SchemeTheory.TopologiesOnSchemes.Fppf.Subcanonical

/-!
# The direct image of the structure sheaf along a finite morphism

Let `f : Y ⟶ X` be a finite morphism of algebraic spaces over a scheme `S`. Then `f_*𝒪_Y` is a
finite `𝒪_X`-algebra.

## Main results

* `AlgebraicGeometry.Space.isFinite_pushforwardAlgebra_of_isFinite`: the direct image of the
  structure sheaf along a finite morphism is a finite algebra.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

attribute [local instance] pointTopology

/-- An affine morphism of algebraic spaces is representable by schemes, with affine base changes. -/
private theorem relativelyRepresentable_and_presheaf_isAffineHom
    {X Y : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (f : X ⟶ Y) (hX : IsAlgebraicSpace B S hS X)
    (hY : IsAlgebraicSpace B S hS Y) (hf : IsAffineHom B S hS f) :
    yoneda.relativelyRepresentable f ∧
      (MorphismProperty.inverseImage
        (@_root_.AlgebraicGeometry.IsAffineHom.{u} : MorphismProperty Scheme.{u})
        (BigFppfOver.toScheme B S hS)).presheaf f :=
  ((isAffineHom_tfae_of_isAlgebraicSpace B S hS f hX hY).out 2 1).mp hf

/-- The direct image of the structure sheaf along a finite morphism is a finite algebra: on every
affine étale chart of the target its structure-algebra map is finite. -/
theorem isFinite_pushforwardAlgebra_of_isFinite {X Y : AlgebraicSpaces B S hS} (f : Y ⟶ X)
    (hf : IsFinite B S hS f.hom) : (pushforwardAlgebra B S hS (Over.mk f)).IsFinite := by
  intro W hW
  have hrep : yoneda.relativelyRepresentable f.hom :=
    (relativelyRepresentable_and_presheaf_isAffineHom B S hS f.hom Y.2 X.2
      (IsFinite.isAffineHom hf)).2.rep
  change RingHom.Finite ((smallEtaleRingedToposHom B S hS (Over.mk f).hom).fSharp.hom.app
    (op W)).hom
  rw [pushforwardAlgebra_algebraMap_eq_comp B S hS f hrep W]
  refine RingHom.Finite.comp ?_ ?_
  · exact RingHom.Finite.of_surjective _ (ConcreteCategory.bijective_of_isIso
      (pushforwardAlgebraSectionsIso B S hS (Over.mk f) hrep W).inv).2
  · rw [← smallBaseChangeChartRingHom_eq B S hS f hrep W]
    exact finite_smallBaseChangeChartRingHom B S hS f hf hrep W hW

end AlgebraicGeometry.Space
