/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/FunctorsAndMorphisms/IntegralTransformQcoh/Convolution.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.AffineDerivedPushforward
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.Coherator.AffinePushforwardExact
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.PushforwardTExactness
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfVarieties.FourierMukai.Composition
public import Preliminaries.HomologicalAlgebra.DerivedCoherent.SerreClass
public import Preliminaries.ModulesOnSites.Sheaf.FlatCriterion
public import Preliminaries.SheavesOfModules.Flat.PullbackTensorExact
public import Preliminaries.SitesAndSheaves.Descent.SingletonCoalgebraObj
public import Preliminaries.Stacks.Sites.Descent.OfRefinement
public import Preliminaries.Tags.StacksAttribute
public import SchemeTheory.CohomologyOfSchemes.DerivedSections
public import SchemeTheory.CohomologyOfSchemes.DerivedVarieties.ExternalTensor.Basic
public import SchemeTheory.CohomologyOfSchemes.RelativeCechAcyclic.Basic
public import SchemeTheory.ConstructionsOfSchemes.Descent
public import SchemeTheory.ConstructionsOfSchemes.ModuleHomGlue.PullbackCover
public import SchemeTheory.Descent.ModuleGlueChartAdjunct
public import SchemeTheory.Descent.ModuleGlueOverlapCocycle
public import SchemeTheory.FunctorsAndMorphisms.Duality.ProjectionFormulaLocal
public import SchemeTheory.FunctorsAndMorphisms.IntegralTransformQcoh.Equivalence
public import SchemeTheory.LimitsOfSchemes.DerivedFunctorAdditive
public import SchemeTheory.LimitsOfSchemes.RestrictPullbackCoherence
public import SchemeTheory.MoreOnFlatness.Flattening.StrictTransformFlatnessTransport
public import SchemeTheory.PropertiesOfSchemes.AffineExtend.Induction
public import SchemeTheory.Schemes.QcohPushforwardOpen.Basic
public import SchemeTheory.Varieties.ClosedCoverGlue.Sections

/-!
# Projections of a triple fibre product

The file also gives, as instances, that `pr_{13}` and `pr_{23}` are quasi-compact, quasi-separated
or affine when the structure morphism they are a base change of is.

## Main results

* `AlgebraicGeometry.isPullback_fourierMukaiPr12_pr13`: the square with sides `pr_{12}`, `pr_{13}`
  over the two projections to `X` is cartesian, so `pr_{13}` is a base change of `Y ⟶ Spec R`.

## References

* [Stacks Project, Tag 0GPC](https://stacks.math.columbia.edu/tag/0GPC)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry

universe u v w

namespace AlgebraicGeometry

/-! ### The third cartesian square of the triple fibre product -/

section Geometry

variable {S X Y Z : Scheme.{u}} (f : X ⟶ S) (g : Y ⟶ S) (h : Z ⟶ S)

/-- **The triple fibre product is the fibre product of `X ×_S Y` and `X ×_S Z` over `X`**: the
square with sides `pr_{12}`, `pr_{13}` over the two projections to `X` is cartesian.

Together with `AlgebraicGeometry.isPullback_fourierMukaiPr12_pr23` this is the third of the three
cartesian squares the triple fibre product carries.  It exhibits `pr_{13}` as a base change of
`pr_1 : X ×_S Y ⟶ X`, which is itself a base change of `g`, and that is how the properties of
`pr_{13}` are deduced from those of `g` alone below. -/
theorem isPullback_fourierMukaiPr12_pr13 :
    IsPullback (fourierMukaiPr12 f g h) (fourierMukaiPr13 f g h) (pullback.fst f g)
      (pullback.fst f h) := by
  refine (IsPullback.of_right ?_ (fourierMukaiPr13_fst f g h)
    (IsPullback.of_hasPullback f h).flip).flip
  rw [fourierMukaiPr13_snd, pullback.condition]
  exact (IsPullback.of_hasPullback (pullback.snd f g ≫ g) h).flip

/-- The first projection of `X ×_S Y` is a base change of `g`, hence quasi-compact when `g`
is. -/
instance quasiCompact_pullbackFst_of_quasiCompact_right [QuasiCompact g] :
    QuasiCompact (pullback.fst f g) :=
  MorphismProperty.IsStableUnderBaseChange.of_isPullback
    (IsPullback.of_hasPullback f g).flip inferInstance

/-- The first projection of `X ×_S Y` is a base change of `g`, hence quasi-separated when `g`
is. -/
instance quasiSeparated_pullbackFst_of_quasiSeparated_right [QuasiSeparated g] :
    QuasiSeparated (pullback.fst f g) :=
  MorphismProperty.IsStableUnderBaseChange.of_isPullback
    (IsPullback.of_hasPullback f g).flip inferInstance

/-- `pr_{13}` is quasi-compact as soon as the middle morphism `g` is, being a base change of a
base change of `g`.  This is sharper than deducing it from all three morphisms. -/
instance quasiCompact_fourierMukaiPr13_of_quasiCompact_middle [QuasiCompact g] :
    QuasiCompact (fourierMukaiPr13 f g h) :=
  MorphismProperty.IsStableUnderBaseChange.of_isPullback
    (isPullback_fourierMukaiPr12_pr13 f g h) inferInstance

/-- `pr_{13}` is quasi-separated as soon as the middle morphism `g` is, being a base change of a
base change of `g`. -/
instance quasiSeparated_fourierMukaiPr13_of_quasiSeparated_middle [QuasiSeparated g] :
    QuasiSeparated (fourierMukaiPr13 f g h) :=
  MorphismProperty.IsStableUnderBaseChange.of_isPullback
    (isPullback_fourierMukaiPr12_pr13 f g h) inferInstance

/-- `pr_{13}` is affine as soon as the middle morphism `g` is, being a base change of a base
change of `g`. -/
instance isAffineHom_fourierMukaiPr13_of_isAffineHom_middle [IsAffineHom g] :
    IsAffineHom (fourierMukaiPr13 f g h) :=
  have : IsAffineHom (pullback.fst f g) :=
    MorphismProperty.IsStableUnderBaseChange.of_isPullback
      (IsPullback.of_hasPullback f g).flip inferInstance
  MorphismProperty.IsStableUnderBaseChange.of_isPullback
    (isPullback_fourierMukaiPr12_pr13 f g h) this

/-- The second projection of `X ×_S Y` is a base change of `f`, hence affine when `f` is. -/
instance isAffineHom_pullbackSnd_of_isAffineHom_left [IsAffineHom f] :
    IsAffineHom (pullback.snd f g) :=
  MorphismProperty.IsStableUnderBaseChange.of_isPullback
    (IsPullback.of_hasPullback f g) inferInstance

/-- `pr_{23}` is affine as soon as the outer morphism `f` is, being a base change of the second
projection of `X ×_S Y` and hence of `f`. -/
instance isAffineHom_fourierMukaiPr23_of_isAffineHom_outer [IsAffineHom f] :
    IsAffineHom (fourierMukaiPr23 f g h) :=
  MorphismProperty.IsStableUnderBaseChange.of_isPullback
    (isPullback_fourierMukaiPr12_pr23 f g h) inferInstance

end Geometry

end AlgebraicGeometry

end
