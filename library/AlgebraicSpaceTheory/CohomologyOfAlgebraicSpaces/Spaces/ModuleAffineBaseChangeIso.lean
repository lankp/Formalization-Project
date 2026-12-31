/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/ModuleAffineBaseChangeIso.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings.
-/
module

public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.AffineDirectImageQuasicoherent
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.AffineHigherPushforwardVanishing
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.ModuleAffineBaseChange
public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.MeromorphicFunctions
public import AlgebraicSpaceTheory.GroupoidsInAlgebraicSpaces.Spaces.Groupoids.QuasicoherentPullback
public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.ImageSystemProperties
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.AffineBaseChangeChart
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.EtaleModulePullbackUnitComp
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ModuleChartCorrespondence
public import Preliminaries.CommutativeAlgebra.CompleteIntersection.FieldGlobalToRingMap
public import Preliminaries.DividedPowerAlgebra.LocalCompleteIntersection.Basic
public import Preliminaries.DividedPowerAlgebra.TateResolution.TorComputation
public import Preliminaries.DividedPowerAlgebra.TateResolution.TwistedDerivation
public import Preliminaries.ModulesOnSites.Sheaf.LocalOnCover.FiniteType
public import Preliminaries.MoreOnAlgebra.BaseChange
public import Preliminaries.MoreOnAlgebra.Concatenation.QuasiRegularAppend
public import SchemeTheory.Descent.FlatBaseChange
public import SchemeTheory.Divisors.AssociatedPoints.Basic
public import SchemeTheory.Divisors.AssociatedPoints.MinimalSupport
public import SchemeTheory.Divisors.AssociatedPoints.Reduced
public import SchemeTheory.Divisors.AssociatedPoints.WeaklyAssociated
public import SchemeTheory.Divisors.Meromorphic.TotalQuotient
public import SchemeTheory.Divisors.NormInvertible.Recognition
public import SchemeTheory.EtaleMorphismsOfSchemes.Morphisms.Permanence
import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.RelativeNormalization
import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.DirectImageSectionsEqualizer

/-!
# The direct image along a representable morphism on sections

## References

* [Stacks Project, Tag 07U8](https://stacks.math.columbia.edu/tag/07U8)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite TensorProduct

universe u

namespace AlgebraicGeometry.Space

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

variable {X Y X' Y' : AlgebraicSpaces B S hS} {f : X ⟶ Y} {g : Y' ⟶ Y} {f' : X' ⟶ Y'}
  {g' : X' ⟶ X}

/-- For a representable `f : X ⟶ Y` and a chart `V` of `Y`, the square of the charts `V ×_Y X` and
`V` over `f`. -/
abbrev smallBaseChangeDiagram (f : X ⟶ Y) (hrep : yoneda.relativelyRepresentable f.hom)
    (V : SmallEtale B S hS Y.1) : ChartDiagram B S hS X.1 Y.1 f.hom :=
  ⟨(smallBaseChange B S hS f hrep).obj V, V, hrep.snd V.1.hom, hrep.w V.1.hom⟩

/-- The morphism `chartLift` of the square `smallBaseChangeDiagram` is the comparison of the two
forms of `V ×_Y X`. -/
theorem chartLift_smallBaseChangeDiagram (f : X ⟶ Y)
    (hrep : yoneda.relativelyRepresentable f.hom) (V : SmallEtale B S hS Y.1) :
    (smallBaseChangeComparisonIso B S hS f hrep V).hom =
      chartLift B S hS f (smallBaseChangeDiagram f hrep V) :=
  chartLift_eq B S hS f (smallBaseChangeDiagram f hrep V) _
    (smallBaseChangeComparisonIso_hom_projection B S hS f hrep V)

/-- The morphism `chartLift` of the square `smallBaseChangeDiagram` is surjective. -/
theorem isSurjective_chartLift_smallBaseChangeDiagram (f : X ⟶ Y)
    (hrep : yoneda.relativelyRepresentable f.hom) (V : SmallEtale B S hS Y.1) :
    IsSurjective B S hS ((SpacesEtale.toSpaces B S hS X).map
      (chartLift B S hS f (smallBaseChangeDiagram f hrep V))).hom := by
  rw [← chartLift_smallBaseChangeDiagram f hrep V]
  let e := (SpacesEtale.toSpaces B S hS X).mapIso (smallBaseChangeComparisonIso B S hS f hrep V)
  intro y
  refine ⟨pointsMap B S hS _ e.inv.hom y, ?_⟩
  rw [← pointsMap_comp_apply]
  have h : e.inv.hom ≫ e.hom.hom = 𝟙 _ := congrArg (fun q ↦ q.hom) e.inv_hom_id
  change pointsMap B S hS _ (e.inv.hom ≫ e.hom.hom) y = y
  rw [h, pointsMap_id, id_eq]

/-- For a representable `f`, the sections of `f_* F` over `V` are those of `F` over `V ×_Y X`. -/
theorem bijective_modulePushforwardCounitApp_smallBaseChangeDiagram (f : X ⟶ Y)
    (hrep : yoneda.relativelyRepresentable f.hom) (F : Modules.{u, u} B S hS X.1 X.2)
    (V : SmallEtale B S hS Y.1) :
    Function.Bijective
      (modulePushforwardCounitApp B S hS f F (smallBaseChangeDiagram f hrep V)) := by
  have hc := isSurjective_chartLift_smallBaseChangeDiagram f hrep V
  refine ⟨injective_modulePushforwardCounitApp f F _ hc, fun p ↦ ?_⟩
  let W := (smallBaseChange B S hS f hrep).obj V
  have hmono : Mono (chartLift B S hS f (smallBaseChangeDiagram f hrep V)) := by
    rw [← chartLift_smallBaseChangeDiagram f hrep V]
    infer_instance
  have hR : IsPullback ((comparisonFunctor B S hS X).map (𝟙 W))
      ((comparisonFunctor B S hS X).map (𝟙 W))
      (chartLift B S hS f (smallBaseChangeDiagram f hrep V))
      (chartLift B S hS f (smallBaseChangeDiagram f hrep V)) := by
    rw [(comparisonFunctor B S hS X).map_id]
    exact IsKernelPair.id_of_mono _
  have hk : IsSurjective B S hS
      ((SpacesEtale.toSpaces B S hS X).map ((comparisonFunctor B S hS X).map (𝟙 W))).hom := by
    rw [(comparisonFunctor B S hS X).map_id, (SpacesEtale.toSpaces B S hS X).map_id]
    exact isSurjective_id B S hS _
  exact exists_modulePushforwardCounitApp_eq f F _ hc (𝟙 W) (𝟙 W) hR (𝟙 W) hk p rfl

end AlgebraicGeometry.Space
