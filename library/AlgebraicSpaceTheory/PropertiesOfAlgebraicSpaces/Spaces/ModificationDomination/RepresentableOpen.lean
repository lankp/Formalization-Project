/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/ModificationDomination/RepresentableOpen.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import AlgebraicSpaceTheory.AlgebraicSpaces.Descent.ClosedImmersionEtaleDescent
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.ClosedSubspaceRange
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.Morphisms
public import AlgebraicSpaceTheory.AlgebraicSpacesOverFields.Spaces.WeilDivisor
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.SchemeImageDominant
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.RelativeLocalCriteria
public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.SupportChartKer
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.FactorThroughClosedSubspace
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.ZeroScheme
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ModificationDomination.AffineCentre
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.OpenImmersionCoverRepresentable
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.OpenSubspaceCorrespondence
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.Points
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.PointsRepresentable
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.PointsTopology
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SheafSupport
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SurjectiveOnPoints
public import Preliminaries.Tags.StacksAttribute
public import SchemeTheory.MoreOnMorphisms.LocalCompleteIntersection.Defs

/-!
# Open subspaces of a scheme and their scheme-theoretic closures

For an object `Q` of the big fppf site over `S` and an open `O` of its underlying scheme, the
open subspace of the algebraic space represented by `Q` cut out by the points over `O` is the
range of the open subscheme `O`; it is compatible with inverse images along morphisms of the
site; and its scheme-theoretic closure is the closed subspace cut out by the kernel of
`𝒪_Q ⟶ ι_*𝒪_O`, which is the scheme-theoretic closure of `O` in the scheme `Q`.

## Main results

* `AlgebraicGeometry.Space.openSubspaceOfPoints_preimage_pointsToScheme`: the open subspace cut
  out by the points over `O` is the range of `O`.
* `AlgebraicGeometry.Space.subspacePointSet_closedSubspaceOfIdeal`: the points of `Z_K`.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Space

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

/-- The points of the algebraic space represented by `Q` in the range of a morphism of the site
are those over the range of the underlying morphism of schemes. -/
theorem range_pointsMap_yoneda_map_eq_preimage {Q Q' : BigFppfOver B S hS} (h : Q' ⟶ Q) :
    Set.range (pointsMap B S hS (yoneda.obj Q') (yoneda.map h)) =
      pointsToScheme B S hS Q ⁻¹' Set.range ((BigFppfOver.toScheme B S hS).map h) :=
  Set.ext fun w => mem_range_pointsMap_yoneda_map_iff B S hS h w

/-- **The open subspace cut out by the points over an open `O` of the scheme is the range of
`O`.** -/
theorem openSubspaceOfPoints_preimage_pointsToScheme (Q : BigFppfOver B S hS)
    (O : ((BigFppfOver.toScheme B S hS).obj Q).Opens) :
    openSubspaceOfPoints B S hS (yoneda.obj Q) (pointsToScheme B S hS Q ⁻¹' (O : Set _)) =
      Subfunctor.range (yoneda.map (openSubHom Q O)) := by
  have h := range_eq_openSubspaceOfPoints_of_isOpenImmersion B S hS (yoneda.map (openSubHom Q O))
    (isOpenImmersion_yoneda_map B S hS _ (by
      rw [toScheme_map_openSubHom B S hS]
      exact inferInstanceAs (AlgebraicGeometry.IsOpenImmersion O.ι)))
  have hr : Set.range ((BigFppfOver.toScheme B S hS).map (openSubHom Q O)) = (O : Set _) := by
    rw [← Scheme.Opens.range_ι O]
    exact congrArg (fun k : (BigFppfOver.toScheme B S hS).obj (openSub Q O) ⟶
      (BigFppfOver.toScheme B S hS).obj Q => Set.range k) (toScheme_map_openSubHom B S hS Q O)
  rw [h, range_pointsMap_yoneda_map_eq_preimage, hr]

/-- **The points of `Z_K` are the points over the support of `K`.** -/
theorem subspacePointSet_closedSubspaceOfIdeal (T : BigFppfOver B S hS)
    (K : ((BigFppfOver.toScheme B S hS).obj T).IdealSheafData) :
    subspacePointSet B S hS (yoneda.obj T) (closedSubspaceOfIdeal T K).1 =
      pointsToScheme B S hS T ⁻¹' (K.support : Set _) := by
  ext w
  have h := mem_range_pointsMap_ι_iff B S hS (schemeSpace T) (closedSubspaceOfIdeal T K)
    (𝟙 (yoneda.obj T)) w
  have h' : pointsMap B S hS (yoneda.obj T) (𝟙 (yoneda.obj T)) w = w :=
    congrFun (pointsMap_id B S hS (yoneda.obj T)) w
  refine ((congrArg (fun z => z ∈ Set.range (pointsMap B S hS _ (closedSubspaceOfIdeal T K).1.ι))
    h').symm.to_iff.trans h).trans ?_
  have h4 := range_rep_snd_eq_support_chartKer (schemeSpace T) (closedSubspaceOfIdeal T K)
    (𝟙 (yoneda.obj T))
  have h5 : chartKer B S hS (schemeSpace T) (closedSubspaceOfIdeal T K) (𝟙 (yoneda.obj T)) = K :=
    ker_rep_snd_closedSubspaceOfIdeal T K
  rw [h5] at h4
  exact Iff.of_eq (congrArg (fun A => pointsToScheme B S hS T w ∈ A) h4)

end AlgebraicGeometry.Space

end
