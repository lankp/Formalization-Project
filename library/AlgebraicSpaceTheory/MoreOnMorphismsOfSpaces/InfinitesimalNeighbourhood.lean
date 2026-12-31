/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/InfinitesimalNeighbourhoodImmersion.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names, docstrings and proofs.
-/
module

public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.IdealPowerQuasicoherent
public import AlgebraicSpaceTheory.DescentAndAlgebraicSpaces.Spaces.FpqcTargetLocalityTransfer
public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.FittingClosedSubspaces
public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.FittingGeneratorOpenSubspace
public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.FittingIdealChain
public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.FittingIdealGeometricStalk
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.ClosedSubspaceFromQuasicoherentIdeal
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ChartOpenNeighborhood
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.EmptyOpenSubspace
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.IdealProduct
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SheafSupportSections
public import AlgebraicSpaceTheory.PushoutsOfAlgebraicSpaces.Spaces.BlowupPropernessAndStrictTransformImage
public import AlgebraicSpaceTheory.ResolutionOfSurfacesRevisited.Spaces.RegularAlterationImpliedProperties

/-!
# The infinitesimal neighbourhoods of a closed subspace

Let `Z` be a closed subspace of an algebraic space `X` with ideal sheaf `I`.  Its `n`-th order
neighbourhood is the closed subspace of `X` with ideal sheaf `I ^ (n + 1)`.

## Main definitions

* `definingIdeals`: the ideal sheaf of a closed subspace, as a sheaf of ideals on the small étale
  site.
* `nthOrderNeighbourhood`: the `n`-th order neighbourhood; `nthOrderNeighbourhoodInclusion` is its
  inclusion.

## Main results

* `definingIdeals_nthOrderNeighbourhood_eq_idealPow`: the ideal sheaf of the neighbourhood.
* `isThickening_preimage_nthOrderNeighbourhood`: the neighbourhood is a thickening of `Z`.

## References

* [Stacks Project](https://stacks.math.columbia.edu), Tags 03MB, 05ZV
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite

universe v₁ u₁ u

/-- A sheaf of ideals `I` is contained in the submodule `I · 𝒪` of the structure sheaf. -/
private theorem DCAG.Sites.le_idealSmul_unit {C : Type u₁} [Category.{v₁} C]
    {J : GrothendieckTopology C} {O : Sheaf J CommRingCat.{u}} (I : IdealSubsheaf O) :
    I ≤ idealSmul I (⊤ : (SheafOfModules.unit (DCAG.SheafOfModules.Tensor.ringSheaf
      O)).Submodule) := by
  intro Z a ha
  have h := smul_mem_idealSmul (N := (⊤ : (SheafOfModules.unit
    (DCAG.SheafOfModules.Tensor.ringSheaf O)).Submodule)) I ha
    (m := (1 : (DCAG.SheafOfModules.Tensor.ringSheaf O).obj.obj Z))
    (DCAG.SheafOfModules.mem_top_obj _)
  convert h using 1
  exact (mul_one (show (DCAG.SheafOfModules.Tensor.ringSheaf O).obj.obj Z from a)).symm

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- For a sheaf of ideals `I`, the submodule `I ^ n · 𝒪` of the structure sheaf is `I ^ n`. -/
private theorem idealPowSubmodule_unit (F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u)
    (hF : IsAlgebraicSpace B S hS F) (I : IdealSheaves B S hS F hF) (n : ℕ) :
    idealPowSubmodule I n (unitModule B S hS hF) =
      DCAG.Sites.idealPow (O := siteStructure B S hS F hF) I n :=
  le_antisymm (DCAG.Sites.idealSmul_le_left (O := siteStructure B S hS F hF) _ _)
    (DCAG.Sites.le_idealSmul_unit (O := siteStructure B S hS F hF) _)

variable (X : AlgebraicSpaces B S hS)

/-- The ideal sheaf of a closed subspace of `X`, as a sheaf of ideals on the small étale ringed site
of `X`. -/
def definingIdeals (Z : ClosedSubspaces B S hS X.1) : IdealSheaves B S hS X.1 X.2 :=
  definingIdealSheaf B S hS X Z

/-- The ideal sheaf of a closed subspace is quasi-coherent. -/
theorem isQuasicoherentOnSite_definingIdeals (Z : ClosedSubspaces B S hS X.1) :
    (definingIdeals B S hS X Z).toSheafOfModules.IsQuasicoherentOnSite :=
  isQuasicoherentOnSite_definingIdealSheaf B S hS X Z

/-- If the ideal sheaf of `W` is contained in that of `Z`, then `Z` is contained in `W`. -/
private theorem le_of_definingIdeals_le {Z W : ClosedSubspaces B S hS X.1}
    (h : definingIdeals B S hS X W ≤ definingIdeals B S hS X Z) : Z.1 ≤ W.1 :=
  le_of_forall_definingIdealAt_le B S hS X Z W fun V _ ↦
    _root_.SheafOfModules.Submodule.le_iff.1 h (op V)

/-- Closed subspaces with the same ideal sheaf are equal. -/
theorem eq_of_definingIdeals_eq (Z W : ClosedSubspaces B S hS X.1)
    (h : definingIdeals B S hS X Z = definingIdeals B S hS X W) : Z = W :=
  Subtype.ext (le_antisymm (le_of_definingIdeals_le B S hS X h.ge)
    (le_of_definingIdeals_le B S hS X h.le))

/-- There is a closed subspace with ideal sheaf `I ^ (n + 1)`, for `I` the ideal sheaf of `Z`. -/
theorem exists_definingIdeals_eq_idealPowSubmodule (Z : ClosedSubspaces B S hS X.1)
    (n : ℕ) : ∃ W : ClosedSubspaces B S hS X.1, definingIdeals B S hS X W =
      idealPowSubmodule (definingIdeals B S hS X Z) (n + 1) (unitModule B S hS X.2) :=
  exists_definingIdealSheaf_eq_of_isQuasicoherentOnSite B S hS X _
    (isQuasicoherentOnSite_idealPowSubmodule B S hS X.1 X.2 _ _
      (isQuasicoherentOnSite_of_isCartesianOnAffineCharts _ isCartesianOnAffineCharts_unit)
      (isQuasicoherentOnSite_definingIdeals B S hS X Z) (n + 1))

/-- The `n`-th order neighbourhood of a closed subspace `Z` of `X`: the closed subspace whose ideal
sheaf is the `(n + 1)`-st power of that of `Z`. -/
def nthOrderNeighbourhood (Z : ClosedSubspaces B S hS X.1) (n : ℕ) : ClosedSubspaces B S hS X.1 :=
  (exists_definingIdeals_eq_idealPowSubmodule B S hS X Z n).choose

/-- The ideal sheaf of the `n`-th order neighbourhood of `Z` is `I ^ (n + 1) · 𝒪`, for `I` the ideal
sheaf of `Z`. -/
theorem definingIdeals_nthOrderNeighbourhood (Z : ClosedSubspaces B S hS X.1) (n : ℕ) :
    definingIdeals B S hS X (nthOrderNeighbourhood B S hS X Z n) =
      idealPowSubmodule (definingIdeals B S hS X Z) (n + 1) (unitModule B S hS X.2) :=
  (exists_definingIdeals_eq_idealPowSubmodule B S hS X Z n).choose_spec

/-- The ideal sheaf of the `n`-th order neighbourhood of `Z` is `I ^ (n + 1)`, for `I` the ideal
sheaf of `Z`. -/
theorem definingIdeals_nthOrderNeighbourhood_eq_idealPow (Z : ClosedSubspaces B S hS X.1)
    (n : ℕ) :
    definingIdeals B S hS X (nthOrderNeighbourhood B S hS X Z n) =
      DCAG.Sites.idealPow (O := siteStructure B S hS X.1 X.2)
        (definingIdeals B S hS X Z) (n + 1) :=
  (definingIdeals_nthOrderNeighbourhood B S hS X Z n).trans (idealPowSubmodule_unit B S hS _ _ _ _)

/-- The neighbourhoods of a closed subspace increase with their order. -/
theorem nthOrderNeighbourhood_mono (Z : ClosedSubspaces B S hS X.1) {m n : ℕ} (h : m ≤ n) :
    (nthOrderNeighbourhood B S hS X Z m).1 ≤ (nthOrderNeighbourhood B S hS X Z n).1 := by
  refine le_of_definingIdeals_le B S hS X ?_
  rw [definingIdeals_nthOrderNeighbourhood, definingIdeals_nthOrderNeighbourhood]
  exact idealPowSubmodule_antitone _ _ (Nat.succ_le_succ h)

/-- A closed subspace is contained in its neighbourhoods. -/
theorem le_nthOrderNeighbourhood (Z : ClosedSubspaces B S hS X.1) (n : ℕ) :
    Z.1 ≤ (nthOrderNeighbourhood B S hS X Z n).1 := by
  refine le_of_definingIdeals_le B S hS X ?_
  rw [definingIdeals_nthOrderNeighbourhood]
  refine (idealPowSubmodule_antitone _ _ (Nat.succ_le_succ n.zero_le)).trans ?_
  rw [idealPowSubmodule_one]
  exact DCAG.Sites.idealSmul_le_left _ _

/-- On an affine étale chart, the ideal of the `n`-th order neighbourhood of `Z` is the `(n + 1)`-st
power of the ideal of `Z`. -/
theorem definingIdealAt_nthOrderNeighbourhood_of_isAffine (Z : ClosedSubspaces B S hS X.1)
    (n : ℕ) (V : SmallEtale B S hS X.1) (hV : IsAffine (chartScheme V)) :
    definingIdealAt B S hS X (nthOrderNeighbourhood B S hS X Z n) (op V) =
      definingIdealAt B S hS X Z (op V) ^ (n + 1) :=
  (congrArg (·.obj (op V)) (definingIdeals_nthOrderNeighbourhood B S hS X Z n)).trans <|
    (chartSubmodule_idealPowSubmodule_eq_of_isAffine B S hS X.1 X.2 (definingIdeals B S hS X Z)
      (unitModule B S hS X.2) isCartesianOnAffineCharts_unit
      (definingIdealSheaf_isCartesianOnAffineCharts B S hS X Z) (n + 1) hV).trans
    ((Ideal.smul_eq_mul _ _).trans (Ideal.mul_top
      (chartSectionIdeal B S hS X.1 X.2 (definingIdeals B S hS X Z) V ^ (n + 1))))

/-- The inclusion of the `n`-th order neighbourhood of a closed subspace of `X` in `X`. -/
abbrev nthOrderNeighbourhoodInclusion (Z : ClosedSubspaces B S hS X.1) (n : ℕ) :
    closedSubspaceSpace B S hS X (nthOrderNeighbourhood B S hS X Z n) ⟶ X :=
  ObjectProperty.homMk (nthOrderNeighbourhood B S hS X Z n).1.ι

/-- The points of the `n`-th order neighbourhood of `Z` are points of `Z`. -/
private theorem range_pointsMap_ι_nthOrderNeighbourhood_subset (Z : ClosedSubspaces B S hS X.1)
    (n : ℕ) :
    Set.range (pointsMap B S hS (nthOrderNeighbourhood B S hS X Z n).1.toFunctor
        (nthOrderNeighbourhood B S hS X Z n).1.ι) ⊆
      Set.range (pointsMap B S hS Z.1.toFunctor Z.1.ι) := by
  rw [range_pointsMap_ι_eq_idealZeroLocus, range_pointsMap_ι_eq_idealZeroLocus]
  refine Set.compl_subset_compl.2 fun x hx ↦ ?_
  obtain ⟨V, hV, hVtop, hxV⟩ := exists_affine_chart_obj_eq_top_of_mem_idealUnitLocus B S hS X
    (definingIdealSheaf B S hS X Z) hx
  refine (mem_idealUnitLocus_iff B S hS X _ x).2 ⟨V, ?_, hxV⟩
  refine (definingIdealAt_nthOrderNeighbourhood_of_isAffine B S hS X Z n V hV).trans ?_
  rw [show definingIdealAt B S hS X Z (op V) = ⊤ from hVtop]
  exact Ideal.top_pow _ _

/-- The `n`-th order neighbourhood of a closed subspace `Z` is a thickening of `Z`. -/
theorem isThickening_preimage_nthOrderNeighbourhood (Z : ClosedSubspaces B S hS X.1) (n : ℕ) :
    IsThickening B S hS (closedSubspaceSpace B S hS X (nthOrderNeighbourhood B S hS X Z n))
      (Z.1.preimage (nthOrderNeighbourhood B S hS X Z n).1.ι) := by
  refine ⟨isClosedSubspace_preimage B S hS (nthOrderNeighbourhood B S hS X Z n).1.ι Z.1 X.2
    (closedSubspaceSpace B S hS X (nthOrderNeighbourhood B S hS X Z n)).2 Z.2, fun y ↦ ?_⟩
  obtain ⟨z, hz⟩ := range_pointsMap_ι_nthOrderNeighbourhood_subset B S hS X Z n ⟨y, rfl⟩
  obtain ⟨w, -, hw⟩ := exists_points_of_isPullback B S hS
    (Subfunctor.isPullback_preimage (nthOrderNeighbourhood B S hS X Z n).1.ι Z.1) z y hz
  exact ⟨w, hw⟩

end AlgebraicGeometry.Space
