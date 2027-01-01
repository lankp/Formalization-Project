/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/BlowupCompositeCentre.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules; docstrings.
-/
module

public import AlgebraicSpaceTheory.ChowGroupsOfSpaces.Spaces.Chow.PreimagePointSet
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.Spaces.Contains
public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.BlowupAnyCentre
public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.BlowupCentreEnlargedByDivisor
public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.BlowupPreimageSupport
public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.BlowupSecondCentreChart
public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.StrictTransformProperties
public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.Spaces.ClosedSubspaceApproximation
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleRepresentableBaseChange
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.InductionPrinciple.EnlargementInduction
public import Preliminaries.CohomologyOfSheaves.PseudoCoherence.Representatives
public import Preliminaries.CohomologyOfSheaves.StrictlyPerfect.LocalLifting
public import Preliminaries.ModulesOnSites.Sheaf.LocalOnCover.FiniteType
public import Preliminaries.ModulesOnSites.Sheaf.SiteCoherenceKernels
public import Preliminaries.SitesAndSheaves.Topos.MorphismOfTopoiRing
public import SchemeTheory.Descent.FpqcHomSheafRefinement
public import SchemeTheory.EtaleCohomology.RecoveringMorphisms.RingedSiteHom
public import SchemeTheory.TopologiesOnSchemes.BigSites.ZariskiPrecoverage
public import SchemeTheory.TopologiesOnSchemes.SiteStructureSheaf
public import SchemeTheory.TopologiesOnSchemes.Smooth.StandardRefinement

/-!
# The composite centre of two blowups of an algebraic space

Let `b : X' ⟶ X` be the blowup of an algebraic space in a closed subspace `Z` of finite
presentation, and `c : X'' ⟶ X'` the blowup of `X'` in a closed subspace `Z'` of finite
presentation.  If `X` is quasi-compact and quasi-separated, there is a closed subspace `Y ⊆ X` of
finite presentation with `|Y| = |Z| ∪ |b|(|Z'|)` such that `c ≫ b` is the blowup of `X` in `Y`
(Stacks 0860).

A *second centre* for `Z'` is a closed subspace `W ⊆ X` of finite presentation with
`b⁻¹(W) = Z' + dE`, where `E = b⁻¹(Z)`, and `|W| ⊆ |Z| ∪ |b|(|Z'|)`.  Then `Y = Z + W`.

## Main definitions

* `AlgebraicGeometry.Space.HasSecondCentre`: every closed subspace of `X'` of finite presentation
  has a second centre.

## Main results

* `AlgebraicGeometry.Space.exists_isCompositeCentre_isBlowupAlong_of_preimage_eq`: the composite
  centre from a second centre.
* `AlgebraicGeometry.Space.exists_isCompositeCentre_isBlowupAlong`: the composite centre, if second
  centres exist.
* `AlgebraicGeometry.Space.hasSecondCentre`: second centres exist on a quasi-compact quasi-separated
  algebraic space.

## References

* [Stacks Project, Tag 0860](https://stacks.math.columbia.edu/tag/0860)
* [Stacks Project, Tag 085N](https://stacks.math.columbia.edu/tag/085N)
* [Stacks Project, Tag 085Y](https://stacks.math.columbia.edu/tag/085Y)
* [Stacks Project, Tag 085X](https://stacks.math.columbia.edu/tag/085X)
* [Stacks Project, Tag 0867](https://stacks.math.columbia.edu/tag/0867)
* [Stacks Project, Tag 080B](https://stacks.math.columbia.edu/tag/080B)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Space

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

/-- Let `c` be the blowup of `𝔅` in `Z₀`, and `D` a closed subspace whose inverse image along `c` is
an effective Cartier divisor.  Then `c` is the blowup of `𝔅` in `Z₀ + D + ⋯ + D`, with one summand
`D` for each entry of the list. -/
theorem isBlowupAlong_sumClosedSubspacesList_const {𝔅 B'' : AlgebraicSpaces B S hS}
    (D Z₀ : ClosedSubspaces B S hS 𝔅.1) {c : B'' ⟶ 𝔅} (hc : IsBlowupAlong B S hS Z₀ c)
    (hcD : IsPullbackDefined B S hS c D) :
    ∀ l : List Unit,
      IsBlowupAlong B S hS (sumClosedSubspacesList 𝔅 (fun _ : Unit ↦ D) Z₀ l) c
  | [] => hc
  | _ :: l => by
    rw [sumClosedSubspacesList, sumClosedSubspaces_comm]
    exact isBlowupAlong_sumClosedSubspaces B S hS _ D
      (isBlowupAlong_sumClosedSubspacesList_const D Z₀ hc hcD l) hcD

/-- The points of `Z₀` are points of the sum `Z₀ + D + ⋯ + D`. -/
theorem subspacePointSet_subset_sumClosedSubspacesList {X : AlgebraicSpaces B S hS}
    (D Z₀ : ClosedSubspaces B S hS X.1) :
    ∀ l : List Unit, subspacePointSet B S hS X.1 Z₀.1 ⊆
      subspacePointSet B S hS X.1 (sumClosedSubspacesList X (fun _ : Unit ↦ D) Z₀ l).1
  | [] => subset_rfl
  | _ :: l => by
    rw [sumClosedSubspacesList, subspacePointSet_sumClosedSubspaces]
    exact (subspacePointSet_subset_sumClosedSubspacesList D Z₀ l).trans Set.subset_union_right

variable {X X' X'' : AlgebraicSpaces B S hS}

/-- If `b⁻¹(W) = Z' + dE` and `|W| ⊆ |Z| ∪ |b|(|Z'|)`, then `Z + W` has the points
`|Z| ∪ |b|(|Z'|)`. -/
private theorem isCompositeCentre_sumClosedSubspaces_of_preimage_eq
    {Z W : ClosedSubspaces B S hS X.1}
    {Z' : ClosedSubspaces B S hS X'.1} {b : X' ⟶ X} {d : ℕ}
    (hWpre : preimageClosedSubspace b W =
      sumClosedSubspacesList X' (fun _ : Unit ↦ preimageClosedSubspace b Z) Z'
        (List.replicate d ()))
    (hWsupp : subspacePointSet B S hS X.1 W.1 ⊆
      subspacePointSet B S hS X.1 Z.1 ∪
        pointsMap B S hS X'.1 b.hom '' subspacePointSet B S hS X'.1 Z'.1) :
    IsCompositeCentre B S hS b Z Z' (sumClosedSubspaces B S hS X Z W) := by
  have himg : pointsMap B S hS X'.1 b.hom '' subspacePointSet B S hS X'.1 Z'.1 ⊆
      subspacePointSet B S hS X.1 W.1 := by
    rw [Set.image_subset_iff, ← subspacePointSet_preimage]
    exact (subspacePointSet_subset_sumClosedSubspacesList _ Z' _).trans
      (congrArg (fun T ↦ subspacePointSet B S hS X'.1 T.1) hWpre).ge
  exact (subspacePointSet_sumClosedSubspaces X Z W).trans <| subset_antisymm
    (Set.union_subset Set.subset_union_left hWsupp)
    (Set.union_subset Set.subset_union_left (himg.trans Set.subset_union_right))

/-- Let `b : X' ⟶ X` be the blowup of `X` in `Z` with exceptional divisor `E`, and `c : X'' ⟶ X'`
the blowup of `X'` in `Z'`, where `Z` is of finite presentation.  Let `W ⊆ X` be a closed subspace
of finite presentation with `b⁻¹(W) = Z' + dE` and `|W| ⊆ |Z| ∪ |b|(|Z'|)`.  Then there is a closed
subspace `Y ⊆ X` of finite presentation with `|Y| = |Z| ∪ |b|(|Z'|)` such that `c ≫ b` is the blowup
of `X` in `Y`. -/
theorem exists_isCompositeCentre_isBlowupAlong_of_preimage_eq
    {Z : ClosedSubspaces B S hS X.1} {b : X' ⟶ X} (hb : IsBlowupAlong B S hS Z b)
    (hZfp : IsFinitePresentation B S hS Z.1.ι)
    {Z' : ClosedSubspaces B S hS X'.1} {c : X'' ⟶ X'} (hc : IsBlowupAlong B S hS Z' c)
    (W : ClosedSubspaces B S hS X.1) (d : ℕ)
    (hWfp : IsFinitePresentation B S hS W.1.ι)
    (hWpre : preimageClosedSubspace b W =
      sumClosedSubspacesList X' (fun _ : Unit ↦ preimageClosedSubspace b Z) Z'
        (List.replicate d ()))
    (hWsupp : subspacePointSet B S hS X.1 W.1 ⊆
      subspacePointSet B S hS X.1 Z.1 ∪
        pointsMap B S hS X'.1 b.hom '' subspacePointSet B S hS X'.1 Z'.1) :
    ∃ Y : ClosedSubspaces B S hS X.1, IsFinitePresentation B S hS Y.1.ι ∧
      IsCompositeCentre B S hS b Z Z' Y ∧ IsBlowupAlong B S hS Y (c ≫ b) := by
  have hcE : IsPullbackDefined B S hS c (preimageClosedSubspace b Z) :=
    hc.isPullbackDefined_of_isEffectiveCartierDivisor _ hb.isPullbackDefined
  have hpre : IsBlowupAlong B S hS (preimageClosedSubspace b W) c :=
    hWpre ▸ isBlowupAlong_sumClosedSubspacesList_const _ Z' hc hcE _
  exact ⟨sumClosedSubspaces B S hS X Z W, isFinitePresentation_ι_sumClosedSubspaces X Z W hZfp hWfp,
    isCompositeCentre_sumClosedSubspaces_of_preimage_eq hWpre hWsupp,
    hb.comp_sumClosedSubspaces hpre⟩

/-- For a morphism `b : X' ⟶ X` and `E = b⁻¹(Z)`: every closed subspace `Z' ⊆ X'` of finite
presentation has a closed subspace `W ⊆ X` of finite presentation and a degree `d` with
`b⁻¹(W) = Z' + dE` and `|W| ⊆ |Z| ∪ |b|(|Z'|)`.  For the blowup in `Z` this is Stacks 085N at the
Rees algebra of `Z`. -/
abbrev HasSecondCentre (Z : ClosedSubspaces B S hS X.1) (b : X' ⟶ X) : Prop :=
  ∀ Z' : ClosedSubspaces B S hS X'.1, IsFinitePresentation B S hS Z'.1.ι →
    ∃ (W : ClosedSubspaces B S hS X.1) (d : ℕ), IsFinitePresentation B S hS W.1.ι ∧
      preimageClosedSubspace b W =
        sumClosedSubspacesList X' (fun _ : Unit ↦ preimageClosedSubspace b Z) Z'
          (List.replicate d ()) ∧
        subspacePointSet B S hS X.1 W.1 ⊆
          subspacePointSet B S hS X.1 Z.1 ∪
            pointsMap B S hS X'.1 b.hom '' subspacePointSet B S hS X'.1 Z'.1

/-- Let `b : X' ⟶ X` be the blowup of `X` in `Z` and `c : X'' ⟶ X'` the blowup of `X'` in `Z'`, both
centres of finite presentation, and let second centres exist for `b`.  Then there is a closed
subspace `Y ⊆ X` of finite presentation with `|Y| = |Z| ∪ |b|(|Z'|)` such that `c ≫ b` is the blowup
of `X` in `Y` (Stacks 0860). -/
@[stacks 0860 "if second centres exist"]
theorem exists_isCompositeCentre_isBlowupAlong
    {Z : ClosedSubspaces B S hS X.1} {b : X' ⟶ X} (hb : IsBlowupAlong B S hS Z b)
    (hZfp : IsFinitePresentation B S hS Z.1.ι)
    {Z' : ClosedSubspaces B S hS X'.1} {c : X'' ⟶ X'} (hc : IsBlowupAlong B S hS Z' c)
    (hZ'fp : IsFinitePresentation B S hS Z'.1.ι) (hbZ : HasSecondCentre Z b) :
    ∃ Y : ClosedSubspaces B S hS X.1, IsFinitePresentation B S hS Y.1.ι ∧
      IsCompositeCentre B S hS b Z Z' Y ∧ IsBlowupAlong B S hS Y (c ≫ b) := by
  obtain ⟨W, d, hWfp, hWpre, hWsupp⟩ := hbZ Z' hZ'fp
  exact exists_isCompositeCentre_isBlowupAlong_of_preimage_eq hb hZfp hc W d hWfp hWpre
    hWsupp

/-- Let `X` be a quasi-compact quasi-separated algebraic space and `b : X' ⟶ X` its blowup in a
closed subspace `Z` of finite presentation.  Then every closed subspace of `X'` of finite
presentation has a second centre. -/
theorem hasSecondCentre (hXqc : IsQuasiCompactSpace B S hS X.1)
    (hXqs : IsAbsolutelyQuasiSeparated B S hS X.1)
    {Z : ClosedSubspaces B S hS X.1} (hZfp : IsFinitePresentation B S hS Z.1.ι)
    {b : X' ⟶ X} (hb : IsBlowupAlong B S hS Z b) : HasSecondCentre Z b := by
  intro Z' hZ'fp
  obtain ⟨d, V, p, J₀, hV, hp, hJ₀, hJ₀C, hT⟩ :=
    exists_chart_le_chartKer_exceptionalSumImage hXqc hZfp hb hZ'fp
  obtain ⟨W, hWfp, hCW, hJW⟩ := exists_isFinitePresentation_le_chartKer B S hS X hXqc hXqs
    (exceptionalSumImage b Z Z' d) p hp J₀ hJ₀ hJ₀C
  have hWpre : preimageClosedSubspace b W = exceptionalSum b Z Z' d :=
    Subtype.ext (le_antisymm (hT W hJW)
      ((exceptionalSum_le_preimage_exceptionalSumImage b Z Z' d).trans fun _ _ hx ↦ hCW _ hx))
  exact ⟨W, d, hWfp, hWpre, subspacePointSet_subset_union_image_of_preimage_eq hb Z' W d hWpre⟩

end AlgebraicGeometry.Space

end
