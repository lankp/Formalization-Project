/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/LocallyPrincipalComplement.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules, docstrings and
proofs.
-/
module

public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.EffectiveCartierEtaleCharts
public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.LocallyPrincipalPullback
public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.Spaces.SupportedSectionsSubsheaf
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Mod
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Ring
public import Mathlib.RingTheory.Etale.Finite
public import Preliminaries.ModulesOnSites.Sheaf.FinitePresentationSections
public import Preliminaries.ModulesOnSites.Sheaf.LocalOnCover.LocalGeneration
public import Preliminaries.ModulesOnSites.Sheaf.RingedPoint
public import Preliminaries.ModulesOnSites.Sheaf.ToposPullbackProperties
public import Preliminaries.SitesAndSheaves.Localization.RingedSiteLocalization
public import Preliminaries.Topology.Dimension.CatenaryOfDimensionFunction
public import SchemeTheory.GroupoidSchemes.IdealSheafComap
public import SchemeTheory.PropertiesOfSchemes.FreeSections

/-!
# The points of a locally principal closed subspace on affine étale charts

Let $Z$ be a closed subspace of an algebraic space $X$. On an affine étale chart $W$ the preimage of
$|Z|$ is the zero locus of the ideal of $Z$ on $W$. If $Z$ is locally principal, it is, locally on
$X$, the zero locus of one function.

## Main results

* `AlgebraicGeometry.Space.mem_range_pointsMap_yoneda_map_iff`: the image of a morphism of schemes
  on points.
* `AlgebraicGeometry.Space.mem_range_pointsMap_ι_iff`: a point of a scheme over $X$ lies over $Z$ if
  and only if it lies in the image of the base change of $Z$.
* `AlgebraicGeometry.Space.range_rep_snd_eq_zeroLocus_definingIdealAt`: this image on an affine
  étale chart is a zero locus.
* `AlgebraicGeometry.Space.exists_affine_chart_mem_range_pointsMap_iff`: the case of a locally
  principal closed subspace.
-/

public section

open CategoryTheory CategoryTheory.Limits Opposite

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- A point of a scheme $A$, as an algebraic space, lies in the image of a morphism $A' \to A$ if
and only if the point of the scheme does. -/
theorem mem_range_pointsMap_yoneda_map_iff {A A' : BigFppfOver B S hS} (h : A' ⟶ A)
    (w : points B S hS (yoneda.obj A)) :
    w ∈ Set.range (pointsMap B S hS (yoneda.obj A') (yoneda.map h)) ↔
      pointsToScheme B S hS A w ∈ Set.range ((BigFppfOver.toScheme B S hS).map h) := by
  refine ⟨?_, exists_pointsMap_yonedaMap_eq_of_mem_range B S hS h w⟩
  rintro ⟨w', rfl⟩
  exact ⟨pointsToScheme B S hS A' w', (pointsToScheme_pointsMap_yoneda B S hS h w').symm⟩

/-- Let $Z$ be a closed subspace of $X$ and $A$ a scheme over $X$. The image in $X$ of a point of
$A$ lies in $Z$ if and only if the point lies in the image of $Z \times_X A \to A$. -/
theorem mem_range_pointsMap_ι_iff (X : AlgebraicSpaces B S hS)
    (Z : ClosedSubspaces B S hS X.1) {A : BigFppfOver B S hS} (q : yoneda.obj A ⟶ X.1)
    (w : points B S hS (yoneda.obj A)) :
    pointsMap B S hS (yoneda.obj A) q w ∈
        Set.range (pointsMap B S hS Z.1.toFunctor Z.1.ι) ↔
      pointsToScheme B S hS A w ∈
        Set.range ((BigFppfOver.toScheme B S hS).map (Z.2.2.rep.snd q)) := by
  rw [← mem_range_pointsMap_yoneda_map_iff B S hS (Z.2.2.rep.snd q) w,
    ← preimage_range_pointsMap_eq_range_pointsMap_snd B S hS Z.2.2.rep q]
  exact Iff.rfl

/-- The image of a closed immersion $T' \to T$ into an affine scheme is the zero locus of the kernel
of the map on global functions. -/
theorem range_eq_zeroLocus_ker_appTop {T T' : Scheme.{u}} (m : T' ⟶ T)
    [_root_.AlgebraicGeometry.IsClosedImmersion m] (hT : IsAffineOpen (⊤ : T.Opens)) :
    Set.range m = T.zeroLocus (RingHom.ker m.appTop.hom : Set Γ(T, ⊤)) := by
  have hclosed : IsClosed (Set.range m) :=
    (_root_.AlgebraicGeometry.IsClosedImmersion.iff_isPreimmersion.mp ‹_›).2
  have h1 : (m.ker.support : Set T) = Set.range m := by
    rw [m.support_ker, hclosed.closure_eq]
  have h2 := m.ker.coe_support_inter ⟨⊤, hT⟩
  rw [Scheme.Hom.ker_apply] at h2
  exact h1.symm.trans ((Set.inter_univ _).symm.trans (h2.trans (Set.inter_univ _)))

/-- For a closed subspace $Z$ of $X$ and an affine étale chart $W$, the image of $Z \times_X W \to
W$ is the zero locus of the ideal of $Z$ on $W$. -/
theorem range_rep_snd_eq_zeroLocus_definingIdealAt (X : AlgebraicSpaces B S hS)
    (Z : ClosedSubspaces B S hS X.1) (W : SmallEtale B S hS X.1)
    [IsAffine ((BigFppfOver.toScheme B S hS).obj W.1.left)] :
    Set.range ((BigFppfOver.toScheme B S hS).map (Z.2.2.rep.snd W.1.hom)) =
      ((BigFppfOver.toScheme B S hS).obj W.1.left).zeroLocus
        {k : Γ((BigFppfOver.toScheme B S hS).obj W.1.left, ⊤) |
          k ∈ definingIdealAt B S hS X Z (op W)} := by
  have : _root_.AlgebraicGeometry.IsClosedImmersion
      ((BigFppfOver.toScheme B S hS).map (Z.2.2.rep.snd W.1.hom)) :=
    Z.2.2.property_snd W.1.hom
  rw [range_eq_zeroLocus_ker_appTop _
    (isAffineOpen_top ((BigFppfOver.toScheme B S hS).obj W.1.left))]
  congr 1
  refine Set.ext fun k ↦ ?_
  simp only [Set.mem_ofPred_eq, SetLike.mem_coe, definingIdealAt_eq_ker B S hS X Z W]
  exact Iff.rfl

/-- Let $Z$ be a locally principal closed subspace of $X$. Each point of an étale chart $U$ lies in
the image of an affine étale chart $W$ over $U$, on which the preimage of $Z$ is the zero locus of
one function. -/
theorem exists_affine_chart_mem_range_pointsMap_iff (X : AlgebraicSpaces B S hS)
    (Z : ClosedSubspaces B S hS X.1) (hZ : IsLocallyPrincipal B S hS X Z)
    (U : SmallEtale B S hS X.1) (x : (BigFppfOver.toScheme B S hS).obj U.1.left) :
    ∃ (W : SmallEtale B S hS X.1) (g : W ⟶ U),
      IsAffine ((BigFppfOver.toScheme B S hS).obj W.1.left) ∧
      (∃ x' : (BigFppfOver.toScheme B S hS).obj W.1.left,
        ((BigFppfOver.toScheme B S hS).map
          ((SmallEtale.toOver B S hS X.1).map g)) x' = x) ∧
      ∃ a : Γ((BigFppfOver.toScheme B S hS).obj W.1.left, ⊤),
        ∀ w : points B S hS (yoneda.obj W.1.left),
          pointsMap B S hS (yoneda.obj W.1.left) W.1.hom w ∈
              Set.range (pointsMap B S hS Z.1.toFunctor Z.1.ι) ↔
            pointsToScheme B S hS W.1.left w ∈
              ((BigFppfOver.toScheme B S hS).obj W.1.left).zeroLocus {a} := by
  obtain ⟨W, g, hWaff, hlift, a, ha⟩ :=
    exists_affine_chart_zeroLocus_definingIdealAt_eq B S hS X Z hZ U x
  refine ⟨W, g, hWaff, hlift, a, fun w ↦ ?_⟩
  have := hWaff
  rw [mem_range_pointsMap_ι_iff B S hS X Z W.1.hom w,
    range_rep_snd_eq_zeroLocus_definingIdealAt B S hS X Z W, ha]

end AlgebraicGeometry.Space
