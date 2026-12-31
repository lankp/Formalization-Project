/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Perfect/ProperModuleSupport.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names, proofs, docstrings.
-/
module

public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.IdealPowerSupport
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.Spaces.DenseSchematicLocus
public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.FittingClosedSubspaces
public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.FittingGeneratorOpenSubspace
public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.FittingIdealChain
public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.FittingIdealGeometricStalk
public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.MeromorphicFunctions
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Descent.ImmersionEtaleDescent
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.ClosedSubspaceIdealOrderIso
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.DiagonalProper
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.ProperClosedSubset
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.Properness.ProperSupport
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.SchemeTheoreticSupport
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.AffineChartAtPoint
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ChartOpenNeighborhood
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.EmptyOpenSubspace
public import Preliminaries.DividedPowerAlgebra.Crystalline.BigSite.TrivialDividedPowers
public import Preliminaries.ModulesOnSites.Sheaf.LocalOnCover.FiniteType
public import Preliminaries.ModulesOnSites.Sheaf.SiteCoherenceKernels
public import Preliminaries.MoreOnAlgebra.Fitting.Rank
public import Preliminaries.Tags.StacksAttribute
public import SchemeTheory.Divisors.AssociatedPoints.Basic
public import SchemeTheory.Divisors.AssociatedPoints.MinimalSupport
public import SchemeTheory.Divisors.AssociatedPoints.Reduced
public import SchemeTheory.Divisors.AssociatedPoints.WeaklyAssociated
public import SchemeTheory.Divisors.Meromorphic.TotalQuotient

/-!
# Modules with proper support

Let `f : X ⟶ Y` be a morphism of algebraic spaces locally of finite type and `F` a quasi-coherent
`𝒪_X`-module of finite type. The support of `F` is proper over `Y` if and only if the
scheme-theoretic support is, and if and only if `F` is the direct image of a module on a closed
subspace that is proper over `Y`.

## References

* [Stacks Project, Lemma 76.40.6 (Tag 0CZI)](https://stacks.math.columbia.edu/tag/0CZI)
* [Stacks Project, Tag 07U0](https://stacks.math.columbia.edu/tag/07U0)
* [Stacks Project, Tag 07U1](https://stacks.math.columbia.edu/tag/07U1)
* [Stacks Project, Tag 07TZ](https://stacks.math.columbia.edu/tag/07TZ)
* [Stacks Project, Tag 0CZC](https://stacks.math.columbia.edu/tag/0CZC)
* [Stacks Project, Tag 0CZD](https://stacks.math.columbia.edu/tag/0CZD)
* [Stacks Project, Tag 0CZE](https://stacks.math.columbia.edu/tag/0CZE)
* [Stacks Project, Tag 04E5](https://stacks.math.columbia.edu/tag/04E5)
* [Stacks Project, Tag 04CJ](https://stacks.math.columbia.edu/tag/04CJ)
* [Stacks Project, Tag 03GA](https://stacks.math.columbia.edu/tag/03GA)
* [Stacks Project, Tag 08KS](https://stacks.math.columbia.edu/tag/08KS)
-/

@[expose] public noncomputable section

open CategoryTheory Opposite

universe u

namespace AlgebraicGeometry.Space

attribute [local instance] pointTopology

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    (X Y : AlgebraicSpaces B S hS) (f : X.1 ⟶ Y.1)
    (hf : IsLocallyOfFiniteType B S hS f)

/-! ### The annihilator and vanishing of sections -/

/-- If the annihilator ideal of a chart is the unit ideal, then `F` is zero over every chart over
it. -/
private theorem subsingleton_of_annihilatorIdealAt_eq_top (F : Modules.{u, u} B S hS X.1 X.2)
    (V : SmallEtale B S hS X.1) (hV : annihilatorIdealAt B S hS X F (op V) = ⊤)
    (W : SmallEtale B S hS X.1) (g : W ⟶ V) :
    Subsingleton (F.val.obj (op W)) := by
  have h1 := (Ideal.eq_top_iff_one (annihilatorIdealAt B S hS X F (op V))).mp hV
  have key : ∀ t : F.val.obj (op W), t = 0 := fun t ↦ by
    have ht := h1 (op W) g.op t
    simp only [map_one] at ht
    exact (one_smul (chartRing B S hS X.1 X.2 W) t).symm.trans ht
  exact ⟨fun a b ↦ (key a).trans (key b).symm⟩

/-- If `F` is zero over every chart over `U`, then the annihilator ideal of `U` is the unit ideal.
-/
private theorem annihilatorIdealAt_eq_top_of_subsingleton (F : Modules.{u, u} B S hS X.1 X.2)
    (U : SmallEtale B S hS X.1)
    (h : ∀ W : SmallEtale B S hS X.1, (W ⟶ U) → Subsingleton (F.val.obj (op W))) :
    annihilatorIdealAt B S hS X F (op U) = ⊤ := by
  refine top_le_iff.1 fun a _ W g t ↦ ?_
  exact @Subsingleton.elim _ (h W.unop g.unop) _ 0

/-! ### The support of a module and closed subspaces -/

/-- If the ideal of a closed subspace `Z` annihilates `F`, then the support of `F` is contained in
the points of `Z`. -/
theorem supportOfSheaf_subset_range_pointsMap_of_annihilatedByKerIdeal
    (F : Modules.{u, u} B S hS X.1 X.2) (Z : ClosedSubspaces B S hS X.1)
    (hann : AnnihilatedByKerIdeal B S hS (closedSubspaceInclusion B S hS X Z) F) :
    supportOfSheaf B S hS X.1 ((SheafOfModules.toSheaf _).obj F) ⊆
      Set.range (pointsMap B S hS Z.1.toFunctor Z.1.ι) := by
  rw [range_pointsMap_ι_eq_idealZeroLocus B S hS X Z]
  refine supportOfSheaf_subset_idealZeroLocus_of_forall_subsingleton B S hS X F _
    fun V hV W g ↦ ?_
  have hle := definingIdealSheaf_le_annihilatorIdealSheaf B S hS X F Z hann
  have htop : annihilatorIdealAt B S hS X F (op V) = ⊤ :=
    top_le_iff.1 fun _ _ ↦ hle (op V) (hV.ge Submodule.mem_top)
  exact subsingleton_of_annihilatorIdealAt_eq_top B S hS X F V htop W g

/-- The points of a closed subspace that is proper over `Y` form a closed subset that is proper over
`Y`. -/
theorem isProperOver_range_pointsMap_of_isProper (Z : ClosedSubspaces B S hS X.1)
    (hZp : IsProper B S hS (Z.1.ι ≫ f)) :
    IsProperOver B S hS X.2 Y.2 f hf (Set.range (pointsMap B S hS Z.1.toFunctor Z.1.ι))
      (isClosed_range_pointsMap_of_isClosedImmersion B S hS X.2 Z.1.ι Z.2.2) :=
  (isProper_reducedClosedSubspace_iff_exists B S hS X.2 Y.2 f hf _ _).2
    ⟨Z.1, Z.2, rfl, hZp⟩

/-- The support of a quasi-coherent module of finite type is the set of points of its
scheme-theoretic support. -/
@[stacks 07U0 "part (4): the support of F is the point set of its scheme-theoretic support"]
theorem supportOfSheaf_eq_range_pointsMap_schemeTheoreticSupport
    (F : Modules.{u, u} B S hS X.1 X.2) (hF : F.IsQuasicoherentOnSite)
    (hFft : SheafOfModules.IsFiniteTypeOnSite F) :
    supportOfSheaf B S hS X.1 ((SheafOfModules.toSheaf _).obj F) =
      Set.range (pointsMap B S hS (schemeTheoreticSupport B S hS X F).toFunctor
        (schemeTheoreticSupport B S hS X F).ι) := by
  obtain ⟨hZ, hid⟩ := exists_isClosedSubspace_schemeTheoreticSupport B S hS X F hF
    (DCAG.SheafOfModules.presheaf_isFiniteType_of_isFiniteTypeOnSite F hFft)
  rw [range_pointsMap_ι_eq_idealZeroLocus B S hS X ⟨schemeTheoreticSupport B S hS X F, hZ⟩, hid]
  refine subset_antisymm (supportOfSheaf_subset_idealZeroLocus_of_forall_subsingleton B S hS X F
    _ fun V hV W g ↦ subsingleton_of_annihilatorIdealAt_eq_top B S hS X F V hV W g) ?_
  intro x hx
  by_contra hns
  obtain ⟨p, hp⟩ := exists_geometricRepresentative B S hS X.1 x
  have hsub : Subsingleton (stalkSet p
      (((SheafOfModules.toSheaf _).obj F).obj ⋙ forget AddCommGrpCat.{u})) := by
    by_contra hc
    exact hns ⟨p, hp, hc⟩
  obtain ⟨N, hN⟩ :=
    exists_zero_neighborhood_of_isFiniteTypeOnSite B S hS X.1 X.2 (𝟙 F) p hsub
  refine (mem_idealZeroLocus_iff B S hS X _ x).1 hx N.chart
    (annihilatorIdealAt_eq_top_of_subsingleton B S hS X F N.chart hN) ?_
  exact ⟨(neighborhoodPoint B S hS X.1 N).image,
    (neighborhoodPoint_image B S hS X.1 N).trans hp⟩

/-! ### Proper support -/

/-- Let `f : X ⟶ Y` be a morphism of algebraic spaces locally of finite type and `F` a
quasi-coherent `𝒪_X`-module of finite type. The following are equivalent: the support of `F` is
proper over `Y`; the scheme-theoretic support of `F` is proper over `Y`; there are a closed subspace
`i : Z ⟶ X` that is proper over `Y` and a quasi-coherent `𝒪_Z`-module `G` of finite type with `i_*G
≅ F`. -/
@[stacks 0CZI]
theorem hasProperSupport_tfae (F : Modules.{u, u} B S hS X.1 X.2)
    (hF : F.IsQuasicoherentOnSite) (hFft : SheafOfModules.IsFiniteTypeOnSite F)
    (hft : PresheafOfModules.IsFiniteType (smallEtaleRingedSite B S hS X.1 X.2).J F.val) :
    List.TFAE
      [HasProperSupport B S hS X.2 Y.2 f hf ((SheafOfModules.toSheaf _).obj F),
        IsProper B S hS ((schemeTheoreticSupport B S hS X F).ι ≫ f),
        ∃ (Z : ClosedSubspaces B S hS X.1)
          (G : Modules.{u, u} B S hS (closedSubspaceToSpace B S hS X Z).1
            (closedSubspaceToSpace B S hS X Z).2),
          G.IsQuasicoherentOnSite ∧ SheafOfModules.IsFiniteTypeOnSite G ∧
            IsProper B S hS (Z.1.ι ≫ f) ∧
            Nonempty ((modulePushforward B S hS
              (closedSubspaceInclusion B S hS X Z)).obj G ≅ F)] := by
  have _ := hFft
  obtain ⟨hZ, hid⟩ := exists_isClosedSubspace_schemeTheoreticSupport B S hS X F hF hft
  have hsuppcl : IsClosed (supportOfSheaf B S hS X.1 ((SheafOfModules.toSheaf _).obj F)) :=
    isClosed_supportOfSheaf_of_isFiniteTypeOnSite B S hS X.1 X.2 F
  have hrange : Set.range (pointsMap B S hS (schemeTheoreticSupport B S hS X F).toFunctor
      (schemeTheoreticSupport B S hS X F).ι) =
      supportOfSheaf B S hS X.1 ((SheafOfModules.toSheaf _).obj F) :=
    (supportOfSheaf_eq_range_pointsMap_schemeTheoreticSupport B S hS X F hF hFft).symm
  tfae_have 1 → 2 := by
    rintro ⟨hcl, hp⟩
    exact (exists_isProper_closedSubspace_iff_forall B S hS X.2 Y.2 f hf _ hcl).1
      ((isProper_reducedClosedSubspace_iff_exists B S hS X.2 Y.2 f hf _ hcl).1 hp)
      (schemeTheoreticSupport B S hS X F) hZ hrange
  tfae_have 2 → 3 := by
    intro h2
    obtain ⟨hZ', G, hGqc, ⟨e⟩⟩ :=
      exists_module_on_schemeTheoreticSupport B S hS X F hF hft
    exact ⟨⟨schemeTheoreticSupport B S hS X F, hZ'⟩, G, hGqc,
      isFiniteTypeOnSite_module_on_closedSubspace B S hS X F hFft
        ⟨schemeTheoreticSupport B S hS X F, hZ'⟩ G e, h2, ⟨e⟩⟩
  tfae_have 3 → 1 := by
    rintro ⟨Z, G, -, -, hZp, ⟨e⟩⟩
    refine ⟨hsuppcl, isProperOver_of_subset B S hS X.2 Y.2 f hf _ _ hsuppcl
      (isClosed_range_pointsMap_of_isClosedImmersion B S hS X.2 Z.1.ι Z.2.2)
      (supportOfSheaf_subset_range_pointsMap_of_annihilatedByKerIdeal B S hS X F Z
        (annihilatedByKerIdeal_of_essImage_modulePushforward B S hS
          (closedSubspaceInclusion B S hS X Z) ⟨G, ⟨e⟩⟩))
      (isProperOver_range_pointsMap_of_isProper B S hS X Y f hf Z hZp)⟩
  tfae_finish

end AlgebraicGeometry.Space

end
