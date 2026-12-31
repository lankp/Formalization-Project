/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/CoherentSupportSeparation.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names, docstrings and proofs.
-/
module

public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.CoherentAbelian
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.CoherentSubquotientNoetherian
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.IdealPowerSupport
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.Spaces.DenseSchematicLocus
public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.FittingClosedSubspaces
public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.FittingIdealChain
public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.FittingIdealGeometricStalk
public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.WeaklyAssociatedGlobalSections
public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.Spaces.ChartBasicOpenLocalization
public import AlgebraicSpaceTheory.MoreOnMorphismsOfSpaces.AnnihilatedByIdealPower
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.ClosedSubspaceFromQuasicoherentIdeal
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.AffineChartAtPoint
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ChartOpenNeighborhood
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.EmptyOpenSubspace
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.EtaleChartSchemePoints
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.QuasiCompactOpenSubspace
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.QuasicoherentCokernelsOnSite
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ReducedIdealSheafOfClosedSet
public import Preliminaries.DividedPowerAlgebra.Crystalline.BigSite.TrivialDividedPowers
public import Preliminaries.ModulesOnSites.Sheaf.GlobalPresentationOfPresentation
public import Preliminaries.MoreOnAlgebra.Fitting.Rank
public import SchemeTheory.Divisors.Groupoids.FittingIdealSheaf

/-!
# Decomposition of a coherent module along its support

Let `F` be a coherent module on a Noetherian algebraic space whose support is a union `Z ∪ Z'` of
closed subsets.  Then `F` is an extension of a module with support in `Z` by a module with support
in `Z'`: the submodule of sections with support in `Z'`, and the quotient.

## Main results

* `supportOfSheaf_cokernel_supportedSections_subset`: the quotient has support in `Z`.
* `exists_shortExact_coherent_supportOfSheaf_subset`: the exact sequence.

## References

* [Stacks Project](https://stacks.math.columbia.edu), Tags 03BZ, 03EA, 07UC, 07UD, 07UP
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite

universe u

attribute [local instance] AlgebraicGeometry.Space.pointTopology

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S) (X : AlgebraicSpaces B S hS)

/-! ### The support of a section lies over the support of the module -/

/-- The support of a section over a chart lies in the preimage of the support of the module. -/
theorem supportOfSection_subset_preimage_supportOfSheaf (F : Modules.{u, u} B S hS X.1 X.2)
    (W : SmallEtale B S hS X.1) (s : F.val.obj (op W)) :
    supportOfSection B S hS X.1 (moduleAddSheaf B S hS X.1 X.2 F) W s ⊆
      pointsMap B S hS (yoneda.obj ((SmallEtale.toOver B S hS X.1).obj W)) W.obj.hom ⁻¹'
        supportOfSheaf B S hS X.1 (moduleAddSheaf B S hS X.1 X.2 F) := by
  intro y hy
  rw [Set.mem_preimage,
    supportOfSheaf_eq_iUnion_image_supportOfSection B S hS X.1 X.2
      (moduleAddSheaf B S hS X.1 X.2 F)]
  exact Set.mem_iUnion.2 ⟨W, Set.mem_iUnion.2 ⟨s, ⟨y, hy, rfl⟩⟩⟩

/-! ### Sections over a chart missing one piece of the support -/

/-- If `Supp F = Z ∪ Z'`, then over a chart whose image misses `Z` every section of `F` has support
in `Z'`. -/
theorem mem_supportedSectionsSubmodule_of_range_subset_compl
    (F : Modules.{u, u} B S hS X.1 X.2) (Z Z' : Set (points B S hS X.1))
    (hF : supportOfSheaf B S hS X.1 (moduleAddSheaf B S hS X.1 X.2 F) = Z ∪ Z')
    (W : SmallEtale B S hS X.1)
    (hW : Set.range (pointsMap B S hS
      (yoneda.obj ((SmallEtale.toOver B S hS X.1).obj W)) W.obj.hom) ⊆ Zᶜ)
    (s : F.val.obj (op W)) :
    s ∈ (supportedSectionsSubmodule B S hS X.1 X.2 Z' F).toSubmodule.obj (op W) := by
  rw [mem_supportedSectionsSubmodule_iff]
  intro y hy
  have hmem := supportOfSection_subset_preimage_supportOfSheaf B S hS X F W s hy
  rw [Set.mem_preimage, hF] at hmem
  rcases hmem with h | h
  · exact absurd h (hW ⟨y, rfl⟩)
  · exact h

/-! ### The quotient has no sections where the submodule is everything -/

/-- If a submodule contains all sections over every chart above `W`, then the quotient has no
nonzero section over `W`. -/
theorem subsingleton_cokernel_val_obj_of_forall_mem (F : Modules.{u, u} B S hS X.1 X.2)
    (N : F.Submodule) (W : SmallEtale B S hS X.1)
    (h : ∀ (W' : SmallEtale B S hS X.1), (W' ⟶ W) →
      ∀ s : F.val.obj (op W'), s ∈ N.toSubmodule.obj (op W')) :
    Subsingleton ((cokernel (C := Modules.{u, u} B S hS X.1 X.2) N.ι).val.obj (op W)) := by
  have hzero : ∀ t : (cokernel (C := Modules.{u, u} B S hS X.1 X.2) N.ι).val.obj (op W),
      t = 0 := by
    intro t
    obtain ⟨Sv, hSv, hcov⟩ :=
      DCAG.SheafOfModules.EpiMono.exists_covering_of_epi
        (cokernel.π (C := Modules.{u, u} B S hS X.1 X.2) N.ι) t
    refine (Presheaf.IsSheaf.isSeparated
      (cokernel (C := Modules.{u, u} B S hS X.1 X.2) N.ι).isSheaf) W Sv hSv t 0 ?_
    intro Y f hf
    obtain ⟨s, hs⟩ := hcov f hf
    have hz : (cokernel.π (C := Modules.{u, u} B S hS X.1 X.2) N.ι).val.app (op Y) s = 0 :=
      (cokernel_π_app_eq_zero_iff B S hS X.1 X.2 N (op Y) s).2 (h Y f s)
    rw [map_zero]
    exact hs.symm.trans hz
  exact ⟨fun a b ↦ by rw [hzero a, hzero b]⟩

/-! ### The support of the quotient -/

/-- If `Supp F = Z ∪ Z'` with `Z` closed, then the quotient of `F` by the sections with support in
`Z'` has support in `Z`. -/
theorem supportOfSheaf_cokernel_supportedSections_subset
    (F : Modules.{u, u} B S hS X.1 X.2) (Z Z' : Set (points B S hS X.1)) (hZ : IsClosed Z)
    (hF : supportOfSheaf B S hS X.1 (moduleAddSheaf B S hS X.1 X.2 F) = Z ∪ Z') :
    supportOfSheaf B S hS X.1 (moduleAddSheaf B S hS X.1 X.2
        (cokernel (C := Modules.{u, u} B S hS X.1 X.2)
          (supportedSectionsSubmodule B S hS X.1 X.2 Z' F).ι)) ⊆ Z := by
  have hI := idealZeroLocus_reducedIdealSheaf B S hS X Z hZ
  rw [← hI]
  refine supportOfSheaf_subset_idealZeroLocus_of_forall_subsingleton B S hS X _
    (reducedIdealSheaf B S hS X Z hZ) fun V hV W g ↦ ?_
  refine subsingleton_cokernel_val_obj_of_forall_mem B S hS X F _ W fun W' g' s ↦ ?_
  refine mem_supportedSectionsSubmodule_of_range_subset_compl B S hS X F Z Z' hF W' ?_ s
  intro x hx
  rw [← hI, Set.mem_compl_iff, mem_idealZeroLocus_iff]
  intro hcon
  obtain ⟨y, hy⟩ := hx
  exact hcon V hV
    ⟨pointsMap B S hS _ (yoneda.map ((SmallEtale.toOver B S hS X.1).map (g' ≫ g))) y,
      (pointsMap_chart_hom B S hS X.1 (g' ≫ g) y).trans hy⟩

/-! ### The exact sequence -/

/-- Let `F` be a coherent module on a Noetherian algebraic space `X` whose support is the union `Z ∪
Z'` of two closed subsets of `|X|`.  Then there is an exact sequence `0 → 𝒢' → F → 𝒢 → 0` of
coherent modules with `𝒢'` supported in `Z'` and `𝒢` in `Z`. -/
@[stacks 07UP]
theorem exists_shortExact_coherent_supportOfSheaf_subset (hN : IsNoetherian B S hS X.1)
    (F : Modules.{u, u} B S hS X.1 X.2) (hF : IsCoherent B S hS X.1 X.2 F)
    (Z Z' : Set (points B S hS X.1)) (hZ : IsClosed Z) (hZ' : IsClosed Z')
    (hsupp : supportOfSheaf B S hS X.1 (moduleAddSheaf B S hS X.1 X.2 F) = Z ∪ Z') :
    ∃ (G' G : Modules.{u, u} B S hS X.1 X.2) (i : G' ⟶ F) (p : F ⟶ G) (w : i ≫ p = 0),
      (ShortComplex.mk i p w).ShortExact ∧ IsCoherent B S hS X.1 X.2 G' ∧
        IsCoherent B S hS X.1 X.2 G ∧
        supportOfSheaf B S hS X.1 (moduleAddSheaf B S hS X.1 X.2 G') ⊆ Z' ∧
        supportOfSheaf B S hS X.1 (moduleAddSheaf B S hS X.1 X.2 G) ⊆ Z := by
  have : Fact (HasEtaleLocalProperty B S hS X.1
    (fun V : Scheme.{u} ↦ IsLocallyNoetherian V)) := ⟨hN.2.2⟩
  have hO : IsOpenSubspace B S hS (openSubspaceOfPoints B S hS X.1 Z'ᶜ) :=
    isOpenSubspace_openSubspaceOfPoints B S hS X.2 Z'ᶜ hZ'.isOpen_compl
  have hqc := isQuasicoherentOnSite_supportedSectionsSubmodule B S hS X.2 F
    hF.toIsQuasicoherentOnSite hZ' hO (range_pointsMap_ι_openSubspaceOfPoints B S hS Z'ᶜ)
    (isQuasiCompact_ι_of_isNoetherian B S hS X.2 hN hO)
  have hG' := isCoherent_of_mono_of_isQuasicoherentOnSite B S hS X.1 X.2
    (supportedSectionsSubmodule B S hS X.1 X.2 Z' F).ι hqc hF
  exact ⟨(supportedSectionsSubmodule B S hS X.1 X.2 Z' F).toSheafOfModules,
    cokernel (C := Modules.{u, u} B S hS X.1 X.2)
      (supportedSectionsSubmodule B S hS X.1 X.2 Z' F).ι,
    (supportedSectionsSubmodule B S hS X.1 X.2 Z' F).ι,
    cokernel.π (C := Modules.{u, u} B S hS X.1 X.2)
      (supportedSectionsSubmodule B S hS X.1 X.2 Z' F).ι,
    cokernel.condition _,
    shortExact_submoduleQuotientShortComplex B S hS X F
      (supportedSectionsSubmodule B S hS X.1 X.2 Z' F),
    hG', isCoherent_cokernel B S hS X.1 X.2 hG' hF _,
    supportOfSheaf_supportedSectionsSubmodule_subset B S hS X Z' F,
    supportOfSheaf_cokernel_supportedSections_subset B S hS X F Z Z' hZ hsupp⟩

end AlgebraicGeometry.Space

end
