/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Cohomology/HypercohomologySpectralSequence/
DerivedGlobalSections.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Preliminaries.Categories.MorphismProperty.NatIsoTransport
public import Preliminaries.CohomologyOfSheaves.FilteredComplexSpectralSequence.HypercohomologySpectralSequence
public import Preliminaries.CohomologyOfSheaves.KFlat.SequentialColimits
public import Preliminaries.CohomologyOfSheaves.ToRingedSite
public import Preliminaries.CohomologyOnSites.DerivedTensor.ResolutionByExtensionsByZero
public import Preliminaries.DerivedCategories.ComponentIso
public import Preliminaries.DerivedCategories.DerivedCategory.ExistsKInjectiveResolution
public import Preliminaries.DerivedCategories.Duality.AffineVanishing.DerivedBounds
public import Preliminaries.DerivedCategories.Duality.AffineVanishing.UpperBounds
public import Preliminaries.DerivedCategories.Duality.DerivedAmplitude.UpperBounds
public import Preliminaries.Injectives.Spaltenstein.RightDerivedFunctor
public import Preliminaries.ModulesOnSites.Presheaf.FlatSliceExtension
public import Preliminaries.MoreOnAlgebra.DerivedCategory.InverseSystem.MittagLeffler
public import Preliminaries.MoreOnAlgebra.DerivedCategory.InverseSystem.MonoHomologyProjection
public import Preliminaries.SitesAndSheaves.GlobalSections
public import SchemeTheory.CohomologyOfSchemes.AlgebraicGeometry.Cohomology.UniformVanishing.Basic
public import SchemeTheory.CohomologyOfSchemes.CoherentDevissage.Ideals

/-!
# Derived global sections and quasi-coherent cohomology

Let `X` be a quasi-compact and quasi-separated scheme.  There is an `N` with `Hᵖ(X, F) = 0` for all
quasi-coherent modules `F` and `p ≥ N`.  Hence, if the cohomology sheaves of `E ∈ D(𝒪_X)` are
quasi-coherent and lie in the degrees `[a, b]`, then the cohomology of `RΓ(X, E)` lies in the
degrees `[a, b + N - 1]`.

## Main definitions

* `groupDerivedSections`: the derived global sections as a functor to the derived category of
  abelian groups.

## Main results

* `exists_isZero_rightDerivedPlus_groupSections`: the bound `N`.
* `groupDerivedSections_isRightDerivedFunctor`: `groupDerivedSections` is a right derived functor.
* `isGE_groupDerivedSections_obj`, `isLE_groupDerivedSections_obj`: the bounds for the degrees.
* `isIso_homology_RΓ_map_truncLEι`: in degrees at most `a` the hypercohomology of `E` is that of
  `τ_{≤ a} E`.

## References

* [Stacks Project](https://stacks.math.columbia.edu), Tag 08D4
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open RingedSpaceModuleAdjunction
open DCAG.Cohomology.FilteredComplex

universe u

-- The derived global sections are built with the standard derived category; another instance with a
-- smaller universe of morphisms is imported.
attribute [local instance 2000] HasDerivedCategory.standard
attribute [local instance]
  DCAG.Cohomology.HypercohomologyEdge.HomologyComparison.evaluation_additive

namespace AlgebraicGeometry

variable (X : Scheme.{u})

/-- The abelian group of a module over the ring of global functions. -/
abbrev sectionsToGroup :
    ModuleCat.{u} ((structureSheafRing X.toRingedSpace).obj.obj (op (⊤ : Opens X.carrier))) ⥤
      AddCommGrpCat.{u} :=
  forget₂ (ModuleCat.{u} ((structureSheafRing X.toRingedSpace).obj.obj (op (⊤ : Opens X.carrier))))
    AddCommGrpCat.{u}

/-- The global sections of a module, as an abelian group. -/
abbrev groupSections :
    SheafOfModules.{u} (structureSheafRing X.toRingedSpace) ⥤ AddCommGrpCat.{u} :=
  SheafOfModules.evaluation (structureSheafRing X.toRingedSpace) (op (⊤ : Opens X.carrier)) ⋙
    sectionsToGroup X

/-- A module is zero if its abelian group is zero. -/
theorem isZero_of_isZero_sectionsToGroup_obj
    {M : ModuleCat.{u} ((structureSheafRing X.toRingedSpace).obj.obj (op (⊤ : Opens X.carrier)))}
    (h : IsZero ((sectionsToGroup X).obj M)) : IsZero M := by
  rw [IsZero.iff_id_eq_zero]
  apply (sectionsToGroup X).map_injective
  rw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_zero]
  exact (IsZero.iff_id_eq_zero _).mp h

/-- On a quasi-compact and quasi-separated scheme `X` there is an `N` with `Hᵖ(X, F) = 0` for all
quasi-coherent modules `F` and all `p ≥ N`. -/
theorem exists_isZero_rightDerivedPlus_groupSections [CompactSpace X] [QuasiSeparatedSpace X] :
    ∃ N : ℕ, ∀ (M : SheafOfModules.{u} (structureSheafRing X.toRingedSpace)), M.IsQuasicoherent →
      ∀ p : ℤ, (N : ℤ) ≤ p → IsZero (((groupSections X).rightDerivedPlus p).obj M) := by
  obtain ⟨n, U, hUaff, hUcov⟩ :=
    exists_fin_affine_cover_of_isCompact (⊤ : X.Opens) (by simpa using isCompact_univ (X := X))
  refine ⟨X.coverDegreeBound U, fun M hM p hp ↦ ?_⟩
  have hp0 : (0 : ℤ) ≤ p := le_trans (Int.natCast_nonneg _) hp
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, (k : ℤ) = p := ⟨p.toNat, Int.toNat_of_nonneg hp0⟩
  have hk : X.coverDegreeBound U ≤ k := by exact_mod_cast hp
  have hsep : ∀ i, (U i).toScheme.IsSeparated := fun i ↦ by
    have : IsAffine (U i).toScheme := hUaff i
    infer_instance
  exact (DCAG.DerivedIndexing.isZero_rightDerivedPlus_obj_iff (groupSections X)
    (rfl : (k : ℤ) = (k : ℕ)) M).2
      (@isZero_cohomology_of_coverDegreeBound_le_of_isSeparated X ‹_› ‹_› M hM n U hUcov
        (fun i ↦ (hUaff i).isCompact) hsep k hk)

variable (L : CochainComplex (SheafOfModules.{u} (structureSheafRing X.toRingedSpace)) ℤ)
  (T : CanonicalTruncationSpectralSequence X.toRingedSpace L)

/-- The derived global sections as a functor to the derived category of abelian groups. -/
abbrev groupDerivedSections :
    DerivedCategory (SheafOfModules.{u} (structureSheafRing X.toRingedSpace)) ⥤
      DerivedCategory AddCommGrpCat.{u} :=
  T.RΓ ⋙ (sectionsToGroup X).mapDerivedCategory

/-- The natural transformation from the global sections of a complex to its derived global sections,
in abelian groups. -/
def groupDerivedSectionsUnit :
    (groupSections X).mapHomotopyCategory (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh ⟶
      DerivedCategory.Qh ⋙ groupDerivedSections X L T :=
  (Functor.isoWhiskerRight
        (Functor.mapHomotopyCategoryCompIso
          (F := SheafOfModules.evaluation (structureSheafRing X.toRingedSpace)
            (op (⊤ : Opens X.carrier)))
          (G := sectionsToGroup X) (H := groupSections X) (Iso.refl _)
          (ComplexShape.up ℤ)).symm DerivedCategory.Qh ≪≫
      Functor.associator _ _ _ ≪≫
      Functor.isoWhiskerLeft
        ((SheafOfModules.evaluation (structureSheafRing X.toRingedSpace)
          (op (⊤ : Opens X.carrier))).mapHomotopyCategory (ComplexShape.up ℤ))
        (sectionsToGroup X).mapDerivedCategoryFactorsh.symm ≪≫
      (Functor.associator _ _ _).symm).hom ≫
    Functor.whiskerRight T.α (sectionsToGroup X).mapDerivedCategory ≫
    (Functor.associator _ _ _).hom

open DCAG.Injectives.KInjectiveResolution
  DCAG.Cohomology.HypercohomologyEdge.HomologyComparison in
/-- The derived global sections in abelian groups are the right derived functor of the global
sections. -/
theorem groupDerivedSections_isRightDerivedFunctor :
    (groupDerivedSections X L T).IsRightDerivedFunctor (groupDerivedSectionsUnit X L T)
      (HomotopyCategory.quasiIso (SheafOfModules.{u} (structureSheafRing X.toRingedSpace))
        (ComplexShape.up ℤ)) := by
  have : IsGrothendieckAbelian.{u} (SheafOfModules.{u} (structureSheafRing X.toRingedSpace)) :=
    inferInstance
  refine isRightDerivedFunctor_of_isIso_app_quotient_isKInjective
    (exists_quasiIso_isKInjective_sheafOfModules (structureSheafRing X.toRingedSpace)) _ _ _
    (fun I hI ↦ ?_)
  have := T.isRightDerived
  have := isIso_unit_app_of_isKInjective X.toRingedSpace T.RΓ T.α I hI
  dsimp only [groupDerivedSectionsUnit]
  simp only [NatTrans.comp_app, Iso.trans_hom, Iso.symm_hom, Functor.isoWhiskerRight_hom,
    Functor.isoWhiskerLeft_hom, Functor.whiskerRight_app, Functor.whiskerLeft_app,
    Functor.associator_hom_app, Functor.associator_inv_app]
  infer_instance

/-- If the cohomology sheaves of `E` are quasi-coherent and lie in degrees at least `a`, then the
cohomology of `RΓ(X, E)` lies in degrees at least `a`. -/
theorem isGE_groupDerivedSections_obj
    (E : DerivedCategory (SheafOfModules.{u} (structureSheafRing X.toRingedSpace)))
    (hcoh : ∀ j : ℤ, ((DerivedCategory.homologyFunctor
      (SheafOfModules.{u} (structureSheafRing X.toRingedSpace)) j).obj E).IsQuasicoherent)
    (a : ℤ) (hE : E.IsGE a) : ((groupDerivedSections X L T).obj E).IsGE a :=
  @AlgebraicGeometry.isGE_rightDerivedFunctor_obj X _ _ _ (HasDerivedCategory.standard _)
    (HasDerivedCategory.standard _) (groupSections X)
    (inferInstanceAs (groupSections X).Additive) (groupDerivedSections X L T)
    (groupDerivedSectionsUnit X L T) (groupDerivedSections_isRightDerivedFunctor X L T)
    E hcoh a hE

/-- If the cohomology of quasi-coherent modules is zero from the degree `N` on, and the cohomology
sheaves of `E` are quasi-coherent and lie in degrees at most `b`, then the cohomology of `RΓ(X, E)`
lies in degrees at most `b + N - 1`. -/
theorem isLE_groupDerivedSections_obj (N : ℕ)
    (hN : ∀ (M : SheafOfModules.{u} (structureSheafRing X.toRingedSpace)), M.IsQuasicoherent →
      ∀ p : ℤ, (N : ℤ) ≤ p → IsZero (((groupSections X).rightDerivedPlus p).obj M))
    (E : DerivedCategory (SheafOfModules.{u} (structureSheafRing X.toRingedSpace)))
    (hcoh : ∀ j : ℤ, ((DerivedCategory.homologyFunctor
      (SheafOfModules.{u} (structureSheafRing X.toRingedSpace)) j).obj E).IsQuasicoherent)
    (b : ℤ) (hE : E.IsLE b) : ((groupDerivedSections X L T).obj E).IsLE (b + (N : ℤ) - 1) :=
  @AlgebraicGeometry.isLE_rightDerivedFunctor_obj_of_isZero_rightDerivedPlus X
    AddCommGrpCat.{u} _ _ _ _ _
    (groupSections X)
    (inferInstanceAs (groupSections X).Additive)
    (inferInstanceAs (PreservesLimitsOfShape (Discrete ℕ) (groupSections X)))
    (groupDerivedSections X L T) (groupDerivedSectionsUnit X L T)
    (groupDerivedSections_isRightDerivedFunctor X L T) N hN E hcoh b hE

/-- If the cohomology sheaves of `E` are quasi-coherent, then in degrees at most `a` the cohomology
groups of `RΓ(X, τ_{≤ a} E)` and `RΓ(X, E)` agree. -/
theorem isIso_homology_groupDerivedSections_map_truncLEι
    (E : DerivedCategory (SheafOfModules.{u} (structureSheafRing X.toRingedSpace)))
    (hE : ∀ j : ℤ, ((DerivedCategory.homologyFunctor
      (SheafOfModules.{u} (structureSheafRing X.toRingedSpace)) j).obj E).IsQuasicoherent)
    (a i : ℤ) (hi : i ≤ a) :
    IsIso ((DerivedCategory.homologyFunctor AddCommGrpCat.{u} i).map
      ((groupDerivedSections X L T).map ((DerivedCategory.TStructure.t.truncLEι a).app E))) :=
  @AlgebraicGeometry.isIso_homologyFunctor_map_rightDerivedFunctor_truncLEι X _ _ _
    (HasDerivedCategory.standard _) (HasDerivedCategory.standard _) (groupSections X)
    (inferInstanceAs (groupSections X).Additive) (groupDerivedSections X L T)
    (groupDerivedSectionsUnit X L T) (groupDerivedSections_isRightDerivedFunctor X L T)
    E hE a i hi

/-- The abelian group of the hypercohomology module in degree `n` is the cohomology in degree `n` of
the derived global sections in abelian groups. -/
def groupHypercohomologyIso
    (E : DerivedCategory (SheafOfModules.{u} (structureSheafRing X.toRingedSpace))) (n : ℤ) :
    (DerivedCategory.homologyFunctor AddCommGrpCat.{u} n).obj
        ((groupDerivedSections X L T).obj E) ≅
      (sectionsToGroup X).obj
        ((DerivedCategory.homologyFunctor
          (ModuleCat.{u} ((structureSheafRing X.toRingedSpace).obj.obj
            (op (⊤ : Opens X.carrier)))) n).obj (T.RΓ.obj E)) :=
  (DCAG.Homology.derivedHomologyIso (sectionsToGroup X) n).app (T.RΓ.obj E)

/-- A hypercohomology module is zero if its abelian group is zero. -/
theorem isZero_homology_RΓ_obj_of_isZero
    (E : DerivedCategory (SheafOfModules.{u} (structureSheafRing X.toRingedSpace))) (n : ℤ)
    (h : IsZero ((DerivedCategory.homologyFunctor AddCommGrpCat.{u} n).obj
      ((groupDerivedSections X L T).obj E))) :
    IsZero ((DerivedCategory.homologyFunctor
      (ModuleCat.{u} ((structureSheafRing X.toRingedSpace).obj.obj
        (op (⊤ : Opens X.carrier)))) n).obj (T.RΓ.obj E)) :=
  isZero_of_isZero_sectionsToGroup_obj X
    (h.of_iso (groupHypercohomologyIso X L T E n).symm)

/-- If the cohomology sheaves of `E` are quasi-coherent and lie in degrees at least `a`, then the
hypercohomology of `E` is zero in degrees below `a`. -/
theorem isZero_hypercohomology_of_isGE
    (E : DerivedCategory (SheafOfModules.{u} (structureSheafRing X.toRingedSpace)))
    (hcoh : ∀ j : ℤ, ((DerivedCategory.homologyFunctor
      (SheafOfModules.{u} (structureSheafRing X.toRingedSpace)) j).obj E).IsQuasicoherent)
    (a n : ℤ) (hE : E.IsGE a) (hn : n < a) :
    IsZero ((DerivedCategory.homologyFunctor
      (ModuleCat.{u} ((structureSheafRing X.toRingedSpace).obj.obj
        (op (⊤ : Opens X.carrier)))) n).obj (T.RΓ.obj E)) := by
  have := isGE_groupDerivedSections_obj X L T E hcoh a hE
  exact isZero_homology_RΓ_obj_of_isZero X L T E n
    (((groupDerivedSections X L T).obj E).isZero_of_isGE a n hn)

/-- If the cohomology of quasi-coherent modules is zero from the degree `N` on, and the cohomology
sheaves of `E` are quasi-coherent and lie in degrees at most `b`, then the hypercohomology of `E` is
zero in degrees from `b + N` on. -/
theorem isZero_hypercohomology_of_isLE (N : ℕ)
    (hN : ∀ (M : SheafOfModules.{u} (structureSheafRing X.toRingedSpace)), M.IsQuasicoherent →
      ∀ p : ℤ, (N : ℤ) ≤ p → IsZero (((groupSections X).rightDerivedPlus p).obj M))
    (E : DerivedCategory (SheafOfModules.{u} (structureSheafRing X.toRingedSpace)))
    (hcoh : ∀ j : ℤ, ((DerivedCategory.homologyFunctor
      (SheafOfModules.{u} (structureSheafRing X.toRingedSpace)) j).obj E).IsQuasicoherent)
    (b n : ℤ) (hE : E.IsLE b) (hn : b + (N : ℤ) - 1 < n) :
    IsZero ((DerivedCategory.homologyFunctor
      (ModuleCat.{u} ((structureSheafRing X.toRingedSpace).obj.obj
        (op (⊤ : Opens X.carrier)))) n).obj (T.RΓ.obj E)) := by
  have := isLE_groupDerivedSections_obj X L T N hN E hcoh b hE
  exact isZero_homology_RΓ_obj_of_isZero X L T E n
    (((groupDerivedSections X L T).obj E).isZero_of_isLE (b + (N : ℤ) - 1) n hn)

/-- If the cohomology sheaves of `E` are quasi-coherent, then in degrees at most `a` the
hypercohomology modules of `τ_{≤ a} E` and `E` agree. -/
theorem isIso_homology_RΓ_map_truncLEι
    (E : DerivedCategory (SheafOfModules.{u} (structureSheafRing X.toRingedSpace)))
    (hE : ∀ j : ℤ, ((DerivedCategory.homologyFunctor
      (SheafOfModules.{u} (structureSheafRing X.toRingedSpace)) j).obj E).IsQuasicoherent)
    (a i : ℤ) (hi : i ≤ a) :
    IsIso ((DerivedCategory.homologyFunctor
      (ModuleCat.{u} ((structureSheafRing X.toRingedSpace).obj.obj
        (op (⊤ : Opens X.carrier)))) i).map
      (T.RΓ.map ((DerivedCategory.TStructure.t.truncLEι a).app E))) := by
  have hgroup := isIso_homology_groupDerivedSections_map_truncLEι X L T E hE a i hi
  have hnat := (DCAG.Homology.derivedHomologyIso (sectionsToGroup X) i).hom.naturality
    (T.RΓ.map ((DerivedCategory.TStructure.t.truncLEι a).app E))
  have hcomp : IsIso
      ((groupHypercohomologyIso X L T
          ((DerivedCategory.TStructure.t.truncLE a).obj E) i).hom ≫
        (sectionsToGroup X).map ((DerivedCategory.homologyFunctor _ i).map
          (T.RΓ.map ((DerivedCategory.TStructure.t.truncLEι a).app E)))) := by
    exact (congrArg IsIso hnat).mp (@IsIso.comp_isIso _ _ _ _ _ _ _ hgroup _)
  have : IsIso ((sectionsToGroup X).map ((DerivedCategory.homologyFunctor _ i).map
      (T.RΓ.map ((DerivedCategory.TStructure.t.truncLEι a).app E)))) :=
    IsIso.of_isIso_comp_left (groupHypercohomologyIso X L T
      ((DerivedCategory.TStructure.t.truncLE a).obj E) i).hom _
  exact isIso_of_reflects_iso _ (sectionsToGroup X)

end AlgebraicGeometry
