/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Scheme/QuasiCoherent/FiniteTypeIdealSheaf.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules, docstrings and
proofs.
-/
module

public import Preliminaries.Topology.Dimension.CatenaryOfDimensionFunction
public import SchemeTheory.Descent.SectionUniverseLiftColimits
public import Preliminaries.ModulesOnSites.Topologies.ModuleTypesOnSite
public import Preliminaries.ModulesOnSites.Sheaf.LocalOnCover.Quasicoherence
public import Preliminaries.ModulesOnSites.Sheaf.Abelian
public import Preliminaries.CohomologyOnSites.DerivedTensor.BifunctorReductionMachinery.RightFactorTriangulated
public import Preliminaries.CohomologyOnSites.DerivedTensor.BifunctorReductionMachinery.LeftFactorTriangulated
public import Preliminaries.Categories.Functor.Bifunctor
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ModulesAbelian
public import Mathlib.Algebra.Homology.DerivedCategory.RightDerivedFunctorPlus
public import Mathlib.Algebra.Homology.Functor
public import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.ColimCoyoneda
public import Mathlib.CategoryTheory.Abelian.ShortExact
public import Mathlib.CategoryTheory.Generator.Preadditive
public import Preliminaries.CohomologyOfSheaves.ExtensionByZero.RestrictionOfKInjectives
public import Preliminaries.CohomologyOfSheaves.HigherDirectImage.LocalizationComparison
public import Preliminaries.DerivedCategories.DerivedCategory.AcyclicObjects
public import Preliminaries.HomologicalAlgebra.Homology.InverseLimit
public import Preliminaries.HomologicalAlgebra.Preadditive.Injective.Adjunction
public import Preliminaries.Injectives.KInjective.Enlargement
public import Preliminaries.Injectives.KInjective.RightDerivedCriterion
public import Preliminaries.MoreOnAlgebra.Fitting.Basic
public import Preliminaries.SheavesOnSpaces.PullbackPseudofunctor.Basic
public import SchemeTheory.Divisors.AssociatedPoints.Finiteness
public import SchemeTheory.MoreOnMorphisms.LocalRing
public import SchemeTheory.PropertiesOfSchemes.AlternatingCechModuleSectionsBaseChange
public import SchemeTheory.PropertiesOfSchemes.InvertibleClasses.Basic
public import SchemeTheory.Schemes.Points.ModuleStalkSpecialization
public import SchemeTheory.Divisors.DivisorFlatPullback.Basic
public import SchemeTheory.Divisors.Meromorphic.FittingIdeals
public import SchemeTheory.GroupoidSchemes.IdealSheafComap

/-!
# Ideal sheaves of finite type and their inverse images

An ideal sheaf on a scheme is of finite type if its ideal on every affine open is finitely
generated. This is a local condition, and it is kept by inverse images.

## Main results

* `AlgebraicGeometry.Scheme.IdealSheafData.isFiniteType_of_forall_exists_basicOpen`: the condition
  is local.
* `AlgebraicGeometry.Scheme.IdealSheafData.IsFiniteType.comap`: inverse images.

## References

* [Stacks Project, Tag 01TV](https://stacks.math.columbia.edu/tag/01TV)
-/

@[expose] public section

open CategoryTheory TopologicalSpace

universe u

namespace AlgebraicGeometry.Scheme.IdealSheafData

variable {X Y : Scheme.{u}}

/-- An ideal sheaf `I` is of finite type if every point of every affine open `U` lies in a standard
open `D(g)`, `g ∈ Γ(U)`, on which the ideal of `I` is finitely generated. -/
theorem isFiniteType_of_forall_exists_basicOpen (I : X.IdealSheafData)
    (H : ∀ (U : X.affineOpens) (x : X), x ∈ U.1 → ∃ g : Γ(X, U.1),
      x ∈ X.basicOpen g ∧ (I.ideal (X.affineBasicOpen g)).FG) :
    I.IsFiniteType := by
  intro U
  let s : Set Γ(X, U.1) := {g | (I.ideal (X.affineBasicOpen g)).FG}
  have hcover : U.1 ≤ ⨆ g : s, X.basicOpen (g : Γ(X, U.1)) := fun x hx ↦ by
    obtain ⟨g, hxg, hfg⟩ := H U x hx
    exact Opens.mem_iSup.mpr ⟨⟨g, hfg⟩, hxg⟩
  refine Ideal.fg_of_localizationSpan s (U.2.self_le_iSup_basicOpen_iff.mp hcover) fun g ↦ ?_
  have := U.2.isLocalization_basicOpen (g : Γ(X, U.1))
  let e : Localization.Away (g : Γ(X, U.1)) ≃ₐ[Γ(X, U.1)] Γ(X, X.basicOpen (g : Γ(X, U.1))) :=
    IsLocalization.algEquiv (Submonoid.powers (g : Γ(X, U.1))) _ _
  have h : ((I.ideal U).map (algebraMap Γ(X, U.1) Γ(X, X.basicOpen (g : Γ(X, U.1))))).FG :=
    (I.map_ideal_basicOpen U g).symm ▸ g.2
  have he : algebraMap Γ(X, U.1) (Localization.Away (g : Γ(X, U.1))) =
      (e.symm : Γ(X, X.basicOpen (g : Γ(X, U.1))) →+* _).comp (algebraMap _ _) :=
    (e.symm.toAlgHom.comp_algebraMap).symm
  rw [he, ← Ideal.map_map]
  exact h.map _

/-- The inverse image of an ideal sheaf of finite type is of finite type. -/
theorem IsFiniteType.comap {I : Y.IdealSheafData} (hI : I.IsFiniteType) (f : X ⟶ Y) :
    (I.comap f).IsFiniteType := by
  refine isFiniteType_of_forall_exists_basicOpen _ fun U x hx ↦ ?_
  obtain ⟨_, ⟨V, hV, rfl⟩, hxV, -⟩ :=
    Y.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ (f x)) isOpen_univ
  obtain ⟨g, hg, hxg⟩ := U.2.exists_basicOpen_le (V := U.1 ⊓ f ⁻¹ᵁ V) ⟨x, hx, hxV⟩ hx
  refine ⟨g, hxg, ?_⟩
  rw [DCAG.IdealSheaf.ideal_comap_appLE I f ⟨V, hV⟩ _ (hg.trans inf_le_right)]
  exact (hI ⟨V, hV⟩).map _

end AlgebraicGeometry.Scheme.IdealSheafData
