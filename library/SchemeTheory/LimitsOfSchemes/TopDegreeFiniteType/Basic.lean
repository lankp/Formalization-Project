/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/TopDegreeFiniteType/Basic.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.Topology.Dimension.CatenaryOfDimensionFunction
public import Preliminaries.DerivedCategories.DerivedCategory.InverseLimitHelpers
public import SchemeTheory.CohomologyOfSchemes.InductionPrinciple.Basic
public import SchemeTheory.Divisors.QuasicoherentExtension.Basic
public import SchemeTheory.PropertiesOfSchemes.ResolutionsAndBounds.QuasiCoherentExtension
public import Preliminaries.ModulesOnSites.Topologies.ModuleTypesOnSite
public import Preliminaries.CommutativeAlgebra.Category.Ring.Epi.Basic
public import Preliminaries.CohomologyOnSites.HigherDirectImage.CompositeRightDerivedFunctors
public import Mathlib.AlgebraicGeometry.ZariskisMainTheorem
public import Preliminaries.HomologicalAlgebra.Abelian.Basic
public import SchemeTheory.CohomologyOfSchemes.FiniteDirectImageCoherent.Basic
public import SchemeTheory.Varieties.Defs.Fibre

/-!
# Modules of finite type and morphisms with finite fibres

## Main results

* `DCAG.AlgebraicGeometry.TopDegreeFiniteType.isFiniteType_of_forall_moduleFinite_sections`: a
  quasi-coherent module with finite modules of sections over the affine opens is of finite type.
* `AlgebraicGeometry.isFinite_of_isProper_of_forall_topologicalKrullDim_fiber_le_zero`: a proper
  morphism whose fibres have dimension at most `0` is finite.
-/

@[expose] public section

open CategoryTheory Limits TopologicalSpace
open AlgebraicGeometry
open DCAG.AlgebraicGeometry.CoherentTFAE

universe u

namespace AlgebraicGeometry

/-! ### Fibres of dimension zero -/

/-- A morphism locally of finite type all of whose fibres have dimension at most `0` is locally
quasi-finite. -/
theorem locallyQuasiFinite_of_forall_topologicalKrullDim_fiber_le_zero {X Y : Scheme.{u}}
    (f : X ⟶ Y) [LocallyOfFiniteType f]
    (hdim : ∀ y : Y, topologicalKrullDim (f.fiber y) ≤ ((0 : ℕ) : WithBot ℕ∞)) :
    LocallyQuasiFinite f := by
  rw [locallyQuasiFinite_iff_isDiscrete_preimage_singleton]
  intro y
  have := isLocallyNoetherian_fiber_of_locallyOfFiniteType f y
  have : IsLocallyArtinian (f.fiber y) :=
    IsLocallyArtinian.of_topologicalKrullDim_le_zero (by simpa using hdim y)
  exact _root_.isDiscrete_iff_discreteTopology.mpr
    ((f.fiberHomeo y).discreteTopology_iff.mp inferInstance)

/-- A proper morphism all of whose fibres have dimension at most `0` is finite. This rests on
Zariski's main theorem, Mathlib's `AlgebraicGeometry.IsFinite.of_isProper_of_locallyQuasiFinite`. -/
@[ega "III 4.4.5" "special case", ega "IV 18.12.4"]
theorem isFinite_of_isProper_of_forall_topologicalKrullDim_fiber_le_zero {X Y : Scheme.{u}}
    (f : X ⟶ Y) [IsProper f]
    (hdim : ∀ y : Y, topologicalKrullDim (f.fiber y) ≤ ((0 : ℕ) : WithBot ℕ∞)) :
    IsFinite f :=
  have : LocallyQuasiFinite f :=
    locallyQuasiFinite_of_forall_topologicalKrullDim_fiber_le_zero f hdim
  IsFinite.of_isProper_of_locallyQuasiFinite f

end AlgebraicGeometry

namespace DCAG.AlgebraicGeometry.TopDegreeFiniteType

/-! ### Finite type from the sections over the affine opens -/

/-- A quasi-coherent module whose sections over every affine open form a finite module is of finite
type. -/
theorem isFiniteType_of_forall_moduleFinite_sections {X : Scheme.{u}} (F : X.Modules)
    [F.IsQuasicoherent] (h : ∀ U : X.affineOpens, Module.Finite Γ(X, U.1) Γ(F, U.1)) :
    F.IsFiniteType :=
  (isQuasicoherent_isFiniteType_of_cover_isFiniteTildeOn F
    (exists_affineOpenCover_isFiniteTildeOn F fun U hU ↦
      FiniteDirectImageCoherent.isFiniteTildeOn_of_moduleFinite_sections F ⟨U, hU⟩
        (h ⟨U, hU⟩))).2

end DCAG.AlgebraicGeometry.TopDegreeFiniteType
