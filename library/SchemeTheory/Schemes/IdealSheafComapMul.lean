/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Scheme/IdealSheafComapMul.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import Preliminaries.Topology.Dimension.CatenaryOfDimensionFunction
public import SchemeTheory.TopologiesOnSchemes.BigSites.CoveringRefinesSieve
public import SchemeTheory.MorphismsOfSchemes.QuasiFinite.ResidueField
public import SchemeTheory.MorphismsOfSchemes.QuasiFinite.Criteria
public import SchemeTheory.MorphismsOfSchemes.Descent.Germs.EtaleQuasiFinite
public import SchemeTheory.Descent.SectionUniverseLiftColimits
public import Preliminaries.ModulesOnSites.Topologies.ModuleTypesOnSite
public import Preliminaries.ModulesOnSites.Sheaf.LocalOnCover.Quasicoherence
public import Preliminaries.CommutativeAlgebra.Ideal.GoingUpGoingDown.Defs
public import Preliminaries.CohomologyOnSites.DerivedTensor.BifunctorReductionMachinery.RightFactorTriangulated
public import Preliminaries.CohomologyOnSites.DerivedTensor.BifunctorReductionMachinery.LeftFactorTriangulated
public import Preliminaries.Categories.Functor.Bifunctor
public import SchemeTheory.PropertiesOfSchemes.InvertibleClasses.Basic
public import Mathlib.AlgebraicGeometry.IdealSheaf.Functorial
public import SchemeTheory.Divisors.DivisorFlatPullback.Basic

/-!
# The inverse image of an ideal sheaf is multiplicative

The inverse image of ideal sheaves under a morphism of schemes commutes with products and powers. On
an affine open `V` that maps to an affine open `U` it is the extension of ideals along `Γ(U) ⟶
Γ(V)`, and such `V` cover the source.

## Main results

* `DCAG.IdealSheaf.comap_mul`, `DCAG.IdealSheaf.comap_pow`: products and powers.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory

universe u

namespace DCAG.IdealSheaf

section Comap

variable {X Y : Scheme.{u}}

/-- Every point of the source of a morphism has an affine open neighbourhood that maps to an affine
open of the target. -/
theorem exists_affineOpens_le_preimage (f : Y ⟶ X) (y : Y) :
    ∃ (U : X.affineOpens) (V : Y.affineOpens),
      (V : Y.Opens) ≤ f ⁻¹ᵁ (U : X.Opens) ∧ y ∈ (V : Y.Opens) := by
  obtain ⟨U, hU, hyU, -⟩ := TopologicalSpace.Opens.isBasis_iff_nbhd.mp X.isBasis_affineOpens
    (show f y ∈ (⊤ : X.Opens) from trivial)
  obtain ⟨V, hV, hyV, hVU⟩ := TopologicalSpace.Opens.isBasis_iff_nbhd.mp Y.isBasis_affineOpens
    (show y ∈ f ⁻¹ᵁ U from hyU)
  exact ⟨⟨U, hU⟩, ⟨V, hV⟩, hVU, hyV⟩

/-- Two ideal sheaves on the source of a morphism are equal if their ideals agree on every affine
open that maps to an affine open of the target. -/
private lemma ext_of_forall_le_preimage (f : Y ⟶ X) {A B : Y.IdealSheafData}
    (h : ∀ (U : X.affineOpens) (V : Y.affineOpens), (V : Y.Opens) ≤ f ⁻¹ᵁ (U : X.Opens) →
      A.ideal V = B.ideal V) : A = B := by
  refine Scheme.IdealSheafData.ext_of_iSup_eq_top (ι := {p : X.affineOpens × Y.affineOpens //
    (p.2 : Y.Opens) ≤ f ⁻¹ᵁ (p.1 : X.Opens)}) (fun p ↦ p.1.2)
    (eq_top_iff.2 fun y _ ↦ ?_) fun p ↦ h _ _ p.2
  obtain ⟨U, V, hVU, hyV⟩ := exists_affineOpens_le_preimage f y
  exact TopologicalSpace.Opens.mem_iSup.mpr ⟨⟨(U, V), hVU⟩, hyV⟩

/-- The inverse image of a product of ideal sheaves is the product of the inverse images. -/
theorem comap_mul (I J : X.IdealSheafData) (f : Y ⟶ X) :
    (I * J).comap f = I.comap f * J.comap f := by
  refine ext_of_forall_le_preimage f fun U V h ↦ ?_
  simp only [ideal_comap_appLE _ _ U V h, Scheme.IdealSheafData.ideal_mul, Pi.mul_apply,
    Ideal.map_mul]

/-- The inverse image of a power of an ideal sheaf is the power of the inverse image. -/
theorem comap_pow (I : X.IdealSheafData) (f : Y ⟶ X) (n : ℕ) :
    (I ^ n).comap f = I.comap f ^ n := by
  refine ext_of_forall_le_preimage f fun U V h ↦ ?_
  simp only [ideal_comap_appLE _ _ U V h, Scheme.IdealSheafData.ideal_pow, Pi.pow_apply,
    Ideal.map_pow]

end Comap

end DCAG.IdealSheaf
