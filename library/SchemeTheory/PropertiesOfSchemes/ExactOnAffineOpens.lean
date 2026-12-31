/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Modules/ExactOnAffineOpens.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs, and revised to its conventions.
-/
module

public import Mathlib.Algebra.Homology.ShortComplex.Ab
public import Mathlib.AlgebraicGeometry.AffineScheme
public import Mathlib.AlgebraicGeometry.Modules.Presheaf
public import Mathlib.CategoryTheory.Limits.Shapes.Countable
public import Preliminaries.ModulesOnSites.Sheaf.EpiLocallySurjective
public import Preliminaries.ModulesOnSites.Sheaf.EvaluationConservative

/-!
# Exactness on affine opens

## Main results

* `AlgebraicGeometry.Scheme.epi_of_surjective_of_isAffineOpen`: a morphism of modules on a scheme is
  an epimorphism if it is surjective on sections over every affine open.
* `AlgebraicGeometry.Scheme.exact_and_epi_of_isAffineOpen`: a short complex of modules on a scheme
  is exact with epimorphic second map if its sections over every affine open are.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace

universe u

namespace AlgebraicGeometry.Scheme

variable {X : Scheme.{u}}

/-- A morphism of modules on a scheme is an epimorphism if it is surjective on sections over every
affine open. -/
theorem epi_of_surjective_of_isAffineOpen {M N : SheafOfModules.{u} X.ringCatSheaf}
    (f : M ⟶ N) (hf : ∀ U : X.Opens, IsAffineOpen U → Function.Surjective (f.val.app (op U))) :
    Epi f := by
  refine DCAG.SheafOfModules.EpiMono.epi_of_isLocallySurjective _ ⟨fun {U} s ↦ ?_⟩
  intro x hx
  obtain ⟨V, hV, hxV, hVU⟩ := (Opens.isBasis_iff_nbhd.1 X.isBasis_affineOpens) hx
  obtain ⟨t, ht⟩ := hf V hV (N.val.map (homOfLE hVU).op s)
  exact ⟨V, homOfLE hVU, ⟨t, ht⟩, hxV⟩

/-- If the sections of a short complex over an open are exact, then the map from the first term to
the cycles is surjective on sections over it. -/
private theorem surjective_map_toCycles (T : ShortComplex (SheafOfModules.{u} X.ringCatSheaf))
    (U : X.Opens)
    (h : (T.map (SheafOfModules.evaluation X.ringCatSheaf (op U) ⋙
      forget₂ _ AddCommGrpCat.{u})).Exact) :
    Function.Surjective ((SheafOfModules.evaluation X.ringCatSheaf (op U) ⋙
      forget₂ _ AddCommGrpCat.{u}).map T.toCycles) := by
  set Φ := SheafOfModules.evaluation X.ringCatSheaf (op U) ⋙ forget₂ _ AddCommGrpCat.{u}
  have hinj : Function.Injective (Φ.map T.iCycles) :=
    (AddCommGrpCat.mono_iff_injective _).1 inferInstance
  intro y
  obtain ⟨x, hx⟩ := (ShortComplex.ab_exact_iff _).1 h (Φ.map T.iCycles y) (by
    change (Φ.map T.iCycles ≫ Φ.map T.g) y = 0
    rw [← Φ.map_comp, T.iCycles_g, Φ.map_zero]
    rfl)
  refine ⟨x, hinj ?_⟩
  change (Φ.map T.toCycles ≫ Φ.map T.iCycles) x = _
  rw [← Φ.map_comp, T.toCycles_i]
  exact hx

/-- A short complex of modules on a scheme is exact with epimorphic second map if its sections over
every affine open are. -/
theorem exact_and_epi_of_isAffineOpen (T : ShortComplex (SheafOfModules.{u} X.ringCatSheaf))
    (h : ∀ U : X.Opens, IsAffineOpen U →
      (T.map (SheafOfModules.evaluation X.ringCatSheaf (op U) ⋙
        forget₂ _ AddCommGrpCat.{u})).Exact ∧
        Epi (T.map (SheafOfModules.evaluation X.ringCatSheaf (op U) ⋙
          forget₂ _ AddCommGrpCat.{u})).g) :
    T.Exact ∧ Epi T.g := by
  refine ⟨?_, epi_of_surjective_of_isAffineOpen _ fun U hU ↦ ?_⟩
  · rw [T.exact_iff_epi_toCycles]
    exact epi_of_surjective_of_isAffineOpen _ fun U hU ↦ surjective_map_toCycles T U (h U hU).1
  · exact (AddCommGrpCat.epi_iff_surjective _).1 (h U hU).2

end AlgebraicGeometry.Scheme
