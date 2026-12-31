/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Duality/CompactGeneration.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names, proofs, docstrings.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.Duality.QuasiCoherentAdjoint.HomologyCoproducts
public import Mathlib.Algebra.Module.LocalizedModule.Exact
public import Mathlib.AlgebraicGeometry.Modules.Tilde
public import Preliminaries.DerivedCategories.DerivedCategory.ProjectiveCorepresents
public import Preliminaries.DerivedCategories.Duality.CompactGeneration.HomologyDirectSums
public import Preliminaries.SheavesOfModules.Exactness
import Mathlib.CategoryTheory.EffectiveEpi.Comp
import Mathlib.CategoryTheory.ExtremalEpi
import Preliminaries.DerivedCategories.BrownRepresentability
import Preliminaries.MoreOnAlgebra.DerivedCategory.IsZero

/-!
# Generators of derived categories

A projective separator `P` of an abelian category detects the cohomology of the derived category: if
`Hom(P[-q], Y) = 0`, then `H^q(Y) = 0`. An equivalence of categories with shift sends a generating
family to a generating family.

## Main results

* `DCAG.Duality.isZero_of_forall_isZero_homology`: an object without cohomology is zero.
* `DCAG.Duality.isZero_homology_of_forall_hom_single_shift_eq_zero`: the statement for `P`.
* `DCAG.Duality.isZero_of_rightOrthogonal_shiftClosure_map_of_equivalence`: the statement for
  equivalences.
* `DCAG.Duality.isZero_of_forall_hom_unit_eq_zero`: a ring is a separator of its modules.

## References

* [Stacks Project, Tag 09IS](https://stacks.math.columbia.edu/tag/09IS)
* [Stacks Project, Tag 09SQ](https://stacks.math.columbia.edu/tag/09SQ)
* [Stacks Project, Tag 07LT](https://stacks.math.columbia.edu/tag/07LT)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.ObjectProperty Opposite

universe v u u'

namespace DCAG.Duality

section

variable {𝒜 : Type u} [Category.{v} 𝒜] [Abelian 𝒜] [HasDerivedCategory.{v} 𝒜]

/-- An object of the derived category whose cohomology vanishes is zero. -/
theorem isZero_of_forall_isZero_homology (Y : DerivedCategory 𝒜)
    (h : ∀ q : ℤ, IsZero ((DerivedCategory.homologyFunctor 𝒜 q).obj Y)) : IsZero Y :=
  (DerivedCategory.isZero_iff_forall_isZero_homology Y).2 h

/-- Let `P` be a projective object such that only the zero object has no nonzero morphism from `P`.
If every morphism `P[-q] ⟶ Y` in the derived category is zero, then `H^q(Y) = 0`. -/
theorem isZero_homology_of_forall_hom_single_shift_eq_zero (P : 𝒜) [Projective P]
    (hP : ∀ M : 𝒜, (∀ f : P ⟶ M, f = 0) → IsZero M) (Y : DerivedCategory 𝒜) (q : ℤ)
    (hY : ∀ g : ((DerivedCategory.singleFunctor 𝒜 0).obj P)⟦-q⟧ ⟶ Y, g = 0) :
    IsZero ((DerivedCategory.homologyFunctor 𝒜 q).obj Y) := by
  refine hP _ fun f ↦ ?_
  obtain ⟨g, hg⟩ := (DerivedCategory.bijective_homologyFromSingle_of_projective P Y q).2 f
  have e := ((DerivedCategory.singleFunctors 𝒜).shiftIso (-q) q 0 (by lia)).app P
  have hzero : g = 0 := by
    rw [← cancel_epi e.hom, comp_zero]
    exact hY (e.hom ≫ g)
  rw [← hg, hzero, map_zero]

end

section

variable {D : Type u} {D' : Type u'} [Category.{v} D] [Category.{v} D'] [Preadditive D]
  [Preadditive D'] [HasShift D ℤ] [HasShift D' ℤ]

/-- Let `e : D ≌ D'` be an additive equivalence that commutes with the shift. If the objects `E i`
generate `D`, their images generate `D'`. -/
theorem isZero_of_rightOrthogonal_shiftClosure_map_of_equivalence (e : D ≌ D')
    [e.functor.Additive] [e.functor.CommShift ℤ] {ι : Type*} (E : ι → D)
    (hE : ∀ Y : D, ((ofObj E).shiftClosure ℤ).rightOrthogonal Y → IsZero Y)
    (Y : D') (hY : ((ofObj fun i ↦ e.functor.obj (E i)).shiftClosure ℤ).rightOrthogonal Y) :
    IsZero Y := by
  rw [CategoryTheory.Pretriangulated.rightOrthogonal_shiftClosure_ofObj_iff] at hY
  have h0 : IsZero (e.inverse.obj Y) := by
    refine hE _
      ((CategoryTheory.Pretriangulated.rightOrthogonal_shiftClosure_ofObj_iff E _).2
        fun i a f ↦ ?_)
    have hcomp : e.functor.map f ≫ e.counitIso.hom.app Y = 0 := by
      rw [← cancel_epi ((e.functor.commShiftIso a).inv.app (E i)), comp_zero]
      exact hY i a _
    have : e.functor.map f = 0 := by
      rw [← cancel_mono (e.counitIso.hom.app Y), hcomp, zero_comp]
    exact e.functor.map_injective (by rw [this, e.functor.map_zero])
  exact (e.functor.map_isZero h0).of_iso (e.counitIso.app Y).symm

end

/-- A module over `R` without a nonzero morphism from `R` is zero. -/
theorem isZero_of_forall_hom_unit_eq_zero (R : Type u) [Ring R] (M : ModuleCat.{u} R)
    (h : ∀ f : ModuleCat.of R R ⟶ M, f = 0) : IsZero M := by
  rw [ModuleCat.isZero_iff_subsingleton]
  have key : ∀ x : M, x = 0 := fun x ↦ by
    have h0 := ModuleCat.hom_ext_iff.1 (h (ModuleCat.ofHom (LinearMap.toSpanSingleton R M x)))
    simpa using LinearMap.congr_fun h0 (1 : R)
  exact ⟨fun m n ↦ by rw [key m, key n]⟩

end DCAG.Duality
