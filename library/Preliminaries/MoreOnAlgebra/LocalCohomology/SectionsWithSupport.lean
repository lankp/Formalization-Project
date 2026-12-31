/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/LocalCohomology/SectionsWithSupport.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names, proofs, docstrings.
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Biproducts
public import Mathlib.Algebra.Category.ModuleCat.EnoughInjectives
public import Mathlib.Algebra.Category.ModuleCat.Presheaf.Abelian
public import Mathlib.Algebra.Homology.DerivedCategory.RightDerivedFunctorPlus
public import Mathlib.Algebra.Module.Torsion.PrimaryComponent
public import Mathlib.AlgebraicTopology.SimplexCategory.Basic
public import Mathlib.CategoryTheory.Limits.FunctorCategory.EpiMono
public import Mathlib.CategoryTheory.Preadditive.LeftExact
public import Mathlib.Order.CompletePartialOrder
public import Mathlib.Topology.Category.TopCat.Basic
public import Preliminaries.CohomologyOfSheaves.CechOfPresheavesOfModules.TermFunctorExactness
public import Preliminaries.DerivedCategories.DerivedCategory.DerivedLimits
public import Preliminaries.DerivedCategories.DerivedCategory.KInjective.AdjointAndProducts
public import Preliminaries.DerivedCategories.DerivedCategory.KInjective.InverseLimit
public import Preliminaries.DerivedCategories.DerivedCategory.KInjective.Locality

/-!
# Sections with support in a subset of the spectrum

Let `T` be a subset of the spectrum of a commutative ring `A`. The sections of an `A`-module with
support in `T` form a submodule, functorially in the module. This functor has a right derived
functor on the unbounded derived category, the local cohomology with support in `T`.

## Main definitions

* `DCAG.LocalCohomology.sectionsWithSupportIn`: the sections of a module with support in `T`.
* `DCAG.LocalCohomology.sectionsWithSupportInFunctor`: the functor.

## Main results

* `DCAG.LocalCohomology.hasPointwiseRightDerivedSectionsWithSupportIn`: the functor has a pointwise
  right derived functor.

## References

* [Stacks Project, Tag 0EEZ](https://stacks.math.columbia.edu/tag/0EEZ)
* [Stacks Project, Tag 0EF4](https://stacks.math.columbia.edu/tag/0EF4)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Functor

attribute [local instance] HasDerivedCategory.standard

universe u v

namespace DCAG.LocalCohomology

/-- The sections of `M` with support in `T`: the sum of the `I`-power torsion submodules over the
ideals `I` whose zero locus lies in `T`. -/
def sectionsWithSupportIn (A : Type u) [CommRing A]
    (T : Set (PrimeSpectrum A)) (M : Type v) [AddCommGroup M] [Module A M] :
    Submodule A M :=
  ⨆ (I : Ideal A) (_ : PrimeSpectrum.zeroLocus (I : Set A) ⊆ T),
    I.primaryComponent M

/-- The functor that takes a module to its sections with support in `T`. -/
@[implicit_reducible, stacks 0EF4 "local_cohomology_with_support_in_t"]
def sectionsWithSupportInFunctor (A : Type u) [CommRing A]
    (T : Set (PrimeSpectrum A)) : ModuleCat.{max u v} A ⥤ ModuleCat.{max u v} A where
  obj M := ModuleCat.of A (sectionsWithSupportIn A T M)
  map {M N} f := ModuleCat.ofHom <|
    (f.hom.domRestrict (sectionsWithSupportIn A T M)).codRestrict
      (sectionsWithSupportIn A T N) (fun x ↦ by
        have hmap : Submodule.map f.hom (sectionsWithSupportIn A T M) ≤
            sectionsWithSupportIn A T N := by
          rw [sectionsWithSupportIn, Submodule.map_iSup]
          refine iSup_le fun I ↦ ?_
          rw [Submodule.map_iSup]
          refine iSup_le fun hI ↦ ?_
          refine le_iSup_of_le I (le_iSup_of_le hI ?_)
          rintro _ ⟨y, hy, rfl⟩
          exact Ideal.primaryComponent_map_mem I f.hom ⟨y, hy⟩
        exact hmap (Submodule.mem_map_of_mem (f := f.hom) x.property))
  map_id M := by ext x; rfl
  map_comp f g := by ext x; rfl

/-- On a morphism the functor `sectionsWithSupportInFunctor` is the restriction. -/
@[simp]
theorem sectionsWithSupportInFunctor_map_val (A : Type u) [CommRing A]
    (T : Set (PrimeSpectrum A)) {M N : ModuleCat.{max u v} A} (f : M ⟶ N)
    (x : sectionsWithSupportIn A T M) :
    (((sectionsWithSupportInFunctor.{u, v} A T).map f).hom x).val = f.hom x.val := rfl

/-- The functor `sectionsWithSupportInFunctor` is additive. -/
instance sectionsWithSupportInFunctor_additive
    (A : Type u) [CommRing A] (T : Set (PrimeSpectrum A)) :
    (sectionsWithSupportInFunctor.{u, v} A T).Additive where
  map_add := by intros; ext; rfl

/-- The functor `sectionsWithSupportInFunctor` has a pointwise right derived functor on the homotopy
category of complexes. -/
instance hasPointwiseRightDerivedSectionsWithSupportIn
    (A : Type u) [CommRing A] (T : Set (PrimeSpectrum A)) :
    HasPointwiseRightDerivedFunctor
      ((sectionsWithSupportInFunctor.{u, v} A T).mapHomotopyCategory (ComplexShape.up ℤ) ⋙
        DerivedCategory.Qh)
      (HomotopyCategory.quasiIso (ModuleCat.{max u v} A) (ComplexShape.up ℤ)) := by
  have : EnoughInjectives (ModuleCat.{max u v} A) := ModuleCat.enoughInjectives A
  let F := sectionsWithSupportInFunctor.{u, v} A T
  exact (hasPointwiseRightDerivedFunctor_and_isIso_app_of_exists_quasiIso_isKInjective.{
        max u v, max (u + 1) (v + 1), max (u + 1) (v + 1),
        max (u + 1) (v + 1), max (u + 1) (v + 1), max (u + 1) (v + 1)}
      (F.mapHomotopyCategory (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh)
      (fun K ↦ by
        obtain ⟨I, q, hq, hI⟩ := CochainComplex.exists_quasiIso_isKInjective K
        exact ⟨I, q, hI, hq⟩)).1

end DCAG.LocalCohomology
