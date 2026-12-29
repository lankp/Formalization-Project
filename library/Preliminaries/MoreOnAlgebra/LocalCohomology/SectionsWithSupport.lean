/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/LocalCohomology/SectionsWithSupport.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Category.ModuleCat.EnoughInjectives
public import Mathlib.Algebra.Homology.DerivedCategory.Plus
public import Mathlib.Algebra.Homology.DerivedCategory.RightDerivedFunctorPlus
public import Mathlib.Algebra.Module.Torsion.PrimaryComponent
public import Preliminaries.CohomologyOfSheaves.CechOfPresheavesOfModules.TermFunctorExactness
public import Preliminaries.DerivedCategories.DerivedCategory.DerivedLimits
public import Preliminaries.DerivedCategories.DerivedCategory.KInjective.AdjointAndProducts
public import Preliminaries.DerivedCategories.DerivedCategory.KInjective.InverseLimit
public import Preliminaries.DerivedCategories.DerivedCategory.KInjective.Locality
public import Preliminaries.Tags.StacksAttribute

/-!
# Local cohomology with a specialization-closed support

For a subset `T` of the prime spectrum of a ring `A`, degree-zero sections with support in
`T` form a functor on `A`-modules. Its total right derived functor defines local cohomology
with support in `T`, both on the bounded-below and the unbounded derived category.

## Main definitions

* `DCAG.LocalCohomology.sectionsWithSupportIn`: the degree-zero sections of a module with
  support in `T`, as a submodule.
* `DCAG.LocalCohomology.sectionsWithSupportInFunctor`: the functor `H⁰_T` on modules.

## Main results

* `DCAG.LocalCohomology.sectionsWithSupportInFunctor_map_val`: the functor `H⁰_T` acts on a
  morphism by restriction.
* `DCAG.LocalCohomology.hasPointwiseRightDerivedSectionsWithSupportIn`: `H⁰_T` has a
  pointwise right derived functor on the unbounded homotopy category.

## References

* [Stacks Project, Tag 0EEZ](https://stacks.math.columbia.edu/tag/0EEZ)
* [Stacks Project, Tag 0EF4](https://stacks.math.columbia.edu/tag/0EF4)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Functor

attribute [local instance] HasDerivedCategory.standard

universe u v

namespace DCAG.LocalCohomology

/-- The degree-zero sections of `M` with support in `T`. It is the supremum of the
`I`-power-torsion submodules as `V(I)` ranges over the closed subsets contained in `T`. -/
def sectionsWithSupportIn (A : Type u) [CommRing A]
    (T : Set (PrimeSpectrum A)) (M : Type v) [AddCommGroup M] [Module A M] :
    Submodule A M :=
  ⨆ (I : Ideal A) (_ : PrimeSpectrum.zeroLocus (I : Set A) ⊆ T),
    I.primaryComponent M

/-- Degree-zero sections with support in `T`, functorial in the module: on objects, the
filtered colimit of the `I`-power-torsion submodules over ideals whose zero locus is contained
in `T`. -/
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

/-- The underlying map of `sectionsWithSupportInFunctor` is the restriction of the given map. -/
@[simp]
theorem sectionsWithSupportInFunctor_map_val (A : Type u) [CommRing A]
    (T : Set (PrimeSpectrum A)) {M N : ModuleCat.{max u v} A} (f : M ⟶ N)
    (x : sectionsWithSupportIn A T M) :
    (((sectionsWithSupportInFunctor.{u, v} A T).map f).hom x).val = f.hom x.val := rfl

/-- Sections with support in `T` is an additive functor. -/
instance sectionsWithSupportInFunctor_additive
    (A : Type u) [CommRing A] (T : Set (PrimeSpectrum A)) :
    (sectionsWithSupportInFunctor.{u, v} A T).Additive where
  map_add := by intros; ext; rfl

/-- Degree-zero sections with support in `T` have a pointwise right derived functor on the
unbounded homotopy category of modules. -/
noncomputable instance hasPointwiseRightDerivedSectionsWithSupportIn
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
