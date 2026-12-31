/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Divisors/AssociatedPoints/Basic.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs.
-/
module

public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.FlatShortExactSequence
public import Mathlib.Algebra.Category.Grp.Zero
public import Mathlib.Algebra.Category.ModuleCat.Biproducts
public import Mathlib.Algebra.Category.ModuleCat.Projective
public import Mathlib.Algebra.Homology.HomologicalComplexAbelian
public import Mathlib.Algebra.Homology.HomologySequenceLemmas
public import Mathlib.CategoryTheory.Abelian.ShortExact
public import Mathlib.CategoryTheory.EffectiveEpi.Comp
public import Mathlib.CategoryTheory.ExtremalEpi
public import Mathlib.CategoryTheory.Monoidal.Mon
public import Mathlib.CategoryTheory.Monoidal.Tor
public import Mathlib.RingTheory.Flat.CategoryTheory
public import Mathlib.RingTheory.Flat.Equalizer
public import Mathlib.RingTheory.WittVector.IsPoly
public import Mathlib.Tactic.ENatToNat
public import Mathlib.Tactic.ReduceModChar
public import Preliminaries.Categories.Abelian.Projective.ResolutionLift
public import Preliminaries.SheavesOfModules.Flat.TensorPreservesMono
public import Std.Tactic.BVDecide.Normalize.Prop
public import Mathlib.Topology.Sheaves.CommRingCat
public import Preliminaries.ModulesOnSites.Sheaf.StalkwiseExactness
public import Preliminaries.SheavesOfModules.Morphisms.Support.Defs
public import Preliminaries.SheavesOnSpaces.Skyscraper.Modules
public import SchemeTheory.Divisors.AssociatedPoints

/-!
# Associated points and the support

## Main results

* `AlgebraicGeometry.associatedPoints_subset_support`: `Ass(F)` lies in the support of `F`.
* `AlgebraicGeometry.associatedPoints_subset_of_mono`: `Ass(F) ⊆ Ass(G)` for a subsheaf `F` of `G`.

## References

* [Stacks Project, Tag 05AD](https://stacks.math.columbia.edu/tag/05AD)
* [Stacks Project, Tag 05AE](https://stacks.math.columbia.edu/tag/05AE)
-/

@[expose] public section

open CategoryTheory

universe u

namespace AlgebraicGeometry

/-- Every associated point of a sheaf of modules lies in its support. -/
@[stacks 05AD]
lemma associatedPoints_subset_support {X : Scheme.{u}} (F : X.Modules) :
    DCAG.Divisors.associatedPoints F ⊆ SheafOfModules.supp F := fun x hx ↦
  (SheafOfModules.mem_supp_iff_nontrivial_stalk
    (show SheafOfModules X.ringCatSheaf from F) x).mpr hx.nontrivial

/-- An injective linear map preserves the annihilator ideal of an element. -/
private theorem colon_span_singleton_map_eq {R M N : Type*} [CommRing R]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] (g : M →ₗ[R] N)
    (hg : Function.Injective g) (m : M) :
    (⊥ : Submodule R N).colon (Submodule.span R {g m}) =
      (⊥ : Submodule R M).colon (Submodule.span R {m}) := by
  ext r
  rw [Submodule.mem_colon_span_singleton, Submodule.mem_bot, ← map_smul, map_eq_zero_iff g hg,
    Submodule.mem_colon_span_singleton, Submodule.mem_bot]

/-- An injective map of modules carries exact-annihilator associated primes to
exact-annihilator associated primes. -/
private theorem associatedPrimeStacks_subset_of_injective {R M N : Type*} [CommRing R]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] (g : M →ₗ[R] N)
    (hg : Function.Injective g) :
    {p : Ideal R | IsStrictlyAssociatedPrime R M p} ⊆
      {p : Ideal R | IsStrictlyAssociatedPrime R N p} := by
  rintro p ⟨hp, m, hm⟩
  exact ⟨hp, g m, (colon_span_singleton_map_eq g hg m).trans hm⟩

/-- The associated points of a subsheaf are associated points of the ambient sheaf. -/
@[stacks 05AE "associated_points_subsheaf_subset"]
theorem associatedPoints_subset_of_mono {X : Scheme.{u}} {F₁ F₂ : X.Modules} (f : F₁ ⟶ F₂)
    [Mono f] :
    DCAG.Divisors.associatedPoints F₁ ⊆ DCAG.Divisors.associatedPoints F₂ := by
  intro x hx
  simp only [DCAG.Divisors.mem_associatedPoints_iff,
    DCAG.Divisors.IsAssociatedPoint] at hx ⊢
  let g : TopCat.Presheaf.stalk (C := Ab.{u}) F₁.val.presheaf x →ₗ[X.presheaf.stalk x]
      TopCat.Presheaf.stalk (C := Ab.{u}) F₂.val.presheaf x :=
    DCAG.Modules.stalkLinearMap (O := X.presheaf) f.val
  exact associatedPrimeStacks_subset_of_injective g
    ((SheafOfModules.mono_iff_injective_stalkMap f).1 ‹_› x) hx

end AlgebraicGeometry
