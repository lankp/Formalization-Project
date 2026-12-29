/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Divisors/AssociatedPoints/Basic.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.CategoryTheory.Abelian.ShortExact
public import SchemeTheory.Divisors.AssociatedPoints
public import Preliminaries.SheavesOfModules.Morphisms.Support.Defs
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.FlatShortExactSequence
public import Preliminaries.CohomologyOfSheaves.KFlat.FlatModuleSheavesAndStalks.Basic
public import Preliminaries.CohomologyOfSheaves.KFlat.FlatModuleSheavesAndStalks.StalkTensor
public import Preliminaries.CohomologyOfSheaves.KFlat.FlatModuleSheavesAndStalks.TorOneAndSkyscraper
public import Preliminaries.CohomologyOfSheaves.KFlat.FlatModuleSheavesAndStalks.FlatIffTorOne
public import Preliminaries.Tags.StacksAttribute

/-!
# Associated points, the support, and short exact sequences

The associated points of a sheaf of modules on a scheme lie in its support, a monomorphism of
sheaves of modules induces an inclusion of associated points, and the associated points of the
middle term of a short exact sequence lie in the union of those of the outer terms.

## Main results

* `AlgebraicGeometry.associatedPoints_subset_support`: `Ass(F)` is contained in the support
  of `F`.
* `AlgebraicGeometry.associatedPoints_subset_of_mono`: the associated points of a subsheaf are
  associated points of the ambient sheaf.

## Implementation notes

The source states these for quasi-coherent sheaves, but none of the three arguments uses
quasi-coherence: they all take place in the stalks, where exactness of the stalk functor and
the corresponding statements for modules over the local ring suffice. They are therefore stated
for every sheaf of modules.

A short exact sequence is represented by a `CategoryTheory.ShortComplex` together with its
`ShortExact` property; the induced short exact sequence of stalks is
`DCAG.SheafOfModules.FlatShortExact.stalkShortExact`.

## References

* [Stacks Project, Tag 05AD](https://stacks.math.columbia.edu/tag/05AD)
* [Stacks Project, Tag 05AE](https://stacks.math.columbia.edu/tag/05AE)
-/

@[expose] public section

open CategoryTheory

universe u

namespace AlgebraicGeometry

/-- **Stacks Project, Tag 05AD.** Every associated point of a sheaf of modules lies in its
support. -/
@[stacks 05AD]
lemma associatedPoints_subset_support {X : Scheme.{u}} (F : X.Modules) :
    DCAG.Divisors.associatedPoints F ⊆ SheafOfModules.supp F := fun x hx =>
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
    {p : Ideal R | IsAssociatedPrimeStacks R M p} ⊆
      {p : Ideal R | IsAssociatedPrimeStacks R N p} := by
  rintro p ⟨hp, m, hm⟩
  exact ⟨hp, g m, (colon_span_singleton_map_eq g hg m).trans hm⟩

/-- **Stacks Project, Tag 05AE.** The associated points of a subsheaf are associated points of
the ambient sheaf. -/
@[stacks 05AE "associated_points_subsheaf_subset"]
theorem associatedPoints_subset_of_mono {X : Scheme.{u}} {F₁ F₂ : X.Modules} (f : F₁ ⟶ F₂)
    [Mono f] :
    DCAG.Divisors.associatedPoints F₁ ⊆ DCAG.Divisors.associatedPoints F₂ := by
  intro x hx
  simp only [DCAG.Divisors.mem_associatedPoints_iff,
    DCAG.Divisors.IsAssociatedPoint] at hx ⊢
  have hmg : Mono ((PresheafOfModules.toPresheaf _).map f.val) := by
    have hval : Mono f.val := by
      let M₁ : SheafOfModules X.ringCatSheaf := F₁
      let M₂ : SheafOfModules X.ringCatSheaf := F₂
      let ff : M₁ ⟶ M₂ := f
      have : Mono ff := ‹Mono f›
      change Mono ((SheafOfModules.forget X.ringCatSheaf).map ff)
      exact Functor.map_mono _ ff
    exact Functor.map_mono _ f.val
  change IsAssociatedPrimeStacks _ (OXModule.stalk F₁ x) _ at hx
  exact associatedPrimeStacks_subset_of_injective (OXModule.stalkLinearMap F₁ F₂ f x)
    (OXModule.inj_of_mono_val F₁ F₂ f hmg x) hx

end AlgebraicGeometry
