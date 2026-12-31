/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/Descent/EqualizerDescent.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.CommutativeAlgebra.Descent.FaithfullyFlatModules

/-!
# Descent from an equalizer

Let `S` be flat over `R`, and `N` an `S`-module with a descent datum. An injective map `M → N` whose
image is the descended module exhibits `N` as the base change of `M`. For the sections over a
covering of an affine scheme, the sheaf axiom gives this image.

## Main results

* `IsBaseChange.bijective_liftBaseChange`: for a base change `M → N`, the map `S ⊗[R] M → N` is
  bijective.
* `Module.Descent.Datum.equivDescended`: the isomorphism of `M` with the descended module.
* `Module.Descent.Datum.isBaseChange_of_mem_descended_iff`,
  `Module.Descent.Datum.bijective_liftBaseChange_of_mem_descended_iff`: `N` is the base change of
  `M`, in two forms.

## References

* [Stacks Project, Tag 023M](https://stacks.math.columbia.edu/tag/023M)
* [Stacks Project, Tag 03DW](https://stacks.math.columbia.edu/tag/03DW)
* [Stacks Project, Tag 03DX](https://stacks.math.columbia.edu/tag/03DX)
-/

@[expose] public section

open TensorProduct

variable {R : Type*} [CommRing R] {S : Type*} [CommRing S] [Algebra R S]
variable {N : Type*} [AddCommGroup N] [Module R N] [Module S N] [IsScalarTower R S N]

/-- The base change of a map exhibiting its target as a base change is bijective. -/
theorem IsBaseChange.bijective_liftBaseChange {M : Type*} [AddCommGroup M] [Module R M]
    {ρ : M →ₗ[R] N} (h : IsBaseChange S ρ) :
    Function.Bijective (ρ.liftBaseChange S) := by
  have he : (ρ.liftBaseChange S : S ⊗[R] M → N) = h.equiv := by
    refine funext fun x ↦ ?_
    induction x with
    | tmul s m => rw [LinearMap.liftBaseChange_tmul, h.equiv_tmul]
    | add x y hx hy => rw [map_add, map_add, hx, hy]
  rw [he]
  exact h.equiv.bijective

namespace Module.Descent.Datum

variable (d : Datum R S N) {M : Type*} [AddCommGroup M] [Module R M] (ρ : M →ₗ[R] N)

/-- An injective map whose values are exactly the elements of the descended module is an isomorphism
onto it. -/
noncomputable def equivDescended (hinj : Function.Injective ρ)
    (hmem : ∀ n : N, n ∈ d.descended ↔ n ∈ LinearMap.range ρ) : M ≃ₗ[R] d.descended :=
  LinearEquiv.ofBijective (LinearMap.codRestrict d.descended ρ fun m ↦ (hmem (ρ m)).2 ⟨m, rfl⟩)
    ⟨fun _ _ h ↦ hinj (congrArg Subtype.val h), fun n ↦ by
      obtain ⟨m, hm⟩ := (hmem n.1).1 n.2
      exact ⟨m, Subtype.ext hm⟩⟩

/-- `Module.Descent.Datum.equivDescended` is `ρ` itself. -/
@[simp]
lemma coe_equivDescended (hinj : Function.Injective ρ)
    (hmem : ∀ n : N, n ∈ d.descended ↔ n ∈ LinearMap.range ρ) (m : M) :
    (d.equivDescended ρ hinj hmem m : N) = ρ m := rfl

variable [Module.Flat R S]

/-- Let `S` be flat over `R`. An injective map `ρ` into `N` whose image is the descended module
exhibits `N` as the base change of its source. -/
theorem isBaseChange_of_mem_descended_iff (hinj : Function.Injective ρ)
    (hmem : ∀ n : N, n ∈ d.descended ↔ n ∈ LinearMap.range ρ) :
    IsBaseChange S ρ := by
  have hρ : ρ = d.descended.subtype ∘ₗ (d.equivDescended ρ hinj hmem).toLinearMap :=
    LinearMap.ext fun _ ↦ rfl
  rw [hρ]
  exact IsBaseChange.comp_equiv _ _ d.isBaseChange

/-- `Module.Descent.Datum.isBaseChange_of_mem_descended_iff` as bijectivity of the base change of
`ρ`. -/
theorem bijective_liftBaseChange_of_mem_descended_iff (hinj : Function.Injective ρ)
    (hmem : ∀ n : N, n ∈ d.descended ↔ n ∈ LinearMap.range ρ) :
    Function.Bijective (ρ.liftBaseChange S) :=
  (d.isBaseChange_of_mem_descended_iff ρ hinj hmem).bijective_liftBaseChange

end Module.Descent.Datum
