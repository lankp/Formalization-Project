/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/Descent/EqualizerDescent.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.CommutativeAlgebra.Descent.FaithfullyFlatModules

/-!
# Descent from an equalizer presentation of the descended module

Effectivity of flat descent, `Module.Descent.Datum.isBaseChange`, identifies an `S`-module
carrying a descent datum with the base change of the submodule the datum cuts out.  A descent
datum arising geometrically comes instead with another module together with a map into `N`, and
the information that the map is injective with image exactly the locus where two comparisons
agree.  For a module of sections on a covering of
an affine base that information is the sheaf axiom, and the two comparisons are the two
restrictions to the double overlap, so this is the shape in which descent is applied.

This file converts that shape into the base-change comparison at the base.  Nothing is assumed
about how the equalizer description arises: the hypothesis is that membership in the descended
module is equivalent to being a value of the given map, which is what the sheaf axiom supplies
once the double-overlap comparison has identified the coaction, and the conclusion is that the
map exhibits `N` as the base change of its source.

Three auxiliary statements are also proved.  The two axioms of a descent datum
are reduced to the comparisons on the double and the triple overlap: the counit axiom to the
existence of a retraction of the comparison, which geometrically is restriction along the
diagonal, and the cocycle axiom to an equality of two composites, which geometrically is
functoriality of restriction.  Both axioms thereby become statements about restriction maps
rather than computations with tensor products.  And `IsBaseChange` is converted into bijectivity
of `LinearMap.liftBaseChange`, the converse of the implication producing an `IsBaseChange` from
such a bijection.

## Main results

* `IsBaseChange.bijective_liftBaseChange`: **the base change of a map exhibiting its target as a
  base change is bijective.**
* `Module.Descent.Datum.equivDescended`: an injective map whose values are exactly the elements
  of the descended module is an isomorphism onto it.
* `Module.Descent.Datum.isBaseChange_of_mem_descended_iff`,
  `Module.Descent.Datum.bijective_liftBaseChange_of_mem_descended_iff` and
  `Module.Descent.Datum.exists_baseChangeEquiv_of_mem_descended_iff`: **an injective map whose
  values are exactly the elements of the descended module exhibits `N` as the base change of its
  source along a flat ring map**, in three equivalent forms.

## Implementation notes

The hypothesis is stated as `∀ n, n ∈ d.descended ↔ n ∈ LinearMap.range ρ` rather than as an
equality of submodules, because that is the form
`Module.Descent.Datum.mem_descended_iff_of_comparison` produces: it describes membership in the
descended module by an equation between two maps out of `N`, and a sheaf axiom describes the
same locus as the image of the restriction from the base, and the two descriptions combine by
composing two equivalences of memberships.

No faithful flatness is needed: flatness of `S` over `R` is what effectivity of descent asks
for, and the injectivity and surjectivity of `ρ` onto the descended module are hypotheses rather
than consequences.  Under these hypotheses the values of `ρ` span `N` over `S`, by
`Module.Descent.span_range_eq_top_of_descended_le`.

## References

* [Stacks Project, Tag 023M](https://stacks.math.columbia.edu/tag/023M)
* [Stacks Project, Tag 03DW](https://stacks.math.columbia.edu/tag/03DW)
* [Stacks Project, Tag 03DX](https://stacks.math.columbia.edu/tag/03DX)
-/

@[expose] public section

open TensorProduct

variable {R : Type*} [CommRing R] {S : Type*} [CommRing S] [Algebra R S]
variable {N : Type*} [AddCommGroup N] [Module R N] [Module S N] [IsScalarTower R S N]

/-- **The base change of a map exhibiting its target as a base change is bijective.**  This is
the converse of the implication used to produce an `IsBaseChange` from a bijection. -/
theorem IsBaseChange.bijective_liftBaseChange {M : Type*} [AddCommGroup M] [Module R M]
    {ρ : M →ₗ[R] N} (h : IsBaseChange S ρ) :
    Function.Bijective (ρ.liftBaseChange S) := by
  have he : (ρ.liftBaseChange S : S ⊗[R] M → N) = h.equiv := by
    refine funext fun x => ?_
    induction x with
    | tmul s m => rw [LinearMap.liftBaseChange_tmul, h.equiv_tmul]
    | add x y hx hy => rw [map_add, map_add, hx, hy]
  rw [he]
  exact h.equiv.bijective

namespace Module.Descent.Datum

variable (d : Datum R S N) {M : Type*} [AddCommGroup M] [Module R M] (ρ : M →ₗ[R] N)

/-- **An injective map whose values are exactly the elements of the descended module is an
isomorphism onto it.** -/
noncomputable def equivDescended (hinj : Function.Injective ρ)
    (hmem : ∀ n : N, n ∈ d.descended ↔ n ∈ LinearMap.range ρ) : M ≃ₗ[R] d.descended :=
  LinearEquiv.ofBijective (LinearMap.codRestrict d.descended ρ fun m => (hmem (ρ m)).2 ⟨m, rfl⟩)
    ⟨fun _ _ h => hinj (congrArg Subtype.val h), fun n => by
      obtain ⟨m, hm⟩ := (hmem n.1).1 n.2
      exact ⟨m, Subtype.ext hm⟩⟩

/-- `Module.Descent.Datum.equivDescended` is `ρ` itself. -/
@[simp]
lemma coe_equivDescended (hinj : Function.Injective ρ)
    (hmem : ∀ n : N, n ∈ d.descended ↔ n ∈ LinearMap.range ρ) (m : M) :
    (d.equivDescended ρ hinj hmem m : N) = ρ m := rfl

variable [Module.Flat R S]

/-- **Descent from an equalizer presentation of the descended module.**  An injective map into
`N` whose values are exactly the elements of the module descended from a descent datum exhibits
`N` as the base change of its source along a flat ring map.

For a module of sections on a covering of an affine base the map is the restriction from the
base, the injectivity and the description of the image are the sheaf axiom, and the conclusion is
the base-change comparison for the sections over the base. -/
theorem isBaseChange_of_mem_descended_iff (hinj : Function.Injective ρ)
    (hmem : ∀ n : N, n ∈ d.descended ↔ n ∈ LinearMap.range ρ) :
    IsBaseChange S ρ := by
  have hρ : ρ = d.descended.subtype ∘ₗ (d.equivDescended ρ hinj hmem).toLinearMap :=
    LinearMap.ext fun _ => rfl
  rw [hρ]
  exact IsBaseChange.comp_equiv _ _ d.isBaseChange

/-- `Module.Descent.Datum.isBaseChange_of_mem_descended_iff` as bijectivity of the base change of
`ρ`. -/
theorem bijective_liftBaseChange_of_mem_descended_iff (hinj : Function.Injective ρ)
    (hmem : ∀ n : N, n ∈ d.descended ↔ n ∈ LinearMap.range ρ) :
    Function.Bijective (ρ.liftBaseChange S) :=
  (d.isBaseChange_of_mem_descended_iff ρ hinj hmem).bijective_liftBaseChange

end Module.Descent.Datum

end
