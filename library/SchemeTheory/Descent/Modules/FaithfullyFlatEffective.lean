/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Descent/Modules/FaithfullyFlatEffective.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.RingTheory.Flat.FaithfullyFlat.Algebra
public import SchemeTheory.Descent.Modules.EffectiveDescent
public import SchemeTheory.Descent.UniversallyInjective.Defs
import Preliminaries.Tags.EgaSgaAttribute

/-!
# Effective descent of modules along a faithfully flat ring map

Stacks 023N says that for a faithfully flat ring map `R → A` every descent datum on modules is
effective and that base extension `M ↦ (A ⊗[R] M, can)` is an equivalence onto the category of
descent data.  The equivalence of effective descent with universal injectivity is Stacks 08XA,
already available as
`ModuleCat.isEffectiveDescentMorphismForModules_iff_universallyInjective`, so the whole content
of Stacks 023N is the implication *faithfully flat ⇒ universally injective*, which is
Stacks 08WP.

## Main results

* `Algebra.UniversallyInjective.of_faithfullyFlat`: a faithfully flat algebra map is universally
  injective.

## Implementation notes

Stacks 08WP is already discharged in this repository, by
`faithfullyFlat_universallyInjective` (tagged through the `add_to_stacks 08WP` of
`library/SchemeTheory/Descent/UniversallyInjective/Defs.lean`), so
`Algebra.UniversallyInjective.of_faithfullyFlat` carries no `@[stacks 08WP]` attribute.  It is
nevertheless not a duplicate: `faithfullyFlat_universallyInjective` takes a bare ring
homomorphism `φ` and states universal injectivity of `Algebra.linearMap` for the algebra
structure `φ.toAlgebra` that it builds itself.  At an ambient `[Algebra R A]` that is a
*different* term in the instance slot of `Algebra.linearMap R A`, so the conclusion does not
unify with `Algebra.UniversallyInjective R A` — which is what Stacks 08XA consumes — and no
universe instantiation repairs it.  The `Algebra`-instance form therefore has to be obtained
directly, from Mathlib's `Module.FaithfullyFlat.tensorProduct_mk_injective`.

Part (3) of Stacks 023N, that the inverse equivalence is `ModuleCat.pushforward` (the invariants
`H⁰` of the associated cosimplicial object), is proved in
`StacksFrontier/AlgebraicGeometry/Descent/Modules/InvariantsInverseFunctor.lean`, as
`DCAG.Descent.faithfullyFlatInvariantsEquivalence` together with
`DCAG.Descent.faithfullyFlatInvariantsEquivalence_inverse`.  It is not proved here because it
needs the unit and the counit of the base-extension/invariants pair as natural isomorphisms,
whereas `ModuleCat.isEffectiveDescentMorphismForModules_iff_universallyInjective` only produces
the equivalence objectwise.

## References

* [Stacks Project, Tag 023N](https://stacks.math.columbia.edu/tag/023N)
* [Stacks Project, Tag 08WP](https://stacks.math.columbia.edu/tag/08WP)
* [Stacks Project, Tag 08XA](https://stacks.math.columbia.edu/tag/08XA)
-/

@[expose] public section

open scoped TensorProduct

universe u w

/-- A faithfully flat algebra map is universally injective: for every `R`-module `Q` the map
`R ⊗[R] Q → A ⊗[R] Q` induced by `R → A` is injective.  This is the `Algebra`-instance form of
Stacks 08WP; see the implementation notes for why it is stated separately. -/
theorem Algebra.UniversallyInjective.of_faithfullyFlat (R A : Type u) [CommRing R] [CommRing A]
    [Algebra R A] [Module.FaithfullyFlat R A] : Algebra.UniversallyInjective R A := by
  intro Q _ _
  have h : Function.Injective (TensorProduct.mk R A Q 1) :=
    Module.FaithfullyFlat.tensorProduct_mk_injective Q
  have hfac : ⇑((TensorProduct.mk R A Q) 1) =
      ((Algebra.linearMap R A).rTensor Q) ∘ ((_root_.TensorProduct.lid R Q).symm) := by
    funext q
    simp
  rw [hfac] at h
  intro x y hxy
  obtain ⟨x', rfl⟩ := (_root_.TensorProduct.lid R Q).symm.surjective x
  obtain ⟨y', rfl⟩ := (_root_.TensorProduct.lid R Q).symm.surjective y
  exact congrArg _ (h hxy)

end
