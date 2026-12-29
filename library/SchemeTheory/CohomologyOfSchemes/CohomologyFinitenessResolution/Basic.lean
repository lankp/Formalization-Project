/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/CohomologyFinitenessResolution/Basic.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import SchemeTheory.CohomologyOfSchemes.CohomologyFinitenessDevissage.Basic
public import SchemeTheory.CohomologyOfSchemes.ClosedImmersionCohomology.OverField
public import SchemeTheory.CohomologyOfSchemes.ClosedPushforward.Coherent
public import SchemeTheory.Varieties.EulerCharDirectSum.Basic
public import SchemeTheory.Varieties.TwistedSheaf.EmptySupport

/-!
# [Stacks, Tag 02O6] over a field from a supply of resolving modules

[Stacks, Tag 02O6] over a field says that `Hⁿ(X, ℱ)` is a finite-dimensional `k`-vector space
for `X` proper over `k` and `ℱ` coherent. `CohomologyFinitenessDevissage` reduces it, through
the dévissage of [Stacks, Tag 01YH], to its two base cases — the structure sheaf and the coherent
modules supported in a proper closed subset. This file gives the *other* reduction, the one the
source itself uses to prove clause (3) of [Stacks, Tag 01YS]: a descending induction on the
degree, run on a supply of modules whose cohomology is already known to be finite-dimensional
and which surject onto every coherent module.

**The induction.** For `X` proper over `k` the cohomology of every quasi-coherent module vanishes
above a single degree `N`
(`exists_forall_finiteDimensional_cohomologyOverField_of_le_of_isProper`), so finite dimensionality
holds for free in degrees `≥ N`. Suppose it holds in all degrees `> n` for all coherent modules,
and let `ℱ` be coherent. Choose a coherent `ℰ` with finite-dimensional cohomology and an
epimorphism `ℰ ⟶ ℱ`; its kernel `𝒦` is coherent ([Stacks, Tag 01BY] (3)), and the long exact
sequence of `0 ⟶ 𝒦 ⟶ ℰ ⟶ ℱ ⟶ 0` places `Hⁿ(X, ℱ)` between `Hⁿ(X, ℰ)` and `Hⁿ⁺¹(X, 𝒦)`, both
finite-dimensional. So `Hⁿ(X, ℱ)` is finite-dimensional, and the induction closes. Nothing else is
used: the propagation step is the unconditional
`finiteDimensional_cohomologyOverField_three_of_shortExact`.

**What this buys.** The dévissage route carries three hypotheses — the dévissage of
[Stacks, Tag 01YH] itself, which is not in the library, and the two base cases. This route
carries *one*, and it is the hypothesis the source discharges on projective space by the Čech
computation of [Stacks, Tag 01XT]: there the resolving modules are the finite direct sums of
twists `𝒪(d)`, and the epimorphism is clause "quotient of twists" of [Stacks, Tag 01YS]. **Both
of those are still absent from the library**, so no `@[stacks]` attribute is attached to anything
here; what is removed is the dévissage, not the projective computation.

**And it transports along a closed immersion.** `Hⁿ(Z, 𝒢) ≅ Hⁿ(X, i_* 𝒢)` for a closed immersion
`i : Z ⟶ X` (`cohomologyOverFieldPushforwardIsoOfIsClosedImmersion`) and `i_* 𝒢` is coherent when
`X` is locally Noetherian ([Stacks, Tag 087T]), so the property for all coherent modules on `X`
gives it for all coherent modules on `Z`. Composed with the induction this says: a scheme
admitting a closed immersion into a proper `X` over `k` for which the resolving modules exist
satisfies [Stacks, Tag 02O6] over `k` — in particular both base cases of the dévissage at once,
the structure sheaf included.

## Main results

* `AlgebraicGeometry.finiteDimensional_cohomologyOverField_biprod`, `…_biprodPow`,
  `…_biproduct` and `…_coproduct`: finite dimensionality of the cohomology is closed under
  binary biproducts, finite powers, and finite biproducts and coproducts of arbitrary families,
  so the hypothesis above need only be supplied for the summands.
* `AlgebraicGeometry.forall_finiteDimensional_cohomologyOverField_of_isClosedImmersion`: the
  property for all coherent modules transports from `X` to a closed subscheme of `X`.
* `…_of_isClosedImmersion_of_exists_epi` and `…_of_eq`: the two composed, the second for a
  structure morphism of `Z` presented as the composite.
* `…_unit_of_isClosedImmersion_of_exists_epi`: **base case (1) of the dévissage** —
  `Hⁿ(Z, 𝒪_Z)` is finite-dimensional — in the shape
  `forall_finiteDimensional_cohomologyOverField_of_devissage` consumes as `hunit`. The elided
  prefix in these two bullets is `AlgebraicGeometry.forall_finiteDimensional_cohomologyOverField`.

## Implementation notes

**The induction is on the gap to the vanishing degree, not on the degree.** A descending
induction is formalised as an ordinary induction on `d` of the statement "for every coherent `ℱ`
and every `n` with `N ≤ n + d`, the space `Hⁿ(X, ℱ)` is finite-dimensional"; the degree `n` is
quantified *inside*, which is what lets the step appeal to the inductive hypothesis at `n + 1`.
Quantifying over coherent modules inside the induction is equally essential, because the step
applies the hypothesis to the kernel `𝒦` and not to `ℱ`.

**The hypothesis asks for one module, not a family.** Supplying it for a direct sum of twists is
then a statement about that single sum, and the four biproduct lemmas below reduce it to the
summands — including the heterogeneous finite coproduct `∐ⱼ 𝒪(dⱼ)` that the source actually
uses. The induction behind that one splits off one summand through
`CategoryTheory.Limits.kernelBiproductπIso`, which identifies the biproduct over the complement
of an index with the kernel of the projection at it; Mathlib states no decomposition of a
`Fin (r + 1)`-indexed biproduct into a binary one, and none is needed.

**`HasFiniteBiproducts X.Modules` is not an instance**, although it is one term —
`HasFiniteBiproducts.of_hasFiniteProducts`, the category being abelian. It is supplied here as a
*local* instance, since a new global instance on `X.Modules` changes instance search for every
consumer of this tree. The public statements nonetheless take `[HasBiproduct ℰ]` as a binder
rather than relying on that local instance: with it alone the statement of
`finiteDimensional_cohomologyOverField_biproduct` fails to elaborate — measurably as a
consequence of elaborating the *proof* of the private induction above it, since replacing that
proof by `sorry` makes the statement elaborate, and re-asserting the local instance immediately
before the statement does not. The binder is also the more general statement.

**The hypothesis is not logically weaker than the conclusion, and that is not the point.** Given
the conclusion one supplies the hypothesis with `ℰ = ℱ` and `φ = 𝟙`, so the two are equivalent as
statements. What makes the reduction worth having is that the hypothesis is *suppliable by a
computation* — on projective space, of the cohomology of the twists — whereas the conclusion is
not. Nothing here is a weakening of anything: no tag is attached.

**Coherence of the kernel is an instance.** `SheafOfModules.kernel_isCoherent` is registered for
the root-level coherence predicate, which is the one
`AlgebraicGeometry.forall_finiteDimensional_cohomologyOverField_of_devissage` uses. Note that
`DCAG.SheafOfModules.IsCoherent` is a *different constant* with the same two fields; the
conversion is `SheafOfModules.isCoherent_iff` and nothing below needs it.

## References

* [Stacks Project, Tag 02O6](https://stacks.math.columbia.edu/tag/02O6)
* [Stacks Project, Tag 01YS](https://stacks.math.columbia.edu/tag/01YS)
* [Stacks Project, Tag 01XT](https://stacks.math.columbia.edu/tag/01XT)
* [Stacks Project, Tag 01BY](https://stacks.math.columbia.edu/tag/01BY)
* [Stacks Project, Tag 087T](https://stacks.math.columbia.edu/tag/087T)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace

namespace AlgebraicGeometry

universe u

variable (k : Type u) [Field k] {X : Scheme.{u}} (f : X ⟶ Spec (.of k))

/-! ### Finite dimensionality is closed under finite biproducts -/

/-- Modules on a scheme have biproducts of finite families: the category is abelian, hence has
finite products, and in a preadditive category a finite product is a biproduct. A theorem made a
*local* instance rather than a global one, for the reason in the implementation notes. -/
theorem hasFiniteBiproducts_modules : HasFiniteBiproducts X.Modules :=
  HasFiniteBiproducts.of_hasFiniteProducts

attribute [local instance] hasFiniteBiproducts_modules

/-! ### Transport to a closed subscheme -/

variable {Z : Scheme.{u}}

/-- **Finite dimensionality of the cohomology of every coherent module transports to a closed
subscheme.** If `i : Z ⟶ X` is a closed immersion into a locally Noetherian `X` and the
cohomology over `k` of every coherent module on `X` is finite-dimensional, then so is that of
every coherent module on `Z`, taken over the composite structure morphism `i ≫ f`.

The direct image `i_* 𝒢` is coherent by [Stacks, Tag 087T] and `Hⁿ(Z, 𝒢) ≅ Hⁿ(X, i_* 𝒢)` as
`k`-vector spaces by `cohomologyOverFieldPushforwardIsoOfIsClosedImmersion`. -/
theorem forall_finiteDimensional_cohomologyOverField_of_isClosedImmersion
    [IsLocallyNoetherian X] (i : Z ⟶ X) [IsClosedImmersion i]
    (h : ∀ G : X.Modules, SheafOfModules.IsCoherent G →
      ∀ n : ℕ, FiniteDimensional k (cohomologyOverField k f G n)) :
    ∀ G : Z.Modules, SheafOfModules.IsCoherent G →
      ∀ n : ℕ, FiniteDimensional k (cohomologyOverField k (i ≫ f) G n) := by
  intro G hG n
  have := hG
  have hpush := h ((Scheme.Modules.pushforward i).obj G)
    (isCoherent_pushforward_of_isClosedImmersion i G) n
  exact Module.Finite.equiv
    (cohomologyOverFieldPushforwardIsoOfIsClosedImmersion k i f G n).toLinearEquiv.symm

end AlgebraicGeometry

end
