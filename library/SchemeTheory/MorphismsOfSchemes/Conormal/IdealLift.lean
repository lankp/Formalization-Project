/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Conormal/IdealLift.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import SchemeTheory.MorphismsOfSchemes.Conormal.AffineSections

/-!
# Lifting an ambient ideal to the ideal sheaf, and the compatibility of open factorizations

[Stacks Project, Tag 01R3] part (2) describes the conormal sheaf of an immersion `i : Z ⟶ X` of
schemes over an affine open `V ⊆ X` on which the scheme-theoretic intersection `Z ∩ V` is
`Spec (Γ(X, V) ⧸ I)`. Every statement of that kind starts from an element `a : I` and needs a
*section of the ideal sheaf* `ℐ_i` over `V` representing it — the hypothesis `he` of the source
says exactly that the ring map `(i)^♯_V : Γ(X, V) ⟶ 𝒪_Z(i⁻¹V)` kills `I`, and the ideal sheaf is
by definition the kernel of the structure-sheaf map.

This file supplies that lift and uses it to identify the quotient map of an arbitrary open
factorization with the factorization-free one on generators, and to reduce the generator property
of part (2) to a single equation mentioning no factorization.

## Main results

* `DCAG.Immersion.app_eq_zero_of_mem` is the ring-level content of the hypothesis `he`: the
  ideal `I` lies in the kernel of `(i)^♯_V`.
* `DCAG.Immersion.isCanonicalAffineGenerators_of_apply_eq_canonical` collapses the whole
  quantification in `DCAG.Immersion.IsCanonicalAffineGenerators` to one equation over `V`:
  that `c.inv` carries `I.toCotangent a` to the image of the section of `ℐ_i` representing `a`
  under `DCAG.Immersion.canonicalConormalQuotientMap`.

## Implementation notes

The lifting lemma needs no hypothesis on `i` beyond `he` itself: `i` is not assumed to be an
immersion, let alone a closed one. Both the ring-level step and the kernel step are available for
an arbitrary morphism of schemes, and that is how they are stated.

The ring-level step is the two identities
`DCAG.Immersion.appLE_eq_ΓSpecIso_inv_comp_appTop` — which routes `(i)^♯_V` through
`Spec Γ(X, V)` — and `DCAG.Immersion.morphismRestrict_comp_isoSpec`, which turns `he` into a
factorization of `i ∣_ V` through `Spec (Γ(X, V) ⧸ I)`. Composing them exhibits `(i)^♯_V`,
followed by an isomorphism, as a map that factors through `Ideal.Quotient.mk I`, and that kills
`a`. The isomorphism is cancelled by composing with its inverse rather than by an injectivity
argument, because the two opens involved, `i ⁻¹ᵁ V` and `(i ⁻¹ᵁ V).ι ''ᵁ ⊤`, are equal but not
syntactically so.

`CategoryTheory.SheafOfModules.evaluation` has no `PreservesZeroMorphisms` instance in Mathlib,
although it has `PreservesFiniteLimits`; without the former, `CategoryTheory.Limits.kernel` of
the evaluated map cannot even be formed. The instance is recorded below; evaluation does not
change the maps on sections, so it is `rfl`.

The sectionwise injectivity is deliberately *not* obtained from
`CategoryTheory.Functor.PreservesMonomorphisms` of the evaluation functor: in this import closure
the instance search for that class resolves through a declaration that is not axiom-clean, as
recorded at `DCAG.Ch19.Sec8.Tag01DS`. Factoring the evaluated inclusion as
`CategoryTheory.Limits.PreservesKernel.iso` followed by
`CategoryTheory.Limits.kernel.ι` of the evaluated map, and using
`CategoryTheory.ModuleCat.mono_iff_injective` on the latter, avoids it.

The generator identification is then assembled from three facts in the library and nothing else: the
lift `y` of `a` to `ℐ_i(V)`, the comparison `DCAG.Immersion.idealSheafComparison` whose
composite with the ideal-sheaf inclusion is plain restriction of sections
(`DCAG.Immersion.idealSheafComparison_comp_ι`), and
`DCAG.Immersion.conormalQuotientMap_apply_idealSheafComparison`, which says each
factorization's quotient map is the factorization-free
`DCAG.Immersion.canonicalConormalQuotientMap` read through that comparison. Sectionwise
injectivity of the ideal-sheaf inclusion identifies the given `x` with the restriction of the
comparison of `y`, which is the only step where the hypothesis relating `x` to `a` is used. No
affine computation enters: the affine open `V` and the hypothesis `he` are used *only* to produce
`y`.

## References

* [Stacks Project, Tag 01R3](https://stacks.math.columbia.edu/tag/01R3)
* [Stacks Project, Tag 01R2](https://stacks.math.columbia.edu/tag/01R2)
* [Stacks Project, Tag 01C2](https://stacks.math.columbia.edu/tag/01C2)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open RingedSpaceModuleAdjunction 
open AlgebraicGeometry AlgebraicGeometry.RingedSpace
open DCAG.ClosedImmersion.AffineConormal DCAG.ClosedImmersion.IdealSheafAffine

universe v u

namespace CategoryTheory.SheafOfModules

/-- **Evaluating a sheaf of modules on a fixed object preserves zero morphisms.** Evaluation does
not change the maps on sections, only forgets all but one of them, so the zero morphism goes to
the zero morphism by definition.

Mathlib has `CategoryTheory.SheafOfModules.evaluationPreservesFiniteLimits` but not this, and
without it `CategoryTheory.Limits.kernel` of an evaluated morphism cannot be formed, so none of
the preservation statements can be used. -/
instance evaluation_preservesZeroMorphisms {C : Type*} [Category C] {J : GrothendieckTopology C}
    (R : Sheaf J RingCat.{u}) (W : Cᵒᵖ) :
    (SheafOfModules.evaluation.{v} R W).PreservesZeroMorphisms where
  map_zero _ _ := rfl

end CategoryTheory.SheafOfModules

end
