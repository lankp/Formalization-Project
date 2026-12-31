/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Duality/IdentityKernelNaturalPullback.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.RegularCoherentPerfect
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfVarieties.FourierMukai.ClosedImmersionKernel
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.IdentityKernelReduction
public import SchemeTheory.LimitsOfSchemes.DerivedPullbackSingleNaturality
public import SchemeTheory.Varieties.Smooth.Regular
import Preliminaries.Tags.EgaSgaAttribute

/-!
# The identity kernel gives a *natural* isomorphism `g^* ≅ 𝟭` on coherent modules

Let `X` be smooth and proper over a field `k`, let `K` be an object of `D(𝒪_{X ×_k X})` whose
Fourier-Mukai functor induces on `D_perf(𝒪_X)` an endofunctor isomorphic to the identity, and let
`s : X ⟶ X ×_k X` be a section of the second projection with `K ≅ Rs_*𝒪_X`.  Writing
`g = pr_1 ∘ s`, this file produces an isomorphism of *functors*

`g^* ≅ 𝟭` on the coherent `𝒪_X`-modules.

## Why naturality

`DCAG.Duality.base_eq_self_of_forall_iso_derivedPullback_single` already extracts from the same
hypotheses an isomorphism `g^*ℱ ≅ ℱ` for each coherent `ℱ`, and concludes that `g` fixes every
point of `X`.  It cannot conclude `g = 𝟙 X`, and not for want of effort: a family of
isomorphisms given one module at a time is genuinely too weak.  Over `Spec 𝔽_4`, viewed as a
smooth proper scheme over `𝔽_2`, the Frobenius `σ` is a self-map inducing the identity of the
space, and the Frobenius twist `σ^*M` of any `𝔽_4`-module is abstractly isomorphic to `M`; so the
pointwise hypothesis holds for a `g` that is not the identity.  What fails for Frobenius is
*naturality*: an isomorphism `η : σ^*(-) ≅ 𝟭` would make the square at the endomorphism
"multiplication by `c`" of `𝔽_4` commute, and that square reads `u·σ(c) = c·u` for a unit `u`,
forcing `σ(c) = c`.

So the natural isomorphism is the extra input the last step of the proof of [Stacks, Tag 0G0E]
needs, and it is what this file supplies.  It is manufactured, not assumed: the isomorphism of
functors is already present in the hypothesis `DCAG.Duality.RepresentsIdentityOnPerfect`, and
the chain that the pointwise argument ran through discards it.  Keeping it costs exactly the
naturality of the top-degree comparison `H^0(Lg^*(ℱ[0])) ≅ g^*ℱ`, which is
`DCAG.AlgebraicGeometry.TopDegreeBaseChange.homologyDerivedPullbackSingleNatIso`.

## Main definitions

* `DCAG.Duality.coherentObjects` — the coherent modules on a scheme, as an object property.

## Implementation notes

*The descent to modules.*  The natural isomorphism on perfect objects is restricted along
`singleCoherentToPerfect` and then pushed through `H^0`.  Two identifications make that a chain
of whiskerings and nothing more: `ObjectProperty.liftCompιIso`, which is the (reflexive)
factorization `P.lift F h ⋙ P.ι ≅ F`, and
`DerivedCategory.singleFunctorCompHomologyFunctorIso`, which is `H^0 ∘ (-)[0] ≅ 𝟭`.  The
reassociations are definitional, `CategoryTheory.Functor.comp` being associative on the nose, so
no associator appears.

*Why the conclusion is `Nonempty`.*  The hypothesis `DCAG.Duality.RepresentsIdentityOnPerfect`
is itself an existence statement wrapping the isomorphism of functors in `Nonempty`, as Tag 0FYQ
does; the conclusion is read the same way.

## References

* [Stacks Project, Tag 0G0E](https://stacks.math.columbia.edu/tag/0G0E)
* [Stacks Project, Tag 0FYQ](https://stacks.math.columbia.edu/tag/0FYQ)
* [Stacks Project, Tag 0FYV](https://stacks.math.columbia.edu/tag/0FYV)
* [Stacks Project, Tag 0EX3](https://stacks.math.columbia.edu/tag/0EX3)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open RingedSpaceModuleAdjunction
open DCAG.DerivedTensor.RingedSite
open DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces

universe u

namespace DCAG.Duality

attribute [local instance 100000] HasDerivedCategory.standard

/-- The coherent modules on a scheme, as an object property. -/
def coherentObjects (X : Scheme.{u}) : ObjectProperty X.Modules := fun F => F.IsCoherent

end DCAG.Duality

end
