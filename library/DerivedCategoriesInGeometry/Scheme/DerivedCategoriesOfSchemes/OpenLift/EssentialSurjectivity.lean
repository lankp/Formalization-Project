/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/DerivedQCoh/OpenLift/EssentialSurjectivity.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.OpenLift.RestrictPushforward
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.QuasiCoherentDirectImage
public import Mathlib.AlgebraicGeometry.Morphisms.QuasiCompact
public import Preliminaries.Tags.StacksAttribute

/-!
# Lifting quasi-coherent derived objects along a quasi-compact open immersion

Let `X` be a scheme and `j : U ⟶ X` a quasi-compact open immersion. Restriction from `X` to `U`
is essentially surjective on the derived categories with quasi-coherent cohomology: every object
of `D_QCoh(𝒪_U)` is the restriction of an object of `D_QCoh(𝒪_X)`. The same holds on
bounded-below objects, and — when `X` is quasi-compact — on bounded-above and on bounded
objects.

The lift is always the derived direct image `Rj_* E`. It has quasi-coherent cohomology because
`j` is quasi-compact and quasi-separated, and restricting it along `j` recovers `E`. What the
four statements differ in is the boundedness that has to be transported: `Rj_*` preserves a
lower cohomological bound unconditionally, while an upper bound is preserved only up to the
cohomological dimension of `j`, which is finite when `X` is quasi-compact.

## Main results

* `AlgebraicGeometry.exists_quasicoherentDerived_lift`: the unbounded lift.

## Implementation notes

Essential surjectivity of a functor at an object is the existence of a preimage together with an
isomorphism, which is what the four statements assert; the restriction is written as the derived
pullback `Lj^*` along the open immersion, which is the canonical form of restriction on derived
categories.

Quasi-compactness of `X` enters the last two statements and only those: it is the hypothesis of
the bound on the cohomological dimension of `j`, and the first two statements hold for an
arbitrary scheme `X`.

## References

* [Stacks Project, Tag 08ED](https://stacks.math.columbia.edu/tag/08ED)
* [Stacks Project, Tag 08D5](https://stacks.math.columbia.edu/tag/08D5)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits
open RingedSpaceModuleAdjunction
open DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces (derivedPullback derivedPushforward
  derivedPushforwardUnit)

universe u

attribute [local instance 10000] HasDerivedCategory.standard

namespace AlgebraicGeometry

section

variable {U X : Scheme.{u}} (j : U ⟶ X) [IsOpenImmersion j] [QuasiCompact j]

/-- The derived direct image of an object of `D_QCoh(𝒪_U)` along a quasi-compact open immersion,
as an object of `D_QCoh(𝒪_X)`. -/
private def pushforwardLift (E : QuasicoherentDerivedCategory U) :
    QuasicoherentDerivedCategory X :=
  ⟨(derivedPushforward j.toLRSHom.toShHom).obj E.obj,
    isQuasicoherent_derivedPushforward j E⟩

/-- **Stacks Project, Tag 08ED.** Every quasi-coherent derived object on a quasi-compact open
subscheme extends to a quasi-coherent derived object on the ambient scheme: the functor
`D_QCoh(𝒪_X) ⟶ D_QCoh(𝒪_U)` given by restriction is essentially surjective. -/
@[stacks 08ED "unbounded derived category"]
theorem exists_quasicoherentDerived_lift (E : QuasicoherentDerivedCategory U) :
    ∃ F : QuasicoherentDerivedCategory X,
      Nonempty ((derivedPullback j.toLRSHom.toShHom).obj F.obj ≅ E.obj) :=
  ⟨pushforwardLift j E, ⟨openDerivedPushforwardRestrictionIso j E.obj⟩⟩

end

end AlgebraicGeometry

end
