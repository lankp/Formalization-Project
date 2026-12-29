/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/Dualizing/TrivialDualityBundlePerfect.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DualizingComplexes.TrivialDualityBundleConjugation
public import DerivedCategoriesInGeometry.Scheme.DualizingComplexes.TrivialDualityInvertibleKernel

/-!
# Stacks 0BZE in the derived change-of-rings shape

`Dualizing.exists_derivedHom_iso_derivedTensor` proves Stacks 0BZE for a map `R → A` making `A`
a perfect `R`-module, in the shape the source's proof produces: derived coextension of scalars is
derived tensoring with a *differential graded* `(R, A)`-bimodule, the two derived categories being
read through `DifferentialGradedModule.degreeZeroDerivedEquivalence`. This file states it in the
derived change-of-rings shape of Stacks 06Y6 instead:
`CochainComplex.DerivedTensor.canonicalDerivedTensorChangeOfRings`.

This file converts the one shape into the other. The conversion is
`Dualizing.nonempty_derivedTensorBimoduleFunctor_iso_canonical`, which identifies the derived
tensor product with a differential graded bimodule over the base ring with the derived
change-of-rings tensor product with its complex of homogeneous components, together with
Stacks 0BYK in bundle form, `Dualizing.InvertibleKernel.derivedTensorIsoOfDerivedIso`, which
replaces the tensor factor by any complex with the same class in `D(A)`. The class of the factor
is pinned by the second conjunct of `Dualizing.exists_derivedHom_iso_derivedTensor`: it is the
value `RHom_R(A, R)` of the functor at the free module of rank one.

## Main results

* `Dualizing.nonempty_derivedHom_iso_canonicalDerivedTensor_of_perfect` — **Stacks 0BZE in the
  derived change-of-rings shape of Tag 06Y6**, at any chosen complex representing
  `RHom_R(A, R)`, for a map making `A` a perfect `R`-module. Nothing is assumed beyond that
  perfectness.

## Implementation notes

The statement is phrased for a bare ring homomorphism `f : R →+* A` with `letI := f.toAlgebra`,
which is the algebra structure `CochainComplex.extendScalarsLarge` builds and therefore the one
`Dualizing.nonempty_derivedTensorBimoduleFunctor_iso_canonical` is stated at. The module universe
is the ring universe, the generality of the differential graded chapter (Tag 09JJ).

## References

* [Stacks Project, Tag 0BZE](https://stacks.math.columbia.edu/tag/0BZE)
* [Stacks Project, Tag 06Y6](https://stacks.math.columbia.edu/tag/06Y6)
* [Stacks Project, Tag 0BYK](https://stacks.math.columbia.edu/tag/0BYK)
-/

@[expose] public noncomputable section

open CategoryTheory CochainComplex CochainComplex.DerivedTensor
open DifferentialGraded DifferentialGradedModule

attribute [local instance 10000] HasDerivedCategory.standard

universe u

namespace Dualizing

variable {R A : Type u} [CommRing R] [CommRing A]

/-- **Stacks 0BZE in the derived change-of-rings shape of Tag 06Y6.** Let `f : R → A` make `A` a
perfect `R`-module and let `L` be a complex of `A`-modules whose class in `D(A)` is the value
`RHom_R(A, R)` of derived coextension of scalars at the free module of rank one. Then
`RHom_R(A, -) : D(R) ⥤ D(A)` is the canonical derived change-of-rings tensor product of
Stacks 06Y6 with `L`.

This is `Dualizing.exists_derivedHom_iso_derivedTensor` — Stacks 0BZE through a Tate resolution —
carried across `Dualizing.nonempty_derivedTensorBimoduleFunctor_iso_canonical` and then across
Stacks 0BYK to the chosen representative `L`. No hypothesis beyond the perfectness that
Stacks 0BZE itself assumes. -/
@[stacks 0BZE "in the derived change-of-rings shape of Tag 06Y6, at module universe equal to the \
ring universe, with no carried hypothesis"]
theorem nonempty_derivedHom_iso_canonicalDerivedTensor_of_perfect (f : R →+* A)
    (hperf : letI := f.toAlgebra
      DCAG.Perfect.IsPerfectModule.{u, u, u + 1} (R := R) A)
    (L : CochainComplex (ModuleCat.{u} A) ℤ)
    (hL : Nonempty (DerivedCategory.Q.obj L ≅
      (Dualizing.derivedHom.{u, u} f).obj
        ((DerivedCategory.singleFunctor (ModuleCat.{u} R) 0).obj (ModuleCat.of R R)))) :
    letI := f.toAlgebra
    Nonempty (Dualizing.derivedHom.{u, u} f ≅
      (canonicalDerivedTensorChangeOfRings.{u, u, u} f L).F) := by
  let := f.toAlgebra
  obtain ⟨M, ⟨eFun⟩, ⟨eClass⟩⟩ := exists_derivedHom_iso_derivedTensor hperf
  obtain ⟨eCanon⟩ := nonempty_derivedTensorBimoduleFunctor_iso_canonical f M
  obtain ⟨eL⟩ := hL
  exact ⟨eFun ≪≫ eCanon ≪≫ InvertibleKernel.derivedTensorIsoOfDerivedIso f
    (((degreeZeroDerivedComponentIso (R := R) (A := A)).app M.rightModule).symm ≪≫
      eClass.symm ≪≫ eL.symm) _ _⟩

/-! ### The same isomorphism, built rather than shown to exist

`Dualizing.exists_derivedHom_iso_derivedTensor` quantifies the differential graded bimodule
existentially, but its witness is a construction: the Tate resolution of
`DividedPowers.TateResolution.exists_tateResolution` along the tautological presentation
`R[X_a : a ∈ A] ↠ A`. Naming that resolution turns the whole route into data. -/

end Dualizing

end
