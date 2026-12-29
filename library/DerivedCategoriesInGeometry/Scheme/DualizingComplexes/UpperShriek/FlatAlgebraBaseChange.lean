/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/Dualizing/UpperShriek/FlatAlgebraBaseChange.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DualizingComplexes.UpperShriek.TorIndependentBaseChange
public import Preliminaries.MoreOnAlgebra.Flat
public import Preliminaries.MoreOnAlgebra.PerfectPresentation
public import Preliminaries.MoreOnAlgebra.Tor.Independence
public import Preliminaries.MoreOnAlgebra.Tor.Presentation
public import Preliminaries.MoreOnAlgebra.TorAmplitude.CanonicalCertificate
public import Preliminaries.Tags.StacksAttribute

/-!
# Base change for the upper shriek of a flat finite-type homomorphism

Let `R → R'` be an arbitrary homomorphism, let `φ : R → A` be flat and of finite type and let
`φ' : R' → A' = R' ⊗_R A` be obtained from `φ` by base change. Flatness of `φ` makes `A` and `R'`
Tor independent over `R`, so the Tor-independent base-change map of [stacks 0BZR] gives the map
of [stacks 0BZS]: `φ^!(K) ⊗_A^L A' ⟶ (φ')^!(K ⊗_R^L R')`, natural in `K` in `D(R)`. Over a
Noetherian base `A` is a perfect module over the polynomial algebra of every presentation of
`φ`, and this map is an isomorphism, given the projection-formula compatibility of
[stacks 0E2A].

## Main results

* `RingTheory.TorIndependence.torIndependent_of_flat_left` — a flat `R`-algebra is Tor
  independent over `R` from every `R`-algebra.
* `Dualizing.PolynomialPresentation.isPerfectModule_of_flat` — for `R` Noetherian and `φ` flat,
  `A` is a perfect module over the polynomial algebra of the presentation.

## References

* [Stacks Project, Tag 0BZS](https://stacks.math.columbia.edu/tag/0BZS)
* [Stacks Project, Tag 0BZR](https://stacks.math.columbia.edu/tag/0BZR)
* [Stacks Project, Tag 0BZP](https://stacks.math.columbia.edu/tag/0BZP)
* [Stacks Project, Tag 0E2A](https://stacks.math.columbia.edu/tag/0E2A)
* [Stacks Project, Tag 067J](https://stacks.math.columbia.edu/tag/067J)
* [Stacks Project, Tag 068Y](https://stacks.math.columbia.edu/tag/068Y)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits
open scoped TensorProduct
open CochainComplex.DerivedExtensionScalars

attribute [local instance] HasDerivedCategory.standard

universe u v

namespace RingTheory.TorIndependence

/-- A flat `R`-algebra `A` is Tor independent over `R` from every `R`-algebra `S`. -/
@[sga "6 VIII 1.4" "partial", sga "7 VIII 1.2" "special case"]
theorem torIndependent_of_flat_left {R A S : Type u} [CommRing R] [CommRing A] [CommRing S]
    [Algebra R A] [Algebra R S] [Module.Flat R A] :
    TorIndependent R A S := by
  rw [torIndependent_iff_isZero_tor]
  intro i hi
  obtain ⟨k, rfl⟩ : ∃ k, i = k + 1 := ⟨i - 1, by omega⟩
  exact isZero_Tor_succ_of_flat (ModuleCat.of R A) (ModuleCat.of R S) k

end RingTheory.TorIndependence

namespace Dualizing

variable {R A R' : Type u} [CommRing R] [CommRing A] [CommRing R']
  [Algebra R A] [Algebra R R']

/-- For a flat `φ : R → A` of finite type over a Noetherian ring `R`, the target is a perfect
module over the polynomial algebra `P` of every polynomial presentation of `φ`. -/
theorem PolynomialPresentation.isPerfectModule_of_flat [IsNoetherianRing R]
    (p : PolynomialPresentation (algebraMap R A)) (hflat : (algebraMap R A).Flat) :
    letI : Module p.Poly A := Module.compHom A p.toRingHom
    DCAG.Perfect.IsPerfectModule (R := p.Poly) A := by
  let : Module.Flat R A := RingHom.flat_algebraMap_iff.mp hflat
  let : Algebra.FiniteType R A := RingHom.finiteType_algebraMap.mp p.finiteType
  let : Algebra.FinitePresentation R A :=
    Algebra.FinitePresentation.of_finiteType.mp inferInstance
  have := Algebra.Perfect.of_flat_of_finitePresentation R A
  let : Module p.Poly A := Module.compHom A p.toRingHom
  exact (DCAG.Perfect.isPerfectModule_iff_exists_finite_projective_resolution A).mpr
    (Algebra.Perfect.exists_finite_projective_resolution
      (AlgHom.mk p.toRingHom fun r ↦ congrArg (· r) p.commutes) p.surjective)

end Dualizing

end
