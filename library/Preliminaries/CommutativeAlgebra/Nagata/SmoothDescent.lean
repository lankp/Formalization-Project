/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/Nagata/SmoothDescent.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.Topology.Sober.Defs
public import Preliminaries.CommutativeAlgebra.Nagata.FiniteType
public import Preliminaries.CommutativeAlgebra.Nagata.IntegralClosure
public import Preliminaries.CommutativeAlgebra.Smooth.Reduced

/-!
# Descent of the Nagata condition along smooth surjective maps

## Main results

* `IsNagataRing.of_smooth_of_comap_surjective`: let `R → S` be smooth and surjective on spectra. If
  `S` is a Nagata ring, then so is `R`.

## References

* [StacksProject 0354](https://stacks.math.columbia.edu/tag/0354)
* [StacksProject 0351](https://stacks.math.columbia.edu/tag/0351)
* [StacksProject 0334](https://stacks.math.columbia.edu/tag/0334)
* [StacksProject 033B](https://stacks.math.columbia.edu/tag/033B)
* [StacksProject 033E](https://stacks.math.columbia.edu/tag/033E)
* [StacksProject 0C21](https://stacks.math.columbia.edu/tag/0C21)
* [StacksProject 03GH](https://stacks.math.columbia.edu/tag/03GH)
-/

@[expose] public section

universe u

namespace DCAG.Nagata.SmoothDescent

open TensorProduct

attribute [local instance] Algebra.TensorProduct.rightAlgebra

/-- A reduced Nagata ring is N-1. -/
private theorem isN1_of_isNagataRing (B : Type u) [CommRing B] [IsReduced B]
    (hB : IsNagataRing B) : IsN1 B := by
  have : IsNoetherianRing B := hB.1
  exact IsIntegralClosure.finite_of_essFiniteType_of_isReduced (S := FractionRing B)
    (A := ↥(integralClosure B (FractionRing B))) hB.2

/-- `Algebra.TensorProduct.comm` as an `S`-algebra equivalence, for the right `S`-algebra
structure on `A ⊗[R] S`. -/
private noncomputable def tensorRightComm (R S A : Type u) [CommRing R] [CommRing S] [CommRing A]
    [Algebra R S] [Algebra R A] : (A ⊗[R] S) ≃ₐ[S] (S ⊗[R] A) :=
  { Algebra.TensorProduct.comm R A S with
    commutes' := fun s ↦ by
      change (Algebra.TensorProduct.comm R A S) (1 ⊗ₜ s) = s ⊗ₜ 1
      simp }

/-- Let `S` be a Nagata ring, smooth and faithfully flat over a Noetherian ring `R`. Then every
domain of finite type over `R` is N-1. -/
private theorem isN1_of_smooth_of_isNagataRing {R S : Type u} [CommRing R] [CommRing S]
    [Algebra R S] [IsNoetherianRing R] [Algebra.Smooth R S] [Module.FaithfullyFlat R S]
    (hS : IsNagataRing S)
    (A : Type u) [CommRing A] [IsDomain A] [Algebra R A] [Algebra.FiniteType R A] : IsN1 A := by
  have hfin : Algebra.FiniteType S (A ⊗[R] S) :=
    Algebra.FiniteType.equiv (inferInstanceAs (Algebra.FiniteType S (S ⊗[R] A)))
      (tensorRightComm R S A).symm
  have hnag : ∀ (T : Type u) [CommRing T] [Algebra S T] [Algebra.FiniteType S T], IsNagataRing T :=
    (isNagataRing_tfae.out 1 2).mp hS
  have hB : IsNagataRing (A ⊗[R] S) := hnag (A ⊗[R] S)
  have : IsNoetherianRing (A ⊗[R] S) := hB.1
  have : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing R A
  have : IsReduced (A ⊗[R] S) := Algebra.isReduced_of_smooth A (A ⊗[R] S)
  exact IsN1.of_faithfullyFlat A (A ⊗[R] S) (isN1_of_isNagataRing _ hB)

/-- Let `R → S` be a smooth ring map that is surjective on spectra. If `S` is a Nagata ring, then so
is `R`. -/
@[stacks 0354]
theorem _root_.IsNagataRing.of_smooth_of_comap_surjective {R S : Type u} [CommRing R]
    [CommRing S] [Algebra R S] [Algebra.Smooth R S]
    (hsurj : Function.Surjective (PrimeSpectrum.comap (algebraMap R S)))
    (hS : IsNagataRing S) : IsNagataRing R := by
  have : Module.FaithfullyFlat R S := Module.FaithfullyFlat.of_comap_surjective hsurj
  have : IsNoetherianRing S := hS.1
  have hnoeth : IsNoetherianRing R :=
    Submodule.IsNoetherian.of_isNoetherian_tensorProduct_of_faithfullyFlat (A := S)
      (isNoetherian_of_linearEquiv (Algebra.TensorProduct.rid R S S).symm.toLinearEquiv)
  exact ⟨hnoeth, fun p _ ↦ (isUniversallyJapaneseRing_of_forall_isN1 R fun C _ _ _ _ ↦
    isN1_of_smooth_of_isNagataRing (R := R) hS C).japanese (R ⧸ p)⟩

end DCAG.Nagata.SmoothDescent
