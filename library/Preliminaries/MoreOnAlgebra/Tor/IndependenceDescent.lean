/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Homology/Tor/IndependenceDescent.lean
StacksFrontier/Homology/Tor/IndependenceEvaluation.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Preliminaries.CommutativeAlgebra.Flat.TensorProductFlatLifts
public import Preliminaries.MoreOnAlgebra.Tor.Independence

/-!
# Descent of the vanishing of Tor along flat homomorphisms

Let `R₀ → R'`, `A₀ ⊗[R₀] R' → A'` and `C₀ ⊗[R₀] R' → C'` be flat, and let `A'` and `C'` be Tor
independent over `R'`. The base change of `Torᵢ(A₀, C₀)` to `A' ⊗[R'] C'` is `Torᵢ(A', C') = 0`. So
the localization of `Torᵢ(A₀, C₀)` is zero at every prime that is the inverse image of a prime of
`A' ⊗[R'] C'`, by faithfully flat descent.

## Main results

* `RingTheory.TorIndependence.subsingleton_localizedModule_torObj_of_flat_lifts`: the statement for
  an inverse image of a prime.
* `RingTheory.TorIndependence.subsingleton_localizedModule_torObj_of_eval`: the statement for the
  kernel of a homomorphism to a field.

## References

* [Stacks Project, Tag 08HW](https://stacks.math.columbia.edu/tag/08HW)
* [Stacks Project, Tag 08HX](https://stacks.math.columbia.edu/tag/08HX)
* [Stacks Project, Tag 08IQ](https://stacks.math.columbia.edu/tag/08IQ)
-/

@[expose] public noncomputable section

open CategoryTheory

open scoped TensorProduct

universe u

/-- Let `e : T ≃+* T'` be an isomorphism of `R₀`-algebras compatible with homomorphisms to `C'`. If
`C₀ ⊗[R₀] T' → C'` is flat, then also `C₀ ⊗[R₀] T → C'`. -/
theorem RingHom.Flat.tensorProduct_lift_congr_base {R₀ C₀ T T' C' : Type u}
    [CommRing R₀] [CommRing C₀] [CommRing T] [CommRing T'] [CommRing C']
    [Algebra R₀ C₀] [Algebra R₀ T] [Algebra R₀ T'] [Algebra R₀ C']
    [Algebra C₀ C'] [Algebra T C'] [Algebra T' C'] [IsScalarTower R₀ C₀ C']
    [IsScalarTower R₀ T C'] [IsScalarTower R₀ T' C']
    (e : T ≃+* T') (he : ∀ r : R₀, e (algebraMap R₀ T r) = algebraMap R₀ T' r)
    (he' : ∀ t : T, algebraMap T' C' (e t) = algebraMap T C' t)
    (hflat : RingHom.Flat (Algebra.TensorProduct.lift
      (IsScalarTower.toAlgHom R₀ C₀ C') (IsScalarTower.toAlgHom R₀ T' C')
      fun _ _ ↦ Commute.all _ _).toRingHom) :
    RingHom.Flat (Algebra.TensorProduct.lift
      (IsScalarTower.toAlgHom R₀ C₀ C') (IsScalarTower.toAlgHom R₀ T C')
      fun _ _ ↦ Commute.all _ _).toRingHom := by
  let eAlg : T ≃ₐ[R₀] T' := { e with commutes' := he }
  let c : (C₀ ⊗[R₀] T) ≃ₐ[R₀] (C₀ ⊗[R₀] T') :=
    Algebra.TensorProduct.congr (AlgEquiv.refl : C₀ ≃ₐ[R₀] C₀) eAlg
  have hcomp : Algebra.TensorProduct.lift (IsScalarTower.toAlgHom R₀ C₀ C')
        (IsScalarTower.toAlgHom R₀ T C') (fun _ _ ↦ Commute.all _ _) =
      (Algebra.TensorProduct.lift (IsScalarTower.toAlgHom R₀ C₀ C')
        (IsScalarTower.toAlgHom R₀ T' C') fun _ _ ↦ Commute.all _ _).comp c.toAlgHom :=
    Algebra.TensorProduct.ext' fun a t ↦ by simp [c, eAlg, he']
  rw [hcomp]
  exact (RingHom.Flat.of_bijective c.bijective).comp hflat

namespace RingTheory.TorIndependence

/-- Let `T → C` be flat, `M` a `T`-module with `C ⊗[T] M = 0`, and `s` the inverse image of a prime
`p` of `C`. Then `M_s = 0`, since `T_s → C_p` is faithfully flat. -/
theorem subsingleton_localizedModule_of_subsingleton_tensorProduct
    {T C M : Type u} [CommRing T] [CommRing C] [Algebra T C]
    [AddCommGroup M] [Module T M]
    (hflat : Module.Flat T C)
    (s : Ideal T) [s.IsPrime] (p : Ideal C) [p.IsPrime]
    (hsp : s = p.comap (algebraMap T C))
    (hsub : Subsingleton (C ⊗[T] M)) :
    Subsingleton (LocalizedModule s.primeCompl M) := by
  let : Algebra (Localization.AtPrime s) (Localization.AtPrime p) :=
    (Localization.localRingHom s p (algebraMap T C) hsp).toAlgebra
  have : IsScalarTower T (Localization.AtPrime s) (Localization.AtPrime p) :=
    IsScalarTower.of_algebraMap_eq fun t ↦
      (Localization.localRingHom_to_map s p (algebraMap T C) hsp t).symm
  have hflatloc : Module.Flat (Localization.AtPrime s) (Localization.AtPrime p) :=
    RingHom.Flat.localRingHom (RingHom.flat_algebraMap_iff.mpr hflat) p s hsp
  have : IsLocalHom
      (algebraMap (Localization.AtPrime s) (Localization.AtPrime p)) :=
    Localization.isLocalHom_localRingHom s p (algebraMap T C) hsp
  have : Module.FaithfullyFlat (Localization.AtPrime s) (Localization.AtPrime p) :=
    Module.FaithfullyFlat.of_flat_of_isLocalHom
  have : Subsingleton (Localization.AtPrime p ⊗[T] M) :=
    TensorProduct.subsingleton_of_algHom (IsScalarTower.toAlgHom T C (Localization.AtPrime p))
  have : Subsingleton
      (Localization.AtPrime p ⊗[Localization.AtPrime s] LocalizedModule s.primeCompl M) :=
    ((TensorProduct.congr (.refl (Localization.AtPrime s) _)
      (LocalizedModule.equivTensorProduct s.primeCompl M)).trans
        (TensorProduct.AlgebraTensorModule.cancelBaseChange T (Localization.AtPrime s)
          (Localization.AtPrime s) (Localization.AtPrime p) M)).injective.subsingleton
  exact Module.FaithfullyFlat.lTensor_reflects_triviality (Localization.AtPrime s)
    (Localization.AtPrime p) (LocalizedModule s.primeCompl M)

/-- Let `R₀ → R'`, `A₀ ⊗[R₀] R' → A'` and `C₀ ⊗[R₀] R' → C'` be flat, and let `A'` and `C'` be Tor
independent over `R'`. Then the localization of `Torᵢ(A₀, C₀)` over `R₀` is zero for `i > 0` at
every prime of `A₀ ⊗[R₀] C₀` that is the inverse image of a prime of `A' ⊗[R'] C'`. -/
theorem subsingleton_localizedModule_torObj_of_flat_lifts
    (R₀ A₀ C₀ R' A' C' : Type u)
    [CommRing R₀] [CommRing A₀] [CommRing C₀] [CommRing R'] [CommRing A'] [CommRing C']
    [Algebra R₀ A₀] [Algebra R₀ C₀] [Algebra R₀ R'] [Algebra R₀ A'] [Algebra R₀ C']
    [Algebra R' A'] [Algebra R' C'] [IsScalarTower R₀ R' A'] [IsScalarTower R₀ R' C']
    (fA : A₀ →ₐ[R₀] A') (fC : C₀ →ₐ[R₀] C')
    (hR' : RingHom.Flat (algebraMap R₀ R'))
    (hA : RingHom.Flat (Algebra.TensorProduct.lift fA
      (IsScalarTower.toAlgHom R₀ R' A') fun _ _ ↦ Commute.all _ _).toRingHom)
    (hC : RingHom.Flat (Algebra.TensorProduct.lift fC
      (IsScalarTower.toAlgHom R₀ R' C') fun _ _ ↦ Commute.all _ _).toRingHom)
    (hTor : TorIndependent R' A' C')
    (s : Ideal (A₀ ⊗[R₀] C₀)) [s.IsPrime]
    (p : Ideal (A' ⊗[R'] C')) [p.IsPrime]
    (hsp : s = p.comap (TorChangeOfRings.tensorProductMap R₀ R' A₀ C₀ A' C' fA fC))
    (i : ℕ) (hi : 0 < i) :
    letI := TorChangeOfRings.moduleStructure R₀ A₀ C₀ i
    Subsingleton (LocalizedModule s.primeCompl (TorChangeOfRings.torObj R₀ i A₀ C₀)) := by
  let := TorChangeOfRings.moduleStructure R₀ A₀ C₀ i
  let := TorChangeOfRings.moduleStructure R' A' C' i
  set e := TorChangeOfRings.extensionMap R₀ R' A₀ C₀ A' C' i fA fC
  have he : IsIso e :=
    TorChangeOfRings.isIso_extensionMap_of_flat R₀ R' A₀ C₀ A' C' fA fC hR' hA
      (RingHom.Flat.tensorProduct_lift_swap fC _ hC) i
  have : Subsingleton (TorChangeOfRings.torObj R' i A' C') :=
    (torIndependent_iff_subsingleton_tor R' A' C').mp hTor i hi
  let : Algebra (A₀ ⊗[R₀] C₀) (A' ⊗[R'] C') :=
    (TorChangeOfRings.tensorProductMap R₀ R' A₀ C₀ A' C' fA fC).toAlgebra
  have hsub : Subsingleton
      ((A' ⊗[R'] C') ⊗[A₀ ⊗[R₀] C₀] TorChangeOfRings.torObj R₀ i A₀ C₀) :=
    ((ModuleCat.mono_iff_injective e).mp inferInstance).subsingleton
  have hflat : Module.Flat (A₀ ⊗[R₀] C₀) (A' ⊗[R'] C') :=
    RingHom.flat_algebraMap_iff.mp
      (RingHom.Flat.tensorProduct_of_flat_lifts fA fC hR' hA hC
        (TorChangeOfRings.tensorProductMap R₀ R' A₀ C₀ A' C' fA fC) fun a c ↦ by
          change (fA a ⊗ₜ[R'] (1 : C')) * ((1 : A') ⊗ₜ[R'] fC c) = _
          simp)
  exact subsingleton_localizedModule_of_subsingleton_tensorProduct hflat s p hsp hsub

/-- Let `R₀ → R'`, `A₀ ⊗[R₀] R' → A'` and `C₀ ⊗[R₀] R' → C'` be flat, and let `A'` and `C'` be Tor
independent over `R'`. Let `ε : A₀ ⊗[R₀] C₀ → Ω` be a homomorphism to a field that is given by
homomorphisms of `R'`-algebras `A' → Ω` and `C' → Ω`. Then the localization of `Torᵢ(A₀, C₀)` over
`R₀` at the kernel of `ε` is zero for `i > 0`. -/
theorem subsingleton_localizedModule_torObj_of_eval
    (R₀ A₀ C₀ R' A' C' : Type u) {Ω : Type u}
    [CommRing R₀] [CommRing A₀] [CommRing C₀] [CommRing R'] [CommRing A'] [CommRing C']
    [Field Ω]
    [Algebra R₀ A₀] [Algebra R₀ C₀] [Algebra R₀ R'] [Algebra R₀ A'] [Algebra R₀ C']
    [Algebra R' A'] [Algebra R' C'] [Algebra A₀ A'] [Algebra C₀ C']
    [IsScalarTower R₀ A₀ A'] [IsScalarTower R₀ C₀ C'] [IsScalarTower R₀ R' A']
    [IsScalarTower R₀ R' C'] [Algebra R' Ω]
    (hR' : RingHom.Flat (algebraMap R₀ R'))
    (hA : RingHom.Flat (Algebra.TensorProduct.lift (IsScalarTower.toAlgHom R₀ A₀ A')
      (IsScalarTower.toAlgHom R₀ R' A') fun _ _ ↦ Commute.all _ _).toRingHom)
    (hC : RingHom.Flat (Algebra.TensorProduct.lift (IsScalarTower.toAlgHom R₀ C₀ C')
      (IsScalarTower.toAlgHom R₀ R' C') fun _ _ ↦ Commute.all _ _).toRingHom)
    (hTor : TorIndependent R' A' C')
    (ε : A₀ ⊗[R₀] C₀ →+* Ω) [(RingHom.ker ε).IsPrime]
    (fA' : A' →ₐ[R'] Ω) (fC' : C' →ₐ[R'] Ω)
    (hA' : ∀ a : A₀, fA' (algebraMap A₀ A' a) = ε (a ⊗ₜ[R₀] (1 : C₀)))
    (hC' : ∀ c : C₀, fC' (algebraMap C₀ C' c) = ε ((1 : A₀) ⊗ₜ[R₀] c))
    (i : ℕ) (hi : 0 < i) :
    letI := TorChangeOfRings.moduleStructure R₀ A₀ C₀ i
    Subsingleton (LocalizedModule (RingHom.ker ε).primeCompl
      (TorChangeOfRings.torObj R₀ i A₀ C₀)) := by
  let ε' := (Algebra.TensorProduct.lift fA' fC' fun _ _ ↦ Commute.all _ _).toRingHom
  have : (RingHom.ker ε').IsPrime := RingHom.ker_isPrime ε'
  have hεT : ε'.comp (TorChangeOfRings.tensorProductMap R₀ R' A₀ C₀ A' C'
      (IsScalarTower.toAlgHom R₀ A₀ A') (IsScalarTower.toAlgHom R₀ C₀ C')) = ε := by
    refine RingHom.ext fun z ↦ ?_
    induction z using TensorProduct.inductionOn with
    | tmul a c => simp [ε', TorChangeOfRings.tensorProductMap, hA', hC', ← map_mul]
    | add x y hx hy => rw [map_add, map_add, hx, hy]
  have hsp : RingHom.ker ε = (RingHom.ker ε').comap
      (TorChangeOfRings.tensorProductMap R₀ R' A₀ C₀ A' C'
        (IsScalarTower.toAlgHom R₀ A₀ A') (IsScalarTower.toAlgHom R₀ C₀ C')) := by
    rw [RingHom.comap_ker, hεT]
  exact subsingleton_localizedModule_torObj_of_flat_lifts
    R₀ A₀ C₀ R' A' C' (IsScalarTower.toAlgHom R₀ A₀ A') (IsScalarTower.toAlgHom R₀ C₀ C')
    hR' hA hC hTor (RingHom.ker ε) (RingHom.ker ε') hsp i hi

end RingTheory.TorIndependence
