/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/Nagata/IntegralClosure.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: names of modules.
-/
module

import Preliminaries.Fields.AlgebraicClosure
import Preliminaries.CommutativeAlgebra.Flat.ReducedFibres
public import Preliminaries.CommutativeAlgebra.Nagata.Defs
import Preliminaries.Tags.EgaSgaAttribute

/-!
# Integral closures of Nagata rings

## Main results

* `IsIntegralClosure.finite_of_essFiniteType_of_isReduced`: the integral closure of a Nagata ring
  `R` in a reduced `R`-algebra essentially of finite type is finite over `R`.

## References

* [Stacks Project, Tag 037J](https://stacks.math.columbia.edu/tag/037J)
* [Stacks Project, Tag 03GH](https://stacks.math.columbia.edu/tag/03GH)
-/

@[expose] public section

universe u v

namespace DCAG.Nagata.IntegralClosureFinite

/-- A reduced ring embeds into the product, over its minimal primes `q`, of the fraction fields
of the domains `S ⧸ q`: an element killed by every one of these maps is zero. -/
private theorem eq_zero_of_forall_algebraMap_fractionRing_eq_zero {S : Type*} [CommRing S]
    [IsReduced S] {s : S} (h : ∀ q ∈ minimalPrimes S,
      algebraMap (S ⧸ q) (FractionRing (S ⧸ q)) (Ideal.Quotient.mk q s) = 0) : s = 0 :=
  DCAG.Flatness.ReducedFibreAscent.eq_zero_of_forall_mem_minimalPrimes fun q hq =>
    Ideal.Quotient.eq_zero_iff_mem.mp
      ((map_eq_zero_iff _ (IsFractionRing.injective (S ⧸ q) (FractionRing (S ⧸ q)))).mp (h q hq))

/-- An injective `R`-algebra map `f : A →ₐ[R] B` whose range contains every element of `B`
integral over `R` carries the integral closure of `R` in `A` *onto* the integral closure of `R`
in `B`. -/
private theorem surjective_mapIntegralClosure {R A B : Type*} [CommRing R] [CommRing A]
    [CommRing B] [Algebra R A] [Algebra R B] (f : A →ₐ[R] B) (hf : Function.Injective f)
    (hrange : ∀ b : B, IsIntegral R b → b ∈ Set.range f) :
    Function.Surjective f.mapIntegralClosure := by
  rintro ⟨b, hb⟩
  obtain ⟨a, rfl⟩ := hrange b hb
  exact ⟨⟨a, (isIntegral_algHom_iff f hf).mp hb⟩, Subtype.ext rfl⟩

/-- Finiteness of integral closures descends along a finite extension of the base: if `A` is a
finite `R`-algebra sitting inside `B` and the integral closure of `A` in `B` is a finite
`A`-module, then the integral closure of `R` in `B` is a finite `R`-module.

The integral closure of `R` in `B` is contained in that of `A`, which is finite over `R` by
transitivity; the containment is enough because `R` is Noetherian. -/
private theorem finite_integralClosure_of_finite_tower {R A B : Type*} [CommRing R]
    [IsNoetherianRing R] [CommRing A] [CommRing B] [Algebra R A] [Algebra R B] [Algebra A B]
    [IsScalarTower R A B] [Module.Finite R A] (h : Module.Finite A (integralClosure A B)) :
    Module.Finite R (integralClosure R B) := by
  have : Module.Finite R ↥(integralClosure A B) := Module.Finite.trans A _
  let ι : ↥(integralClosure R B) →ₗ[R] ↥(integralClosure A B) :=
    { toFun := fun x => ⟨x, x.2.tower_top⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  exact Module.Finite.of_injective ι fun _ _ hab =>
    Subtype.ext (congrArg (fun z : ↥(integralClosure A B) => (z : B)) hab)

/-- The integral closure of an N-2 domain `R` in a field `K` essentially of finite type over `R`
and containing `R` is a finite `R`-module.

Every element of `K` integral over `R` is algebraic over `Frac(R)`, hence lies in the relative
algebraic closure `L` of `Frac(R)` in `K`, which is a finite extension of `Frac(R)` by Tag 037J;
so the N-2 hypothesis applies to `L`. -/
private theorem finite_integralClosure_of_isJapaneseRing {R : Type u} [CommRing R] [IsDomain R]
    (hR : IsJapaneseRing R) {K : Type u} [Field K] [Algebra R K] [Algebra.EssFiniteType R K]
    (hinj : Function.Injective (algebraMap R K)) :
    Module.Finite R (integralClosure R K) := by
  let _ : Algebra (FractionRing R) K := (IsFractionRing.lift hinj).toAlgebra
  have : IsScalarTower R (FractionRing R) K :=
    IsScalarTower.of_algebraMap_eq fun x => (IsFractionRing.lift_algebraMap hinj x).symm
  have : Algebra.EssFiniteType (FractionRing R) K := Algebra.EssFiniteType.of_comp R _ K
  have := hR.finite (algebraicClosure (FractionRing R) K)
  let φ := (IntermediateField.val (algebraicClosure (FractionRing R) K)).restrictScalars R
  exact Module.Finite.of_surjective φ.mapIntegralClosure.toLinearMap
    (surjective_mapIntegralClosure φ Subtype.val_injective fun y hy =>
      ⟨⟨y, mem_algebraicClosure_iff.mpr (hy.tower_top (A := FractionRing R)).isAlgebraic⟩, rfl⟩)

/-- The integral closure of a Nagata ring `R` in a field `K` essentially of finite type over `R`
is a finite `R`-module.

The kernel `p` of `R → K` is prime, and `K` is essentially of finite type over the domain
`R ⧸ p`, which embeds into `K` and is N-2 by hypothesis; `R ⧸ p` is a finite `R`-module, so the
previous two lemmas apply in turn. -/
private theorem finite_integralClosure_field {R : Type u} [CommRing R] [IsNoetherianRing R]
    (hR : ∀ (p : Ideal R) [p.IsPrime], IsJapaneseRing (R ⧸ p))
    {K : Type u} [Field K] [Algebra R K] [Algebra.EssFiniteType R K] :
    Module.Finite R (integralClosure R K) := by
  have : (RingHom.ker (algebraMap R K)).IsPrime := RingHom.ker_isPrime _
  set p := RingHom.ker (algebraMap R K)
  let _ : Algebra (R ⧸ p) K := (RingHom.kerLift (algebraMap R K)).toAlgebra
  have : IsScalarTower R (R ⧸ p) K :=
    IsScalarTower.of_algebraMap_eq fun x => (RingHom.kerLift_mk (algebraMap R K) x).symm
  have : Algebra.EssFiniteType (R ⧸ p) K := Algebra.EssFiniteType.of_comp R _ K
  exact finite_integralClosure_of_finite_tower
    (finite_integralClosure_of_isJapaneseRing (hR p) (RingHom.kerLift_injective (algebraMap R K)))

/-- A reduced ring with finitely many minimal primes embeds into the product of the fraction
fields of its quotients `S ⧸ q` by them, so its integral closure over a Noetherian base `R` is
finite as soon as each of theirs is. -/
private theorem finite_integralClosure_of_forall_minimalPrimes {R S : Type*} [CommRing R]
    [IsNoetherianRing R] [CommRing S] [Algebra R S] [IsReduced S] [Finite (minimalPrimes S)]
    (h : ∀ q : minimalPrimes S,
      Module.Finite R (integralClosure R (FractionRing (S ⧸ (q : Ideal S))))) :
    Module.Finite R (integralClosure R S) := by
  let ψ : ∀ q : minimalPrimes S, S →ₐ[R] FractionRing (S ⧸ (q : Ideal S)) := fun q =>
    (IsScalarTower.toAlgHom R (S ⧸ (q : Ideal S)) _).comp (Ideal.Quotient.mkₐ R _)
  have : Module.Finite R
      (∀ q : minimalPrimes S, ↥(integralClosure R (FractionRing (S ⧸ (q : Ideal S))))) :=
    Module.Finite.pi (h := h)
  refine Module.Finite.of_injective
    (LinearMap.pi fun q => (ψ q).mapIntegralClosure.toLinearMap) fun a b hab => ?_
  refine Subtype.ext (sub_eq_zero.mp
    (eq_zero_of_forall_algebraMap_fractionRing_eq_zero fun q hq => ?_))
  simpa [ψ, sub_eq_zero, Subtype.ext_iff] using congrFun hab ⟨q, hq⟩

/-- **A Nagata ring has finite integral closure in a reduced algebra essentially of finite type.**

Let `R` be a Nagata ring, that is, a Noetherian ring such that `R ⧸ p` is N-2 (Japanese) for
every prime `p`, and let `S` be a reduced `R`-algebra essentially of finite type. Then the
integral closure `A` of `R` in `S` is a finite `R`-module. -/
@[stacks 03GH, ega "II 6.3.10" "special case"]
public theorem _root_.IsIntegralClosure.finite_of_essFiniteType_of_isReduced
    {R : Type u} [CommRing R] [IsNoetherianRing R]
    {S : Type u} [CommRing S] [Algebra R S] [Algebra.EssFiniteType R S] [IsReduced S]
    {A : Type v} [CommRing A] [Algebra R A] [Algebra A S] [IsScalarTower R A S]
    [IsIntegralClosure A R S]
    (hR : ∀ (p : Ideal R) [p.IsPrime], IsJapaneseRing (R ⧸ p)) :
    Module.Finite R A := by
  have : IsNoetherianRing S := Algebra.EssFiniteType.isNoetherianRing R S
  have : Finite (minimalPrimes S) := (minimalPrimes.finite_of_isNoetherianRing S).to_subtype
  -- a local instance, so that each `Frac(S ⧸ q)` below is a field
  have : ∀ q : minimalPrimes S, (q : Ideal S).IsPrime :=
    fun q => (Minimal.prop (Set.mem_ofPred.mp q.2)).1
  have : Module.Finite R (integralClosure R S) :=
    finite_integralClosure_of_forall_minimalPrimes fun _ => finite_integralClosure_field hR
  exact Module.Finite.equiv
    (IsIntegralClosure.equiv R A S (integralClosure R S)).symm.toLinearEquiv

end DCAG.Nagata.IntegralClosureFinite

@[expose] public section

end
