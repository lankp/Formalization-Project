/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/Nagata/IntegralClosure.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Mathlib.Topology.Sheaves.Init
public import Mathlib.Tactic.NormNum.RealSqrt
public import Mathlib.Tactic.NormNum.Prime
public import Mathlib.Tactic.NormNum.Parity
public import Mathlib.Tactic.NormNum.Ordinal
public import Mathlib.Tactic.NormNum.NatSqrt
public import Mathlib.Tactic.NormNum.NatLog
public import Mathlib.Tactic.NormNum.NatFib
public import Mathlib.Tactic.NormNum.ModEq
public import Mathlib.Tactic.NormNum.LegendreSymbol
public import Mathlib.Tactic.NormNum.IsSquare
public import Mathlib.Tactic.NormNum.IsCoprime
public import Mathlib.Tactic.NormNum.Irrational
public import Mathlib.Tactic.Echelon.Zsqrtd
public import Mathlib.RingTheory.Radical.NatInt
public import Mathlib.NumberTheory.SelbergSieve
public import Mathlib.NumberTheory.LucasLehmer
public import Mathlib.NumberTheory.Height.Projectivization
public import Mathlib.NumberTheory.Height.NumberField
public import Mathlib.NumberTheory.Chebyshev
public import Mathlib.Geometry.Euclidean.Altitude
public import Mathlib.Data.Nat.Choose.Multinomial
public import Mathlib.Data.NNRat.Floor
public import Mathlib.Combinatorics.SimpleGraph.Triangle.Removal
public import Mathlib.Combinatorics.Enumerative.DyckWord
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Bernstein
public import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
public import Mathlib.Algebra.Order.Interval.Basic
public import Mathlib.Algebra.Order.Floor.Extended
public import Preliminaries.CommutativeAlgebra.Flat.ReducedFibres
public import Preliminaries.CommutativeAlgebra.Nagata.Finiteness
public import Preliminaries.Fields.AlgebraicClosure
public import Preliminaries.Tags.EgaSgaAttribute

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

/-- An element of a reduced ring `S` is zero if its image in the field of fractions of `S ⧸ q` is
zero for each minimal prime `q`. -/
private theorem eq_zero_of_forall_algebraMap_fractionRing_eq_zero {S : Type*} [CommRing S]
    [IsReduced S] {s : S} (h : ∀ q ∈ minimalPrimes S,
      algebraMap (S ⧸ q) (FractionRing (S ⧸ q)) (Ideal.Quotient.mk q s) = 0) : s = 0 :=
  DCAG.Flatness.ReducedFibreAscent.eq_zero_of_forall_mem_minimalPrimes fun q hq ↦
    Ideal.Quotient.eq_zero_iff_mem.mp
      ((map_eq_zero_iff _ (IsFractionRing.injective (S ⧸ q) (FractionRing (S ⧸ q)))).mp (h q hq))

/-- If the image of an injective map `f : A →ₐ[R] B` contains every element integral over `R`, then
`f` maps the integral closure of `R` in `A` onto that in `B`. -/
private theorem surjective_mapIntegralClosure {R A B : Type*} [CommRing R] [CommRing A]
    [CommRing B] [Algebra R A] [Algebra R B] (f : A →ₐ[R] B) (hf : Function.Injective f)
    (hrange : ∀ b : B, IsIntegral R b → b ∈ Set.range f) :
    Function.Surjective f.mapIntegralClosure := by
  rintro ⟨b, hb⟩
  obtain ⟨a, rfl⟩ := hrange b hb
  exact ⟨⟨a, (isIntegral_algHom_iff f hf).mp hb⟩, Subtype.ext rfl⟩

/-- Let `K` be a field essentially of finite type over an N-2 domain `R` that it contains. Then the
integral closure of `R` in `K` is a finite `R`-module. -/
private theorem finite_integralClosure_of_isJapaneseRing {R : Type u} [CommRing R] [IsDomain R]
    (hR : IsJapaneseRing R) {K : Type u} [Field K] [Algebra R K] [Algebra.EssFiniteType R K]
    (hinj : Function.Injective (algebraMap R K)) :
    Module.Finite R (integralClosure R K) := by
  let _ : Algebra (FractionRing R) K := (IsFractionRing.lift hinj).toAlgebra
  have : IsScalarTower R (FractionRing R) K :=
    IsScalarTower.of_algebraMap_eq fun x ↦ (IsFractionRing.lift_algebraMap hinj x).symm
  have : Algebra.EssFiniteType (FractionRing R) K := Algebra.EssFiniteType.of_comp R _ K
  have := hR.finite (algebraicClosure (FractionRing R) K)
  let φ := (IntermediateField.val (algebraicClosure (FractionRing R) K)).restrictScalars R
  exact Module.Finite.of_surjective φ.mapIntegralClosure.toLinearMap
    (surjective_mapIntegralClosure φ Subtype.val_injective fun y hy ↦
      ⟨⟨y, mem_algebraicClosure_iff.mpr (hy.tower_top (A := FractionRing R)).isAlgebraic⟩, rfl⟩)

/-- The integral closure of a Nagata ring `R` in a field essentially of finite type over `R` is a
finite `R`-module. -/
private theorem finite_integralClosure_field {R : Type u} [CommRing R] [IsNoetherianRing R]
    (hR : ∀ (p : Ideal R) [p.IsPrime], IsJapaneseRing (R ⧸ p))
    {K : Type u} [Field K] [Algebra R K] [Algebra.EssFiniteType R K] :
    Module.Finite R (integralClosure R K) := by
  have : (RingHom.ker (algebraMap R K)).IsPrime := RingHom.ker_isPrime _
  set p := RingHom.ker (algebraMap R K)
  let _ : Algebra (R ⧸ p) K := (RingHom.kerLift (algebraMap R K)).toAlgebra
  have : IsScalarTower R (R ⧸ p) K :=
    IsScalarTower.of_algebraMap_eq fun x ↦ (RingHom.kerLift_mk (algebraMap R K) x).symm
  have : Algebra.EssFiniteType (R ⧸ p) K := Algebra.EssFiniteType.of_comp R _ K
  exact module_finite_integralClosure_of_finite (R ⧸ p)
    (finite_integralClosure_of_isJapaneseRing (hR p) (RingHom.kerLift_injective (algebraMap R K)))

/-- Let `S` be a reduced algebra over a Noetherian ring `R`, with finitely many minimal primes. If
the integral closure of `R` in the field of fractions of `S ⧸ q` is finite for each minimal prime
`q`, then so is the integral closure of `R` in `S`. -/
private theorem finite_integralClosure_of_forall_minimalPrimes {R S : Type*} [CommRing R]
    [IsNoetherianRing R] [CommRing S] [Algebra R S] [IsReduced S] [Finite (minimalPrimes S)]
    (h : ∀ q : minimalPrimes S,
      Module.Finite R (integralClosure R (FractionRing (S ⧸ (q : Ideal S))))) :
    Module.Finite R (integralClosure R S) := by
  let ψ : ∀ q : minimalPrimes S, S →ₐ[R] FractionRing (S ⧸ (q : Ideal S)) := fun q ↦
    (IsScalarTower.toAlgHom R (S ⧸ (q : Ideal S)) _).comp (Ideal.Quotient.mkₐ R _)
  have : Module.Finite R
      (∀ q : minimalPrimes S, ↥(integralClosure R (FractionRing (S ⧸ (q : Ideal S))))) :=
    Module.Finite.pi (h := h)
  refine Module.Finite.of_injective
    (LinearMap.pi fun q ↦ (ψ q).mapIntegralClosure.toLinearMap) fun a b hab ↦ ?_
  refine Subtype.ext (sub_eq_zero.mp
    (eq_zero_of_forall_algebraMap_fractionRing_eq_zero fun q hq ↦ ?_))
  simpa [ψ, sub_eq_zero, Subtype.ext_iff] using congrFun hab ⟨q, hq⟩

/-- Let `R` be a Nagata ring and `S` a reduced `R`-algebra essentially of finite type. Then the
integral closure `A` of `R` in `S` is a finite `R`-module. -/
@[stacks 03GH, ega "II 6.3.10" "special case"]
theorem _root_.IsIntegralClosure.finite_of_essFiniteType_of_isReduced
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
    fun q ↦ (Minimal.prop (Set.mem_ofPred.mp q.2)).1
  have : Module.Finite R (integralClosure R S) :=
    finite_integralClosure_of_forall_minimalPrimes fun _ ↦ finite_integralClosure_field hR
  exact Module.Finite.equiv
    (IsIntegralClosure.equiv R A S (integralClosure R S)).symm.toLinearEquiv

end DCAG.Nagata.IntegralClosureFinite
