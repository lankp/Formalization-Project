/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/Nagata/Shrink.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Mathlib.Algebra.Algebra.Shrink
public import Mathlib.Algebra.Field.Shrink
public import Mathlib.Logic.Equiv.PartialEquiv
public import Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Basic
public import Preliminaries.CommutativeAlgebra.Nagata.Defs

/-!
# Finiteness of integral closures

## Main results

* `module_finite_integralClosure_of_isJapaneseRing`: the integral closure of an N-2 domain in a
  finite extension of any of its fields of fractions is finite, in all universes.
* `isN1_iff_module_finite_integralClosure`: the same for N-1.
* `IsJapaneseRing.of_ringEquiv`: N-2 is invariant under isomorphisms.
* `module_finite_integralClosure_of_injective`, `module_finite_integralClosure_of_finite`:
  finiteness of integral closures passes to subalgebras, and down along finite extensions of the
  base.
* `isJapaneseRing_of_isField`: a field is N-2.
-/

@[expose] public section

universe u v w uR uS

/-- A finite-dimensional vector space over a field in `Type u` is `u`-small. -/
theorem small_of_finite_field {E : Type u} [Field E] (M : Type v) [AddCommGroup M] [Module E M]
    [Module.Finite E M] : Small.{u} M := by
  obtain ⟨n, f, hf⟩ := Module.Finite.exists_fin (R := E) (M := M)
  refine small_of_surjective (f := Fintype.linearCombination E f) ?_
  rwa [← LinearMap.range_eq_top, Fintype.range_linearCombination]

/-- Shrinking a ring along `Small` transports a scalar tower `R ⊂ S ⊂ M`. -/
theorem shrink_isScalarTower {R : Type uR} {S : Type uS} {M : Type v}
    [CommRing R] [CommRing S] [CommRing M]
    [Algebra R S] [Algebra R M] [Algebra S M] [IsScalarTower R S M]
    [Small.{w} M] :
    IsScalarTower R S (Shrink.{w} M) := by
  refine IsScalarTower.of_algebraMap_eq (fun x ↦ ?_)
  apply (Shrink.algEquiv S M).injective
  rw [(Shrink.algEquiv S M).commutes, ← IsScalarTower.algebraMap_apply R S M]
  exact (Shrink.algEquiv R M).commutes x

/-- Finiteness of the integral closure in a fixed ring passes along an isomorphism of the base. -/
theorem Module.Finite.integralClosure_of_ringEquiv {R : Type u} {S : Type v} {L : Type w}
    [CommRing R] [CommRing S] [CommRing L] [Algebra R L] [Algebra S L] (e : R ≃+* S)
    (hcomp : (algebraMap S L).comp (e : R →+* S) = algebraMap R L)
    (h : Module.Finite R (integralClosure R L)) :
    Module.Finite S (integralClosure S L) := by
  have hmem : ∀ x : L, x ∈ integralClosure R L ↔ x ∈ integralClosure S L := fun x ↦ by
    simpa only [mem_integralClosure_iff] using RingEquiv.isIntegral_iff e hcomp x
  let e₂ : ↥(integralClosure R L) ≃+* ↥(integralClosure S L) :=
    { toFun := fun z ↦ ⟨z.1, (hmem z.1).mp z.2⟩
      invFun := fun z ↦ ⟨z.1, (hmem z.1).mpr z.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_mul' := fun _ _ ↦ rfl
      map_add' := fun _ _ ↦ rfl }
  exact Module.Finite.of_equiv_equiv e e₂ (by
    ext r
    change algebraMap S L (e r) = algebraMap R L r
    rw [← hcomp]
    rfl)

/-- Let `A` be an N-2 domain and `L` a finite extension of a field of fractions `F` of `A`, in any
universe. Then the integral closure of `A` in `L` is a finite `A`-module. -/
theorem module_finite_integralClosure_of_isJapaneseRing {A : Type u} [CommRing A] [IsDomain A]
    (hA : IsJapaneseRing A) (F : Type w) [Field F] [Algebra A F] [IsFractionRing A F]
    (L : Type v) [Field L] [Algebra A L] [Algebra F L] [IsScalarTower A F L]
    [FiniteDimensional F L] :
    Module.Finite A (integralClosure A L) := by
  let e : FractionRing A ≃ₐ[A] F := FractionRing.algEquiv A F
  let _ : Algebra (FractionRing A) L := ((algebraMap F L).comp e.toRingHom).toAlgebra
  have hmap : algebraMap (FractionRing A) L = (algebraMap F L).comp e.toRingHom :=
    RingHom.algebraMap_toAlgebra _
  have htowerA : IsScalarTower A (FractionRing A) L :=
    .of_algebraMap_eq fun x ↦ by simp [hmap, ← IsScalarTower.algebraMap_apply]
  have hfin : Module.Finite (FractionRing A) L := by
    rw [← RingHom.finite_algebraMap, hmap]
    exact (RingHom.finite_algebraMap.mpr inferInstance).comp (RingEquiv.finite e.toRingEquiv)
  have hsmall : Small.{u} L := small_of_finite_field (E := FractionRing A) L
  have htower : IsScalarTower A (FractionRing A) (Shrink.{u} L) :=
    shrink_isScalarTower (R := A) (S := FractionRing A) (M := L)
  have hfd : FiniteDimensional (FractionRing A) (Shrink.{u} L) :=
    Module.Finite.equiv (Shrink.algEquiv (FractionRing A) L).symm.toLinearEquiv
  have hshrunk : Module.Finite A (integralClosure A (Shrink.{u} L)) :=
    @IsJapaneseRing.finite A _ _ hA (Shrink.{u} L) _ _ _ htower hfd
  exact Module.Finite.equiv (Shrink.algEquiv A L).mapIntegralClosure.toLinearEquiv

/-- Module-finiteness of an algebra transfers along a ring isomorphism of the base. -/
private theorem module_finite_of_ringEquiv_algebraMap {K K' L : Type*} [CommRing K] [CommRing K']
    [CommRing L] [Algebra K L] [Algebra K' L] (e : K ≃+* K')
    (h : ∀ k, algebraMap K L k = algebraMap K' L (e k)) (hfin : Module.Finite K' L) :
    Module.Finite K L := by
  rw [← RingHom.finite_algebraMap,
    show algebraMap K L = (algebraMap K' L).comp e.toRingHom from RingHom.ext h]
  exact (RingHom.finite_algebraMap.mpr hfin).comp (RingEquiv.finite e)

/-- N-2 is invariant under isomorphisms of rings, also between different universes. -/
lemma IsJapaneseRing.of_ringEquiv {R : Type u} {S : Type v}
    [CommRing R] [IsDomain R] [CommRing S]
    [IsDomain S] (e : R ≃+* S) (hR : IsJapaneseRing R) : IsJapaneseRing S := by
  refine { finite := fun L _ _ _ _ hfin ↦ ?_ }
  let e' : FractionRing R ≃+* FractionRing S := IsFractionRing.ringEquivOfRingEquiv e
  let _ : Algebra R L := ((algebraMap S L).comp e.toRingHom).toAlgebra
  let _ : Algebra (FractionRing R) L :=
    ((algebraMap (FractionRing S) L).comp e'.toRingHom).toAlgebra
  have hRL : ∀ r : R, (algebraMap R L) r = (algebraMap S L) (e r) := fun _ ↦ rfl
  have hKRL : ∀ k : FractionRing R,
      (algebraMap (FractionRing R) L) k = (algebraMap (FractionRing S) L) (e' k) := fun _ ↦ rfl
  have he' : ∀ r : R, e' (algebraMap R (FractionRing R) r)
      = algebraMap S (FractionRing S) (e r) :=
    fun r ↦ IsFractionRing.ringEquivOfRingEquiv_algebraMap e r
  have htower : IsScalarTower R (FractionRing R) L := by
    apply IsScalarTower.of_algebraMap_eq
    intro r
    rw [hRL r, hKRL (algebraMap R (FractionRing R) r), he' r,
      ← IsScalarTower.algebraMap_apply S (FractionRing S) L (e r)]
  have hfinR : Module.Finite (FractionRing R) L := by
    exact module_finite_of_ringEquiv_algebraMap e' hKRL hfin
  exact Module.Finite.integralClosure_of_ringEquiv e rfl
    (module_finite_integralClosure_of_isJapaneseRing hR (FractionRing R) L)

/-- A Nagata domain is N-2. -/
theorem IsNagataRing.isJapaneseRing {R : Type u} [CommRing R] [IsDomain R]
    (hR : IsNagataRing R) : IsJapaneseRing R := by
  have : (⊥ : Ideal R).IsPrime := Ideal.isPrime_bot
  exact IsJapaneseRing.of_ringEquiv (RingEquiv.quotientBot R) (hR.2 ⊥)

/-- A ring is N-1 if and only if its integral closure in some field of fractions `K` is finite over
it. -/
theorem isN1_iff_module_finite_integralClosure {A : Type*} [CommRing A] (K : Type*) [Field K]
    [Algebra A K] [IsFractionRing A K] : IsN1 A ↔ Module.Finite A (integralClosure A K) :=
  ⟨fun _ ↦ .equiv (FractionRing.algEquiv A K).mapIntegralClosure.toLinearEquiv,
    fun _ ↦ .equiv (FractionRing.algEquiv A K).mapIntegralClosure.symm.toLinearEquiv⟩

/-- Over a Noetherian ring, finiteness of integral closures descends along an injection of
`R`-algebras `f : A →ₐ[R] B`, which carries the integral closure of `R` in `A` into the integral
closure of `R` in `B`. -/
theorem module_finite_integralClosure_of_injective {R A B : Type*} [CommRing R]
    [IsNoetherianRing R] [CommRing A] [CommRing B] [Algebra R A] [Algebra R B] (f : A →ₐ[R] B)
    (hf : Function.Injective f) (hB : Module.Finite R (integralClosure R B)) :
    Module.Finite R (integralClosure R A) :=
  have := hB
  .of_injective
    ((f.comp (integralClosure R A).val).codRestrict (integralClosure R B)
      (fun x ↦ x.2.map f)).toLinearMap
    fun _ _ h ↦ Subtype.ext (hf (congrArg Subtype.val h))

/-- Let `A` be a finite `R`-algebra and `B` an `A`-algebra.  If the integral closure of `A` in `B`
is finite over `A`, then that of `R` in `B` is finite over `R`. -/
theorem module_finite_integralClosure_of_finite {R : Type*} (A : Type*) {B : Type*} [CommRing R]
    [IsNoetherianRing R] [CommRing A] [CommRing B] [Algebra R A] [Algebra R B] [Algebra A B]
    [IsScalarTower R A B] [Module.Finite R A] (h : Module.Finite A (integralClosure A B)) :
    Module.Finite R (integralClosure R B) := by
  have : Module.Finite R (integralClosure A B) := .trans A _
  let ι : integralClosure R B →ₗ[R] integralClosure A B :=
    { toFun x := ⟨x, x.2.tower_top⟩
      map_add' _ _ := rfl
      map_smul' _ _ := rfl }
  exact .of_injective ι fun _ _ hab ↦ Subtype.ext <|
    congrArg (fun z : integralClosure A B ↦ (z : B)) hab

/-- A field is N-2. -/
theorem isJapaneseRing_of_isField (A : Type u) [CommRing A] [IsDomain A] (hA : IsField A) :
    IsJapaneseRing A := by
  refine { finite := fun L _ _ _ _ _ ↦ ?_ }
  have : Module.Finite A (FractionRing A) :=
    Module.Finite.equiv (IsLocalization.atUnits A (nonZeroDivisors A) fun x hx ↦
      isUnit_iff_exists_inv.2 (hA.mul_inv_cancel (nonZeroDivisors.ne_zero hx))).toLinearEquiv
  have : Module.Finite A L := Module.Finite.trans (FractionRing A) L
  have hint : Algebra.IsIntegral A L := Algebra.IsIntegral.of_finite A L
  rw [integralClosure_eq_top_iff.2 hint]
  exact Module.Finite.equiv (Subalgebra.topEquiv (R := A) (A := L)).symm.toLinearEquiv

