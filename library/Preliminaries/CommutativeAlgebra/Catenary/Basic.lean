/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/Catenary/Basic.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.CommutativeAlgebra.Catenary.Defs
public import Preliminaries.Topology.Dimension.DimensionFunctionCatenary
public import Mathlib.RingTheory.Ideal.KrullsHeightTheorem
public import Mathlib.RingTheory.Ideal.Quotient.Noetherian
import Mathlib.RingTheory.RingHom.FiniteType
import Mathlib.RingTheory.Finiteness.Small
import Mathlib.Algebra.Algebra.Shrink
import Preliminaries.Tags.EgaSgaAttribute

/-!
# Catenary and universally catenary rings

A commutative ring `R` is *catenary* if for every pair of primes `p ⊆ q` the lengths of the chains
of primes from `p` to `q` are bounded and all maximal such chains have the same length. A
Noetherian ring is *universally catenary* if every algebra of finite type over it is catenary.

## Main definitions

* `IsCatenaryRing`: catenarity, phrased with `PrimeChain`.
* `Ring.IsCatenary`: catenarity, phrased with `LTSeries` and covering pairs.
* `Ring.IsUniversallyCatenary`: every finite-type algebra satisfies `Ring.IsCatenary`; no
  Noetherian condition.

## Main results

* `Ring.isCatenary_and_isUniversallyCatenary_of_surjective`: catenarity and universal catenarity
  pass to the target of a surjective ring map.
-/

@[expose] public section

@[expose] public section

universe u

/-! ## Main Definitions -/

/-- A commutative ring `R` is *catenary* if for every pair of primes `p ⊆ q` the lengths of all
finite chains of primes from `p` to `q` are bounded above, and any two maximal chains of primes
from `p` to `q` have the same length. -/
@[ega "0 16.1.4"]
def IsCatenaryRing (R : Type u) [CommRing R] : Prop :=
  ∀ p q : PrimeSpectrum R, p ≤ q →
    (∃ n : ℕ, ∀ c : PrimeChain R p q, c.length ≤ n) ∧
    (∀ c d : PrimeChain R p q, c.IsMaximal → d.IsMaximal → c.length = d.length)

/-! ## Localization -/

private theorem image_ssubset_of_injective {α β : Type*} {f : α → β}
    (hf : Function.Injective f) {s t : Set α} (h : s ⊂ t) : f '' s ⊂ f '' t := by
  rw [Set.ssubset_iff_subset_ne] at h ⊢
  exact ⟨Set.image_mono h.left, fun he => h.right ((Set.image_eq_image hf).mp he)⟩

/-- Catenarity is a topological property: it transfers across a homeomorphism. -/
theorem isCatenary_of_homeomorph
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (e : X ≃ₜ Y) (hX : IrreducibleClosedsCodim.IsCatenarySpace X) :
    IrreducibleClosedsCodim.IsCatenarySpace Y := by
  rw [IrreducibleClosedsCodim.isCatenarySpace_iff_isIrreducibleChain] at hX ⊢
  intro T T' hT hTc hT' hT'c hTT'
  have himg : ∀ S : Set Y, IsIrreducible S → IsClosed S →
      IsIrreducible (e.symm '' S) ∧ IsClosed (e.symm '' S) := fun S hS hSc =>
    ⟨hS.image e.symm e.symm.continuous.continuousOn, (e.symm.isClosed_image).mpr hSc⟩
  obtain ⟨n, hle, hmax⟩ := hX (e.symm '' T) (e.symm '' T') (himg T hT hTc).1 (himg T hT hTc).2
    (himg T' hT' hT'c).1 (himg T' hT' hT'c).2 (Set.image_mono hTT')
  set f : Set Y → Set X := fun S => e.symm '' S with hf
  have chainX : ∀ c : List (Set Y), TopologicalSpace.IsIrreducibleChain T T' c →
      TopologicalSpace.IsIrreducibleChain (e.symm '' T) (e.symm '' T') (c.map f) := by
    rintro c ⟨hchain, hmem, hhead, hlast⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [List.isChain_map]
      exact hchain.imp fun a b hab => image_ssubset_of_injective e.symm.injective hab
    · intro S hS
      rw [List.mem_map] at hS
      obtain ⟨W, hW, rfl⟩ := hS
      exact himg W (hmem W hW).1 (hmem W hW).2
    · rw [List.head?_map, hhead]; rfl
    · rw [List.getLast?_map, hlast]; rfl
  refine ⟨n, fun c hc => ?_, fun c hc hcmax => ?_⟩
  · have := hle _ (chainX c hc); rwa [List.length_map] at this
  · have hmaxX : TopologicalSpace.IsIrreducibleChain.IsMaximal (c.map f) := by
      have hcmax' := hcmax
      unfold TopologicalSpace.IsIrreducibleChain.IsMaximal at hcmax' ⊢
      rw [List.isChain_map]
      refine hcmax'.imp fun A B hAB => ?_
      rintro ⟨S, hSi, hSc, hAS, hSB⟩
      refine hAB ⟨e '' S, hSi.image e e.continuous.continuousOn, (e.isClosed_image).mpr hSc, ?_, ?_⟩
      · have h := image_ssubset_of_injective e.injective hAS
        simpa [hf, Set.image_image] using h
      · have h := image_ssubset_of_injective e.injective hSB
        simpa [hf, Set.image_image] using h
    have := hmax _ (chainX c hc) hmaxX; rwa [List.length_map] at this

/-- A finite-type algebra over a universally catenary ring, in an arbitrary universe, has catenary
spectrum. -/
theorem IsUniversallyCatenary.isCatenarySpace {R : Type u} [CommRing R]
    (h : IsUniversallyCatenary R) (C : Type*) [CommRing C] [Algebra R C]
    (hC : Algebra.FiniteType R C) :
    IrreducibleClosedsCodim.IsCatenarySpace (PrimeSpectrum C) := by
  let : Small.{u} C := Algebra.FiniteType.small (R := R)
  have hcat := h (Shrink.{u} C)
    (Algebra.FiniteType.of_surjective (Shrink.algEquiv R C).symm.toAlgHom
      (Shrink.algEquiv R C).symm.surjective)
  exact isCatenary_of_homeomorph
    (PrimeSpectrum.homeomorphOfRingEquiv (Shrink.ringEquiv C)) hcat

/-- A finite-type algebra over a universally catenary ring is universally catenary. -/
theorem IsUniversallyCatenary.trans {A B : Type*} [CommRing A] [CommRing B] [Algebra A B]
    [Algebra.FiniteType A B] (h : IsUniversallyCatenary A) : IsUniversallyCatenary B := by
  intro C _ _ hC
  let : Algebra A C := ((algebraMap B C).comp (algebraMap A B)).toAlgebra
  have : IsScalarTower A B C := IsScalarTower.of_algebraMap_eq fun _ => rfl
  exact h.isCatenarySpace C (Algebra.FiniteType.trans inferInstance hC)

/-! ## Catenary Noetherian local rings and dimension functions -/

@[expose] public section

open Order TopologicalSpace

/-! ## Catenarity is detected by localizations -/

@[expose] public section

open Ring

/-! ## Algebras essentially of finite type over a universally catenary ring -/

@[expose] public section

/-! ## Catenarity passes to the target of a surjection -/

@[expose] public section

namespace DCAG.Catenary.SurjectiveImage

open PrimeSpectrum Set

/-- `IsCatenaryAt p q`, for two elements of a preorder: the chains from `p` to `q` have bounded
length, and the non-refinable ones (all of whose steps are covering pairs `⋖`) have one and the
same length. -/
public def IsCatenaryAt {α : Type*} [Preorder α] (p q : α) : Prop :=
  (∃ N : ℕ, ∀ s : LTSeries α, s.head = p → s.last = q → s.length ≤ N) ∧
    ∃ n : ℕ, ∀ s : LTSeries α, s.head = p → s.last = q →
      (∀ i : Fin s.length, s i.castSucc ⋖ s i.succ) → s.length = n

/-- Catenarity at a pair transfers backwards along an order embedding with order-connected
range. -/
public theorem IsCatenaryAt.of_image {α β : Type*} [Preorder α] [Preorder β] (e : α ↪o β)
    (he : (range e).OrdConnected) {p q : α} (h : IsCatenaryAt (e p) (e q)) : IsCatenaryAt p q := by
  obtain ⟨⟨N, hN⟩, n, hn⟩ := h
  refine ⟨⟨N, fun s hs hl => ?_⟩, n, fun s hs hl hcov => ?_⟩
  · simpa using hN (s.map e e.strictMono) (by simp [hs]) (by simp [hl])
  · simpa using hn (s.map e e.strictMono) (by simp [hs]) (by simp [hl])
      fun i => (hcov i).image e he

/-- A zero locus is an upper set of the prime spectrum: a prime containing `s` still contains `s`
after growing. -/
private theorem isUpperSet_zeroLocus {R : Type*} [CommSemiring R] (s : Set R) :
    IsUpperSet (zeroLocus s) := fun _ _ hpq hp => by
  rw [mem_zeroLocus] at hp ⊢; exact hp.trans hpq

section Surjective

variable {A B : Type*} [CommRing A] [CommRing B] (f : A →+* B) (hf : Function.Surjective f)

include f hf in
/-- For a surjective ring map `f : A →+* B`, taking preimages of primes is an order embedding
`Spec(B) ↪o Spec(A)`. -/
private noncomputable def comapOrderEmbedding : PrimeSpectrum B ↪o PrimeSpectrum A :=
  (Ideal.primeSpectrumOrderIsoZeroLocusOfSurj f hf rfl).toOrderEmbedding.trans
    (OrderEmbedding.subtype _)

/-- `comapOrderEmbedding f hf` is `PrimeSpectrum.comap f`. -/
private theorem coe_comapOrderEmbedding :
    (comapOrderEmbedding f hf : PrimeSpectrum B → PrimeSpectrum A) = comap f := rfl

/-- The range of `comapOrderEmbedding f hf` is the zero locus of `ker f`: the primes of `A`
containing `ker f` are exactly the preimages of the primes of `B`. -/
private theorem range_comapOrderEmbedding :
    range (comapOrderEmbedding f hf) = zeroLocus (RingHom.ker f) := by
  rw [coe_comapOrderEmbedding]; exact range_comap_of_surjective B f hf

/-- The range of `comapOrderEmbedding f hf` is order-connected: a prime of `A` squeezed between
two primes containing `ker f` again contains `ker f`, hence is a preimage. -/
private theorem ordConnected_range_comapOrderEmbedding :
    (range (comapOrderEmbedding f hf)).OrdConnected :=
  range_comapOrderEmbedding f hf ▸ (isUpperSet_zeroLocus _).ordConnected

end Surjective

end DCAG.Catenary.SurjectiveImage

end

/-! ## Catenarity in terms of `LTSeries` -/

@[expose] public section

/-- A commutative ring `R` is **catenary** if for every pair of prime ideals `p ⊆ q` there is an
integer bounding the lengths of the finite chains of primes from `p` to `q`, and all non-refinable
such chains have the same length. Chains are `LTSeries` in `PrimeSpectrum R`, and
non-refinability of a chain with fixed endpoints is the condition that each of its steps be a
covering pair `⋖`. -/
@[stacks 00NI, ega "0 16.1.4" "catenary ring def"]
public def Ring.IsCatenary (R : Type*) [CommRing R] : Prop :=
  ∀ p q : PrimeSpectrum R, p ≤ q →
    (∃ N : ℕ, ∀ s : LTSeries (PrimeSpectrum R), s.head = p → s.last = q → s.length ≤ N) ∧
    ∃ n : ℕ, ∀ s : LTSeries (PrimeSpectrum R), s.head = p → s.last = q →
      (∀ i : Fin s.length, s i.castSucc ⋖ s i.succ) → s.length = n

/-- Every `R`-algebra of finite type, in the universe of `R`, is catenary. This is the second
clause of Stacks Definition 00NL only: it does not require `R` to be Noetherian, so it is strictly
weaker than the source's notion, which is `Ring.IsUniversallyCatenaryNoetherian`. Results stated
for a Noetherian `R` with this hypothesis use the source's notion. -/
public def Ring.IsUniversallyCatenary (R : Type u) [CommRing R] : Prop :=
  ∀ (C : Type u) [CommRing C] [Algebra R C] [Algebra.FiniteType R C], Ring.IsCatenary C

/-- If `f : A →+* B` is surjective, then `B` is catenary if `A` is, and `B` is universally catenary
if `A` is. -/
@[stacks 00NK, ega "0 16.1.4", ega "IV 5.6.3" "partial"]
public theorem Ring.isCatenary_and_isUniversallyCatenary_of_surjective {A B : Type u} [CommRing A]
    [CommRing B] {f : A →+* B} (hf : Function.Surjective f) :
    (Ring.IsCatenary A → Ring.IsCatenary B) ∧
      (Ring.IsUniversallyCatenary A → Ring.IsUniversallyCatenary B) := by
  constructor
  · intro hA p q hpq
    exact DCAG.Catenary.SurjectiveImage.IsCatenaryAt.of_image
      (DCAG.Catenary.SurjectiveImage.comapOrderEmbedding f hf)
      (DCAG.Catenary.SurjectiveImage.ordConnected_range_comapOrderEmbedding f hf)
      (hA _ _ ((DCAG.Catenary.SurjectiveImage.comapOrderEmbedding f hf).monotone hpq))
  · intro hA C _ _ _
    let : Algebra A C := ((algebraMap B C).comp f).toAlgebra
    have : Algebra.FiniteType A C :=
      (RingHom.finiteType_algebraMap.2 ‹Algebra.FiniteType B C›).comp (.of_surjective f hf)
    exact hA C

/-- If `f : A →+* B` is surjective and `A` is catenary, then so is `B`. -/
@[stacks 00NK]
public theorem Ring.IsCatenary.of_surjective {A B : Type u} [CommRing A] [CommRing B]
    {f : A →+* B} (hf : Function.Surjective f) (hA : Ring.IsCatenary A) : Ring.IsCatenary B :=
  (Ring.isCatenary_and_isUniversallyCatenary_of_surjective hf).1 hA

/-- If `f : A →+* B` is surjective and `A` is universally catenary, then so is `B`. -/
@[stacks 00NK]
public theorem Ring.IsUniversallyCatenary.of_surjective {A B : Type u} [CommRing A] [CommRing B]
    {f : A →+* B} (hf : Function.Surjective f) (hA : Ring.IsUniversallyCatenary A) :
    Ring.IsUniversallyCatenary B :=
  (Ring.isCatenary_and_isUniversallyCatenary_of_surjective hf).2 hA
