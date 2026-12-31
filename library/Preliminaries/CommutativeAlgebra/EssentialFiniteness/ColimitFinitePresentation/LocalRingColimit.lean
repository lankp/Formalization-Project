/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/EssentialFiniteness/ColimitFinitePresentation/LocalRingColimit.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Colimit.Ring
public import Mathlib.Algebra.Lie.OfAssociative
public import Mathlib.RingTheory.MvPolynomial.IrreducibleQuadratic
public import Mathlib.RingTheory.TotallySplit
import Preliminaries.Tags.EgaSgaAttribute

/-!
# Local rings as directed colimits

Let `β : B → S` be a homomorphism of `K`-algebras to a local ring. The localization of `B` at the
contraction of the maximal ideal of `S` is a local ring with a local homomorphism to `S`.

## Main definitions

* `IsLocalRing.LocalizationComap`: this localization.
* `IsLocalRing.LocalizationComap.toRing`, `IsLocalRing.LocalizationComap.map`: the map to `S`, and
  the map induced by a map over `S`.

## Main results

* `IsLocalRing.LocalizationComap.exists_ringEquiv_directLimit`: this localization commutes with
  directed colimits of the rings `B`.
* `exists_directed_colimit_essFiniteType_int`: a local ring is the colimit of a directed system of
  local rings essentially of finite type over `ℤ` and local homomorphisms.

## References

* [Stacks Project, Tag 00QT](https://stacks.math.columbia.edu/tag/00QT)
-/

@[expose] public section

universe u

/-- Let `g i : G i → P` be compatible ring homomorphisms from a directed system. If they are jointly
surjective and every element killed by some `g i` is killed at a later stage, then `P` is the
colimit. -/
theorem Ring.DirectLimit.exists_ringEquiv_of_surjective {Λ : Type*} [Preorder Λ] [Nonempty Λ]
    [IsDirected Λ (· ≤ ·)] {G : Λ → Type*} [∀ i, CommRing (G i)] (f : ∀ i j, i ≤ j → G i →+* G j)
    {P : Type*} [CommRing P] (g : ∀ i, G i →+* P) (hg : ∀ i j h x, g j (f i j h x) = g i x)
    (hsurj : ∀ x, ∃ i y, g i y = x) (hzero : ∀ i x, g i x = 0 → ∃ j h, f i j h x = 0) :
    ∃ e : Ring.DirectLimit G (fun i j h ↦ f i j h) ≃+* P,
      ∀ i x, e (Ring.DirectLimit.of G (fun i j h ↦ f i j h) i x) = g i x := by
  refine ⟨.ofBijective (Ring.DirectLimit.lift G (fun i j h ↦ f i j h) P g hg) ⟨?_, fun x ↦ ?_⟩,
    fun i x ↦ Ring.DirectLimit.lift_of _ _ hg i x⟩
  · refine (injective_iff_map_eq_zero _).2 fun z hz ↦ ?_
    obtain ⟨i, x, rfl⟩ := Ring.DirectLimit.exists_of z
    obtain ⟨j, h, hx⟩ := hzero i x (by rwa [Ring.DirectLimit.lift_of] at hz)
    rw [← Ring.DirectLimit.of_f h, hx, map_zero]
  · obtain ⟨i, y, rfl⟩ := hsurj x
    exact ⟨_, Ring.DirectLimit.lift_of _ _ hg i y⟩

/-- A map of colimits is determined by its values on the members of the system. -/
lemma Ring.DirectLimit.comp_eq_comp_map {Λ : Type*} [Preorder Λ] {G H : Λ → Type*}
    [∀ i, CommRing (G i)] [∀ i, CommRing (H i)] {f : ∀ i j, i ≤ j → G i →+* G j}
    {F : ∀ i j, i ≤ j → H i →+* H j} {P Q : Type*} [CommRing P] [CommRing Q] (φ : P →+* Q)
    (e : Ring.DirectLimit G (fun i j h ↦ f i j h) →+* P)
    (e' : Ring.DirectLimit H (fun i j h ↦ F i j h) →+* Q) (ψ : ∀ i, G i →+* H i)
    (comm : ∀ i j h, (ψ j).comp (f i j h) = (F i j h).comp (ψ i))
    (h : ∀ i x, φ (e (Ring.DirectLimit.of _ _ i x)) = e' (Ring.DirectLimit.of _ _ i (ψ i x))) :
    φ.comp e = e'.comp (Ring.DirectLimit.map ψ comm) :=
  Ring.DirectLimit.hom_ext (h := fun i ↦ RingHom.ext fun x ↦ by simp [h])

namespace IsLocalRing

variable {K B B' B'' S : Type*} [CommRing K] [CommRing B] [CommRing B'] [CommRing B''] [CommRing S]
  [Algebra K B] [Algebra K B'] [Algebra K B''] [Algebra K S] [IsLocalRing S]

/-- The localization of `B` at the contraction of the maximal ideal along a homomorphism `β` to a
local ring. -/
abbrev LocalizationComap (β : B →ₐ[K] S) : Type _ :=
  Localization.AtPrime ((maximalIdeal S).comap β)

namespace LocalizationComap

/-- The map from the localization to the local ring. -/
noncomputable def toRing (β : B →ₐ[K] S) : LocalizationComap β →ₐ[K] S :=
  IsLocalization.liftAlgHom (M := ((maximalIdeal S).comap β).primeCompl) (f := β)
    fun y ↦ notMem_maximalIdeal.1 y.2

/-- `toRing β` extends `β`. -/
@[simp] lemma toRing_algebraMap (β : B →ₐ[K] S) (b : B) :
    toRing β (algebraMap _ _ b) = β b :=
  IsLocalization.lift_eq _ b

/-- `toRing β` sends `b / c` to `β b / β c`. -/
lemma toRing_mk' (β : B →ₐ[K] S) (b : B) (c : ((maximalIdeal S).comap β).primeCompl) :
    toRing β (IsLocalization.mk' _ b c) * β c = β b := by
  rw [← toRing_algebraMap β c, ← map_mul, IsLocalization.mk'_spec, toRing_algebraMap]

/-- If `β` is injective, then so is `toRing β`. -/
lemma toRing_injective {β : B →ₐ[K] S} (hβ : Function.Injective β) :
    Function.Injective (toRing β) := by
  refine (injective_iff_map_eq_zero _).2 fun x hx ↦ ?_
  obtain ⟨b, c, rfl⟩ := IsLocalization.exists_mk'_eq ((maximalIdeal S).comap β).primeCompl x
  have hb : b = 0 := hβ (by rw [← toRing_mk' β b c, hx, zero_mul, map_zero])
  rw [hb, IsLocalization.mk'_zero]

instance isLocalHom_toRing (β : B →ₐ[K] S) : IsLocalHom (toRing β).toRingHom := by
  refine ⟨fun x hx ↦ ?_⟩
  obtain ⟨b, c, rfl⟩ := IsLocalization.exists_mk'_eq ((maximalIdeal S).comap β).primeCompl x
  rw [IsLocalization.AtPrime.isUnit_mk'_iff _ ((maximalIdeal S).comap β)]
  refine notMem_maximalIdeal.2 ?_
  rw [← toRing_mk' β b c]
  exact hx.mul (notMem_maximalIdeal.1 c.2)

/-- The map of localizations induced by a homomorphism `f : B → B'` over the local ring. -/
noncomputable def map {β : B →ₐ[K] S} {β' : B' →ₐ[K] S} (f : B →ₐ[K] B') (h : β'.comp f = β) :
    LocalizationComap β →ₐ[K] LocalizationComap β' :=
  Localization.localAlgHom _ _ f (by subst h; rfl)

section map

variable {β : B →ₐ[K] S} {β' : B' →ₐ[K] S} {β'' : B'' →ₐ[K] S}

/-- `map f h` extends `f`. -/
@[simp] lemma map_algebraMap (f : B →ₐ[K] B') (h : β'.comp f = β) (b : B) :
    map f h (algebraMap _ _ b) = algebraMap _ _ (f b) :=
  Localization.localRingHom_to_map _ _ f.toRingHom (by subst h; rfl) b

/-- Two homomorphisms from the localization agree if they agree on `B`. -/
lemma algHom_ext {A : Type*} [CommRing A] [Algebra K A] {g g' : LocalizationComap β →ₐ[K] A}
    (h : ∀ b : B, g (algebraMap _ _ b) = g' (algebraMap _ _ b)) : g = g' :=
  IsLocalization.algHom_ext ((maximalIdeal S).comap β).primeCompl (AlgHom.ext h)

/-- `map f h` commutes with the maps to `S`. -/
@[simp] lemma toRing_map (f : B →ₐ[K] B') (h : β'.comp f = β) (x : LocalizationComap β) :
    toRing β' (map f h x) = toRing β x :=
  DFunLike.congr_fun (f := (toRing β').comp (map f h)) (algHom_ext fun b ↦ by simp [← h]) x

instance isLocalHom_map (f : B →ₐ[K] B') (h : β'.comp f = β) : IsLocalHom (map f h).toRingHom :=
  have : (toRing β').toRingHom.comp (map f h).toRingHom = (toRing β).toRingHom :=
    RingHom.ext (toRing_map f h)
  have : IsLocalHom ((toRing β').toRingHom.comp (map f h).toRingHom) := this ▸ inferInstance
  isLocalHom_of_comp _ (toRing β').toRingHom

/-- `map` of the identity is the identity. -/
lemma map_id_apply (h : β.comp (.id K B) = β) (x : LocalizationComap β) : map (.id K B) h x = x :=
  DFunLike.congr_fun (g := .id K _) (algHom_ext fun b ↦ by simp) x

/-- `map` is compatible with composition. -/
lemma map_map_apply (f : B →ₐ[K] B') (h : β'.comp f = β) (f' : B' →ₐ[K] B'') (h' : β''.comp f' = β')
    (f'' : B →ₐ[K] B'') (h'' : β''.comp f'' = β) (hf : f'.comp f = f'') (x : LocalizationComap β) :
    map f' h' (map f h x) = map f'' h'' x :=
  DFunLike.congr_fun (f := (map f' h').comp (map f h)) (algHom_ext fun b ↦ by simp [← hf]) x

end map

section Colimit

variable {Λ : Type*} [Preorder Λ] {G : Λ → Type*} [∀ i, CommRing (G i)] [∀ i, Algebra K (G i)]
  (f : ∀ i j, i ≤ j → G i →ₐ[K] G j) {β : ∀ i, G i →ₐ[K] S}
  (hβ : ∀ i j h, (β j).comp (f i j h) = β i)

include hβ in
/-- The localizations of a directed system of algebras over a local ring form a directed system. -/
lemma directedSystem [DirectedSystem G fun i j h ↦ f i j h] :
    DirectedSystem (fun i ↦ LocalizationComap (β i)) fun i j h ↦ map (f i j h) (hβ i j h) where
  map_self i x := by
    have : f i i le_rfl = .id K _ := AlgHom.ext fun x ↦ DirectedSystem.map_self (f := (f · · ·)) x
    simp only [this, map_id_apply]
  map_map _ _ _ _ _ x := map_map_apply _ _ _ _ _ _
    (AlgHom.ext fun x ↦ DirectedSystem.map_map (f := (f · · ·)) _ _ x) x

/-- Suppose that every element of `ker (β i)` is killed in some `G j` by an element that is a unit
in `S`. Then an element of the localization of `G i` that is zero in `S` is zero in the localization
of some `G j`. -/
private theorem exists_map_eq_zero_of_toRing_eq_zero
    (h : ∀ i b, β i b = 0 → ∃ j h, ∃ y, IsUnit (β j y) ∧ y * f i j h b = 0) (i : Λ)
    (x : LocalizationComap (β i)) (hx : toRing (β i) x = 0) :
    ∃ j h, map (f i j h) (hβ i j h) x = 0 := by
  obtain ⟨b, d, rfl⟩ := IsLocalization.exists_mk'_eq ((maximalIdeal S).comap (β i)).primeCompl x
  obtain ⟨j, hij, y, hy, hyb⟩ := h i b (by
    rw [← toRing_mk' (β i) b d]
    exact mul_eq_zero_of_left hx _)
  have hu := IsLocalization.map_units (LocalizationComap (β j))
    (⟨y, notMem_maximalIdeal.2 hy⟩ : ((maximalIdeal S).comap (β j)).primeCompl)
  have hd := (IsLocalization.map_units (LocalizationComap (β i)) d).map (map (f i j hij) (hβ ..))
  refine ⟨j, hij, hd.mul_left_cancel (hu.mul_left_cancel ?_)⟩
  have hy' := congrArg (algebraMap _ (LocalizationComap (β j))) hyb
  rw [map_mul, map_zero] at hy'
  rw [← map_mul, mul_comm (algebraMap _ _ _) (IsLocalization.mk' ..), IsLocalization.mk'_spec,
    map_algebraMap, mul_zero, mul_zero]
  exact hy'

/-- Let `T` be the colimit of a directed system `G i`, with structure maps `c i`, and let `S` be a
local ring which is a localization of `T`. Then `S` is the colimit of the localizations of the
`G i`. -/
theorem exists_ringEquiv_directLimit [Nonempty Λ] [IsDirected Λ (· ≤ ·)]
    [DirectedSystem G fun i j h ↦ f i j h] {T : Type*} [CommRing T] [Algebra T S]
    (M : Submonoid T) [IsLocalization M S] (c : ∀ i, G i →+* T)
    (hc : ∀ i j h x, c j (f i j h x) = c i x) (hcβ : ∀ i x, algebraMap T S (c i x) = β i x)
    (hsurj : ∀ t, ∃ i x, c i x = t) (hzero : ∀ i x, c i x = 0 → ∃ j h, f i j h x = 0) :
    ∃ e : Ring.DirectLimit (fun i ↦ LocalizationComap (β i))
        (fun i j h ↦ map (f i j h) (hβ i j h)) ≃+* S,
      ∀ i x, e (Ring.DirectLimit.of _ _ i x) = toRing (β i) x := by
  have hsurj₂ (t t' : T) : ∃ i x x', c i x = t ∧ c i x' = t' := by
    obtain ⟨i, x, rfl⟩ := hsurj t
    obtain ⟨j, y, rfl⟩ := hsurj t'
    obtain ⟨k, hik, hjk⟩ := exists_ge_ge i j
    exact ⟨k, f i k hik x, f j k hjk y, hc .., hc ..⟩
  have hM {i} {x : G i} (hx : c i x ∈ M) : IsUnit (β i x) :=
    hcβ i x ▸ IsLocalization.map_units S (⟨_, hx⟩ : M)
  refine Ring.DirectLimit.exists_ringEquiv_of_surjective
    (fun i j h ↦ (map (f i j h) (hβ i j h)).toRingHom)
    (fun i ↦ (toRing (β i)).toRingHom) (fun i j h ↦ toRing_map _ _) (fun s ↦ ?_)
    (exists_map_eq_zero_of_toRing_eq_zero f hβ fun i b hb ↦ ?_)
  · obtain ⟨t, m, rfl⟩ := IsLocalization.exists_mk'_eq M s
    obtain ⟨i, x, y, rfl, hy⟩ := hsurj₂ t m
    have hyM : c i y ∈ M := hy ▸ m.2
    refine ⟨i, IsLocalization.mk' _ x (⟨y, notMem_maximalIdeal.2 (hM hyM)⟩ :
      ((maximalIdeal S).comap (β i)).primeCompl), ?_⟩
    rw [IsLocalization.eq_mk'_iff_mul_eq, ← hy, hcβ, hcβ]
    exact toRing_mk' ..
  · obtain ⟨m, hm⟩ := (IsLocalization.map_eq_zero_iff M S _).1 ((hcβ i b).trans hb)
    obtain ⟨j, y, hy⟩ := hsurj m
    obtain ⟨k, hik, hjk⟩ := exists_ge_ge i j
    obtain ⟨l, hkl, hl⟩ := hzero k (f j k hjk y * f i k hik b) (by rw [map_mul, hc, hc, hy, hm])
    refine ⟨l, hik.trans hkl, f k l hkl (f j k hjk y), hM (by rw [hc, hc, hy]; exact m.2), ?_⟩
    rw [← DirectedSystem.map_map (f := (f · · ·)) hik hkl b, ← map_mul, hl]

end Colimit

/-- If `B` is of finite type over `ℤ`, its localization is essentially of finite type. -/
lemma essFiniteType_int [Algebra.FiniteType ℤ B] (β : B →ₐ[K] S) :
    Algebra.EssFiniteType ℤ (LocalizationComap β) :=
  have : Algebra.EssFiniteType B (LocalizationComap β) :=
    .of_isLocalization _ ((maximalIdeal S).comap β).primeCompl
  .comp ℤ B _

section Subalgebra

variable {Λ : Type*} [Preorder Λ] {A : Λ → Subalgebra K S} (hA : Monotone A)

/-- For `i ≤ j`, the map between the localizations of two members of an increasing family of
subalgebras of a local ring. -/
noncomputable def inclusion (i j : Λ) (h : i ≤ j) :
    LocalizationComap (A i).val →ₐ[K] LocalizationComap (A j).val :=
  map (Subalgebra.inclusion (hA h)) rfl

/-- The transition maps commute with the maps to `S`. -/
@[simp] lemma toRing_inclusion (i j : Λ) (h : i ≤ j) (x : LocalizationComap (A i).val) :
    toRing (A j).val (inclusion hA i j h x) = toRing (A i).val x :=
  toRing_map ..

/-- The localizations of the subalgebras `A i` form a directed system. -/
lemma directedSystem_inclusion :
    DirectedSystem (fun i ↦ LocalizationComap (A i).val) (inclusion hA · · ·) :=
  have : DirectedSystem (fun i ↦ A i) fun _ _ h ↦ Subalgebra.inclusion (hA h) :=
    ⟨fun _ _ ↦ rfl, fun _ _ _ _ _ _ ↦ rfl⟩
  directedSystem (fun _ _ h ↦ Subalgebra.inclusion (hA h)) fun _ _ _ ↦ rfl

end Subalgebra

end LocalizationComap

end IsLocalRing

open IsLocalRing LocalizationComap in
/-- Let `R` be a local algebra over a ring `K` of finite type over `ℤ`. Then `R` is the directed
union of local `K`-algebras essentially of finite type over `ℤ` with local inclusions. -/
theorem IsLocalRing.exists_directedSystem_algebra (K : Type*) (R : Type u) [CommRing K]
    [Algebra.FiniteType ℤ K] [CommRing R] [IsLocalRing R] [Algebra K R] :
    ∃ (Λ : Type u) (_ : Preorder Λ) (_ : Nonempty Λ) (_ : IsDirected Λ (· ≤ ·)) (G : Λ → Type u)
      (_ : ∀ i, CommRing (G i)) (_ : ∀ i, IsLocalRing (G i)) (_ : ∀ i, Algebra K (G i))
      (f : ∀ i j, i ≤ j → G i →ₐ[K] G j) (g : ∀ i, G i →ₐ[K] R),
      DirectedSystem G (fun i j h ↦ f i j h) ∧ (∀ i j h, IsLocalHom (f i j h).toRingHom) ∧
      (∀ i, IsLocalHom (g i).toRingHom) ∧ (∀ i j h x, g j (f i j h x) = g i x) ∧
      (∀ x, ∃ i y, g i y = x) ∧ (∀ i, Function.Injective (g i)) ∧
      ∀ i, Algebra.EssFiniteType ℤ (G i) := by
  classical
  obtain ⟨A, hA, hsurj, hfin⟩ : ∃ A : Finset R → Subalgebra K R, Monotone A ∧
      (∀ x, ∃ s, x ∈ A s) ∧ ∀ s, Algebra.FiniteType ℤ (A s) :=
    ⟨fun s ↦ Algebra.adjoin K (s : Set R), fun _ _ h ↦ Algebra.adjoin_mono (Finset.coe_subset.2 h),
      fun x ↦ ⟨{x}, Algebra.subset_adjoin (by simp)⟩,
      fun s ↦ .trans ‹Algebra.FiniteType ℤ K› (.adjoin_of_finite s.finite_toSet)⟩
  refine ⟨Finset R, inferInstance, inferInstance, inferInstance,
    fun s ↦ LocalizationComap (A s).val, inferInstance, inferInstance, inferInstance, inclusion hA,
    fun s ↦ toRing (A s).val, directedSystem_inclusion hA, fun _ _ _ ↦ isLocalHom_map _ _,
    fun _ ↦ isLocalHom_toRing _, toRing_inclusion hA, fun x ↦ ?_,
    fun _ ↦ toRing_injective Subtype.val_injective, fun s ↦ ?_⟩
  · obtain ⟨s, hs⟩ := hsurj x
    exact ⟨s, algebraMap (A s) _ ⟨x, hs⟩, toRing_algebraMap ..⟩
  · have := hfin s
    convert essFiniteType_int (A s).val
    exact Subsingleton.elim _ _

/-- **Stacks 00QT.** Every local ring is the colimit of a directed system of local rings,
essentially of finite type over `ℤ`, and local homomorphisms. -/
@[sga "3 X 4.4" "partial"]
theorem exists_directed_colimit_essFiniteType_int (R : Type u) [CommRing R] [IsLocalRing R] :
    ∃ (Λ : Type u) (_ : Preorder Λ) (_ : Nonempty Λ) (_ : IsDirected Λ (· ≤ ·))
      (Robj : Λ → Type u) (_ : ∀ i, CommRing (Robj i)) (_ : ∀ i, IsLocalRing (Robj i))
      (fR : ∀ i j, i ≤ j → Robj i →+* Robj j),
      (DirectedSystem Robj (fun i j h ↦ (fR i j h : Robj i → Robj j))) ∧
      (∀ i j (hij : i ≤ j), IsLocalHom (fR i j hij)) ∧
      (∀ i, Algebra.EssFiniteType ℤ (Robj i)) ∧
      (∃ (eR : Ring.DirectLimit Robj (fun i j h ↦ (fR i j h : Robj i → Robj j)) ≃+* R),
        ∀ i, IsLocalHom ((eR.toRingHom).comp (Ring.DirectLimit.of Robj _ i))) := by
  obtain ⟨Λ, _, _, _, G, _, _, _, f, g, hdir, hf, hg, hgf, hsurj, hinj, hess⟩ :=
    IsLocalRing.exists_directedSystem_algebra ℤ R
  obtain ⟨e, he⟩ := Ring.DirectLimit.exists_ringEquiv_of_surjective
    (fun i j h ↦ (f i j h).toRingHom) (fun i ↦ (g i).toRingHom) hgf hsurj
    fun i x hx ↦ ⟨i, le_rfl, (congrArg _ (hinj i (hx.trans (map_zero (g i)).symm))).trans
      (map_zero _)⟩
  refine ⟨Λ, inferInstance, inferInstance, inferInstance, G, inferInstance, inferInstance,
    fun i j h ↦ (f i j h).toRingHom, hdir, hf, hess, e, fun i ↦ ?_⟩
  exact (RingHom.ext (he i) : e.toRingHom.comp (Ring.DirectLimit.of _ _ i) = _) ▸ hg i
