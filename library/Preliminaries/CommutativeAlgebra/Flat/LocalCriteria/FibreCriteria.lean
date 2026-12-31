/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/Flat/LocalCriteria/FibreCriteria.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.CategoryTheory.Quotient
public import Mathlib.RingTheory.PicardGroup
public import Mathlib.RingTheory.Regular.RegularSequence
public import Mathlib.RingTheory.TotallySplit
public import Preliminaries.CommutativeAlgebra.Flat.LocalCriteria.SquareZeroCriterion
public import Preliminaries.Tags.EgaSgaAttribute
import all Preliminaries.CommutativeAlgebra.Flat.LocalCriteria.SquareZeroTor
import all Preliminaries.CommutativeAlgebra.Flat.LocalCriteria.SquareZeroCriterion

/-!
# Flatness, regular sequences and exactness from the fibre

Let `R → S` be a local homomorphism of Noetherian local rings with closed fibre `S/𝔪S`.

## Main results

* `Module.Flat.injective_and_flat_quotient_range_of_injective_mapQ`: a map from a finite `S`-module
to a flat `R`-module that is injective modulo `𝔪` is injective with flat cokernel.
* `Module.Flat.isRegular_and_flat_quotient_ofList_take_of_isRegular_maximalIdeal`: a sequence in a
  flat `S` that is regular in `S/𝔪S` is regular with flat quotients.
* `Module.Flat.free_and_flat_of_free_maximalIdeal`: a finite `S`-module, flat over `R`, is free if
  its fibre is free.
* `Module.Flat.ker_eq_range_and_flat_quotient_range_of_mem_sup_smul_top`: a complex is exact if its
  fibre is.

## References

* [Stacks Project, Tag 00ME](https://stacks.math.columbia.edu/tag/00ME)
* [Stacks Project, Tag 00MF](https://stacks.math.columbia.edu/tag/00MF)
* [Stacks Project, Tag 00MG](https://stacks.math.columbia.edu/tag/00MG)
* [Stacks Project, Tag 00MH](https://stacks.math.columbia.edu/tag/00MH)
-/

@[expose] public section

section

universe u v w

section

open Function TensorProduct IsLocalRing

namespace DCAG.Flatness.LocalCriterion

/-- The fibre of a quotient is the quotient of the fibre: the class of `x` lies in `J(M/p)` exactly
when `x` lies in `JM + p`. -/
private lemma mk_mem_smul_top_iff {A B : Type*} [CommRing A] [AddCommGroup B] [Module A B]
    (J : Ideal A) (p : Submodule A B) (x : B) :
    (Submodule.Quotient.mk x : B ⧸ p) ∈ J • (⊤ : Submodule A (B ⧸ p)) ↔
      x ∈ J • (⊤ : Submodule A B) ⊔ p := by
  have hmap : J • (⊤ : Submodule A (B ⧸ p)) = Submodule.map p.mkQ (J • ⊤) := by
    rw [Submodule.map_smul'', Submodule.map_top, Submodule.range_mkQ]
  rw [hmap, ← Submodule.mkQ_apply, ← Submodule.mem_comap, Submodule.comap_map_mkQ, sup_comm]

section Noetherian

variable {R S N M : Type*} [CommRing R] [CommRing S] [IsLocalRing R] [IsLocalRing S] [Algebra R S]
  [IsLocalHom (algebraMap R S)] [IsNoetherianRing S] [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module R N] [Module S N] [IsScalarTower R S N]

/-- Krull's intersection theorem for the finite `S`-module `N/IN`, whose `𝔪S`-adic filtration is
the image of the filtration by `𝔪ⁿ + I`, turns
`DCAG.Flatness.LocalCriterion.comap_smul_top_pow_add_le` into `u⁻¹(IM) ⊆ IN`. -/
private lemma comap_smul_top_le [Module.Flat R M] [Module.Finite S N] (u : N →ₗ[R] M)
    (hu : Injective (u.lTensor (R ⧸ maximalIdeal R))) (I : Ideal R) :
    ((I • (⊤ : Submodule R M)).comap u) ≤ I • (⊤ : Submodule R N) := by
  have hmax := IsLocalRing.maximalIdeal.isMaximal R
  set 𝔪 := maximalIdeal R
  intro y hy
  rw [Submodule.mem_comap] at hy
  -- `IN` is an `S`-submodule of `N`, so Krull's intersection theorem applies to `N/IN`.
  set K : Submodule S N := (I.map (algebraMap R S)) • ⊤ with hK
  rw [← Module.Flat.mem_map_smul_top_iff (S := S) I y, ← hK]
  have : Module.Finite S (N ⧸ K) := Module.Finite.of_surjective K.mkQ (Submodule.mkQ_surjective K)
  have hmk : K.mkQ y = 0 := by
    have hmem : K.mkQ y ∈
        ⨅ n : ℕ, (𝔪.map (algebraMap R S)) ^ n • (⊤ : Submodule S (N ⧸ K)) := by
      rw [Submodule.mem_iInf]
      intro n
      have h1 : y ∈ (𝔪 ^ n + I) • (⊤ : Submodule R N) :=
        comap_smul_top_pow_add_le u hu I n (Submodule.smul_mono_left le_sup_right hy)
      rw [Ideal.add_eq_sup, Submodule.sup_smul, Submodule.mem_sup] at h1
      obtain ⟨y₁, hy₁, y₂, hy₂, rfl⟩ := h1
      rw [Submodule.mkQ_apply, mk_mem_smul_top_iff]
      refine Submodule.add_mem_sup ?_ ((Module.Flat.mem_map_smul_top_iff (S := S) I y₂).2 hy₂)
      rw [← Ideal.map_pow]
      exact (Module.Flat.mem_map_smul_top_iff (S := S) (𝔪 ^ n) y₁).2 hy₁
    rwa [Ideal.iInf_pow_smul_eq_bot_of_isLocalRing (M := N ⧸ K) _
      (IsLocalRing.map_maximalIdeal_lt_top (algebraMap R S)).ne] at hmem
  rwa [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at hmk

end Noetherian

section Fibre

variable {R N M : Type*} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]

/-- If the fibre `N/IN → M/IM` of `u` is injective, then so is `R/I ⊗ u`. -/
private lemma injective_lTensor_of_injective_mapQ {I : Ideal R} (u : N →ₗ[R] M)
    (hu : Injective (Submodule.mapQ (I • (⊤ : Submodule R N)) (I • (⊤ : Submodule R M)) u
      (Submodule.smul_top_le_comap_smul_top I u))) :
    Injective (u.lTensor (R ⧸ I)) := by
  have hmkN : Surjective (TensorProduct.mk R (R ⧸ I) N 1) := by
    rw [← TensorProduct.quotTensorEquivQuotSMul_symm_comp_mkQ]
    exact (TensorProduct.quotTensorEquivQuotSMul N I).symm.surjective.comp
      (Submodule.mkQ_surjective _)
  rw [injective_iff_map_eq_zero]
  intro z hz
  obtain ⟨y, rfl⟩ := hmkN z
  rw [show (u.lTensor (R ⧸ I)) (TensorProduct.mk R (R ⧸ I) N 1 y)
      = TensorProduct.mk R (R ⧸ I) M 1 (u y) from by simp,
    ← LinearMap.mem_ker, LinearMap.ker_tensorProductMk] at hz
  have h3 : (I • (⊤ : Submodule R N)).mkQ y = 0 := by
    refine hu ?_
    rw [map_zero, Submodule.mkQ_apply, Submodule.mapQ_apply]
    exact (Submodule.Quotient.mk_eq_zero _).2 hz
  rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at h3
  rw [← LinearMap.mem_ker, LinearMap.ker_tensorProductMk]
  exact h3

end Fibre

open IsLocalRing in
/-- Let `R → S` be a local homomorphism of local rings with `S` Noetherian and let `u : N → M` be a
map of `R`-modules from a finite `S`-module to a flat `R`-module. If `N/𝔪N → M/𝔪M` is injective,
then `u` is injective and `M/u(N)` is flat over `R`. -/
@[stacks 00ME, ega "III 4.6.7.1"]
theorem
    _root_.Module.Flat.injective_and_flat_quotient_range_of_injective_mapQ
    {R S N M : Type*} [CommRing R] [CommRing S] [IsLocalRing R] [IsLocalRing S] [Algebra R S]
    [IsLocalHom (algebraMap R S)] [IsNoetherianRing S]
    [AddCommGroup M] [Module R M] [Module.Flat R M]
    [AddCommGroup N] [Module R N] [Module S N] [IsScalarTower R S N] [Module.Finite S N]
    (u : N →ₗ[R] M)
    (hu : Function.Injective (Submodule.mapQ (maximalIdeal R • (⊤ : Submodule R N))
      (maximalIdeal R • (⊤ : Submodule R M)) u
      (Submodule.smul_top_le_comap_smul_top (maximalIdeal R) u))) :
    Function.Injective u ∧ Module.Flat R (M ⧸ LinearMap.range u) := by
  have hkey := comap_smul_top_le (S := S) u (injective_lTensor_of_injective_mapQ u hu)
  refine ⟨?_, flat_quotient_range_of_comap_smul_top_le u hkey⟩
  have h := hkey ⊥
  rw [Submodule.bot_smul, Submodule.bot_smul, le_bot_iff] at h
  exact LinearMap.ker_eq_bot.1 h

end DCAG.Flatness.LocalCriterion

end

/-! ### Nonzerodivisors -/

section

namespace DCAG.Flatness.FibreNonZeroDivisor

/-- The map induced by `g` on the quotients `M ⧸ p → N ⧸ q` is injective if and only if `g` reflects
membership, that is when `q.comap g ≤ p`. -/
lemma mapQ_injective_iff {R M N : Type*} [Ring R] [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] {p : Submodule R M} {q : Submodule R N} {g : M →ₗ[R] N}
    (h : p ≤ q.comap g) :
    Function.Injective (Submodule.mapQ p q g h) ↔ q.comap g ≤ p := by
  rw [← LinearMap.ker_eq_bot, Submodule.ker_mapQ, eq_bot_iff, Submodule.map_le_iff_le_comap,
    Submodule.comap_bot, Submodule.ker_mkQ]

section

variable {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]

/-- If the class of `f` is a nonzerodivisor in `S/IS`, then multiplication by `f` is injective on
`S/IS`. -/
private lemma injective_mapQ_mul_of_mem_nonZeroDivisors (I : Ideal R) {f : S}
    (hf : Ideal.Quotient.mk (Ideal.map (algebraMap R S) I) f ∈
      nonZeroDivisors (S ⧸ Ideal.map (algebraMap R S) I)) :
    Function.Injective (Submodule.mapQ (I • (⊤ : Submodule R S)) (I • (⊤ : Submodule R S))
      ((LinearMap.mul S S f).restrictScalars R)
      (Submodule.smul_top_le_comap_smul_top I _)) := by
  refine (mapQ_injective_iff _).2 fun x hx ↦ ?_
  simp only [Submodule.mem_comap, LinearMap.restrictScalars_apply, LinearMap.mul_apply',
    Ideal.smul_top_eq_map, Submodule.restrictScalars_mem, ← Ideal.Quotient.eq_zero_iff_mem,
    map_mul] at hx ⊢
  exact (mem_nonZeroDivisors_iff.1 hf).1 _ hx

/-- The cokernel of multiplication by `f` on an `R`-algebra `S`: the range of `f · : S → S`, viewed
as an `R`-submodule of `S`, is the ideal `fS` with its scalars restricted to `R`. -/
private lemma range_restrictScalars_mul (f : S) :
    LinearMap.range ((LinearMap.mul S S f).restrictScalars R)
      = Submodule.restrictScalars R (Ideal.span {f}) := by
  rw [LinearMap.range_restrictScalars, Ideal.range_mul']

end

/-- Let `R → S` be a flat local homomorphism of Noetherian local rings. If `f ∈ S` is a
nonzerodivisor in `S/𝔪S`, then it is one in `S` and `S/fS` is flat over `R`. -/
@[stacks 00MF,
  sga "3 V 7.2"]
theorem
    _root_.Module.Flat.mem_nonZeroDivisors_and_flat_quotient_span_singleton
    {R S : Type*} [CommRing R] [CommRing S] [IsLocalRing R] [IsLocalRing S] [Algebra R S]
    [IsLocalHom (algebraMap R S)] [IsNoetherianRing S] [Module.Flat R S]
    {f : S}
    (hf : Ideal.Quotient.mk (Ideal.map (algebraMap R S) (IsLocalRing.maximalIdeal R)) f ∈
      nonZeroDivisors (S ⧸ Ideal.map (algebraMap R S) (IsLocalRing.maximalIdeal R))) :
    f ∈ nonZeroDivisors S ∧ Module.Flat R (S ⧸ Ideal.span {f}) := by
  obtain ⟨hinj, hflat⟩ :=
    Module.Flat.injective_and_flat_quotient_range_of_injective_mapQ
      (S := S) ((LinearMap.mul S S f).restrictScalars R)
      (injective_mapQ_mul_of_mem_nonZeroDivisors _ hf)
  exact ⟨isRegular_iff_mem_nonZeroDivisors.1 (isLeftRegular_iff_isRegular.1 hinj),
    Module.Flat.of_linearEquiv
      ((Submodule.Quotient.restrictScalarsEquiv R (Ideal.span {f})).symm.trans
        (Submodule.quotEquivOfEq _ _ (range_restrictScalars_mul f).symm))⟩

end DCAG.Flatness.FibreNonZeroDivisor

end

section

namespace Module.Flat

/-- The map of `R`-fibres `N/IN → M/IM` induced by an `S`-linear map `u : N → M` over an `R`-algebra
`S` is injective if `u a ∈ (IS) • ⊤` forces `a ∈ (IS) • ⊤`, a condition on the `S`-side: the `R`-
and `S`-side fibres are quotients by submodules with the same elements. -/
lemma injective_mapQ_restrictScalars_of_forall_mem {R S M N : Type*} [CommRing R]
    [CommRing S] [Algebra R S] [AddCommGroup M] [Module R M] [Module S M] [IsScalarTower R S M]
    [AddCommGroup N] [Module R N] [Module S N] [IsScalarTower R S N] (I : Ideal R) (u : N →ₗ[S] M)
    (h : ∀ a : N, u a ∈ Ideal.map (algebraMap R S) I • (⊤ : Submodule S M) →
      a ∈ Ideal.map (algebraMap R S) I • (⊤ : Submodule S N)) :
    Function.Injective (Submodule.mapQ (I • (⊤ : Submodule R N)) (I • (⊤ : Submodule R M))
      (u.restrictScalars R) (Submodule.smul_top_le_comap_smul_top _ _)) := by
  refine (DCAG.Flatness.FibreNonZeroDivisor.mapQ_injective_iff _).2 fun a ha ↦ ?_
  rw [Submodule.mem_comap, LinearMap.restrictScalars_apply,
    ← mem_map_smul_top_iff (S := S)] at ha
  exact (mem_map_smul_top_iff (S := S) I a).1 (h a ha)

end Module.Flat

end

/-! ### Regular sequences -/

section

namespace Module.Flat

/-- Flatness over a base `R` passes to a quotient by a submodule that vanishes. -/
lemma quotient_of_eq_bot {R S M : Type*} [CommRing R] [CommRing S] [Algebra R S]
    [AddCommGroup M] [Module R M] [Module S M] [IsScalarTower R S M] [Module.Flat R M]
    {p : Submodule S M} (hp : p = ⊥) : Module.Flat R (M ⧸ p) :=
  .of_linearEquiv ((Submodule.quotEquivOfEqBot p hp).restrictScalars R)

end Module.Flat

end

section

namespace DCAG.Flatness.RegularSequenceQuotient

open RingTheory.Sequence
open scoped Pointwise

/-- Regularity of a sequence in a commutative ring is invariant under ring isomorphism. -/
lemma isRegular_ringEquiv_congr {A B : Type*} [CommRing A] [CommRing B] (e : A ≃+* B)
    (as : List A) : IsRegular A as ↔ IsRegular B (as.map e) :=
  AddEquiv.isRegular_congr (e := e.toAddEquiv) (List.forall₂_map_right_iff.mpr
    (List.forall₂_same.mpr fun r _ x ↦ by simp))

/-- A sequence `a :: as` in `A` is regular if and only if `a` is a nonzerodivisor and the image of
`as` in `A ⧸ (a)` is regular. -/
private lemma isRegular_cons_iff_mem_nonZeroDivisors {A : Type*} [CommRing A] (a : A)
    (as : List A) :
    IsRegular A (a :: as) ↔ a ∈ nonZeroDivisors A ∧
      IsRegular (A ⧸ Ideal.span {a}) (as.map (Ideal.Quotient.mk (Ideal.span {a}))) := by
  rw [isRegular_cons_iff']
  refine and_congr ?_ ?_
  · rw [← isLeftRegular_iff, isLeftRegular_iff_isRegular, isRegular_iff_mem_nonZeroDivisors]
  · have h : (a • (⊤ : Submodule A A)) = (Ideal.span {a} : Ideal A) := by
      rw [← Submodule.ideal_span_singleton_smul]; simp
    exact AddEquiv.isRegular_congr (e := (Submodule.quotEquivOfEq _ _ h).toAddEquiv)
      (List.forall₂_same.mpr (by
        intro r _ x
        obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective r
        induction x using Quotient.ind
        rfl))

/-- A commutative ring carrying a regular sequence in one of its quotients is nonzero: `IsRegular`
demands that the last quotient of the sequence be nonzero. -/
private lemma nontrivial_of_isRegular_quotient {A : Type*} [CommRing A] {I : Ideal A}
    {as : List (A ⧸ I)} (h : IsRegular (A ⧸ I) as) : Nontrivial A :=
  have := h.nontrivial
  (Ideal.Quotient.mk_surjective : Function.Surjective (Ideal.Quotient.mk I)).nontrivial

/-- A local homomorphism into a local ring `S` stays local after composing with a quotient map of
`S` onto a nonzero ring, that quotient being local as well. -/
private lemma isLocalHom_algebraMap_quotient {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]
    [IsLocalRing S] [IsLocalHom (algebraMap R S)] (J : Ideal S) [Nontrivial (S ⧸ J)] :
    IsLocalHom (algebraMap R (S ⧸ J)) := by
  have : IsLocalHom (Ideal.Quotient.mk J) := .of_surjective _ Ideal.Quotient.mk_surjective
  rw [← Ideal.Quotient.mk_comp_algebraMap]
  infer_instance

/-- The two ways of forming the fibre over `𝔪` of `R → S ⧸ (f)`: quotient the fibre of `R → S` by
the image of `f`, or quotient `S ⧸ (f)` by the image of `𝔪`. -/
private noncomputable def fibreQuotEquiv {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]
    (𝔪 : Ideal R) (f : S) :
    ((S ⧸ Ideal.map (algebraMap R S) 𝔪) ⧸
        Ideal.span {Ideal.Quotient.mk (Ideal.map (algebraMap R S) 𝔪) f}) ≃+*
      ((S ⧸ Ideal.span {f}) ⧸ Ideal.map (algebraMap R (S ⧸ Ideal.span {f})) 𝔪) :=
  (Ideal.quotEquivOfEq (by rw [Ideal.map_span, Set.image_singleton])).trans
    ((DoubleQuot.quotQuotEquivComm (Ideal.map (algebraMap R S) 𝔪) (Ideal.span {f})).trans
      (Ideal.quotEquivOfEq (by rw [Ideal.map_map, Ideal.Quotient.mk_comp_algebraMap])))

/-- `fibreQuotEquiv` carries the class of `x : S` to the class of `x`. -/
private lemma fibreQuotEquiv_mk_mk {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]
    (𝔪 : Ideal R) (f x : S) :
    fibreQuotEquiv 𝔪 f (Ideal.Quotient.mk _ (Ideal.Quotient.mk _ x)) =
      Ideal.Quotient.mk _ (Ideal.Quotient.mk (Ideal.span {f}) x) := rfl

/-- A sequence in the fibre of `R → S` is regular modulo the image of `f` if and only if its image
in the fibre of `R → S ⧸ (f)` is regular. This is the identification of the two fibres,
`fibreQuotEquiv`, read on sequences. It serves the induction on the length of the sequence in
`Module.Flat.isRegular_and_flat_quotient_ofList_take_of_isRegular_maximalIdeal`. -/
private lemma isRegular_fibre_quotient_span_singleton_iff {R S : Type*} [CommRing R] [CommRing S]
    [Algebra R S] (𝔪 : Ideal R) (f : S) (l : List S) :
    IsRegular ((S ⧸ Ideal.map (algebraMap R S) 𝔪) ⧸
        Ideal.span {Ideal.Quotient.mk (Ideal.map (algebraMap R S) 𝔪) f})
      ((l.map (Ideal.Quotient.mk (Ideal.map (algebraMap R S) 𝔪))).map (Ideal.Quotient.mk
        (Ideal.span {Ideal.Quotient.mk (Ideal.map (algebraMap R S) 𝔪) f}))) ↔
      IsRegular ((S ⧸ Ideal.span {f}) ⧸ Ideal.map (algebraMap R (S ⧸ Ideal.span {f})) 𝔪)
        ((l.map (Ideal.Quotient.mk (Ideal.span {f}))).map (Ideal.Quotient.mk
          (Ideal.map (algebraMap R (S ⧸ Ideal.span {f})) 𝔪))) := by
  rw [isRegular_ringEquiv_congr (fibreQuotEquiv 𝔪 f)]
  simp only [List.map_map, Function.comp_def, fibreQuotEquiv_mk_mk]

/-- The partial quotients of `S` along `f :: l` are flat over `R` if `S` is and the partial
quotients of `S ⧸ (f)` along the image of `l` are, since `S ⧸ (f, l₁, …, l_i)` is
`(S ⧸ (f)) ⧸ (l̄₁, …, l̄_i)`. -/
private lemma flat_quotient_ofList_take_cons {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]
    [Module.Flat R S] (f : S) (l : List S)
    (h : ∀ i, Module.Flat R ((S ⧸ Ideal.span {f}) ⧸
      Ideal.ofList ((l.map (Ideal.Quotient.mk (Ideal.span {f}))).take i))) :
    ∀ i, Module.Flat R (S ⧸ Ideal.ofList ((f :: l).take i))
  | 0 => Module.Flat.quotient_of_eq_bot (by simp)
  | i + 1 => by
    have hi : Module.Flat R ((S ⧸ Ideal.span {f}) ⧸
        Ideal.map (Ideal.Quotient.mk (Ideal.span {f})) (Ideal.ofList (l.take i))) := by
      have := h i; rwa [← List.map_take, ← Ideal.map_ofList] at this
    have e : (S ⧸ (Ideal.span {f} ⊔ Ideal.ofList (l.take i))) ≃ₗ[R]
        ((S ⧸ Ideal.span {f}) ⧸
          Ideal.map (Ideal.Quotient.mk (Ideal.span {f})) (Ideal.ofList (l.take i))) :=
      (DoubleQuot.quotQuotEquivQuotSupₐ R (Ideal.span {f})
        (Ideal.ofList (l.take i))).symm.toLinearEquiv
    rw [List.take_succ_cons, Ideal.ofList_cons]
    exact .of_linearEquiv e

open Module.Flat in
/-- Let `R → S` be a flat local homomorphism of Noetherian local rings. If the images of
`f_1, …, f_n` form a regular sequence on `S/𝔪S`, then the sequence is regular on `S` and each
`S/(f_1, …, f_i)` is flat over `R`. -/
private theorem isRegular_and_flat_quotient_take (n : ℕ) :
    ∀ {R : Type u} {S : Type v} [CommRing R] [CommRing S] [IsLocalRing R] [IsLocalRing S]
      [Algebra R S] [IsLocalHom (algebraMap R S)] [IsNoetherianRing R] [IsNoetherianRing S]
      [Module.Flat R S] (fs : List S), fs.length = n →
      IsRegular (S ⧸ Ideal.map (algebraMap R S) (IsLocalRing.maximalIdeal R))
        (fs.map (Ideal.Quotient.mk (Ideal.map (algebraMap R S) (IsLocalRing.maximalIdeal R)))) →
      IsRegular S fs ∧ ∀ i, Module.Flat R (S ⧸ Ideal.ofList (fs.take i)) := by
  induction n with
  | zero =>
    intro R S _ _ _ _ _ _ _ _ _ fs hlen _
    obtain rfl := List.eq_nil_of_length_eq_zero hlen
    exact ⟨.nil S S, fun _ ↦ Module.Flat.quotient_of_eq_bot (by simp)⟩
  | succ n ih =>
    intro R S _ _ _ _ _ _ _ _ _ fs hlen hfs
    obtain ⟨f, l, rfl⟩ := List.exists_of_length_succ fs hlen
    rw [List.map_cons, isRegular_cons_iff_mem_nonZeroDivisors] at hfs
    obtain ⟨hfnzd, hflat⟩ :=
      mem_nonZeroDivisors_and_flat_quotient_span_singleton
        (S := S) hfs.1
    -- The fibre of `R → S ⧸ (f)` is the fibre of `R → S` modulo the image of `f`.
    have hfib := (isRegular_fibre_quotient_span_singleton_iff
      (IsLocalRing.maximalIdeal R) f l).mp hfs.2
    -- so `S ⧸ (f)` is again a Noetherian local ring, flat and local over `R`.
    have : Nontrivial (S ⧸ Ideal.span {f}) := nontrivial_of_isRegular_quotient hfib
    have : IsLocalRing (S ⧸ Ideal.span {f}) :=
      IsLocalRing.of_surjective' _ Ideal.Quotient.mk_surjective
    have : IsLocalHom (algebraMap R (S ⧸ Ideal.span {f})) := isLocalHom_algebraMap_quotient _
    obtain ⟨hreg, hflats⟩ :=
      ih (l.map (Ideal.Quotient.mk (Ideal.span {f}))) (by simpa using hlen) hfib
    exact ⟨(isRegular_cons_iff_mem_nonZeroDivisors f l).mpr ⟨hfnzd, hreg⟩,
      flat_quotient_ofList_take_cons f l hflats⟩

/-- Let `R → S` be a flat local homomorphism of Noetherian local rings. If the images of
`f₁, …, f_c ∈ S` in `S/𝔪S` form a regular sequence, then `f₁, …, f_c` is regular in `S` and each
`S/(f₁, …, f_i)` is flat over `R`. See also [EGA, IV 11.3.8], [EGA, 0 15.1.16]. -/
@[stacks 00MG]
theorem _root_.Module.Flat.isRegular_and_flat_quotient_ofList_take_of_isRegular_maximalIdeal
    {R S : Type*} [CommRing R] [CommRing S] [IsLocalRing R] [IsLocalRing S] [Algebra R S]
    [IsLocalHom (algebraMap R S)] [IsNoetherianRing R] [IsNoetherianRing S] [Module.Flat R S]
    {fs : List S}
    (hfs : RingTheory.Sequence.IsRegular
      (S ⧸ Ideal.map (algebraMap R S) (IsLocalRing.maximalIdeal R))
      (fs.map (Ideal.Quotient.mk (Ideal.map (algebraMap R S) (IsLocalRing.maximalIdeal R))))) :
    RingTheory.Sequence.IsRegular S fs ∧
      ∀ i, Module.Flat R (S ⧸ Ideal.ofList (fs.take i)) :=
  isRegular_and_flat_quotient_take fs.length fs rfl hfs

end DCAG.Flatness.RegularSequenceQuotient

end

/-! ### Free modules -/

section

namespace DCAG.Flatness.FreeFromFreeFibre

open IsLocalRing Module.Flat

/-- A tuple over a finite index type all of whose entries lie in `I` lies in `I • ⊤`. -/
private theorem mem_smul_top_of_forall_mem {S ι : Type*} [CommRing S] [Finite ι] {I : Ideal S}
    {a : ι → S} (ha : ∀ i, a i ∈ I) : a ∈ I • (⊤ : Submodule S (ι → S)) := by
  classical
  cases nonempty_fintype ι
  rw [← Finset.univ_sum_single a]
  refine Submodule.sum_mem _ fun i _ ↦ ?_
  have h : Pi.single i (a i) = a i • (Pi.single i 1 : ι → S) := by
    ext j; by_cases h : j = i <;> simp [h]
  rw [h]
  exact Submodule.smul_mem_smul (ha i) Submodule.mem_top

section Fibre

variable {S M ι : Type*} [CommRing S] [AddCommGroup M] [Module S M] [Fintype ι]

/-- Reducing modulo `I` the map `S^ι → M` defined by a family `x` gives the map `(S/I)^ι → M/IM`
defined by the reductions of the `x i`. -/
private theorem mkQ_linearCombination (I : Ideal S) (x : ι → M) (a : ι → S) :
    (I • (⊤ : Submodule S M)).mkQ (Fintype.linearCombination S x a)
      = Fintype.linearCombination (S ⧸ I) (fun i ↦ (I • (⊤ : Submodule S M)).mkQ (x i))
          (fun i ↦ Ideal.Quotient.mk I (a i)) := by
  simp [Fintype.linearCombination_apply]

/-- The map `S^ι → M` defined by a basis of `M` is surjective. -/
private theorem surjective_linearCombination_basis (b : Module.Basis ι S M) :
    Function.Surjective (Fintype.linearCombination S b) :=
  fun y ↦ ⟨b.repr y, by rw [Fintype.linearCombination_apply]; exact b.sum_repr y⟩

/-- Nakayama's lemma for a family: a finite family `x` generates a finite `S`-module `M` if
its reductions generate the fibre `M/IM` over `S/I`, for `I` inside the Jacobson radical of `S`. -/
private theorem surjective_linearCombination_of_surjective_linearCombination_mkQ
    [Module.Finite S M] {I : Ideal S} (hI : I ≤ Ideal.jacobson ⊥) (x : ι → M)
    (hx : Function.Surjective (Fintype.linearCombination (S ⧸ I)
      fun i ↦ (I • (⊤ : Submodule S M)).mkQ (x i))) :
    Function.Surjective (Fintype.linearCombination S x) := by
  refine LinearMap.surjective_of_surjective_comp_mkQ _ I hI fun z ↦ ?_
  obtain ⟨c, hc⟩ := hx z
  choose a ha using fun i ↦ Ideal.Quotient.mk_surjective (I := I) (c i)
  exact ⟨a, by rw [LinearMap.comp_apply, mkQ_linearCombination]; simpa [ha] using hc⟩

/-- If the reductions of a family `x` are linearly independent over `S/I`, then a combination
`∑ aᵢ xᵢ` lying in `IM` has all its coefficients in `I`. -/
private theorem mem_of_linearCombination_mem_smul_top {I : Ideal S} {x : ι → M}
    (hx : LinearIndependent (S ⧸ I) fun i ↦ (I • (⊤ : Submodule S M)).mkQ (x i)) {a : ι → S}
    (ha : Fintype.linearCombination S x a ∈ I • (⊤ : Submodule S M)) (i : ι) : a i ∈ I := by
  rw [Fintype.linearIndependent_iff] at hx
  refine Ideal.Quotient.eq_zero_iff_mem.mp (hx (fun i ↦ Ideal.Quotient.mk I (a i)) ?_ i)
  rw [← Fintype.linearCombination_apply, ← mkQ_linearCombination]
  simpa using ha

end Fibre

/-- Let `M` be flat over `R` and let `x : ι → M` be a finite family that is linearly independent
over `S/𝔪S` modulo `𝔪M`. Then `S^ι → M` is injective. -/
private theorem injective_linearCombination_of_linearIndependent_mkQ {R S M ι : Type*}
    [CommRing R] [CommRing S] [IsLocalRing R] [IsLocalRing S] [Algebra R S]
    [IsLocalHom (algebraMap R S)] [IsNoetherianRing S] [AddCommGroup M] [Module R M] [Module S M]
    [IsScalarTower R S M] [Module.Flat R M] [Fintype ι] {x : ι → M}
    (hx : LinearIndependent (S ⧸ Ideal.map (algebraMap R S) (maximalIdeal R))
      fun i ↦ (Ideal.map (algebraMap R S) (maximalIdeal R) • (⊤ : Submodule S M)).mkQ (x i)) :
    Function.Injective (Fintype.linearCombination S x) :=
  (injective_and_flat_quotient_range_of_injective_mapQ
    (S := S) (N := ι → S) ((Fintype.linearCombination S x).restrictScalars R)
    (injective_mapQ_restrictScalars_of_forall_mem _ _ fun _ ha ↦
      mem_smul_top_of_forall_mem fun i ↦ mem_of_linearCombination_mem_smul_top hx ha i)).1

/-- A nonzero module over an `R`-algebra `S` that is `S`-linearly isomorphic to a product of copies
of `S` has `S` as a direct summand, so flatness over `R` descends from it to `S`. The product is
over a nonempty index type precisely because the module is nonzero. -/
private theorem flat_of_linearEquiv_pi {R S M ι : Type*} [CommRing R] [CommRing S] [Algebra R S]
    [AddCommGroup M] [Module R M] [Module S M] [IsScalarTower R S M] [Nontrivial M]
    [Module.Flat R M] (e : (ι → S) ≃ₗ[S] M) : Module.Flat R S := by
  classical
  have : Module.Flat R (ι → S) := Module.Flat.of_linearEquiv (e.restrictScalars R)
  rcases isEmpty_or_nonempty ι with h | h
  · exact absurd e.toEquiv.symm.subsingleton (not_subsingleton M)
  · obtain ⟨i⟩ := h
    exact Module.Flat.of_retract (LinearMap.single R (fun _ : ι ↦ S) i) (LinearMap.proj i)
      (by ext s; simp)

/-- Let `R → S` be a local homomorphism of Noetherian local rings and let `M ≠ 0` be a finite
`S`-module, flat over `R`. If `M/𝔪M` is free over `S/𝔪S`, then `M` is free over `S` and `S` is flat
over `R`. See also [EGA, 0 10.1.3]. -/
@[stacks 00MH]
theorem _root_.Module.Flat.free_and_flat_of_free_maximalIdeal
    {R S M : Type*} [CommRing R] [CommRing S] [IsLocalRing R] [IsLocalRing S] [Algebra R S]
    [IsLocalHom (algebraMap R S)] [IsNoetherianRing R] [IsNoetherianRing S]
    [AddCommGroup M] [Module R M] [Module S M] [IsScalarTower R S M] [Module.Finite S M]
    [Nontrivial M] [Module.Flat R M]
    (hM : Module.Free (S ⧸ Ideal.map (algebraMap R S) (IsLocalRing.maximalIdeal R))
      (M ⧸ Ideal.map (algebraMap R S) (IsLocalRing.maximalIdeal R) • (⊤ : Submodule S M))) :
    Module.Free S M ∧ Module.Flat R S := by
  classical
  set J : Ideal S := Ideal.map (algebraMap R S) (maximalIdeal R)
  -- a basis of the fibre `M/𝔪M` over `S/𝔪S`, and a lift `x` of it to `M`
  set ι := Module.Free.ChooseBasisIndex (S ⧸ J) (M ⧸ J • (⊤ : Submodule S M))
  have : Fintype ι := Module.Free.ChooseBasisIndex.fintype _ _
  set b := Module.Free.chooseBasis (S ⧸ J) (M ⧸ J • (⊤ : Submodule S M))
  choose x hx using fun i : ι ↦ Submodule.Quotient.mk_surjective (J • (⊤ : Submodule S M)) (b i)
  have hxb : (fun i ↦ (J • (⊤ : Submodule S M)).mkQ (x i)) = b := funext hx
  have hbij : Function.Bijective (Fintype.linearCombination S x) :=
    ⟨injective_linearCombination_of_linearIndependent_mkQ (by rw [hxb]; exact b.linearIndependent),
      surjective_linearCombination_of_surjective_linearCombination_mkQ
        ((map_maximalIdeal_le (algebraMap R S)).trans
          (jacobson_eq_maximalIdeal (⊥ : Ideal S) bot_ne_top).ge) x
        (by rw [hxb]; exact surjective_linearCombination_basis b)⟩
  have e : (ι → S) ≃ₗ[S] M := LinearEquiv.ofBijective _ hbij
  exact ⟨Module.Free.of_equiv e, flat_of_linearEquiv_pi e⟩

end DCAG.Flatness.FreeFromFreeFibre

end

/-! ### Exact complexes -/

section

namespace DCAG.Flatness.LocalExactnessCriterion

open CategoryTheory Limits IsLocalRing TensorProduct

/-! ### The local criterion at one index of a complex -/

/-- Let `R → S` be a local homomorphism of local rings with `S` Noetherian and let `P →[g] N →[f] M`
be a complex of `S`-modules with `N` finite over `S` and `M` flat over `R`. If `f x ∈ 𝔪M` implies
`x ∈ 𝔪N + g(P)`, then `Ker f = Im g` and `M/f(N)` is flat over `R`. See also [EGA, IV 11.3.7],
[EGA, 0 10.2.4]. -/
theorem _root_.Module.Flat.ker_eq_range_and_flat_quotient_range_of_mem_sup_smul_top
    {R S P N M : Type*} [CommRing R] [CommRing S] [IsLocalRing R] [IsLocalRing S] [Algebra R S]
    [IsLocalHom (algebraMap R S)] [IsNoetherianRing S]
    [AddCommGroup P] [Module S P]
    [AddCommGroup N] [Module R N] [Module S N] [IsScalarTower R S N] [Module.Finite S N]
    [AddCommGroup M] [Module R M] [Module S M] [IsScalarTower R S M] [Module.Flat R M]
    (g : P →ₗ[S] N) (f : N →ₗ[S] M) (hfg : f ∘ₗ g = 0)
    (hex : ∀ x : N, f x ∈ Ideal.map (algebraMap R S) (maximalIdeal R) • (⊤ : Submodule S M) →
      x ∈ Ideal.map (algebraMap R S) (maximalIdeal R) • (⊤ : Submodule S N) ⊔ LinearMap.range g) :
    LinearMap.ker f = LinearMap.range g ∧ Module.Flat R (M ⧸ LinearMap.range f) := by
  have hle : LinearMap.range g ≤ LinearMap.ker f := LinearMap.range_le_ker_iff.mpr hfg
  obtain ⟨hinj, hflat⟩ :=
    Module.Flat.injective_and_flat_quotient_range_of_injective_mapQ
      (S := S) ((Submodule.liftQ _ f hle).restrictScalars R)
      (Module.Flat.injective_mapQ_restrictScalars_of_forall_mem (S := S) _ _ fun q hq ↦ by
        obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ q
        exact (DCAG.Flatness.LocalCriterion.mk_mem_smul_top_iff _ _ x).mpr (hex x hq))
  have hinj' : Function.Injective (Submodule.liftQ (LinearMap.range g) f hle) := hinj
  rw [LinearMap.range_restrictScalars, Submodule.range_liftQ] at hflat
  exact ⟨(LinearMap.ker_eq_bot_range_liftQ_iff hle).mp (LinearMap.ker_eq_bot.mpr hinj'), hflat⟩

end DCAG.Flatness.LocalExactnessCriterion

end

end
