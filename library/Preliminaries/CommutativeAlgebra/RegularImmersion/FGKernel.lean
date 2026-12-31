/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/RegularImmersion/FGKernel.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Preliminaries.CommutativeAlgebra.SpreadingOut.FlatModel.FiniteTypeModel

/-!
# Multiplication by an element with flat quotient

## Main results

* `DCAG.RingTheory.SpreadingOut.fg_ker_lsmul_of_flat_quotient`: if `A → B` is of finite presentation
  and `B/hB` is flat over `A`, then the kernel of multiplication by `h` on `B` is finitely
  generated.

## References

* [Stacks Project, Tag 062Y](https://stacks.math.columbia.edu/tag/062Y)
* [Stacks Project, Tag 02JO](https://stacks.math.columbia.edu/tag/02JO)
* [Stacks Project, Tag 00R1](https://stacks.math.columbia.edu/tag/00R1)
-/

@[expose] public section

universe u v

open scoped TensorProduct

namespace DCAG.RingTheory.SpreadingOut

attribute [local instance] Algebra.TensorProduct.rightAlgebra

/-- If `s` spans `ker(h' ·)`, then its image under a ring map `f` spans a submodule of `ker(f h' ·)`
that contains the image of `ker(h' ·)`. -/
private lemma span_image_le_ker_lsmul {B' B : Type*} [CommRing B'] [CommRing B] [DecidableEq B]
    (f : B' →+* B) (h' : B') (s : Finset B')
    (hs : Submodule.span B' (↑s : Set B') = LinearMap.ker (LinearMap.lsmul B' B' h')) :
    Submodule.span B ↑(s.image f) ≤ LinearMap.ker (LinearMap.lsmul B B (f h')) ∧
      ∀ y ∈ LinearMap.ker (LinearMap.lsmul B' B' h'), f y ∈ Submodule.span B ↑(s.image f) := by
  refine ⟨?_, fun y hy ↦ ?_⟩
  · rw [Submodule.span_le]
    intro x hx
    simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe] at hx
    obtain ⟨k, hk, rfl⟩ := hx
    have hhk : h' * k = 0 := by
      have := hs ▸ Submodule.subset_span (Finset.mem_coe.mpr hk)
      simpa [LinearMap.mem_ker] using this
    simp [LinearMap.mem_ker, smul_eq_mul, ← map_mul, hhk]
  · rw [← hs] at hy
    have := Ideal.mem_map_of_mem f hy
    rwa [Ideal.map_span, ← Finset.coe_image] at this

/-- If `K → M → N → Q → 0` is exact and `Q` is flat, then `A ⊗ K → A ⊗ M → A ⊗ N` is exact. -/
private theorem exact_lTensor_of_flat {R K M N Q : Type*} [CommRing R] [AddCommGroup K] [Module R K]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] [AddCommGroup Q] [Module R Q]
    [Module.Flat R Q] {i : K →ₗ[R] M} {f : M →ₗ[R] N} {p : N →ₗ[R] Q} (hif : Function.Exact i f)
    (hfp : Function.Exact f p) (hp : Function.Surjective p) (A : Type*) [AddCommGroup A]
    [Module R A] : Function.Exact (i.lTensor A) (f.lTensor A) := by
  have hrange : Function.Exact i f.rangeRestrict := by
    rw [LinearMap.exact_iff, LinearMap.ker_rangeRestrict, hif.linearMap_ker_eq]
  have hsub : Function.Exact (LinearMap.range f).subtype p := by
    rw [LinearMap.exact_iff, hfp.linearMap_ker_eq, Submodule.range_subtype]
  have hinj := LinearMap.lTensor_injective_of_exact_of_flat p hp _
    (LinearMap.range f).injective_subtype hsub A
  have h := (lTensor_exact A hrange f.surjective_rangeRestrict).comp_injective _ hinj (map_zero _)
  rwa [← LinearMap.coe_comp, ← LinearMap.lTensor_comp, LinearMap.subtype_comp_codRestrict] at h

/-- Let `B = A ⊗_{A₂} B₂` and let `h₂ ∈ B₂` be such that `B₂/h₂B₂` is flat over `A₂` and
`ker(h₂ · : B₂ → B₂)` is finitely generated. Then the kernel of multiplication by the image of `h₂`
on `B` is finitely generated. -/
theorem fg_ker_lsmul_of_isPushout
    {A₂ A B₂ B : Type*} [CommRing A₂] [CommRing A] [CommRing B₂] [CommRing B]
    [Algebra A₂ A] [Algebra A₂ B₂] [Algebra A₂ B] [Algebra A B] [Algebra B₂ B]
    [IsScalarTower A₂ A B] [IsScalarTower A₂ B₂ B] [Algebra.IsPushout A₂ A B₂ B]
    (h₂ : B₂) (hfg : (LinearMap.ker (LinearMap.lsmul B₂ B₂ h₂)).FG)
    (Q : Type*) [AddCommGroup Q] [Module A₂ Q] [Module.Flat A₂ Q]
    (π : B₂ →ₗ[A₂] Q) (hπ : Function.Surjective π)
    (hker : ∀ y : B₂, π y = 0 ↔ ∃ b : B₂, h₂ * b = y) :
    (LinearMap.ker (LinearMap.lsmul B B (algebraMap B₂ B h₂))).FG := by
  classical
  obtain ⟨s, hs⟩ := hfg
  obtain ⟨hle, hN⟩ := span_image_le_ker_lsmul (algebraMap B₂ B) h₂ s hs
  refine ⟨s.image (algebraMap B₂ B), le_antisymm hle fun x hx ↦ ?_⟩
  let K := (LinearMap.ker (LinearMap.lsmul B₂ B₂ h₂)).restrictScalars A₂
  have hK : Function.Exact K.subtype (LinearMap.mulLeft A₂ h₂) := fun y ↦ by simp [K]
  have hQ : Function.Exact (LinearMap.mulLeft A₂ h₂) π := hker
  let e := Algebra.IsPushout.equiv A₂ A B₂ B
  obtain ⟨y, rfl⟩ := e.surjective x
  have key (y : A ⊗[A₂] B₂) :
      e ((LinearMap.mulLeft A₂ h₂).lTensor A y) = algebraMap B₂ B h₂ * e y := by
    induction y using TensorProduct.inductionOn with
    | tmul a b => simp [e, Algebra.IsPushout.equiv_tmul, mul_left_comm]
    | add u v hu hv => simp only [map_add, hu, hv, mul_add]
  obtain ⟨z, rfl⟩ := (exact_lTensor_of_flat hK hQ hπ A y).mp
    (e.injective ((key y).trans (hx.trans (map_zero e).symm)))
  clear hx
  induction z using TensorProduct.inductionOn with
  | tmul a k =>
    simpa [e, Algebra.IsPushout.equiv_tmul] using
      Submodule.smul_mem _ (algebraMap A B a) (hN _ k.2)
  | add u v hu hv => simpa only [map_add] using Submodule.add_mem _ hu hv

/-- If `C ⧸ IC` is flat over `A`, then so is `C ⊗[S₀] (S₀ ⧸ I)`. -/
private lemma flat_tensorQuotient {A C S₀ : Type*} [CommRing A] [CommRing C] [CommRing S₀]
    [Algebra A C] [Algebra S₀ C] (I : Ideal S₀)
    (hflat : Module.Flat A (C ⧸ I.map (algebraMap S₀ C))) :
    Module.Flat A (C ⊗[S₀] (S₀ ⧸ I)) :=
  Module.Flat.of_linearEquiv
    ((Algebra.TensorProduct.quotIdealMapEquivTensorQuot C I).toLinearEquiv.restrictScalars A).symm

/-- If `B ⧸ I` is flat over `A`, then so is `B_q ⧸ I B_q` for every prime `q` of `B`. -/
lemma flat_quotient_localization {A B : Type*} [CommRing A] [CommRing B] [Algebra A B]
    (I : Ideal B) (q : Ideal B) [q.IsPrime] (hflat : Module.Flat A (B ⧸ I)) :
    Module.Flat A (Localization.AtPrime q ⧸ I.map (algebraMap B (Localization.AtPrime q))) := by
  have : IsScalarTower A (B ⧸ I)
      (Localization.AtPrime q ⧸ I.map (algebraMap B (Localization.AtPrime q))) :=
    .of_algebraMap_eq fun a ↦ congrArg (Ideal.Quotient.mk _)
      (IsScalarTower.algebraMap_apply A B (Localization.AtPrime q) a)
  exact Module.Flat.of_isLocalizedModule_of_tower
    (Algebra.algebraMapSubmonoid (B ⧸ I) q.primeCompl)
    (Algebra.linearMap (B ⧸ I)
      (Localization.AtPrime q ⧸ I.map (algebraMap B (Localization.AtPrime q))))

/-- If `B ⧸ I₀B` is flat over `A`, then so is `B_q ⊗_{S₀} (S₀ ⧸ I₀)` for every prime `q`
of `B`. -/
private lemma flat_tensorQuotient_localization {A B S₀ : Type*} [CommRing A] [CommRing B]
    [CommRing S₀] [Algebra A B] [Algebra S₀ B] (I₀ : Ideal S₀) (q : Ideal B) [q.IsPrime]
    (hflat : Module.Flat A (B ⧸ I₀.map (algebraMap S₀ B))) :
    Module.Flat A (Localization.AtPrime q ⊗[S₀] (S₀ ⧸ I₀)) := by
  refine flat_tensorQuotient I₀ ?_
  have hmap : I₀.map (algebraMap S₀ (Localization.AtPrime q)) =
      (I₀.map (algebraMap S₀ B)).map (algebraMap B (Localization.AtPrime q)) := by
    rw [Ideal.map_map, ← IsScalarTower.algebraMap_eq S₀ B (Localization.AtPrime q)]
  rw [hmap]
  exact flat_quotient_localization _ q hflat

/-- The map `C → C ⊗[S₀] (S₀ ⧸ (h₀))`, `c ↦ c ⊗ 1`, is surjective with kernel the ideal generated by
`h₀`. -/
private lemma exists_linearMap_tensorQuotient {S₀ C A₂ : Type*} [CommRing S₀] [CommRing C]
    [CommRing A₂] [Algebra S₀ C] [Algebra A₂ C] (h₀ : S₀) :
    ∃ π : C →ₗ[A₂] (C ⊗[S₀] (S₀ ⧸ Ideal.span {h₀})),
      Function.Surjective π ∧
      ∀ y : C, π y = 0 ↔ ∃ b, (algebraMap S₀ C h₀) * b = y := by
  classical
  set I : Ideal S₀ := Ideal.span {h₀} with hI
  set e := Algebra.TensorProduct.quotIdealMapEquivTensorQuot C I with he
  refine ⟨{ toFun := fun b ↦ b ⊗ₜ (1 : S₀ ⧸ I)
            map_add' := fun x y ↦ by rw [TensorProduct.add_tmul]
            map_smul' := fun a x ↦ by rw [TensorProduct.smul_tmul']; rfl }, ?_, ?_⟩
  · intro x
    obtain ⟨b, hb⟩ := Ideal.Quotient.mk_surjective (e.symm x)
    exact ⟨b, by
      change b ⊗ₜ (1 : S₀ ⧸ I) = x
      rw [show b ⊗ₜ (1 : S₀ ⧸ I) = e (Ideal.Quotient.mk _ b) from rfl, hb,
        e.apply_symm_apply]⟩
  · intro y
    have hmapI : I.map (algebraMap S₀ C) = Ideal.span {algebraMap S₀ C h₀} := by
      rw [hI, Ideal.map_span, Set.image_singleton]
    constructor
    · intro hy
      have h0 : e (Ideal.Quotient.mk _ y) = 0 := hy
      have hq0 : (Ideal.Quotient.mk (I.map (algebraMap S₀ C)) y) = 0 :=
        e.injective (by rw [h0]; simp)
      rw [Ideal.Quotient.eq_zero_iff_mem, hmapI, Ideal.mem_span_singleton'] at hq0
      obtain ⟨c, hc⟩ := hq0
      exact ⟨c, by rwa [mul_comm]⟩
    · rintro ⟨b, hb⟩
      have hq0 : (Ideal.Quotient.mk (I.map (algebraMap S₀ C)) y) = 0 := by
        rw [Ideal.Quotient.eq_zero_iff_mem, hmapI, Ideal.mem_span_singleton']
        exact ⟨b, by rwa [mul_comm]⟩
      change e (Ideal.Quotient.mk _ y) = 0
      rw [hq0, map_zero]

/-- Finite generation of the kernel of multiplication by an element is preserved by ring
isomorphisms. -/
private lemma fg_ker_lsmul_of_ringEquiv {B' B : Type*} [CommRing B'] [CommRing B]
    (e : B' ≃+* B) (h' : B') (hfg : (LinearMap.ker (LinearMap.lsmul B' B' h')).FG) :
    (LinearMap.ker (LinearMap.lsmul B B (e h'))).FG := by
  classical
  obtain ⟨s, hs⟩ := hfg
  obtain ⟨hle, hmem⟩ := span_image_le_ker_lsmul (e : B' →+* B) h' s hs
  refine ⟨s.image e, le_antisymm hle fun x hx ↦ ?_⟩
  have hx0 : e h' * x = 0 := by simpa [LinearMap.mem_ker, smul_eq_mul] using hx
  have hh : h' * e.symm x = 0 :=
    e.injective (by rw [map_mul, e.apply_symm_apply, hx0, map_zero])
  have := hmem _ (by rwa [LinearMap.mem_ker, LinearMap.lsmul_apply, smul_eq_mul] : e.symm x ∈ _)
  simpa using this

open Algebra.FiniteTypeSystem in
/-- An algebra `B` of finite presentation over `A` is the base change of an algebra `S₁` of finite
type over a subring `R₁` of finite type over `ℤ`, and `S₁` can be taken so that a given element of
`B` comes from it. -/
private theorem exists_finiteType_isPushout {A B : Type u} [CommRing A] [CommRing B] [Algebra A B]
    [Algebra.FinitePresentation A B] (h : B) :
    ∃ (R₁ : Subring A) (S₁ : Type u) (_ : CommRing S₁) (_ : Algebra R₁ S₁) (_ : Algebra S₁ B)
      (_ : IsScalarTower R₁ S₁ B), Algebra.FiniteType ℤ R₁ ∧ Algebra.FiniteType R₁ S₁ ∧
        Algebra.IsPushout R₁ A S₁ B ∧ ∃ h₀, algebraMap S₁ B h₀ = h := by
  obtain ⟨R₀, S₀, M₀, _, _, _, _, _, _, _, _, f, hft0, hft1, hfin, hpush, hbc⟩ :=
    Algebra.exists_subring_finiteType_int_isPushout_isBaseChange (R := A) (S := B) B
  obtain ⟨i, h₀, hh₀⟩ := (ring_colimit R₀ S₀ (S := B)).1 h
  let : Algebra R₀ i.1.toSubring := inferInstanceAs (Algebra R₀ (Base R₀ i))
  let : Algebra i.1.toSubring (Ring R₀ S₀ i) := inferInstanceAs (Algebra (Base R₀ i) (Ring R₀ S₀ i))
  have : IsScalarTower R₀ i.1.toSubring A := inferInstanceAs (IsScalarTower R₀ (Base R₀ i) A)
  have : IsScalarTower R₀ i.1.toSubring (Ring R₀ S₀ i) :=
    inferInstanceAs (IsScalarTower R₀ (Base R₀ i) (Ring R₀ S₀ i))
  have : Algebra.IsPushout R₀ i.1.toSubring S₀ (Ring R₀ S₀ i) :=
    inferInstanceAs (Algebra.IsPushout R₀ (Base R₀ i) S₀ (Ring R₀ S₀ i))
  have : IsScalarTower i.1.toSubring A B := .of_algebraMap_eq fun _ ↦ rfl
  have : IsScalarTower i.1.toSubring (Ring R₀ S₀ i) B := .of_algebraMap_eq fun x ↦ by
    have hx := ringToRing_tmul R₀ S₀ (S := B) i x 1
    rw [map_one, mul_one] at hx
    exact hx.symm
  exact ⟨i.1.toSubring, Ring R₀ S₀ i, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstanceAs (Algebra.FiniteType ℤ (Base R₀ i)),
    inferInstanceAs (Algebra.FiniteType (Base R₀ i) (Ring R₀ S₀ i)),
    (Algebra.IsPushout.comp_iff R₀ i.1.toSubring S₀ (S' := Ring R₀ S₀ i) (T := A) (T' := B)).mp
      inferInstance, h₀, hh₀⟩

open Algebra.FiniteTypeSystem in
/-- `fg_ker_lsmul_of_flat_quotient` for `A` and `B` in the same universe. -/
private theorem fg_ker_lsmul_of_flat_quotient_aux {A B : Type u} [CommRing A] [CommRing B]
    [Algebra A B] [Algebra.FinitePresentation A B] (h : B)
    (hflat : Module.Flat A (B ⧸ Ideal.span {h})) :
    (LinearMap.ker (LinearMap.lsmul B B h)).FG := by
  obtain ⟨R₁, S₁, _, _, _, _, _, _, _, h₀, rfl⟩ := exists_finiteType_isPushout (A := A) h
  have hspan : (Ideal.span {h₀}).map (algebraMap S₁ B) = Ideal.span {algebraMap S₁ B h₀} := by
    rw [Ideal.map_span, Set.image_singleton]
  obtain ⟨j, hj⟩ := exists_flat_stage (R := A) (S := B) R₁ S₁ (S₁ ⧸ Ideal.span {h₀}) fun q ↦
    flat_tensorQuotient_localization (Ideal.span {h₀}) q.asIdeal (by rwa [hspan])
  have : IsNoetherianRing (Base R₁ j) := Algebra.FiniteType.isNoetherianRing ℤ _
  have : IsNoetherianRing (Ring R₁ S₁ j) := Algebra.FiniteType.isNoetherianRing (Base R₁ j) _
  have : Algebra.IsPushout (Base R₁ j) A (Ring R₁ S₁ j) B := ringToRing_isPushout R₁ S₁ j
  obtain ⟨π, hπ, hker⟩ := exists_linearMap_tensorQuotient (C := Ring R₁ S₁ j) (A₂ := Base R₁ j) h₀
  rw [IsScalarTower.algebraMap_apply S₁ (Ring R₁ S₁ j) B]
  exact fg_ker_lsmul_of_isPushout (A := A) _ (IsNoetherian.noetherian _) _ π hπ hker

/-- Let `A → B` be of finite presentation and let `h ∈ B` be such that `B/hB` is flat over `A`.
Then `ker(h · : B → B)` is a finitely generated `B`-module. See also [EGA, IV 11.3.9.1]. -/
theorem fg_ker_lsmul_of_flat_quotient {A : Type u} {B : Type v} [CommRing A] [CommRing B]
    [Algebra A B] [Algebra.FinitePresentation A B] (h : B)
    (hflat : Module.Flat A (B ⧸ Ideal.span {h})) :
    (LinearMap.ker (LinearMap.lsmul B B h)).FG := by
  have : Small.{u} B := Algebra.FiniteType.small (R := A)
  set e : Shrink.{u} B ≃ₐ[A] B := Shrink.algEquiv A B with he
  have : Algebra.FinitePresentation A (Shrink.{u} B) :=
    Algebra.FinitePresentation.equiv e.symm
  have hspan : Ideal.span {h} = (Ideal.span {e.symm h}).map (e : Shrink.{u} B →+* B) := by
    rw [Ideal.map_span, Set.image_singleton]
    simp
  have hflat' : Module.Flat A (Shrink.{u} B ⧸ Ideal.span {e.symm h}) :=
    Module.Flat.of_linearEquiv
      (Ideal.quotientEquivAlg (R₁ := A) (Ideal.span {e.symm h}) (Ideal.span {h}) e
        hspan).toLinearEquiv
  simpa using fg_ker_lsmul_of_ringEquiv e.toRingEquiv (e.symm h)
    (fg_ker_lsmul_of_flat_quotient_aux (A := A) (e.symm h) hflat')

end DCAG.RingTheory.SpreadingOut
