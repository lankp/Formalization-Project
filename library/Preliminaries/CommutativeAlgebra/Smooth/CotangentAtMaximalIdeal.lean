/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/Smooth/CotangentAtMaximalIdeal.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.RingTheory.FiniteLength
public import Mathlib.RingTheory.KrullDimension.Zero
public import Mathlib.RingTheory.PicardGroup
public import Mathlib.RingTheory.Spectrum.Prime.Noetherian
public import Mathlib.RingTheory.TotallySplit

/-!
# The cotangent space of an algebra of finite type at a maximal ideal

## Main definitions

* `cotangentDerivationOfSection`: for a section `σ` of `S → S ⧸ I` the derivation
  `s ↦ s - σ (s mod I)` into `I/I²`.

## Main results

* `finrank_kaehler_baseChange_eq_finrank_cotangent`: for an algebra `S` of finite type over an
  algebraically closed field `k` and a maximal ideal `𝔪` the spaces `Ω_{S/k} ⊗_S κ(𝔪)` and `𝔪/𝔪²`
  have the same dimension.

If `f` is an element of a `ℚ`-algebra `S` over `R` such that `d f` is a basis of a direct summand of
`Ω_{S/R}`, then `f` is not nilpotent, and `f` is a nonzerodivisor if `S` is a Noetherian local ring.

## References

* [Stacks 00TR](https://stacks.math.columbia.edu/tag/00TR), Lemma 10.140.1
* [Stacks 00TW](https://stacks.math.columbia.edu/tag/00TW)
-/

@[expose] public section

open scoped TensorProduct

/-- For `k` algebraically closed and `S` a finite-type `k`-algebra with maximal ideal `𝔪`, the
structure map `k → S/𝔪` to the residue field is surjective. -/
theorem residue_algebraMap_surjective
    (k S : Type*) [Field k] [IsAlgClosed k] [CommRing S] [Algebra k S]
    [Algebra.FiniteType k S] (𝔪 : Ideal S) [𝔪.IsMaximal] :
    Function.Surjective (algebraMap k (S ⧸ 𝔪)) := by
  let := Ideal.Quotient.field 𝔪
  have : Algebra.FiniteType k (S ⧸ 𝔪) :=
    Algebra.FiniteType.trans (S := S) inferInstance
      (Algebra.FiniteType.of_surjective (Algebra.ofId S (S ⧸ 𝔪)) Ideal.Quotient.mk_surjective)
  have : Module.Finite k (S ⧸ 𝔪) :=
    finite_of_finite_type_of_isJacobsonRing k (S ⧸ 𝔪)
  have : Algebra.IsIntegral k (S ⧸ 𝔪) := Algebra.IsIntegral.of_finite k (S ⧸ 𝔪)
  exact (IsAlgClosed.algebraMap_bijective_of_isIntegral (k := k) (K := S ⧸ 𝔪)).surjective

/-- If `σ` is a `k`-algebra section of `S → S ⧸ I`, then `s - σ (s mod I)` lies in `I`. -/
theorem sub_quotientSection_mem {k S : Type*} [CommRing k] [CommRing S] [Algebra k S]
    {I : Ideal S} (σ : (S ⧸ I) →ₐ[k] S) (hσ : ∀ c, Ideal.Quotient.mk I (σ c) = c) (s : S) :
    s - σ (Ideal.Quotient.mk I s) ∈ I := by
  rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, hσ, sub_self]

/-- The `k`-derivation `s ↦ (s - σ (s mod I)) mod I²` into `I/I²` attached to a `k`-algebra
section `σ` of `S → S ⧸ I`. -/
def cotangentDerivationOfSection {k S : Type*} [CommRing k] [CommRing S] [Algebra k S]
    {I : Ideal S} (σ : (S ⧸ I) →ₐ[k] S) (hσ : ∀ c, Ideal.Quotient.mk I (σ c) = c) :
    Derivation k S I.Cotangent :=
  Derivation.mk' ((I.toCotangent.restrictScalars k).comp
      ((LinearMap.id - σ.toLinearMap.comp (Ideal.Quotient.mkₐ k I).toLinearMap).codRestrict
        (I.restrictScalars k) (sub_quotientSection_mem σ hσ))) fun a b ↦ by
    change I.toCotangent _ = a • I.toCotangent _ + b • I.toCotangent _
    rw [← map_smul, ← map_smul, ← map_add, Ideal.toCotangent_eq, pow_two]
    convert neg_mem (Ideal.mul_mem_mul (sub_quotientSection_mem σ hσ a)
      (sub_quotientSection_mem σ hσ b)) using 1
    change a * b - σ (Ideal.Quotient.mk I (a * b)) -
      (a * (b - σ (Ideal.Quotient.mk I b)) + b * (a - σ (Ideal.Quotient.mk I a))) = _
    rw [map_mul, map_mul]
    ring

/-- The value of `cotangentDerivationOfSection σ hσ` at `s` is the class of `s - σ (s mod I)`. -/
theorem cotangentDerivationOfSection_apply {k S : Type*} [CommRing k] [CommRing S]
    [Algebra k S] {I : Ideal S} (σ : (S ⧸ I) →ₐ[k] S)
    (hσ : ∀ c, Ideal.Quotient.mk I (σ c) = c) (s : S) :
    cotangentDerivationOfSection σ hσ s = I.toCotangent ⟨_, sub_quotientSection_mem σ hσ s⟩ :=
  rfl

/-- For `k` algebraically closed and `S` of finite type over `k`, the residue map
`S → S ⧸ 𝔪` at a maximal ideal has a `k`-algebra section. -/
theorem exists_algHom_section_residue
    (k S : Type*) [Field k] [IsAlgClosed k] [CommRing S] [Algebra k S]
    [Algebra.FiniteType k S] (𝔪 : Ideal S) [𝔪.IsMaximal] :
    ∃ σ : (S ⧸ 𝔪) →ₐ[k] S, ∀ c, Ideal.Quotient.mk 𝔪 (σ c) = c := by
  let e := AlgEquiv.ofBijective (Algebra.ofId k (S ⧸ 𝔪))
    ⟨(algebraMap k (S ⧸ 𝔪)).injective, residue_algebraMap_surjective k S 𝔪⟩
  exact ⟨(Algebra.ofId k S).comp e.symm.toAlgHom, e.apply_symm_apply⟩

/-- For `k` algebraically closed, `S` a finite-type `k`-algebra and `𝔪` a maximal ideal of `S`,
the map `KaehlerDifferential.kerCotangentToTensor k S (S ⧸ 𝔪)` from the conormal module of
`S → S ⧸ 𝔪` to `(S ⧸ 𝔪) ⊗_S Ω[S⁄k]` is injective. See also [SGA, 3 III 4.25], [SGA, 1 II 5.9],
[SGA, 1 II 4.10]. -/
theorem kerCotangentToTensor_injective
    (k S : Type*) [Field k] [IsAlgClosed k] [CommRing S] [Algebra k S]
    [Algebra.FiniteType k S] (𝔪 : Ideal S) [𝔪.IsMaximal] :
    Function.Injective (KaehlerDifferential.kerCotangentToTensor k S (S ⧸ 𝔪)) := by
  obtain ⟨σ, hσ⟩ := exists_algHom_section_residue k S 𝔪
  let D := cotangentDerivationOfSection σ hσ
  refine (injective_iff_map_eq_zero _).mpr fun x hx ↦ ?_
  obtain ⟨y, rfl⟩ := Ideal.toCotangent_surjective _ x
  have := congr(D.liftKaehlerDifferential.liftBaseChange (S ⧸ 𝔪) $hx)
  rw [map_zero, KaehlerDifferential.kerCotangentToTensor_toCotangent,
    LinearMap.liftBaseChange_tmul, one_smul, D.liftKaehlerDifferential_comp_D,
    cotangentDerivationOfSection_apply, Ideal.toCotangent_eq_zero] at this
  have hy : Ideal.Quotient.mk 𝔪 (y : S) = 0 := RingHom.mem_ker.mp y.2
  rw [Ideal.toCotangent_eq_zero, show RingHom.ker (algebraMap S (S ⧸ 𝔪)) ^ 2 = 𝔪 ^ 2 by
    rw [Ideal.Quotient.algebraMap_eq, Ideal.mk_ker]]
  simpa [hy] using this

/-- For `k` algebraically closed, `S` a finite-type `k`-algebra and `𝔪` a maximal ideal of `S`,
the map `KaehlerDifferential.kerCotangentToTensor k S (S ⧸ 𝔪)` from the conormal module of
`S → S ⧸ 𝔪` to `(S ⧸ 𝔪) ⊗_S Ω[S⁄k]` is surjective. See also [EGA, 0 20.6.22]. -/
theorem kerCotangentToTensor_surjective
    (k S : Type*) [Field k] [IsAlgClosed k] [CommRing S] [Algebra k S]
    [Algebra.FiniteType k S] (𝔪 : Ideal S) [𝔪.IsMaximal] :
    Function.Surjective (KaehlerDifferential.kerCotangentToTensor k S (S ⧸ 𝔪)) := by
  have : Subsingleton (Ω[(S ⧸ 𝔪)⁄k]) :=
    KaehlerDifferential.subsingleton_of_surjective k _ (residue_algebraMap_surjective k S 𝔪)
  rw [← LinearMap.range_eq_top, KaehlerDifferential.range_kerCotangentToTensor (R := k) (A := S)
    (B := S ⧸ 𝔪) Ideal.Quotient.mk_surjective, (LinearMap.ker _).eq_top_iff'.mpr fun _ ↦
    Subsingleton.elim _ _, Submodule.restrictScalars_top]

/-- For an algebra `S` of finite type over an algebraically closed field `k` and a maximal ideal `𝔪`
the spaces `Ω_{S/k} ⊗_S κ(𝔪)` and `𝔪/𝔪²` have the same dimension over `κ(𝔪)`. -/
@[stacks 00TR]
theorem finrank_kaehler_baseChange_eq_finrank_cotangent
    (k S : Type*) [Field k] [IsAlgClosed k] [CommRing S] [Algebra k S]
    [Algebra.FiniteType k S] (𝔪 : Ideal S) [𝔪.IsMaximal] :
    Module.finrank (S ⧸ 𝔪) ((S ⧸ 𝔪) ⊗[S] KaehlerDifferential k S) =
      Module.finrank (S ⧸ 𝔪) 𝔪.Cotangent := by
  have hker : RingHom.ker (algebraMap S (S ⧸ 𝔪)) = 𝔪 := by
    simp [Ideal.Quotient.algebraMap_eq, Ideal.mk_ker]
  obtain e₀ := LinearEquiv.ofBijective _
    ⟨kerCotangentToTensor_injective k S 𝔪, kerCotangentToTensor_surjective k S 𝔪⟩
  rw [hker] at e₀
  exact (LinearEquiv.extendScalarsOfSurjective (R := S) (S := S ⧸ 𝔪)
    Ideal.Quotient.mk_surjective e₀).symm.finrank_eq
