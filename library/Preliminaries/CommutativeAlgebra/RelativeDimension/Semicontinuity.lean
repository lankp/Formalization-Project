/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/RelativeDimension/Semicontinuity.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.CommutativeAlgebra.QuasiFinite.AffineSpaceDimension
import Preliminaries.CommutativeAlgebra.RelativeDimension.QuasiFinite
public import Preliminaries.CommutativeAlgebra.RelativeDimension.BaseChange
public import Mathlib.RingTheory.Spectrum.Prime.Topology
public import Preliminaries.Topology.Dimension.LocalKrullDim
public import Mathlib.RingTheory.RingHom.QuasiFinite
public import Preliminaries.CommutativeAlgebra.RelativeDimension.QuasiFiniteAffineSpace

/-!
# Semicontinuity of the relative dimension

Let `S` be an `R`-algebra of finite type.

## Main results

* `Algebra.exists_notMem_ringKrullDim_fiber_le`: if the relative dimension at `𝔮` is at most `n`,
  there is `g ∉ 𝔮` such that all fibres of `Spec S_g → Spec R` have dimension at most `n`.
* `Algebra.isOpen_setOf_relativeDimensionAt_le`: the primes of `S` with relative dimension at most
  `n` form an open set.

## References

* [Stacks Project, Tag 00QD](https://stacks.math.columbia.edu/tag/00QD)
* [Stacks Project, Tag 00QE](https://stacks.math.columbia.edu/tag/00QE)
* [Stacks Project, Tag 00QG](https://stacks.math.columbia.edu/tag/00QG)
* [Stacks Project, Tag 00QH](https://stacks.math.columbia.edu/tag/00QH)
-/

@[expose] public section

@[expose] public section

namespace DCAG.RelativeDimension.Semicontinuity

open scoped TensorProduct

attribute [local instance] MvPolynomial.algebraMvPolynomial

/-! ### The dimension of a space at a point -/

/-- An element of `WithBot ℕ∞` which is nonnegative and at most a natural number `n` is a
natural number `m ≤ n`. -/
theorem exists_nat_eq_of_zero_le_of_le_nat {x : WithBot ℕ∞} {n : ℕ} (h₀ : 0 ≤ x)
    (h : x ≤ (n : WithBot ℕ∞)) : ∃ m : ℕ, x = (m : WithBot ℕ∞) ∧ m ≤ n := by
  cases x with
  | bot => simp at h₀
  | coe a =>
    cases a with
    | top =>
      rw [show (n : WithBot ℕ∞) = ((n : ℕ∞) : WithBot ℕ∞) by norm_cast] at h
      simp only [WithBot.coe_le_coe, top_le_iff, ENat.natCast_ne_top] at h
    | coe b => exact ⟨b, by norm_cast, mod_cast h⟩

/-! ### The dimension of a fibre of a quasi-finite cover of affine space -/

/-- A fibre of an algebra which is quasi-finite over a polynomial algebra `R[t_i ; i ∈ σ]` in
finitely many variables has Krull dimension at most `#σ`.

The fibre `κ(𝔭) ⊗_R T` is `κ(𝔭)[t_i] ⊗_{R[t_i]} T`, the base change of `R[t_i] → T` along
`R[t_i] → κ(𝔭)[t_i]`, hence quasi-finite over the polynomial algebra `κ(𝔭)[t_i]` over the field
`κ(𝔭)`; Stacks 00QG then bounds its dimension by `#σ`. -/
private theorem ringKrullDim_fiber_le_natCard {R T σ : Type*} [CommRing R] [CommRing T]
    [Algebra R T] [Finite σ] [Algebra (MvPolynomial σ R) T]
    [IsScalarTower R (MvPolynomial σ R) T] [Algebra.QuasiFinite (MvPolynomial σ R) T]
    (𝔭 : Ideal R) [𝔭.IsPrime] :
    ringKrullDim (𝔭.Fiber T) ≤ (Nat.card σ : WithBot ℕ∞) := by
  have hmap : ∀ x : MvPolynomial σ R,
      (MvPolynomial.algebraTensorAlgEquiv R 𝔭.ResidueField)
          ((Algebra.TensorProduct.comm R (MvPolynomial σ R) 𝔭.ResidueField)
            (algebraMap (MvPolynomial σ R) (MvPolynomial σ R ⊗[R] 𝔭.ResidueField) x))
        = algebraMap (MvPolynomial σ R) (MvPolynomial σ 𝔭.ResidueField) x := fun x ↦ by
    simp [Algebra.TensorProduct.algebraMap_apply]
  let eP : (MvPolynomial σ R ⊗[R] 𝔭.ResidueField) ≃ₐ[MvPolynomial σ R]
      MvPolynomial σ 𝔭.ResidueField :=
    AlgEquiv.ofRingEquiv
      (f := (Algebra.TensorProduct.comm R (MvPolynomial σ R) 𝔭.ResidueField).toRingEquiv.trans
        (MvPolynomial.algebraTensorAlgEquiv R 𝔭.ResidueField).toRingEquiv) hmap
  have e : 𝔭.Fiber T ≃+* (MvPolynomial σ 𝔭.ResidueField) ⊗[MvPolynomial σ R] T :=
    (Algebra.TensorProduct.comm R 𝔭.ResidueField T).toRingEquiv.trans
      (((Algebra.TensorProduct.cancelBaseChange R (MvPolynomial σ R) (MvPolynomial σ R) T
            𝔭.ResidueField).symm.toRingEquiv).trans
        ((Algebra.TensorProduct.congr (AlgEquiv.refl (R := MvPolynomial σ R) (A₁ := T))
            eP).toRingEquiv.trans
          (Algebra.TensorProduct.comm (MvPolynomial σ R) T
            (MvPolynomial σ 𝔭.ResidueField)).toRingEquiv))
  exact (ringKrullDim_eq_of_ringEquiv e).trans_le
    (ringKrullDim_le_natCard_of_quasiFinite_mvPolynomial 𝔭.ResidueField)

/-! ### Locality of the relative dimension -/

/-- The relative dimension at a prime `𝔮` of `S` outside `V(g)` is at most the dimension of the
whole fibre of `Spec S_g → Spec R` through `𝔮`.

`Spec S_g → Spec S` is an open embedding onto `D(g)`, so it carries the fibre of
`Spec S_g → Spec R` over `𝔭 = R ∩ 𝔮` open-embeddingly into the fibre of `Spec S → Spec R` over
`𝔭`, taking the point above `𝔮` to `𝔮`; the dimension at a point is unchanged by an open
embedding and is at most the dimension of the whole space. -/
public theorem relativeDimensionAt_le_ringKrullDim_fiber {R S : Type*} [CommRing R]
    [CommRing S] [Algebra R S] (g : S) (Sg : Type*) [CommRing Sg] [Algebra S Sg]
    [IsLocalization.Away g Sg] [Algebra R Sg] [IsScalarTower R S Sg] (𝔮 : PrimeSpectrum S)
    (𝔭 : PrimeSpectrum R) (h𝔭 : PrimeSpectrum.comap (algebraMap R S) 𝔮 = 𝔭)
    (hg : 𝔮 ∈ PrimeSpectrum.basicOpen g) :
    Algebra.relativeDimensionAt R 𝔮.asIdeal ≤ ringKrullDim (𝔭.asIdeal.Fiber Sg) := by
  subst h𝔭
  obtain ⟨qg, hqg⟩ : 𝔮 ∈ Set.range (PrimeSpectrum.comap (algebraMap S Sg)) := by
    rwa [PrimeSpectrum.localization_away_comap_range Sg g]
  have hcomp : PrimeSpectrum.comap (algebraMap R Sg)
      = PrimeSpectrum.comap (algebraMap R S) ∘ PrimeSpectrum.comap (algebraMap S Sg) := by
    rw [IsScalarTower.algebraMap_eq R S Sg, ← PrimeSpectrum.comap_comp]
  have hB : PrimeSpectrum.comap (algebraMap R Sg) ⁻¹' {PrimeSpectrum.comap (algebraMap R S) 𝔮}
      = PrimeSpectrum.comap (algebraMap S Sg) ⁻¹'
          (PrimeSpectrum.comap (algebraMap R S) ⁻¹'
            {PrimeSpectrum.comap (algebraMap R S) 𝔮}) := by
    rw [hcomp, Set.preimage_comp]
  have hmem : qg ∈ PrimeSpectrum.comap (algebraMap S Sg) ⁻¹'
      (PrimeSpectrum.comap (algebraMap R S) ⁻¹'
        {PrimeSpectrum.comap (algebraMap R S) 𝔮}) := by
    simp only [Set.mem_preimage, hqg, Set.mem_singleton_iff]
  have hpt : (PrimeSpectrum.comap (algebraMap R S) ⁻¹'
        {PrimeSpectrum.comap (algebraMap R S) 𝔮}).restrictPreimage
      (PrimeSpectrum.comap (algebraMap S Sg)) ⟨qg, hmem⟩ = ⟨𝔮, rfl⟩ := Subtype.ext hqg
  calc Algebra.relativeDimensionAt R 𝔮.asIdeal
      = topologicalKrullDimAt ↥(PrimeSpectrum.comap (algebraMap R S) ⁻¹'
            {PrimeSpectrum.comap (algebraMap R S) 𝔮})
          ((PrimeSpectrum.comap (algebraMap R S) ⁻¹'
            {PrimeSpectrum.comap (algebraMap R S) 𝔮}).restrictPreimage
              (PrimeSpectrum.comap (algebraMap S Sg)) ⟨qg, hmem⟩) := by
        rw [hpt, Algebra.relativeDimensionAt]
    _ = topologicalKrullDimAt ↥(PrimeSpectrum.comap (algebraMap S Sg) ⁻¹'
          (PrimeSpectrum.comap (algebraMap R S) ⁻¹'
            {PrimeSpectrum.comap (algebraMap R S) 𝔮})) ⟨qg, hmem⟩ :=
        ((PrimeSpectrum.localization_away_isOpenEmbedding Sg g).restrictPreimage
          (PrimeSpectrum.comap (algebraMap R S) ⁻¹'
            {PrimeSpectrum.comap (algebraMap R S) 𝔮})).topologicalKrullDimAt_eq _
    _ ≤ topologicalKrullDim ↥(PrimeSpectrum.comap (algebraMap S Sg) ⁻¹'
          (PrimeSpectrum.comap (algebraMap R S) ⁻¹'
            {PrimeSpectrum.comap (algebraMap R S) 𝔮})) :=
        topologicalKrullDimAt_le_topologicalKrullDim _
    _ = ringKrullDim ((PrimeSpectrum.comap (algebraMap R S) 𝔮).asIdeal.Fiber Sg) := by
        rw [← hB, ← PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim]
        exact IsHomeomorph.topologicalKrullDim_eq _
          (PrimeSpectrum.preimageHomeomorphFiber R Sg
            (PrimeSpectrum.comap (algebraMap R S) 𝔮)).isHomeomorph

/-! ### Stacks 00QH -/

/-- **The fibres of a principal neighbourhood.** Let `R → S` be of finite type and let `𝔮` be a
prime of `S` with `dim_𝔮(S/R) ≤ n`. There is a `g ∈ S`, `g ∉ 𝔮`, such that every fibre of
`Spec(S_g) → Spec(R)` has dimension at most `n`: after inverting `g` the algebra `S_g` is
quasi-finite over `R[t_1, …, t_m]`, `m = dim_𝔮(S/R)` (Lemma 00QE), and the fibres of such an
algebra have dimension at most `m` (Lemma 00QG). -/
public theorem _root_.Algebra.exists_notMem_ringKrullDim_fiber_le {R S : Type*} [CommRing R]
    [CommRing S] [Algebra R S] [Algebra.FiniteType R S] (𝔮 : Ideal S) [𝔮.IsPrime] {n : ℕ}
    (h𝔮 : Algebra.relativeDimensionAt R 𝔮 ≤ (n : WithBot ℕ∞)) :
    ∃ g ∉ 𝔮, ∀ (p : Ideal R) [p.IsPrime],
      ringKrullDim (p.Fiber (Localization.Away g)) ≤ (n : WithBot ℕ∞) := by
  obtain ⟨m, hm, hmn⟩ := exists_nat_eq_of_zero_le_of_le_nat
    (by rw [Algebra.relativeDimensionAt]; exact topologicalKrullDimAt_nonneg _) h𝔮
  obtain ⟨g, hg, ψ, hqf⟩ := exists_quasiFinite_mvPolynomial_away (R := R) 𝔮 hm
  let _ : Algebra (MvPolynomial (Fin m) R) (Localization.Away g) := ψ.toRingHom.toAlgebra
  have : IsScalarTower R (MvPolynomial (Fin m) R) (Localization.Away g) :=
    IsScalarTower.of_algebraMap_eq fun x ↦ (ψ.commutes x).symm
  have : Algebra.QuasiFinite (MvPolynomial (Fin m) R) (Localization.Away g) := hqf
  refine ⟨g, hg, fun p _ ↦ (ringKrullDim_fiber_le_natCard (σ := Fin m) p).trans ?_⟩
  simp only [Nat.card_eq_fintype_card, Fintype.card_fin]
  exact_mod_cast hmn

/-- **Stacks 00QH.** Let `R → S` be a finite type ring map and let `n : ℕ`. The set of primes `𝔮`
of `S` at which the fibre of `Spec S → Spec R` has dimension at most `n`, that is
`dim_𝔮(S/R) ≤ n`, is open in `Spec S`. Equivalently, every prime `𝔮` with `dim_𝔮(S/R) = n` has an
open neighbourhood `V` in `Spec S` such that `dim_{𝔮'}(S/R) ≤ n` for all `𝔮' ∈ V`. -/
@[stacks 00QH "The source's open neighbourhood `V` of a single prime `𝔮` with `dim_𝔮(S/R) = n` is
pinned as the sublevel set `{𝔮 | dim_𝔮(S/R) ≤ n}`, whose openness the remark following the lemma
in the source gives as an equivalent reading of it; `dim_𝔮(S/R)` is `Algebra.relativeDimensionAt R
𝔮` (tag 00QD)."]
public theorem _root_.Algebra.isOpen_setOf_relativeDimensionAt_le {R S : Type*} [CommRing R]
    [CommRing S]
    [Algebra R S] [Algebra.FiniteType R S] (n : ℕ) :
    IsOpen {𝔮 : PrimeSpectrum S |
      Algebra.relativeDimensionAt R 𝔮.asIdeal ≤ (n : WithBot ℕ∞)} := by
  refine isOpen_iff_forall_mem_open.mpr fun 𝔮 h𝔮 ↦ ?_
  obtain ⟨g, hg, hfib⟩ := Algebra.exists_notMem_ringKrullDim_fiber_le (R := R) 𝔮.asIdeal h𝔮
  exact ⟨(PrimeSpectrum.basicOpen g : Set (PrimeSpectrum S)), fun 𝔮' h𝔮' ↦
    (relativeDimensionAt_le_ringKrullDim_fiber g (Localization.Away g) 𝔮' _ rfl h𝔮').trans
      (hfib _), (PrimeSpectrum.basicOpen g).isOpen, hg⟩

end DCAG.RelativeDimension.Semicontinuity

end

@[expose] public section

namespace Algebra

end Algebra

end

@[expose] public section

end

@[expose] public section

end
