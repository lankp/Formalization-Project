/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/RelativeDimension/QuasiFinite.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Preliminaries.Tags.StacksAttribute
public import Mathlib.Algebra.Order.Floor.Extended
public import Mathlib.Algebra.Order.Interval.Basic
public import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
public import Mathlib.Analysis.SpecialFunctions.Bernstein
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Combinatorics.Enumerative.DyckWord
public import Mathlib.Combinatorics.SimpleGraph.Triangle.Removal
public import Mathlib.Data.NNRat.Floor
public import Mathlib.Data.Nat.Choose.Multinomial
public import Mathlib.Geometry.Euclidean.Altitude
public import Mathlib.NumberTheory.Chebyshev
public import Mathlib.NumberTheory.Height.NumberField
public import Mathlib.NumberTheory.Height.Projectivization
public import Mathlib.NumberTheory.LucasLehmer
public import Mathlib.NumberTheory.SelbergSieve
public import Mathlib.Order.CompletePartialOrder
public import Mathlib.RingTheory.Henselian
public import Mathlib.RingTheory.KrullDimension.Field
public import Mathlib.RingTheory.KrullDimension.Polynomial
public import Mathlib.RingTheory.MvPolynomial.IrreducibleQuadratic
public import Mathlib.RingTheory.NoetherNormalization
public import Mathlib.RingTheory.Radical.NatInt
public import Mathlib.RingTheory.RegularLocalRing.Defs
public import Mathlib.RingTheory.RingHom.QuasiFinite
public import Mathlib.RingTheory.SimpleRing.Principal
public import Mathlib.RingTheory.TotallySplit
public import Mathlib.RingTheory.WittVector.IsPoly
public import Mathlib.RingTheory.ZariskisMainTheorem
public import Mathlib.Tactic.Echelon.Zsqrtd
public import Mathlib.Tactic.NormNum.Irrational
public import Mathlib.Tactic.NormNum.IsCoprime
public import Mathlib.Tactic.NormNum.IsSquare
public import Mathlib.Tactic.NormNum.LegendreSymbol
public import Mathlib.Tactic.NormNum.ModEq
public import Mathlib.Tactic.NormNum.NatFib
public import Mathlib.Tactic.NormNum.NatLog
public import Mathlib.Tactic.NormNum.NatSqrt
public import Mathlib.Tactic.NormNum.Ordinal
public import Mathlib.Tactic.NormNum.Parity
public import Mathlib.Tactic.NormNum.Prime
public import Mathlib.Tactic.NormNum.RealSqrt
public import Mathlib.Tactic.Polynomial.Basic
public import Mathlib.Tactic.ReduceModChar
public import Mathlib.Topology.Sheaves.Init
public import Preliminaries.Topology.Dimension.Krull
public import Preliminaries.CommutativeAlgebra.RelativeDimension.Basic
import Preliminaries.CommutativeAlgebra.KrullDimension.IntegralExtension
import Preliminaries.Tags.EgaSgaAttribute

/-!
# Relative dimension and quasi-finite maps to a polynomial ring

## Main results

* `Algebra.exists_quasiFinite_mvPolynomial_away`: if an `R`-algebra `S` of finite type has relative
  dimension `n` at a prime `𝔮`, there are `g ∉ 𝔮` and a quasi-finite `R`-algebra map
  `R[x_1, …, x_n] → S_g`.
* `Algebra.WeaklyQuasiFiniteAt.exists_notMem_quasiFinite_away`: an algebra of finite type that is
  quasi-finite at `𝔮` is quasi-finite on a principal open neighbourhood of `𝔮`.
* `Algebra.WeaklyQuasiFiniteAt.of_finite_baseChange`: quasi-finiteness at a prime of an algebra that
  becomes finite after a base change.

## References

* [Stacks Project, Tag 00QA](https://stacks.math.columbia.edu/tag/00QA)
* [Stacks Project, Tag 00QE](https://stacks.math.columbia.edu/tag/00QE)
-/

@[expose] public section

open TensorProduct

/-- Every map `κ(𝔭)[x_i] → κ(𝔭) ⊗_R S` becomes `x_i ↦ 1 ⊗ y_i` for some `y_i ∈ S` after the
variables are multiplied by elements of `κ(𝔭)ˣ`. -/
theorem Ideal.Fiber.exists_algEquiv_comp_eq_aeval_one_tmul {R S ι : Type*} [CommRing R]
    [CommRing S] [Algebra R S] (p : Ideal R) [p.IsPrime]
    (φ : MvPolynomial ι p.ResidueField →ₐ[p.ResidueField] p.Fiber S) :
    ∃ (y : ι → S) (σ : MvPolynomial ι p.ResidueField ≃ₐ[p.ResidueField]
        MvPolynomial ι p.ResidueField),
      (∀ s : Set ι, (Ideal.span (MvPolynomial.X '' s)).comap σ = Ideal.span (MvPolynomial.X '' s)) ∧
        φ.comp σ = MvPolynomial.aeval fun i ↦ 1 ⊗ₜ y i := by
  choose r hr y hy using fun i ↦ Ideal.Fiber.exists_smul_eq_one_tmul p (φ (.X i))
  have hr' i : algebraMap R p.ResidueField (r i) ≠ 0 := by simpa using hr i
  let f (c : ι → p.ResidueField) :
      MvPolynomial ι p.ResidueField →ₐ[p.ResidueField] MvPolynomial ι p.ResidueField :=
    MvPolynomial.aeval fun i ↦ c i • .X i
  have hf (c s) : (Ideal.span (MvPolynomial.X '' s)).map (f c) ≤
      Ideal.span (MvPolynomial.X '' s) := by
    rw [Ideal.map_span, Ideal.span_le]
    rintro _ ⟨_, ⟨i, hi, rfl⟩, rfl⟩
    simpa [f] using Submodule.smul_of_tower_mem _ (c i)
      (Ideal.subset_span (Set.mem_image_of_mem MvPolynomial.X hi))
  have hff (c c' : ι → p.ResidueField) (h : ∀ i, c' i * c i = 1) : (f c).comp (f c') = .id _ _ :=
    MvPolynomial.algHom_ext fun i ↦ by
      simp only [f, AlgHom.comp_apply, MvPolynomial.aeval_X, map_smul, smul_smul, h, one_smul,
        AlgHom.id_apply]
  let σ := AlgEquiv.ofAlgHom (f fun i ↦ algebraMap R _ (r i)) (f fun i ↦ (algebraMap R _ (r i))⁻¹)
    (hff _ _ fun i ↦ inv_mul_cancel₀ (hr' i)) (hff _ _ fun i ↦ mul_inv_cancel₀ (hr' i))
  refine ⟨y, σ, fun s ↦ le_antisymm ?_ (Ideal.map_le_iff_le_comap.mp (hf _ s)), ?_⟩
  · intro P hP
    rw [← σ.symm_apply_apply P]
    exact hf _ s (Ideal.mem_map_of_mem _ hP)
  · refine MvPolynomial.algHom_ext fun i ↦ ?_
    simp only [AlgHom.comp_apply, MvPolynomial.aeval_X, ← hy]
    exact (congrArg φ (MvPolynomial.aeval_X _ i)).trans ((map_smul φ _ _).trans
      (algebraMap_smul _ (r i) _))

/-- Let `S` be of finite type over `R` and `𝔭` a prime of `R` such that `κ(𝔭) ⊗_R S` has dimension
`n`. There are `y_1, …, y_n ∈ S` whose images make `κ(𝔭) ⊗_R S` finite over `κ(𝔭)[x_1, …, x_n]`. -/
theorem Ideal.Fiber.exists_finite_aeval_one_tmul {R S : Type*} [CommRing R] [CommRing S]
    [Algebra R S] [Algebra.FiniteType R S] (p : Ideal R) [p.IsPrime] {n : ℕ}
    (hn : ringKrullDim (p.Fiber S) = n) :
    ∃ y : Fin n → S, (MvPolynomial.aeval (fun i ↦ 1 ⊗ₜ y i) :
      MvPolynomial (Fin n) p.ResidueField →ₐ[p.ResidueField] p.Fiber S).toRingHom.Finite := by
  have : Nontrivial (p.Fiber S) := by
    refine not_subsingleton_iff_nontrivial.mp fun h ↦ ?_
    simp [ringKrullDim_eq_bot_of_subsingleton] at hn
  obtain ⟨m, φ, hinj, hfin⟩ := exists_finite_inj_algHom_of_fg p.ResidueField (p.Fiber S)
  obtain rfl : m = n := by
    let := φ.toRingHom.toAlgebra
    have : Module.Finite (MvPolynomial (Fin m) p.ResidueField) (p.Fiber S) := hfin
    have : FaithfulSMul (MvPolynomial (Fin m) p.ResidueField) (p.Fiber S) :=
      (faithfulSMul_iff_algebraMap_injective _ _).mpr hinj
    have h := Algebra.IsIntegral.ringKrullDim_eq (MvPolynomial (Fin m) p.ResidueField) (p.Fiber S)
    simp only [hn, MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite,
      ringKrullDim_eq_zero_of_field, Nat.card_eq_fintype_card, Fintype.card_fin, zero_add] at h
    exact_mod_cast h
  obtain ⟨y, σ, -, h⟩ := Ideal.Fiber.exists_algEquiv_comp_eq_aeval_one_tmul p φ
  exact ⟨y, h ▸ hfin.comp (RingHom.Finite.of_surjective _ σ.surjective)⟩

private theorem Algebra.WeaklyQuasiFiniteAt.of_finite_baseChange_aux {A B C K : Type*} [CommRing A]
    [CommRing B] [CommRing C] [CommRing K] [Algebra A B] [Algebra B C] [Algebra A C]
    [IsScalarTower A B C] [Algebra A K]
    (h : (Algebra.TensorProduct.map (AlgHom.id K K) (IsScalarTower.toAlgHom A B C)).Finite)
    {q : Ideal C} [q.IsPrime] (θ : K →ₐ[A] (q.under B).ResidueField) :
    let p := q.under B
    Module.Finite p.ResidueField (p.Fiber C) := by
  intro p
  let := (Algebra.TensorProduct.map (AlgHom.id K K) (IsScalarTower.toAlgHom A B C)).toAlgebra
  have : Module.Finite (K ⊗[A] B) (K ⊗[A] C) := h
  let := (Algebra.TensorProduct.lift θ (IsScalarTower.toAlgHom A B p.ResidueField)
    fun _ _ ↦ .all _ _).toAlgebra
  let ψ : K ⊗[A] C →ₐ[A] p.Fiber C := Algebra.TensorProduct.lift
    (((Algebra.TensorProduct.includeLeft : p.ResidueField →ₐ[B] p.Fiber C).restrictScalars
      A).comp θ) (Algebra.TensorProduct.includeRight.restrictScalars A) fun _ _ ↦ .all _ _
  let ψ' : K ⊗[A] C →ₐ[K ⊗[A] B] p.Fiber C := { ψ.toRingHom with
    commutes' := fun x ↦ by
      induction x using TensorProduct.inductionOn with
      | tmul a b => simp [ψ, RingHom.algebraMap_toAlgebra]
      | add x y hx hy => simp_all [map_add] }
  let χ : p.ResidueField ⊗[K ⊗[A] B] (K ⊗[A] C) →ₐ[p.ResidueField] p.Fiber C :=
    Algebra.TensorProduct.lift (Algebra.ofId _ _) ψ' fun _ _ ↦ .all _ _
  refine Module.Finite.of_surjective χ.toLinearMap fun x ↦ ?_
  induction x using TensorProduct.inductionOn with
  | tmul a c => exact ⟨a ⊗ₜ (1 ⊗ₜ c), by simp [χ, ψ', ψ]⟩
  | add x y hx hy =>
    obtain ⟨x, rfl⟩ := hx
    obtain ⟨y, rfl⟩ := hy
    exact ⟨x + y, map_add _ _ _⟩

/-- Let `A → B → C` and `A → K` be ring maps such that `K ⊗_A C` is finite over `K ⊗_A B`. Let `𝔮`
be a prime of `C` over the prime `𝔭` of `B` such that `A → κ(𝔭)` factors through `K`. Then `C` is
quasi-finite over `B` at `𝔮`. -/
theorem Algebra.WeaklyQuasiFiniteAt.of_finite_baseChange {A B C K : Type*} [CommRing A]
    [CommRing B] [CommRing C] [CommRing K] [Algebra A B] [Algebra B C] [Algebra A C]
    [IsScalarTower A B C] [Algebra A K]
    (h : (Algebra.TensorProduct.map (AlgHom.id K K) (IsScalarTower.toAlgHom A B C)).Finite)
    (q : Ideal C) [q.IsPrime] (θ : K →ₐ[A] (q.under B).ResidueField) :
    Algebra.WeaklyQuasiFiniteAt B q := by
  set p := q.under B
  have : q.LiesOver p := ⟨rfl⟩
  have : Module.Finite p.ResidueField (p.Fiber C) :=
    Algebra.WeaklyQuasiFiniteAt.of_finite_baseChange_aux h θ
  let h : p.Fiber C →ₐ[B] q.ResidueField :=
    Algebra.TensorProduct.lift (Ideal.ResidueField.mapₐ p q (Algebra.ofId B C) rfl)
      (IsScalarTower.toAlgHom B C _) fun _ _ ↦ .all _ _
  have : (RingHom.ker h.toRingHom).IsPrime := RingHom.ker_isPrime _
  refine .of_quasiFiniteAt_residueField p q (RingHom.ker h.toRingHom) ?_
  rw [RingHom.comap_ker]
  convert Ideal.ker_algebraMap_residueField q
  ext x
  simp [h]

/-- **Stacks 00QA.** An algebra of finite type that is quasi-finite at a prime `𝔮` is quasi-finite
after inverting some `g ∉ 𝔮`. -/
@[ega "II 6.2.1" "(b) ⇒ (a), affine case", ega "IV 13.1.4" "special case"]
theorem Algebra.WeaklyQuasiFiniteAt.exists_notMem_quasiFinite_away {R S : Type*} [CommRing R]
    [CommRing S] [Algebra R S] [Algebra.FiniteType R S] (q : Ideal S) [q.IsPrime]
    [Algebra.WeaklyQuasiFiniteAt R q] :
    ∃ g ∉ q, Algebra.QuasiFinite R (Localization.Away g) := by
  obtain ⟨S', hfg, g, hg, hbij⟩ :=
    Algebra.QuasiFiniteAt.exists_fg_and_exists_notMem_and_awayMap_bijective (R := R) q
  have : Module.Finite R S' := Module.Finite.iff_fg.mpr hfg
  exact ⟨g, hg, (Algebra.QuasiFinite.iff_of_algEquiv
    (AlgEquiv.ofBijective (Localization.awayMapₐ S'.val g) hbij)).mp inferInstance⟩

/-- Let `𝔔` be a prime of `S_g` over a prime `𝔮` of `S`, let `S_g` be an algebra over `A`, and let
`(S_g)_h` be quasi-finite over `A` for some `h ∉ 𝔔`. Then there are `g' ∉ 𝔮` and an `S`-algebra map
`S_g → S_{g'}` such that `A → S_g → S_{g'}` is quasi-finite. -/
private theorem Algebra.exists_quasiFinite_comp_algebraMap_away {A S : Type*} [CommRing A]
    [CommRing S] {q : Ideal S} [q.IsPrime] {g : S} (hg : g ∉ q) [Algebra A (Localization.Away g)]
    (Q : Ideal (Localization.Away g)) [Q.IsPrime]
    (hQ : Q.comap (algebraMap S (Localization.Away g)) = q) {h : Localization.Away g} (hh : h ∉ Q)
    (hqf : Algebra.QuasiFinite A (Localization.Away h)) :
    ∃ g' ∉ q, ∃ τ : Localization.Away g →ₐ[S] Localization.Away g',
      (τ.toRingHom.comp (algebraMap A (Localization.Away g))).QuasiFinite := by
  let T := Localization.Away g
  obtain ⟨⟨s, _, j, rfl⟩, hs⟩ := IsLocalization.surj (Submonoid.powers g) h
  have hsQ : s ∉ q := by
    rw [← hQ, Ideal.mem_comap, ← hs]
    refine Ideal.IsPrime.mul_notMem ‹_› hh fun h' ↦
      Ideal.IsPrime.ne_top ‹_› (Ideal.eq_top_of_isUnit_mem _ h' ?_)
    exact IsLocalization.map_units T (⟨g ^ j, j, rfl⟩ : Submonoid.powers g)
  have hu : IsUnit (algebraMap S (Localization.Away (g * s)) (g * s)) :=
    IsLocalization.Away.algebraMap_isUnit _
  rw [map_mul, IsUnit.mul_iff] at hu
  let τ : T →ₐ[S] Localization.Away (g * s) := IsLocalization.liftAlgHom (M := .powers g)
    (f := Algebra.ofId S _) (by rintro ⟨_, j, rfl⟩; simpa using hu.1.pow j)
  have hτh : IsUnit (τ h) := by
    refine isUnit_of_mul_isUnit_left (y := τ (algebraMap S T (g ^ j))) ?_
    rw [← map_mul, hs, τ.commutes]
    exact hu.2
  let δ : Localization.Away h →+* Localization.Away (g * s) :=
    IsLocalization.Away.lift (g := τ.toRingHom) h hτh
  have hδ : δ.comp (algebraMap T (Localization.Away h)) = τ.toRingHom :=
    IsLocalization.Away.lift_comp h hτh
  have hδqf : δ.QuasiFinite := by
    refine .of_comp (g := (algebraMap T (Localization.Away h)).comp (algebraMap S T)) ?_
    rw [← RingHom.comp_assoc, hδ, show τ.toRingHom.comp (algebraMap S T) = _ from τ.comp_algebraMap]
    exact .holdsForLocalizationAway _ (g * s)
  refine ⟨g * s, Ideal.IsPrime.mul_notMem ‹_› hg hsQ, τ, ?_⟩
  rw [← hδ, RingHom.comp_assoc, ← IsScalarTower.algebraMap_eq]
  exact hδqf.comp (RingHom.quasiFinite_algebraMap.mpr hqf)

/-- Let `𝔮` be a prime of `S` over `𝔭 ⊆ R` and `g ∉ 𝔮`, and let `y_1, …, y_n ∈ S_g` make
`κ(𝔭) ⊗_R S_g` finite over `κ(𝔭)[x_1, …, x_n]`. Then `R[x_1, …, x_n] → S_{g'}`, `x_i ↦ y_i`, is
quasi-finite for some `g' ∉ 𝔮` such that `S → S_{g'}` factors through `S_g`. -/
theorem Algebra.exists_quasiFinite_comp_aeval_away {R S : Type*} [CommRing R] [CommRing S]
    [Algebra R S] [Algebra.FiniteType R S] (q : Ideal S) [q.IsPrime] {n : ℕ} {g : S} (hg : g ∉ q)
    (y : Fin n → Localization.Away g) (hy : (MvPolynomial.aeval (fun i ↦ 1 ⊗ₜ y i) :
      MvPolynomial (Fin n) (q.under R).ResidueField →ₐ[(q.under R).ResidueField]
        (q.under R).Fiber (Localization.Away g)).toRingHom.Finite) :
    ∃ g' ∉ q, ∃ τ : Localization.Away g →ₐ[S] Localization.Away g',
      ((τ.restrictScalars R).comp (MvPolynomial.aeval (R := R) y)).toRingHom.QuasiFinite := by
  revert y
  set T := Localization.Away g
  intro y hy
  let ψ : MvPolynomial (Fin n) R →ₐ[R] T := MvPolynomial.aeval y
  let := ψ.toRingHom.toAlgebra
  have : IsScalarTower R (MvPolynomial (Fin n) R) T := .of_algebraMap_eq fun a ↦
    (ψ.commutes a).symm
  have : Algebra.FiniteType (MvPolynomial (Fin n) R) T := .of_restrictScalars_finiteType R _ _
  obtain ⟨Q, hQ⟩ : (⟨q, ‹_›⟩ : PrimeSpectrum S) ∈
      Set.range (PrimeSpectrum.comap (algebraMap S T)) := by
    rwa [PrimeSpectrum.localization_away_comap_range T g]
  replace hQ : Q.asIdeal.comap (algebraMap S T) = q := congrArg PrimeSpectrum.asIdeal hQ
  have hQR : q.under R = (Q.asIdeal.under (MvPolynomial (Fin n) R)).under R := by
    rw [Ideal.under_under, ← hQ, Ideal.under_def, Ideal.comap_comap,
      ← IsScalarTower.algebraMap_eq]
  have : Algebra.WeaklyQuasiFiniteAt (MvPolynomial (Fin n) R) Q.asIdeal := by
    refine .of_finite_baseChange (A := R) (K := (q.under R).ResidueField)
      (.of_comp_finite (f := MvPolynomial.aeval fun i ↦ 1 ⊗ₜ MvPolynomial.X i)
        ((congrArg RingHom.Finite ?_).mpr hy)) Q.asIdeal
      (Ideal.ResidueField.mapₐ _ _ (Algebra.ofId R _) hQR)
    refine MvPolynomial.ringHom_ext (fun a ↦ ?_) fun i ↦ ?_
    · simp [← MvPolynomial.algebraMap_eq]
    · simp [RingHom.algebraMap_toAlgebra, ψ]
  obtain ⟨h, hh, hqf⟩ := Algebra.WeaklyQuasiFiniteAt.exists_notMem_quasiFinite_away
    (R := MvPolynomial (Fin n) R) Q.asIdeal
  obtain ⟨g', hg', τ, hτ⟩ := Algebra.exists_quasiFinite_comp_algebraMap_away hg Q.asIdeal hQ hh hqf
  exact ⟨g', hg', τ, hτ⟩

/-- **Stacks 00QE.** Let `S` be an `R`-algebra of finite type and `𝔮` a prime of `S` with
`dim_𝔮(S/R) = n`. There are `g ∉ 𝔮` and a quasi-finite `R`-algebra map
`R[x_1, …, x_n] → S_g`. -/
@[stacks 00QE]
theorem Algebra.exists_quasiFinite_mvPolynomial_away {R S : Type*} [CommRing R] [CommRing S]
    [Algebra R S] [Algebra.FiniteType R S] (q : Ideal S) [q.IsPrime] {n : ℕ}
    (hn : Algebra.relativeDimensionAt R q = n) :
    ∃ g ∉ q, ∃ φ : MvPolynomial (Fin n) R →ₐ[R] Localization.Away g,
      φ.toRingHom.QuasiFinite := by
  obtain ⟨g, hg, hdim⟩ := Algebra.exists_notMem_ringKrullDim_fiber_eq (R := R) q
  obtain ⟨y, hy⟩ := Ideal.Fiber.exists_finite_aeval_one_tmul (q.under R) (hdim.trans hn)
  obtain ⟨g', hg', τ, hτ⟩ := Algebra.exists_quasiFinite_comp_aeval_away q hg y hy
  exact ⟨g', hg', _, hτ⟩
