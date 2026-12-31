/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/Dualizing/DimensionFunctionSpecialization.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to what this library needs,
and revised to its conventions.
-/
module

public import Preliminaries.MoreOnAlgebra.Tor.DerivedExtensionScalarsTor
public import DerivedCategoriesInGeometry.Scheme.DualizingComplexes.DimensionFunctionSurjective
public import DerivedCategoriesInGeometry.Scheme.DualizingComplexes.MinimalPrimeNonvanishing
public import Preliminaries.CommutativeAlgebra.Localization.LocalizedModuleTwoStep
public import Preliminaries.Topology.Dimension.DimensionFunction

/-!
# The dimension function of a dualizing complex is a dimension function

Let `K` be a dualizing complex over a Noetherian ring `A`.  The function `δ_K : Spec A → ℤ` of
`Dualizing.dualizingDimension` drops by one along every immediate specialization and is strictly
decreasing along every nontrivial specialization.

## Main definitions

* `Dualizing.dualizingDimensionFunction`: `δ_K` as a `TopologicalSpace.DimensionFunction`.

## Main results

* `Dualizing.dualizingDimension_eq_succ_of_isImmediateSpecialization`: `δ_K(p) = δ_K(q) + 1` for an
  immediate specialization `p ⤳ q`.
* `Dualizing.dualizingDimension_lt_of_specializes`: `δ_K(q) < δ_K(p)` for a nontrivial
  specialization `p ⤳ q`.

## References

* [Stacks Project, Tag 0A7Z](https://stacks.math.columbia.edu/tag/0A7Z)
* [Stacks Project, Tag 0A7Y](https://stacks.math.columbia.edu/tag/0A7Y)
* [Stacks Project, Tag 0A7X](https://stacks.math.columbia.edu/tag/0A7X)
* [Stacks Project, Tag 0A7V](https://stacks.math.columbia.edu/tag/0A7V)
* [Stacks Project, Tag 0A7W](https://stacks.math.columbia.edu/tag/0A7W)
-/

@[expose] public noncomputable section

open CategoryTheory DCAG.PseudoCoherence TopologicalSpace

attribute [local instance] HasDerivedCategory.standard

universe u v

namespace Dualizing

/-! ### Localizing twice -/

/-- Localizing at a prime `P` of `A[T⁻¹]` is localizing at its preimage in `A`. -/
private def localizationTwiceEquiv
    {A : Type u} {M : Type (max v u)} [CommRing A]
    [AddCommGroup M] [Module A M] (T : Submonoid A)
    (P : Ideal (Localization T)) [P.IsPrime] :
    let p := P.comap (algebraMap A (Localization T))
    LocalizedModule p.primeCompl M ≃ₗ[A]
      LocalizedModule P.primeCompl (LocalizedModule T M) := by
  let p := P.comap (algebraMap A (Localization T))
  haveI : p.IsPrime := Ideal.comap_isPrime _ P
  haveI : IsLocalization p.primeCompl (Localization.AtPrime P) :=
    IsLocalization.isLocalization_atPrime_localization_atPrime T P
  let g : M →ₗ[A] LocalizedModule P.primeCompl (LocalizedModule T M) :=
    (LocalizedModule.mkLinearMap P.primeCompl (LocalizedModule T M)).restrictScalars A ∘ₗ
      LocalizedModule.mkLinearMap T M
  haveI : IsLocalizedModule p.primeCompl g := DCAG.isLocalizedModule_comp_mkLinearMap T M P
  exact IsLocalizedModule.linearEquiv p.primeCompl
    (LocalizedModule.mkLinearMap p.primeCompl M) g

/-- The zero ideal of a localization of a domain has the zero ideal as preimage. -/
private theorem comap_bot_localizationAtPrime {A : Type u} [CommRing A] [IsDomain A]
    (q : PrimeSpectrum A) :
    (⊥ : Ideal (Localization.AtPrime q.asIdeal)).comap
      (algebraMap A (Localization.AtPrime q.asIdeal)) = ⊥ :=
  Ideal.comap_bot_of_injective _
    (IsLocalization.injective _ q.asIdeal.primeCompl_le_nonZeroDivisors)

/-- Over a domain, the cohomology of `K` is nonzero at the generic point if and only if
that of the localization of `K` at a prime `q` is. -/
private theorem nontrivial_generic_homology_localization_iff
    {A : Type u} [CommRing A] [IsDomain A]
    (K : DerivedCategory (ModuleCat.{max v u} A)) (q : PrimeSpectrum A)
    (i : ℤ) :
    Nontrivial (LocalizedModule (⊥ : Ideal A).primeCompl
      ((DerivedCategory.homologyFunctor (ModuleCat.{max v u} A) i).obj K)) ↔
    Nontrivial (LocalizedModule (⊥ : Ideal (Localization.AtPrime q.asIdeal)).primeCompl
      ((DerivedCategory.homologyFunctor (ModuleCat.{max v u}
        (Localization.AtPrime q.asIdeal)) i).obj
        ((derivedExtensionScalars (algebraMap A (Localization.AtPrime q.asIdeal))).obj K))) := by
  let T := q.asIdeal.primeCompl
  let R := Localization.AtPrime q.asIdeal
  let M := (DerivedCategory.homologyFunctor (ModuleCat.{max v u} A) i).obj K
  let N := (DerivedCategory.homologyFunctor (ModuleCat.{max v u} R) i).obj
    ((derivedExtensionScalars (algebraMap A R)).obj K)
  let P : Ideal R := ⊥
  have hprimeCompl : (P.comap (algebraMap A R)).primeCompl = (⊥ : Ideal A).primeCompl := by
    ext x
    change x ∉ P.comap (algebraMap A R) ↔ x ∉ (⊥ : Ideal A)
    rw [comap_bot_localizationAtPrime]
  let eTwice : LocalizedModule (⊥ : Ideal A).primeCompl M ≃ₗ[A]
      LocalizedModule P.primeCompl (LocalizedModule T M) :=
    hprimeCompl.symm ▸ localizationTwiceEquiv (A := A) (M := M) T P
  let : Module A N := Module.compHom N (algebraMap A R)
  have : IsScalarTower A R N := IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl
  let eA : N ≃ₗ[A] LocalizedModule T M :=
    (homologyDerivedExtensionScalarsIso T R K i).toLinearEquiv
  let eR := (CochainComplex.DerivedTensor.localizedModuleFunctor.{u, max v u} P.primeCompl).mapIso
    (eA.extendScalarsOfIsLocalization T R).toModuleIso
  exact (eTwice.toEquiv.trans eR.symm.toLinearEquiv.toEquiv).nontrivial_congr

/-! ### Passing to the quotient by the generic point -/

/-- The image in `A/p` of a prime `q` containing `p`. -/
private def quotientPrime {A : Type u} [CommRing A] (p q : PrimeSpectrum A)
    (hpq : p.asIdeal ≤ q.asIdeal) : PrimeSpectrum (A ⧸ p.asIdeal) :=
  ⟨Ideal.map (Ideal.Quotient.mk p.asIdeal) q.asIdeal,
    Ideal.map_isPrime_of_surjective (Ideal.Quotient.mk_surjective (I := p.asIdeal))
      (by rw [Ideal.mk_ker]; exact hpq)⟩

/-- The image of `q` in `A/p` contracts back to `q`. -/
private theorem comap_quotientPrime {A : Type u} [CommRing A] (p q : PrimeSpectrum A)
    (hpq : p.asIdeal ≤ q.asIdeal) :
    PrimeSpectrum.comap (Ideal.Quotient.mk p.asIdeal) (quotientPrime p q hpq) = q := by
  apply PrimeSpectrum.ext
  change Ideal.comap (Ideal.Quotient.mk p.asIdeal)
    (Ideal.map (Ideal.Quotient.mk p.asIdeal) q.asIdeal) = q.asIdeal
  rw [Ideal.comap_map_of_surjective (Ideal.Quotient.mk p.asIdeal)
    (Ideal.Quotient.mk_surjective (I := p.asIdeal)) q.asIdeal, ← RingHom.ker_eq_comap_bot,
    Ideal.mk_ker, sup_eq_left.mpr hpq]

/-- The generic point of `Spec A/p` contracts to `p`. -/
private theorem quotientBot_comap {A : Type u} [CommRing A] (p : PrimeSpectrum A)
    [IsDomain (A ⧸ p.asIdeal)] :
    PrimeSpectrum.comap (Ideal.Quotient.mk p.asIdeal)
      (⊥ : PrimeSpectrum (A ⧸ p.asIdeal)) = p := by
  apply PrimeSpectrum.ext
  change Ideal.comap (Ideal.Quotient.mk p.asIdeal) ⊥ = p.asIdeal
  rw [← RingHom.ker_eq_comap_bot, Ideal.mk_ker]

/-- An immediate specialization `p ⤳ q` becomes an immediate specialization from the generic
point of `Spec A/p`. -/
private theorem quotient_immediate {A : Type u} [CommRing A] (p q : PrimeSpectrum A)
    (hpq : p.asIdeal ≤ q.asIdeal) (himm : IsImmediateSpecialization p q) :
    letI : IsDomain (A ⧸ p.asIdeal) := (Ideal.Quotient.isDomain_iff_prime _).2 p.isPrime
    IsImmediateSpecialization (⊥ : PrimeSpectrum (A ⧸ p.asIdeal))
      (quotientPrime p q hpq) := by
  let : IsDomain (A ⧸ p.asIdeal) := (Ideal.Quotient.isDomain_iff_prime _).2 p.isPrime
  let f := Ideal.Quotient.mk p.asIdeal
  let qbar := quotientPrime p q hpq
  have hcq : PrimeSpectrum.comap f qbar = q := comap_quotientPrime p q hpq
  refine (isImmediateSpecialization_iff _ _).2 ⟨?_, ?_, ?_⟩
  · exact (PrimeSpectrum.le_iff_specializes _ _).mp bot_le
  · intro h
    have h' := congrArg (PrimeSpectrum.comap f) h
    rw [quotientBot_comap, hcq] at h'
    exact ((isImmediateSpecialization_iff p q).mp himm).2.1 h'
  · intro z hz0 hzq
    have hinj := PrimeSpectrum.comap_injective_of_surjective f Ideal.Quotient.mk_surjective
    have hcont := PrimeSpectrum.continuous_comap f
    have hp : p ⤳ PrimeSpectrum.comap f z := by
      simpa only [f, quotientBot_comap] using hz0.map hcont
    have hq : PrimeSpectrum.comap f z ⤳ q := by
      simpa only [f, comap_quotientPrime] using hzq.map hcont
    exact (((isImmediateSpecialization_iff p q).mp himm).2.2 _ hp hq).imp
      (fun h ↦ hinj (h.trans (quotientBot_comap p).symm)) fun h ↦ hinj (h.trans hcq.symm)

/-- A prime of a Noetherian domain that is an immediate specialization of the generic point has
height one. -/
private theorem height_eq_one_of_bot_immediate {B : Type u} [CommRing B]
    [IsNoetherianRing B] [IsDomain B] {q : PrimeSpectrum B}
    (himm : IsImmediateSpecialization (⊥ : PrimeSpectrum B) q) : q.asIdeal.height = 1 := by
  have hparts := (isImmediateSpecialization_iff (⊥ : PrimeSpectrum B) q).mp himm
  have hbotq : (⊥ : PrimeSpectrum B) < q := bot_lt_iff_ne_bot.mpr (Ne.symm hparts.2.1)
  have : q.asIdeal.FiniteHeight := Ideal.finiteHeight_of_isNoetherianRing _
  have hfinite : Order.height q < ⊤ := by
    simpa [PrimeSpectrum.height_eq_orderHeight] using
      (Ideal.height_lt_top_of_isPrime : q.asIdeal.height < ⊤)
  have horder : Order.height q = (1 : ℕ∞) :=
    (Order.height_eq_coe_add_one_iff).2 ⟨hfinite,
      ⟨⊥, hbotq, Order.height_bot _⟩,
      fun y hy ↦ by
        have hyEq := hparts.2.2 y
          ((PrimeSpectrum.le_iff_specializes _ _).mp bot_le)
          ((PrimeSpectrum.le_iff_specializes _ _).mp (le_of_lt hy))
        rcases hyEq with rfl | hEq
        · simp
        · subst y
          exact False.elim (lt_irrefl q hy)⟩
  simpa [PrimeSpectrum.height_eq_orderHeight] using horder

/-! ### The step at the generic point of a domain -/

/-- Over a Noetherian domain, at a prime `q` of height `d` the cohomology of `K` at the generic
point is nonzero in degree `-d - δ_K(q)`. -/
private theorem nontrivial_generic_homology_of_height
    {A : Type u} [CommRing A] [IsNoetherianRing A] [IsDomain A]
    (K : DerivedCategory (ModuleCat.{max v u} A)) (hK : IsDualizingComplex K)
    (q : PrimeSpectrum A) (d : ℕ) (hq : q.asIdeal.height = d) :
    Nontrivial (LocalizedModule (⊥ : Ideal A).primeCompl
      ((DerivedCategory.homologyFunctor (ModuleCat.{max v u} A)
        (-(d : ℤ) - dualizingDimension.{u, v} K q)).obj K)) := by
  let R := Localization.AtPrime q.asIdeal
  have : IsNoetherianRing R :=
    IsLocalization.isNoetherianRing q.asIdeal.primeCompl R inferInstance
  let Kq := (derivedExtensionScalars (algebraMap A R)).obj K
  let n := dualizingDimension.{u, v} K q
  have hn : IsNormalizedDualizingComplex.{u, v} (Kq⟦-n⟧) :=
    dualizingDimension_spec.{u, v} K hK q
  have hmin : IsMinimalPrime (⊥ : Ideal R) := ⟨⟨inferInstance, bot_le⟩, fun _ _ _ ↦ bot_le⟩
  have hdim : ringKrullDim (R ⧸ (⊥ : Ideal R)) = ((d : ℕ) : WithBot ℕ∞) := by
    rw [ringKrullDim_eq_of_ringEquiv (RingEquiv.quotientBot R)]
    simpa [hq] using IsLocalization.AtPrime.ringKrullDim_eq_height q.asIdeal R
  have hloc : Nontrivial (LocalizedModule (⊥ : PrimeSpectrum R).asIdeal.primeCompl
      ((DerivedCategory.homologyFunctor (ModuleCat.{max v u} R) (-(d : ℤ))).obj (Kq⟦-n⟧))) :=
    (nontrivial_localized_homology_iff_eq_neg_dimension.{u, v} (Kq⟦-n⟧) hn
      (⊥ : PrimeSpectrum R) hmin d hdim (-(d : ℤ))).mpr rfl
  let H := DerivedCategory.homologyFunctor (ModuleCat.{max v u} R) 0
  let eShift :=
    (CochainComplex.DerivedTensor.localizedModuleFunctor.{u, max v u}
      (⊥ : PrimeSpectrum R).asIdeal.primeCompl).mapIso
        ((H.shiftIso (-n) (-(d : ℤ)) (-(d : ℤ) - n) (by lia)).app Kq)
  have hraw : Nontrivial (LocalizedModule (⊥ : PrimeSpectrum R).asIdeal.primeCompl
      ((DerivedCategory.homologyFunctor (ModuleCat.{max v u} R) (-(d : ℤ) - n)).obj Kq)) :=
    eShift.toLinearEquiv.toEquiv.nontrivial_congr.mp hloc
  exact (nontrivial_generic_homology_localization_iff.{u, v} K q (-(d : ℤ) - n)).2 hraw

/-- Over a Noetherian domain the dimension function drops by one from the generic point to a
prime of height one. -/
private theorem dualizingDimension_bot_heightOne_step
    {A : Type u} [CommRing A] [IsNoetherianRing A] [IsDomain A]
    (K : DerivedCategory (ModuleCat.{max v u} A))
    (hK : IsDualizingComplex K) (q : PrimeSpectrum A)
    (hq : q.asIdeal.height = 1) :
    dualizingDimension.{u, v} K (⊥ : PrimeSpectrum A) =
      dualizingDimension.{u, v} K q + 1 := by
  have hminA : IsMinimalPrime (⊥ : Ideal A) := ⟨⟨inferInstance, bot_le⟩, fun _ _ _ ↦ bot_le⟩
  obtain ⟨i₀, -, hi₀_unique⟩ :=
    existsUnique_nontrivial_localized_homology.{u, max v u} K hK (⊥ : Ideal A) hminA
  have hheight₀ : (⊥ : PrimeSpectrum A).asIdeal.height = ((0 : ℕ) : ℕ∞) :=
    Ideal.height_eq_zero_iff.2 (show (⊥ : Ideal A) ∈ minimalPrimes A from hminA)
  have h₀ := hi₀_unique _ (nontrivial_generic_homology_of_height.{u, v} K hK ⊥ 0 hheight₀)
  have h₁ := hi₀_unique _
    (nontrivial_generic_homology_of_height.{u, v} K hK q 1 (by simpa using hq))
  push_cast at h₀ h₁
  lia

/-! ### The dimension function -/

/-- The dimension function of a dualizing complex drops by exactly one along an immediate
specialization. -/
@[stacks 0A7Z "δ(p) = δ(q) + 1 for an immediate specialization p ⤳ q"]
theorem dualizingDimension_eq_succ_of_isImmediateSpecialization
    {A : Type u} [CommRing A] [IsNoetherianRing A]
    (K : DerivedCategory (ModuleCat.{max v u} A)) (hK : IsDualizingComplex K)
    {p q : PrimeSpectrum A} (himm : IsImmediateSpecialization p q) :
    dualizingDimension.{u, v} K p = dualizingDimension.{u, v} K q + 1 := by
  have hpq : p.asIdeal ≤ q.asIdeal :=
    (PrimeSpectrum.asIdeal_le_asIdeal p q).mpr
      ((PrimeSpectrum.le_iff_specializes p q).mpr
        ((isImmediateSpecialization_iff p q).mp himm).1)
  let f := Ideal.Quotient.mk p.asIdeal
  have : IsDomain (A ⧸ p.asIdeal) := (Ideal.Quotient.isDomain_iff_prime _).2 p.isPrime
  let qbar := quotientPrime p q hpq
  have hheight : qbar.asIdeal.height = 1 :=
    height_eq_one_of_bot_immediate (quotient_immediate p q hpq himm)
  let Kbar := (derivedHom.{u, v} f).obj K
  have hKbar : IsDualizingComplex Kbar :=
    isDualizingComplex_derivedHom_of_finite.{u, v} f
      (RingHom.Finite.of_surjective f (Ideal.Quotient.mk_surjective (I := p.asIdeal))) K hK
  have hdimQ : dualizingDimension.{u, v} Kbar qbar = dualizingDimension.{u, v} K q := by
    have h := dualizingDimension_derivedHom_of_surjective.{u, v} f
      (Ideal.Quotient.mk_surjective (I := p.asIdeal)) K hK qbar
    rwa [comap_quotientPrime p q hpq] at h
  have hdimP : dualizingDimension.{u, v} Kbar (⊥ : PrimeSpectrum (A ⧸ p.asIdeal)) =
      dualizingDimension.{u, v} K p := by
    have h := dualizingDimension_derivedHom_of_surjective.{u, v} f
      (Ideal.Quotient.mk_surjective (I := p.asIdeal)) K hK
      (⊥ : PrimeSpectrum (A ⧸ p.asIdeal))
    rwa [quotientBot_comap p] at h
  rw [← hdimP, ← hdimQ]
  exact dualizingDimension_bot_heightOne_step.{u, v} Kbar hKbar qbar hheight

/-- In a Noetherian ring the height increases strictly along a nontrivial specialization. -/
private theorem height_toNat_lt {A : Type*} [CommRing A] [IsNoetherianRing A]
    {p q : PrimeSpectrum A} (h : p ⤳ q) (hne : p ≠ q) :
    p.asIdeal.height.toNat < q.asIdeal.height.toNat := by
  have : p.asIdeal.FiniteHeight := Ideal.finiteHeight_of_isNoetherianRing _
  have : q.asIdeal.FiniteHeight := Ideal.finiteHeight_of_isNoetherianRing _
  have hlt : p.asIdeal < q.asIdeal :=
    lt_of_le_of_ne ((PrimeSpectrum.le_iff_specializes p q).2 h) fun h ↦ hne (PrimeSpectrum.ext h)
  have hht := Ideal.height_strict_mono_of_isPrime_of_isPrime hlt
  rw [← ENat.natCast_toNat (Ideal.height_ne_top_of_isPrime (I := p.asIdeal)),
    ← ENat.natCast_toNat (Ideal.height_ne_top_of_isPrime (I := q.asIdeal))] at hht
  exact_mod_cast hht

/-- A nontrivial specialization that is not immediate has a point strictly between. -/
private theorem exists_specializes_of_not_isImmediateSpecialization {X : Type*}
    [TopologicalSpace X] {x y : X} (h : x ⤳ y) (hne : x ≠ y)
    (himm : ¬ IsImmediateSpecialization x y) : ∃ z, x ⤳ z ∧ z ⤳ y ∧ z ≠ x ∧ z ≠ y := by
  by_contra hcon
  push Not at hcon
  exact himm ((isImmediateSpecialization_iff x y).2
    ⟨h, hne, fun z hxz hzy ↦ or_iff_not_imp_left.2 (hcon z hxz hzy)⟩)

/-- On the spectrum of a Noetherian ring, a function that drops by one along every immediate
specialization is strictly decreasing along every nontrivial specialization. -/
private theorem strictAnti_of_step {A : Type*} [CommRing A] [IsNoetherianRing A]
    (d : PrimeSpectrum A → ℤ)
    (hstep : ∀ ⦃p q : PrimeSpectrum A⦄, IsImmediateSpecialization p q → d p = d q + 1)
    ⦃p q : PrimeSpectrum A⦄ (hpq : p ⤳ q) (hne : p ≠ q) : d q < d p := by
  induction hn : q.asIdeal.height.toNat - p.asIdeal.height.toNat using Nat.strong_induction_on
    generalizing p q with
  | h n ih =>
    by_cases himm : IsImmediateSpecialization p q
    · have h := hstep himm
      lia
    · obtain ⟨r, hpr, hrq, hrp, hrq'⟩ :=
        exists_specializes_of_not_isImmediateSpecialization hpq hne himm
      have h₁ := height_toNat_lt hpr hrp.symm
      have h₂ := height_toNat_lt hrq hrq'
      exact (ih _ (by lia) hrq hrq' rfl).trans (ih _ (by lia) hpr hrp.symm rfl)

/-- The dimension function of a dualizing complex drops strictly along a non-trivial
specialization. -/
@[stacks 0A7Z "δ(q) < δ(p) for a non-trivial specialization p ⤳ q"]
theorem dualizingDimension_lt_of_specializes
    {A : Type u} [CommRing A] [IsNoetherianRing A]
    (K : DerivedCategory (ModuleCat.{max v u} A)) (hK : IsDualizingComplex K)
    {p q : PrimeSpectrum A} (hpq : p ⤳ q) (hne : p ≠ q) :
    dualizingDimension.{u, v} K q < dualizingDimension.{u, v} K p :=
  strictAnti_of_step (dualizingDimension.{u, v} K)
    (fun _ _ himm ↦ dualizingDimension_eq_succ_of_isImmediateSpecialization.{u, v} K hK himm)
    hpq hne

/-- The dimension function `δ_K` of a dualizing complex `K` over a Noetherian ring `A`, as a
dimension function on `Spec A`. -/
@[stacks 0A7Z "the function δ of a dualizing complex is a dimension function on Spec A"]
def dualizingDimensionFunction {A : Type u} [CommRing A] [IsNoetherianRing A]
    (K : DerivedCategory (ModuleCat.{max v u} A)) (hK : IsDualizingComplex K) :
    TopologicalSpace.DimensionFunction (PrimeSpectrum A) where
  toFun := dualizingDimension.{u, v} K
  strictAnti_specializes _ _ hpq hne := dualizingDimension_lt_of_specializes.{u, v} K hK hpq hne
  step_immediate _ _ himm :=
    dualizingDimension_eq_succ_of_isImmediateSpecialization.{u, v} K hK himm

/-- The value of `dualizingDimensionFunction K hK` at `p` is `dualizingDimension K p`. -/
@[simp]
theorem dualizingDimensionFunction_apply {A : Type u} [CommRing A] [IsNoetherianRing A]
    (K : DerivedCategory (ModuleCat.{max v u} A)) (hK : IsDualizingComplex K)
    (p : PrimeSpectrum A) :
    dualizingDimensionFunction.{u, v} K hK p = dualizingDimension.{u, v} K p :=
  rfl

end Dualizing
