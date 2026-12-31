/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Discriminant/GorensteinLocus.lean
Changed: reduced to the declarations that this library needs, and revised to its conventions.
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.FiniteOpenFactorizationExistence
public import DerivedCategoriesInGeometry.Scheme.DualizingComplexes.Discriminant.DualizingModuleCompleteIntersection
public import DerivedCategoriesInGeometry.Scheme.DualizingComplexes.GorensteinFormalFibreAxioms
public import Preliminaries.CommutativeAlgebra.Etale.LocalStructure
public import Preliminaries.CommutativeAlgebra.Support.Basic
public import Preliminaries.ModulesOnSites.Sheaf.RingedPoint
public import Preliminaries.MoreOnAlgebra.Dualizing.GorensteinTransport
public import Preliminaries.SheavesOfModules.FiniteLocallyFreeRank.Sheaf
public import SchemeTheory.AlgebraicAndFormalGeometry.AlgebraizeAffine
public import SchemeTheory.DiscriminantsAndDifferents.DualizingBaseChange.Tower
public import SchemeTheory.DiscriminantsAndDifferents.DualizingComposition.Factorizations
public import SchemeTheory.DiscriminantsAndDifferents.DualizingModule
public import SchemeTheory.DiscriminantsAndDifferents.DualizingModuleFinite
public import SchemeTheory.DiscriminantsAndDifferents.DualizingModulesQuasi.FlatAlgebraBaseChange
public import SchemeTheory.DiscriminantsAndDifferents.FlatOverBase
public import SchemeTheory.DiscriminantsAndDifferents.LocalizedModuleFree
public import SchemeTheory.DiscriminantsAndDifferents.OpenImmersionOfAway
public import SchemeTheory.DiscriminantsAndDifferents.SelfFactorization
public import SchemeTheory.Divisors.EffectiveCartier
public import SchemeTheory.LimitsOfSchemes.ModuleDescent.InvertibleInput
public import SchemeTheory.MoreOnMorphisms.Duality.GorensteinMorphisms.Fibres
public import SchemeTheory.MoreOnMorphisms.FiniteOverSmooth.ResidueFieldMap
public import SchemeTheory.MoreOnMorphisms.Thickenings
public import SchemeTheory.MorphismsOfSchemes.Pullback.AffineOpens
public import SchemeTheory.PropertiesOfSchemes.FreeSections
public import SchemeTheory.PropertiesOfSchemes.QuasicoherentBasicOpen.LocalSections
public import SchemeTheory.Schemes.QuasiCoherent.AffineLocalFree

/-!
# The Gorenstein locus of a flat quasi-finite algebra

Let `A → B` be a flat quasi-finite homomorphism of finite type of Noetherian rings, with relative
dualizing module `ω_{B/A}`. The local ring at a prime `q` of the fibre through `q` is Gorenstein
exactly when `(ω_{B/A})_q` is an invertible `B_q`-module. Consequently the set of primes of `B` at
which the fibre local ring is Gorenstein is open.

## Main results

* `DCAG.Discriminant.isGorensteinLocalRing_iff_invertible_baseChange_dual`: for a finite algebra
  `F` over a field `k` and a prime `Q` of `F`, the local ring `F_Q` is Gorenstein exactly when
  `F_Q ⊗_F Hom_k(F, k)` is an invertible `F_Q`-module.
* `DCAG.Discriminant.isGorensteinLocalRing_fiber_iff_invertible_dualizingModule`: the pointwise
  criterion in terms of `ω_{B/A}`.
* `DCAG.Discriminant.isOpen_setOf_isGorensteinLocalRing_fiber`: openness of the locus.
-/

@[expose] public section

open scoped TensorProduct

universe u

namespace DCAG.Discriminant

attribute [local instance] algebraDualModule

/-- Invertibility of a base change passes along a homomorphism of algebras. -/
theorem invertible_baseChange_of_algHom {R S T M : Type*} [CommRing R] [CommRing S]
    [CommRing T] [Algebra R S] [Algebra R T] [AddCommGroup M] [Module R M]
    (φ : S →ₐ[R] T) (h : Module.Invertible S (S ⊗[R] M)) :
    Module.Invertible T (T ⊗[R] M) := by
  let : Algebra S T := φ.toRingHom.toAlgebra
  let : IsScalarTower R S T := IsScalarTower.of_algebraMap_eq fun r ↦ (φ.commutes r).symm
  exact Module.Invertible.congr (TensorProduct.AlgebraTensorModule.cancelBaseChange R S T T M)

/-- Invertibility is invariant under linear equivalence. -/
private theorem invertible_iff_of_linearEquiv {R M N : Type*} [CommRing R] [AddCommGroup M]
    [Module R M] [AddCommGroup N] [Module R N] (e : M ≃ₗ[R] N) :
    Module.Invertible R M ↔ Module.Invertible R N :=
  ⟨fun _ ↦ Module.Invertible.congr e, fun _ ↦ Module.Invertible.congr e.symm⟩

/-- An invertible module over a local ring is free of rank one. -/
theorem nonempty_linearEquiv_of_invertible_of_isLocalRing {R M : Type*} [CommRing R]
    [IsLocalRing R] [AddCommGroup M] [Module R M] [Module.Invertible R M] :
    Nonempty (M ≃ₗ[R] R) :=
  Module.Invertible.free_iff_linearEquiv.mp inferInstance

/-- In an artinian ring every prime `Q` is the only prime avoiding some element. -/
theorem exists_notMem_and_forall_mem_of_ne {F : Type*} [CommRing F] [IsArtinianRing F]
    (Q : Ideal F) [hQ : Q.IsPrime] :
    ∃ h : F, h ∉ Q ∧ ∀ P : Ideal F, P.IsPrime → P ≠ Q → h ∈ P := by
  classical
  have hpick (P : PrimeSpectrum F) : ∃ a : F, a ∉ Q ∧ (P.asIdeal ≠ Q → a ∈ P.asIdeal) := by
    by_cases hP : P.asIdeal = Q
    · exact ⟨1, Q.ne_top_iff_one.mp hQ.ne_top, fun h ↦ absurd hP h⟩
    · have hle : ¬ P.asIdeal ≤ Q := fun hle ↦
        hP ((IsArtinianRing.isMaximal_of_isPrime P.asIdeal).eq_of_le hQ.ne_top hle)
      obtain ⟨a, haP, haQ⟩ := Set.not_subset.mp hle
      exact ⟨a, haQ, fun _ ↦ haP⟩
  choose a ha using hpick
  have : Fintype (PrimeSpectrum F) := Fintype.ofFinite _
  refine ⟨∏ P, a P, fun hmem ↦ ?_, fun P hP hne ↦ ?_⟩
  · obtain ⟨P, -, hP⟩ := (hQ.prod_mem_iff).mp hmem
    exact (ha P).1 hP
  · exact Ideal.mem_of_dvd _ (Finset.dvd_prod_of_mem a (Finset.mem_univ ⟨P, hP⟩))
      ((ha ⟨P, hP⟩).2 hne)

/-- If `h ∉ Q` lies in every other prime of an artinian ring `F`, then `F_h` is the localization of
`F` at `Q`. -/
private theorem isLocalizationAtPrime_away {F : Type*} [CommRing F] (Q : Ideal F)
    [Q.IsPrime] {h : F} (hhQ : h ∉ Q) (hh : ∀ P : Ideal F, P.IsPrime → P ≠ Q → h ∈ P) :
    IsLocalization.AtPrime (Localization.Away h) Q := by
  refine IsLocalization.of_le (Submonoid.powers h) Q.primeCompl
    (Submonoid.powers_le.mpr hhQ) fun s hs ↦ ?_
  by_contra hns
  obtain ⟨M, hM, hsM⟩ := exists_max_ideal_of_mem_nonunits hns
  have hPQ : M.comap (algebraMap F (Localization.Away h)) = Q := by
    by_contra hne
    exact hM.ne_top (Ideal.eq_top_of_isUnit_mem _ (hh _ (Ideal.IsPrime.comap _) hne)
      (IsLocalization.Away.algebraMap_isUnit h))
  exact hs (hPQ ▸ hsM)

/-- An artinian local ring is Gorenstein as a local ring exactly when it is a Gorenstein ring. -/
private theorem isGorensteinLocalRing_iff_isGorensteinRing (F : Type u) [CommRing F]
    [IsLocalRing F] [IsArtinianRing F] :
    Dualizing.IsGorensteinLocalRing F ↔ Dualizing.IsGorensteinRing F := by
  refine ⟨fun hF P hP ↦ ?_, Dualizing.isGorensteinLocalRing_of_isGorensteinRing F⟩
  obtain rfl : P = IsLocalRing.maximalIdeal F :=
    IsLocalRing.eq_maximalIdeal (IsArtinianRing.isMaximal_of_isPrime P)
  exact Dualizing.isGorensteinLocalRing_of_ringEquiv
    (IsLocalization.atUnits F (IsLocalRing.maximalIdeal F).primeCompl
      (S := Localization.AtPrime (IsLocalRing.maximalIdeal F))
      (fun x hx ↦ (IsLocalRing.notMem_maximalIdeal.mp hx : IsUnit x))).symm.toRingEquiv hF

/-- For a finite algebra `F` over a field `k` and `h ∈ F` with `F_h` finite over `k`,
`F_h ⊗_F Hom_k(F, k) ≅ Hom_k(F_h, k)`. -/
private noncomputable def awayDualEquiv {k F : Type u} [Field k] [CommRing F] [Algebra k F]
    [Module.Finite k F] (h : F) [Module.Finite k (Localization.Away h)] :
    Localization.Away h ⊗[F] Module.Dual k F ≃ₗ[Localization.Away h]
      Module.Dual k (Localization.Away h) :=
  haveI : IsNoetherianRing F := .of_finite k F
  (LinearEquiv.baseChange F (Localization.Away h) _ _ selfFactorizationDualEquiv.symm).trans
    ((LocalizedModule.isBaseChange (Submonoid.powers h)
      (dualizingModule (selfFactorization k F))).equiv.trans
        ((localizedModule_dualizingModule_equiv h (selfFactorization k F)
          (selfFactorization k (Localization.Away h)) (LocalizedModule.mkLinearMap _ _)
          inferInstance).trans selfFactorizationDualEquiv))

/-- The Gorenstein criterion over a field, at a prime. Let `F` be a finite algebra over a field `k`
and let `L` be the localization of `F` at a prime `Q`. Then `L` is Gorenstein exactly when
`L ⊗_F Hom_k(F, k)` is an invertible `L`-module. -/
theorem isGorensteinLocalRing_iff_invertible_baseChange_dual
    {k F L : Type u} [Field k] [CommRing F] [Algebra k F] [Module.Finite k F]
    [CommRing L] [Algebra F L] (Q : Ideal F) [Q.IsPrime] [IsLocalization.AtPrime L Q]
    [IsNoetherianRing L] [IsLocalRing L] :
    Dualizing.IsGorensteinLocalRing L ↔ Module.Invertible L (L ⊗[F] Module.Dual k F) := by
  have : IsArtinianRing F := IsArtinianRing.of_finite k F
  obtain ⟨h, hhQ, hh⟩ := exists_notMem_and_forall_mem_of_ne Q
  let Fh := Localization.Away h
  have : IsLocalization.AtPrime Fh Q := isLocalizationAtPrime_away Q hhQ hh
  let e : L ≃ₐ[F] Fh := IsLocalization.algEquiv Q.primeCompl L Fh
  have : IsLocalRing Fh := e.toRingEquiv.isLocalRing
  have : IsNoetherianRing Fh := isNoetherianRing_of_ringEquiv L e.toRingEquiv
  have : Module.Finite k Fh :=
    Module.Finite.of_surjective (IsScalarTower.toAlgHom k F Fh).toLinearMap
      (IsArtinianRing.localization_surjective (Submonoid.powers h) Fh)
  have hG : Dualizing.IsGorensteinLocalRing L ↔ Dualizing.IsGorensteinLocalRing Fh :=
    DCAG.Duality.isGorensteinLocalRing_ringEquiv_iff e.toRingEquiv
  have hInv : Module.Invertible L (L ⊗[F] Module.Dual k F) ↔
      Module.Invertible Fh (Fh ⊗[F] Module.Dual k F) :=
    ⟨invertible_baseChange_of_algHom e.toAlgHom, invertible_baseChange_of_algHom e.symm.toAlgHom⟩
  have : IsArtinianRing Fh := IsArtinianRing.of_finite k Fh
  have hDual : Dualizing.IsGorensteinRing Fh ↔ Module.Invertible Fh (Fh ⊗[F] Module.Dual k F) :=
    ⟨fun hFh ↦ (invertible_iff_of_linearEquiv (awayDualEquiv h)).mpr
        (invertible_dual_of_isGorensteinRing (k := k) hFh),
      fun hFh ↦ let := (invertible_iff_of_linearEquiv (awayDualEquiv h)).mp hFh
        isGorensteinRing_of_invertible_dual (k := k)⟩
  exact hG.trans ((isGorensteinLocalRing_iff_isGorensteinRing Fh).trans (hDual.trans hInv.symm))

/-- Two primes of the fibre `κ(𝔭) ⊗_A B` with the same contraction to `B` are equal. -/
theorem fiber_prime_eq_of_comap_eq {A B : Type*} [CommRing A] [CommRing B] [Algebra A B]
    (p : Ideal A) [p.IsPrime] (P Q : Ideal (p.Fiber B)) [P.IsPrime] [Q.IsPrime]
    (h : P.comap (Algebra.TensorProduct.includeRight : B →ₐ[A] p.Fiber B).toRingHom =
      Q.comap (Algebra.TensorProduct.includeRight : B →ₐ[A] p.Fiber B).toRingHom) : P = Q := by
  have := (PrimeSpectrum.preimageEquivFiber A B ⟨p, inferInstance⟩).symm.injective
    (a₁ := ⟨P, inferInstance⟩) (a₂ := ⟨Q, inferInstance⟩) (Subtype.ext (PrimeSpectrum.ext h))
  exact congrArg PrimeSpectrum.asIdeal this

attribute [local instance] Algebra.TensorProduct.rightAlgebra in
/-- For a prime `q` of an `R`-algebra `B` over `𝔭`, the `B`-algebra `B_q ⧸ 𝔭B_q` is an algebra over
the fibre `κ(𝔭) ⊗_R B`. -/
private theorem nonempty_algHom_fiber_quotient {R B : Type*} [CommRing R] [CommRing B] [Algebra R B]
    (q : Ideal B) [q.IsPrime] :
    Nonempty ((q.under R).Fiber B →ₐ[B]
      Localization.AtPrime q ⧸ (q.under R).map (algebraMap R (Localization.AtPrime q))) := by
  let S := Localization.AtPrime q
  let J := (q.under R).map (algebraMap R S)
  have hker : q.under R ≤ RingHom.ker (algebraMap R (S ⧸ J)) := fun a ha ↦ by
    change algebraMap R (S ⧸ J) a = 0
    rw [← Ideal.Quotient.mk_algebraMap R J, Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.mem_map_of_mem _ ha
  have hunits : (q.under R).primeCompl ≤
      Submonoid.comap (algebraMap R (S ⧸ J)) (IsUnit.submonoid (S ⧸ J)) := fun a ha ↦ by
    change IsUnit (algebraMap R (S ⧸ J) a)
    rw [IsScalarTower.algebraMap_apply R S (S ⧸ J), IsScalarTower.algebraMap_apply R B S]
    exact (IsLocalization.map_units (M := q.primeCompl) S ⟨algebraMap R B a, ha⟩).map _
  let : Algebra (q.under R).ResidueField (S ⧸ J) :=
    (Ideal.ResidueField.lift (q.under R) (algebraMap R (S ⧸ J)) hker hunits).toAlgebra
  have : IsScalarTower R (q.under R).ResidueField (S ⧸ J) :=
    IsScalarTower.of_algebraMap_eq fun a ↦ (Ideal.ResidueField.lift_algebraMap _ _ _ _ a).symm
  let ψ : (q.under R).Fiber B →ₐ[R] S ⧸ J := Algebra.TensorProduct.lift
    (IsScalarTower.toAlgHom R _ (S ⧸ J)) (IsScalarTower.toAlgHom R B (S ⧸ J))
    fun _ _ ↦ Commute.all _ _
  exact ⟨{ ψ with
    commutes' := fun b ↦ by
      change ψ (1 ⊗ₜ[R] b) = algebraMap B (S ⧸ J) b
      rw [Algebra.TensorProduct.lift_tmul, map_one, one_mul]
      rfl }⟩

attribute [local instance] Algebra.TensorProduct.rightAlgebra in
/-- Let `q` be a prime of an `R`-algebra `B` over `𝔭` and `Q` the prime of the fibre `κ(𝔭) ⊗_R B`
over `q`. The local ring of the fibre at `Q` maps to `B_q ⧸ 𝔭B_q`. -/
private theorem nonempty_algHom_localization_fiber_quotient {R B : Type*} [CommRing R] [CommRing B]
    [Algebra R B] (q : Ideal B) [q.IsPrime] (Q : Ideal ((q.under R).Fiber B)) [Q.IsPrime]
    (hQ : Q.comap (Algebra.TensorProduct.includeRight :
      B →ₐ[R] (q.under R).Fiber B).toRingHom = q) :
    Nonempty (Localization.AtPrime Q →ₐ[B]
      Localization.AtPrime q ⧸ (q.under R).map (algebraMap R (Localization.AtPrime q))) := by
  let S := Localization.AtPrime q
  let T := S ⧸ (q.under R).map (algebraMap R S)
  have : IsLocalRing T := (Ideal.localizationFiberPointRingEquiv R q).isLocalRing
  obtain ⟨ψ⟩ := nonempty_algHom_fiber_quotient (R := R) q
  have hmaxT : (IsLocalRing.maximalIdeal T).comap (algebraMap B T) = q := by
    have : (IsLocalRing.maximalIdeal T).comap (algebraMap S T) = IsLocalRing.maximalIdeal S :=
      IsLocalRing.eq_maximalIdeal
        (Ideal.comap_isMaximal_of_surjective _ Ideal.Quotient.mk_surjective)
    rw [IsScalarTower.algebraMap_eq B S T, ← Ideal.comap_comap, this]
    exact Localization.AtPrime.under_maximalIdeal
  refine ⟨IsLocalization.liftAlgHom (M := Q.primeCompl) (f := ψ) fun ⟨y, hy⟩ ↦ ?_⟩
  by_contra hny
  have hmem : ψ y ∈ IsLocalRing.maximalIdeal T := hny
  have hPQ : (IsLocalRing.maximalIdeal T).comap ψ.toRingHom = Q := by
    apply fiber_prime_eq_of_comap_eq
    rw [hQ, Ideal.comap_comap]
    convert hmaxT using 2
    exact ψ.comp_algebraMap
  exact hy (hPQ ▸ hmem)

attribute [local instance] Algebra.TensorProduct.rightAlgebra in
/-- Let `q` be a prime of an `R`-algebra `B` over `𝔭` and `Q` the prime of the fibre `κ(𝔭) ⊗_R B`
over `q`. The ring `B_q ⧸ 𝔭B_q` maps to the local ring of the fibre at `Q`. -/
private theorem nonempty_algHom_quotient_localization_fiber {R B : Type*} [CommRing R] [CommRing B]
    [Algebra R B] (q : Ideal B) [q.IsPrime] (Q : Ideal ((q.under R).Fiber B)) [Q.IsPrime]
    (hQ : Q.comap (Algebra.TensorProduct.includeRight :
      B →ₐ[R] (q.under R).Fiber B).toRingHom = q) :
    Nonempty (Localization.AtPrime q ⧸ (q.under R).map (algebraMap R (Localization.AtPrime q))
      →ₐ[B] Localization.AtPrime Q) := by
  let S := Localization.AtPrime q
  let Fib := (q.under R).Fiber B
  let L := Localization.AtPrime Q
  have hunits (y : q.primeCompl) : IsUnit ((Algebra.ofId B L) y) := by
    obtain ⟨y, hy⟩ := y
    change IsUnit (algebraMap B L y)
    rw [IsScalarTower.algebraMap_apply B Fib L]
    exact IsLocalization.map_units (M := Q.primeCompl) L
      ⟨algebraMap B Fib y, fun hmem ↦ hy (hQ ▸ hmem)⟩
  let σ : S →ₐ[B] L :=
    IsLocalization.liftAlgHom (M := q.primeCompl) (f := Algebra.ofId B L) hunits
  refine ⟨Ideal.Quotient.liftₐ _ σ fun a ha ↦ ?_⟩
  refine (Ideal.map_le_iff_le_comap.mpr (fun r hr ↦ ?_) ha : a ∈ RingHom.ker σ)
  change σ (algebraMap R S r) = 0
  rw [IsScalarTower.algebraMap_apply R B S, σ.commutes, IsScalarTower.algebraMap_apply B Fib L]
  change algebraMap Fib L ((1 : (q.under R).ResidueField) ⊗ₜ[R] algebraMap R B r) = 0
  rw [← Algebra.TensorProduct.tmul_one_eq_one_tmul,
    (Ideal.algebraMap_residueField_eq_zero).mpr hr, TensorProduct.zero_tmul, map_zero]

attribute [local instance] Algebra.TensorProduct.rightAlgebra in
/-- Let `R → B` be quasi-finite of finite type and flat with relative dualizing module `ω`, `𝔭` a
prime of `R` and `L` the local ring of the fibre `κ(𝔭) ⊗_R B` at a prime. Then `L` is Gorenstein
exactly when `L ⊗_B ω` is invertible. -/
private theorem isGorensteinLocalRing_fiber_iff_invertible_baseChange {R B : Type u} [CommRing R]
    [CommRing B] [Algebra R B] [IsNoetherianRing R]
    [Algebra.QuasiFinite R B] [Module.Flat R B] (F : FiniteOpenFactorization.{u, u, u} R B)
    (p : Ideal R) [p.IsPrime] (Q : Ideal (p.Fiber B)) [Q.IsPrime] :
    Dualizing.IsGorensteinLocalRing (Localization.AtPrime Q) ↔ Module.Invertible
      (Localization.AtPrime Q) (Localization.AtPrime Q ⊗[B] dualizingModule F) := by
  let k := p.ResidueField
  let Fib := p.Fiber B
  let L := Localization.AtPrime Q
  have : Module.Finite k Fib := Module.Finite.of_quasiFinite
  let H := FiniteOpenFactorization.baseChange F k
  let eB : Fib ⊗[B] dualizingModule F ≃ₗ[Fib] dualizingModule H :=
    LinearEquiv.ofBijective (dualizingModule.baseChangeLinearMap F k)
      (dualizingModule.baseChangeLinearMap_bijective F k)
  let eL : L ⊗[Fib] Module.Dual k Fib ≃ₗ[L] L ⊗[B] dualizingModule F :=
    (LinearEquiv.baseChange Fib L _ _ (eB.trans ((dualizingModuleEquiv H
      (selfFactorization k Fib)).trans selfFactorizationDualEquiv)).symm).trans
      (TensorProduct.AlgebraTensorModule.cancelBaseChange B Fib L L (dualizingModule F))
  exact (isGorensteinLocalRing_iff_invertible_baseChange_dual (k := k) (F := Fib) (L := L) Q).trans
    (invertible_iff_of_linearEquiv eL)

/-- For a flat quasi-finite algebra `R → B` with relative dualizing module `ω` and a prime `q` of
`B` over `𝔭`, the module `ω_q` is invertible exactly when `ω_q ⧸ 𝔭ω_q` is invertible over
`B_q ⧸ 𝔭B_q`. -/
private theorem invertible_quotient_baseChange_iff {R B : Type u} [CommRing R] [CommRing B]
    [Algebra R B] [IsNoetherianRing R] [IsNoetherianRing B] [Algebra.FiniteType R B]
    [Algebra.QuasiFinite R B] [Module.Flat R B] (F : FiniteOpenFactorization.{u, u, u} R B)
    (q : Ideal B) [q.IsPrime] :
    let S := Localization.AtPrime q
    let T := S ⧸ (q.under R).map (algebraMap R S)
    Module.Invertible T (T ⊗[S] LocalizedModule q.primeCompl (dualizingModule F)) ↔
      Module.Invertible S (LocalizedModule q.primeCompl (dualizingModule F)) := by
  intro S T
  let ω := dualizingModule F
  let N := LocalizedModule q.primeCompl ω
  have : IsLocalRing T := (Ideal.localizationFiberPointRingEquiv R q).isLocalRing
  refine ⟨fun h ↦ ?_, fun h ↦ inferInstance⟩
  let : Module R ω := Module.compHom ω (algebraMap R B)
  have : IsScalarTower R B ω := IsScalarTower.of_compHom R B ω
  have : Module.Finite B ω := dualizingModule_finite F
  have : Module.Flat R ω := dualizingModule_flat F
  have : Module.Free S N := free_localizedModule_of_free_quotient (A := R) (M := ω) q
    (inferInstanceAs (Module.Free T (T ⊗[S] N)))
  exact Module.Invertible.congr (LinearEquiv.ofFinrankEq S N (by
    rw [Module.finrank_self, ← Module.finrank_baseChange (R := T) (S := S),
      Module.Invertible.finrank_eq_one]))

attribute [local instance] Algebra.TensorProduct.rightAlgebra in
/-- The Gorenstein criterion for a flat quasi-finite algebra, at a prime. Let `A → B` be a flat
quasi-finite homomorphism of finite type of Noetherian rings with relative dualizing module
`ω_{B/A}`, let `q` be a prime of `B` over `𝔭`, and let `Q` be the corresponding prime of the fibre
`κ(𝔭) ⊗_A B`. The local ring of the fibre at `Q` is Gorenstein exactly when `(ω_{B/A})_q` is an
invertible `B_q`-module. -/
theorem isGorensteinLocalRing_fiber_iff_invertible_dualizingModule
    {R B : Type u} [CommRing R] [CommRing B] [Algebra R B]
    [IsNoetherianRing R] [IsNoetherianRing B]
    [Algebra.FiniteType R B] [Algebra.QuasiFinite R B] [Module.Flat R B]
    (F : FiniteOpenFactorization.{u, u, u} R B) (q : Ideal B) [q.IsPrime]
    (p : Ideal R) [p.IsPrime] (Q : Ideal (p.Fiber B)) [Q.IsPrime]
    (hQ : Q.comap (Algebra.TensorProduct.includeRight : B →ₐ[R] p.Fiber B).toRingHom = q) :
    Dualizing.IsGorensteinLocalRing (Localization.AtPrime Q) ↔
      Module.Invertible (Localization.AtPrime q)
        (LocalizedModule q.primeCompl (dualizingModule F)) := by
  have hp : q.under R = p := by
    rw [← hQ, Ideal.under, Ideal.comap_comap, AlgHom.toRingHom_eq_coe, AlgHom.comp_algebraMap]
    exact (Ideal.LiesOver.over (P := Q) (p := p)).symm
  subst hp
  let S := Localization.AtPrime q
  let T := S ⧸ (q.under R).map (algebraMap R S)
  obtain ⟨φ₁⟩ := nonempty_algHom_localization_fiber_quotient q Q hQ
  obtain ⟨φ₂⟩ := nonempty_algHom_quotient_localization_fiber q Q hQ
  let eT : T ⊗[S] LocalizedModule q.primeCompl (dualizingModule F) ≃ₗ[T]
      T ⊗[B] dualizingModule F :=
    (LinearEquiv.baseChange S T _ _
        (LocalizedModule.isBaseChange q.primeCompl (dualizingModule F)).equiv.symm).trans
      (TensorProduct.AlgebraTensorModule.cancelBaseChange B S T T (dualizingModule F))
  exact (isGorensteinLocalRing_fiber_iff_invertible_baseChange F _ Q).trans
    (Iff.trans ⟨invertible_baseChange_of_algHom φ₁, invertible_baseChange_of_algHom φ₂⟩
      ((invertible_iff_of_linearEquiv eT).symm.trans (invertible_quotient_baseChange_iff F q)))

/-- The primes at which a finitely presented module becomes invertible form an open set. -/
theorem isOpen_setOf_invertible_localizedModule {B M : Type u} [CommRing B] [AddCommGroup M]
    [Module B M] [Module.FinitePresentation B M] :
    IsOpen {q : PrimeSpectrum B | Module.Invertible (Localization.AtPrime q.asIdeal)
      (LocalizedModule q.asIdeal.primeCompl M)} := by
  have hset : {q : PrimeSpectrum B | Module.Invertible (Localization.AtPrime q.asIdeal)
      (LocalizedModule q.asIdeal.primeCompl M)} =
      Subtype.val '' {x : Module.freeLocus B M | Module.rankAtStalk M x.1 = 1} := by
    ext q
    constructor
    · intro h
      rw [Set.mem_ofPred_eq] at h
      obtain ⟨e⟩ := nonempty_linearEquiv_of_invertible_of_isLocalRing
        (R := Localization.AtPrime q.asIdeal) (M := LocalizedModule q.asIdeal.primeCompl M)
      have : Module.Free (Localization.AtPrime q.asIdeal)
          (LocalizedModule q.asIdeal.primeCompl M) := Module.Free.of_equiv e.symm
      exact ⟨⟨q, this⟩, Module.Invertible.finrank_eq_one _ _, rfl⟩
    · rintro ⟨⟨q, hq⟩, hr, rfl⟩
      have : Module.Free (Localization.AtPrime q.asIdeal)
          (LocalizedModule q.asIdeal.primeCompl M) := hq
      exact Module.Invertible.congr (LinearEquiv.ofFinrankEq _ _
        (by rw [Module.finrank_self]; exact hr.symm))
  rw [hset]
  exact Module.isOpen_freeLocus.isOpenMap_subtype_val _
    (Module.isLocallyConstant_rankAtStalk_freeLocus.isOpen_fiber 1)

/-- The Gorenstein locus of a flat quasi-finite algebra is open. Let `A → B` be a flat quasi-finite
homomorphism of finite type of Noetherian rings. For every prime `q` of `B` let `Q q` be the prime
of the fibre through `q` corresponding to `q`. Then the set of `q` at which the local ring of the
fibre at `Q q` is Gorenstein is open in `Spec B`. -/
theorem isOpen_setOf_isGorensteinLocalRing_fiber
    {R B : Type u} [CommRing R] [CommRing B] [Algebra R B]
    [IsNoetherianRing R] [IsNoetherianRing B]
    [Algebra.FiniteType R B] [Algebra.QuasiFinite R B] [Module.Flat R B]
    (p : PrimeSpectrum B → Ideal R) [∀ q, (p q).IsPrime]
    (Q : (q : PrimeSpectrum B) → Ideal ((p q).Fiber B)) [∀ q, (Q q).IsPrime]
    (hQ : ∀ q, (Q q).comap (Algebra.TensorProduct.includeRight :
      B →ₐ[R] (p q).Fiber B).toRingHom = q.asIdeal) :
    IsOpen {q : PrimeSpectrum B |
      Dualizing.IsGorensteinLocalRing (Localization.AtPrime (Q q))} := by
  obtain ⟨F⟩ := exists_finiteOpenFactorization (A := R) (B := B)
  have : Module.Finite B (dualizingModule F) := dualizingModule_finite F
  have : Module.FinitePresentation B (dualizingModule F) :=
    Module.finitePresentation_of_finite B _
  have hset : {q : PrimeSpectrum B | Dualizing.IsGorensteinLocalRing
      (Localization.AtPrime (Q q))} = {q : PrimeSpectrum B | Module.Invertible
        (Localization.AtPrime q.asIdeal) (LocalizedModule q.asIdeal.primeCompl
          (dualizingModule F))} := Set.ext fun q ↦
    isGorensteinLocalRing_fiber_iff_invertible_dualizingModule F q.asIdeal (p q) (Q q) (hQ q)
  rw [hset]
  exact isOpen_setOf_invertible_localizedModule

end DCAG.Discriminant
