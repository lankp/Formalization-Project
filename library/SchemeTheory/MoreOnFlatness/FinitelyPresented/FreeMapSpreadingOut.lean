/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Flatness/FinitelyPresented/FreeMapSpreadingOut.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs.
-/
module

public import Mathlib.RingTheory.Coalgebra.IsFrobenius
public import Mathlib.Tactic.Basify
public import Preliminaries.CommutativeAlgebra.Flat.DevissageLocalizeAtPrime
public import Preliminaries.CommutativeAlgebra.Module.FinitePresentation.Locus
public import SchemeTheory.MoreOnFlatness.FinitelyPresented.FreeMapAtGenericFibre
public import SchemeTheory.MoreOnFlatness.Flat.EtaleNeighborhoodProjectiveSections
public import SchemeTheory.MoreOnFlatness.Smooth.GeometricallyIrreducibleFibres

/-!
# Universal injectivity of a map from a free module that is an isomorphism at a generic fibre

Let `R → S` be a flat ring map of finite presentation with geometrically integral fibres and
`q` a prime ideal of `S` over the prime ideal `r` of `R`.  The ideal `p = rS` is prime, the generic
point of the fibre over `r`.  Let `α : Sⁿ → N` be a map to a finite `S`-module that is injective, or
bijective, over the residue field of `p`, and let `N_q` be flat over `R`.

## Main results

* `Ideal.isPrime_map_of_geometricallyIntegral`: the ideal `rS` is prime.
* `Module.universallyInjective_localizedMap_of_flat_localizedModule`: `α_r` is universally injective
  over `R`.
* `Module.exists_universallyInjective_localizedModule_away_of_flat_localizedModule`: so is `α_f` for
  some `f ∉ r`.
* `Module.flat_localizedModule_coker_of_flat_localizedModule`: the localization at `q` of the
  cokernel of `α` is flat over `R`.

## References

* [Stacks Project, Tag 05IA](https://stacks.math.columbia.edu/tag/05IA)
* [Stacks Project, Tag 05CM](https://stacks.math.columbia.edu/tag/05CM)
* [Stacks Project, Tag 00I1](https://stacks.math.columbia.edu/tag/00I1)
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CommRingCat
open DCAG.UniversalInjectivity.LocalizationCriteria
open scoped TensorProduct

universe u v w

/-- For a flat algebra `S` over `R` with geometrically integral fibres, the extension `rS` of a
prime `r` of `R` is prime. -/
theorem Ideal.isPrime_map_of_geometricallyIntegral (R S : Type u) [CommRing R]
    [CommRing S] [Algebra R S] [Module.Flat R S]
    [GeometricallyIntegral (Spec.map (ofHom (algebraMap R S)))] (r : Ideal R) [r.IsPrime] :
    (Ideal.map (algebraMap R S) r).IsPrime := by
  let : Algebra r.ResidueField (S ⊗[R] r.ResidueField) := Algebra.TensorProduct.rightAlgebra
  have hgi := Algebra.isGeometricallyIntegral_tensorProduct_residueField R S r
  have ht := (Algebra.isGeometricallyIntegral_iff_isDomain_tensorProduct _ _).mp hgi
    r.ResidueField
  have hd : IsDomain (S ⊗[R] r.ResidueField) :=
    (Algebra.TensorProduct.rid r.ResidueField r.ResidueField
      (S ⊗[R] r.ResidueField)).symm.toRingEquiv.injective.isDomain _
  have hker : RingHom.ker (algebraMap S (S ⊗[R] r.ResidueField)) =
      Ideal.map (algebraMap R S) r := by
    rw [Algebra.ker_algebraMap_tensorProduct_left, Ideal.ker_algebraMap_residueField]
  exact hker ▸ RingHom.ker_isPrime _

/-- For an `R`-algebra `R'` and an `R'`-module `M`, an element of `M` lies in
`I.map (algebraMap R R') • ⊤` if and only if it lies in `I • ⊤`. -/
theorem Ideal.mem_map_smul_top_iff {R R' : Type*} [CommRing R] [CommRing R'] [Algebra R R']
    (I : Ideal R) {M : Type*} [AddCommGroup M] [Module R M] [Module R' M] [IsScalarTower R R' M]
    (y : M) :
    y ∈ (I.map (algebraMap R R')) • (⊤ : Submodule R' M) ↔ y ∈ I • (⊤ : Submodule R M) := by
  rw [← Submodule.restrictScalars_top R R' M, ← Ideal.smul_restrictScalars,
    Submodule.restrictScalars_mem]

/-- The localization of the base at the contraction of `q` acts on `N_q` compatibly with `R`. -/
instance isScalarTower_localizationAtPrime_under (R S : Type u) [CommRing R] [CommRing S]
    [Algebra R S] (q : Ideal S) [q.IsPrime] (N : Type w) [AddCommGroup N] [Module S N]
    [Module R N] [IsScalarTower R S N] :
    IsScalarTower R (Localization.AtPrime (q.under R)) (LocalizedModule q.primeCompl N) :=
  IsScalarTower.of_algebraMap_smul fun a z => by
    rw [← IsScalarTower.algebraMap_smul (Localization.AtPrime q)
      (algebraMap R (Localization.AtPrime (q.under R)) a) z,
      ← IsScalarTower.algebraMap_apply, IsScalarTower.algebraMap_smul]

/-- Let `W₁ ≤ W` be submonoids of an `R`-algebra `S` and let `β₁` and `β` be the localizations of a
map `α` of `S`-modules at `W₁` and at `W`.  If `β₁ ⊗[R] Q` is injective, then so is `β ⊗[R] Q`. -/
private theorem injective_rTensor_of_le {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]
    {W₁ W : Submonoid S} (hle : W₁ ≤ W) {M M' P₁ P₁' P P' : Type*}
    [AddCommGroup M] [Module S M] [AddCommGroup M'] [Module S M']
    [AddCommGroup P₁] [Module S P₁] [Module R P₁] [IsScalarTower R S P₁]
    [AddCommGroup P₁'] [Module S P₁'] [Module R P₁'] [IsScalarTower R S P₁']
    [AddCommGroup P] [Module S P] [Module R P] [IsScalarTower R S P]
    [AddCommGroup P'] [Module S P'] [Module R P'] [IsScalarTower R S P']
    (γ₁ : M →ₗ[S] P₁) [IsLocalizedModule W₁ γ₁] (γ₁' : M' →ₗ[S] P₁') [IsLocalizedModule W₁ γ₁']
    (γ : M →ₗ[S] P) [IsLocalizedModule W γ] (γ' : M' →ₗ[S] P') [IsLocalizedModule W γ']
    {α : M →ₗ[S] M'} {β₁ : P₁ →ₗ[S] P₁'} (hβ₁ : ∀ m, β₁ (γ₁ m) = γ₁' (α m)) {β : P →ₗ[S] P'}
    (hβ : ∀ m, β (γ m) = γ' (α m)) (Q : Type*) [AddCommGroup Q] [Module R Q]
    (h : Function.Injective ((β₁.restrictScalars R).rTensor Q)) :
    Function.Injective ((β.restrictScalars R).rTensor Q) := by
  refine IsLocalizedModule.rTensor_injective_of_rTensor_injective W
    (IsLocalizedModule.liftOfLE W₁ W hle γ₁ γ) (IsLocalizedModule.liftOfLE W₁ W hle γ₁' γ')
    β₁ β ?_ Q h
  refine IsLocalizedModule.ext W₁ γ₁
    (fun x ↦ IsLocalizedModule.map_units γ' ⟨x, hle x.2⟩) (LinearMap.ext fun m ↦ ?_)
  simp only [LinearMap.comp_apply, IsLocalizedModule.liftOfLE_apply, hβ₁, hβ]

/-- If the localization of `α` at the prime ideal `q.under R` of `R` is universally injective over
`R`, then so is its localization at `q`. -/
theorem Module.injective_rTensor_localizedMap_atPrime_of_under
    {R S : Type u} [CommRing R] [CommRing S] [Algebra R S]
    {M M' : Type w} [AddCommGroup M] [Module S M] [Module R M] [IsScalarTower R S M]
    [AddCommGroup M'] [Module S M'] [Module R M'] [IsScalarTower R S M']
    (α : M →ₗ[S] M') (q : Ideal S) [q.IsPrime]
    (h : ∀ (Q : Type (max u w)) [AddCommGroup Q] [Module R Q],
      Function.Injective (((LocalizedModule.map (q.under R).primeCompl
        (α.restrictScalars R)).restrictScalars R).rTensor Q))
    (Q : Type (max u w)) [AddCommGroup Q] [Module R Q] :
    Function.Injective (((LocalizedModule.map q.primeCompl α).restrictScalars R).rTensor Q) := by
  let W := Algebra.algebraMapSubmonoid S (q.under R).primeCompl
  have hle : W ≤ q.primeCompl := by
    rintro x ⟨a, ha, rfl⟩
    exact ha
  have : IsLocalizedModule (q.under R).primeCompl
      ((LocalizedModule.mkLinearMap W M).restrictScalars R) :=
    IsLocalizedModule.restrictScalars _ (LocalizedModule.mkLinearMap W M)
  have : IsLocalizedModule (q.under R).primeCompl
      ((LocalizedModule.mkLinearMap W M').restrictScalars R) :=
    IsLocalizedModule.restrictScalars _ (LocalizedModule.mkLinearMap W M')
  have h₁ := injective_rTensor_of_le (R := R) (S := R) (le_refl (q.under R).primeCompl)
    (LocalizedModule.mkLinearMap (q.under R).primeCompl M)
    (LocalizedModule.mkLinearMap (q.under R).primeCompl M')
    ((LocalizedModule.mkLinearMap W M).restrictScalars R)
    ((LocalizedModule.mkLinearMap W M').restrictScalars R) (α := α.restrictScalars R)
    (β₁ := (LocalizedModule.map (q.under R).primeCompl (α.restrictScalars R)).restrictScalars R)
    (by simp [LocalizedModule.mkLinearMap_apply])
    (β := ((LocalizedModule.map W α).restrictScalars S).restrictScalars R)
    (by simp [LocalizedModule.mkLinearMap_apply]) Q (h Q)
  exact injective_rTensor_of_le hle (LocalizedModule.mkLinearMap W M)
    (LocalizedModule.mkLinearMap W M') (LocalizedModule.mkLinearMap q.primeCompl M)
    (LocalizedModule.mkLinearMap q.primeCompl M') (α := α)
    (β₁ := (LocalizedModule.map W α).restrictScalars S)
    (by simp [LocalizedModule.mkLinearMap_apply])
    (β := (LocalizedModule.map q.primeCompl α).restrictScalars S)
    (by simp [LocalizedModule.mkLinearMap_apply]) Q h₁

/-- The image of an element of `T` in `S[T⁻¹]` lies in no prime ideal. -/
private theorem algebraMap_mem_primeCompl {S : Type*} [CommRing S]
    (T : Submonoid S) (Sf : Type*)
    [CommRing Sf] [Algebra S Sf] [IsLocalization T Sf] (Q' : Ideal Sf) [Q'.IsPrime] (t : T) :
    algebraMap S Sf (t : S) ∈ Q'.primeCompl :=
  fun hmem ↦ ‹Q'.IsPrime›.ne_top
    (Ideal.eq_top_of_isUnit_mem _ hmem (IsLocalization.map_units Sf t))

/-- Up to an element of `T`, an element of `S[T⁻¹]` outside the prime ideal `Q'` acts as an element
of `S` outside the inverse image of `Q'`. -/
private theorem exists_smul_eq_smul {S : Type*} [CommRing S] (T : Submonoid S) (Sf : Type*)
    [CommRing Sf] [Algebra S Sf] [IsLocalization T Sf] (Q' : Ideal Sf) [Q'.IsPrime]
    (w : Q'.primeCompl) (X : Type*) [AddCommGroup X] [Module S X] [Module Sf X]
    [IsScalarTower S Sf X] :
    ∃ (a : (Q'.comap (algebraMap S Sf)).primeCompl) (t : T), ∀ x : X,
      (a : S) • x = (t : S) • ((w : Sf) • x) := by
  obtain ⟨⟨a, t⟩, ha⟩ := IsLocalization.mk'_surjective T (w : Sf)
  simp only at ha
  have key : algebraMap S Sf a = algebraMap S Sf (t : S) * (w : Sf) := by
    rw [← ha, mul_comm, IsLocalization.mk'_spec]
  have hmem : a ∈ (Q'.comap (algebraMap S Sf)).primeCompl := by
    change algebraMap S Sf a ∈ Q'.primeCompl
    rw [key]
    exact fun hm => (‹Q'.IsPrime›.mem_or_mem hm).elim
      (algebraMap_mem_primeCompl T Sf Q' t) w.2
  refine ⟨⟨a, hmem⟩, t, fun x => ?_⟩
  rw [← algebraMap_smul (A := Sf) (a : S) x]
  change algebraMap S Sf a • x = _
  rw [key, mul_smul, algebraMap_smul]

/-- If `P` is a module over `S[T⁻¹]` on which the elements outside the prime ideal `Q'` are
invertible, then the elements of `S` outside the inverse image of `Q'` are invertible on `P`. -/
private theorem isUnit_algebraMap_end_of_comap {S : Type*} [CommRing S] (Sf : Type*) [CommRing Sf]
    [Algebra S Sf] (Q' : Ideal Sf) [Q'.IsPrime] {N P : Type*} [AddCommGroup N] [Module Sf N]
    [AddCommGroup P] [Module S P] [Module Sf P] [IsScalarTower S Sf P] (g : N →ₗ[Sf] P)
    [IsLocalizedModule Q'.primeCompl g] (a : (Q'.comap (algebraMap S Sf)).primeCompl) :
    IsUnit (algebraMap S (Module.End S P) a) := by
  have h : ⇑(algebraMap S (Module.End S P) (a : S)) =
      ⇑(algebraMap Sf (Module.End Sf P) (algebraMap S Sf (a : S))) := funext fun x ↦ by
    simp only [Module.algebraMap_end_apply, algebraMap_smul]
  rw [Module.End.isUnit_iff, h]
  exact (Module.End.isUnit_iff _).mp
    (IsLocalizedModule.map_units g (⟨algebraMap S Sf (a : S), a.2⟩ : Q'.primeCompl))

/-- Localizing at `T ⊆ S` and then at the complement of a prime `Q'` of `S[T⁻¹]` is the same as
localizing at the complement of the contraction of `Q'` to `S`. -/
private theorem isLocalizedModule_comp_atPrime {S : Type*} [CommRing S]
    (T : Submonoid S) (Sf : Type*)
    [CommRing Sf] [Algebra S Sf] [IsLocalization T Sf] (Q' : Ideal Sf) [Q'.IsPrime]
    {M N P : Type*} [AddCommGroup M] [Module S M]
    [AddCommGroup N] [Module S N] [Module Sf N] [IsScalarTower S Sf N]
    [AddCommGroup P] [Module S P] [Module Sf P] [IsScalarTower S Sf P]
    (g₁ : M →ₗ[S] N) [IsLocalizedModule T g₁]
    (g₂ : N →ₗ[Sf] P) [IsLocalizedModule Q'.primeCompl g₂] :
    IsLocalizedModule (Q'.comap (algebraMap S Sf)).primeCompl
      ((g₂.restrictScalars S) ∘ₗ g₁) where
  map_units := isUnit_algebraMap_end_of_comap Sf Q' g₂
  surj y := by
    obtain ⟨⟨n, w⟩, hw⟩ := IsLocalizedModule.surj Q'.primeCompl g₂ y
    obtain ⟨a, t₀, hat⟩ := exists_smul_eq_smul T Sf Q' w P
    obtain ⟨⟨m, t⟩, ht⟩ := IsLocalizedModule.surj T g₁ n
    refine ⟨⟨(t₀ : S) • m, a * ⟨(t : S), algebraMap_mem_primeCompl T Sf Q' t⟩⟩, ?_⟩
    have hay : (a : S) • y = (t₀ : S) • g₂ n := by
      rw [hat y, show (w : Sf) • y = g₂ n from hw]
    change ((a : S) * (t : S)) • y = g₂ (g₁ ((t₀ : S) • m))
    rw [mul_comm, mul_smul, hay, g₁.map_smul, ← ht,
      g₂.map_smul_of_tower, g₂.map_smul_of_tower]
    exact smul_comm _ _ _
  exists_of_eq {x₁ x₂} he := by
    have he' : g₂ (g₁ x₁) = g₂ (g₁ x₂) := he
    obtain ⟨w, hw⟩ := IsLocalizedModule.exists_of_eq (S := Q'.primeCompl) (f := g₂) he'
    obtain ⟨a, t₀, hat⟩ := exists_smul_eq_smul T Sf Q' w N
    have ha : g₁ ((a : S) • x₁) = g₁ ((a : S) • x₂) := by
      rw [map_smul, map_smul, hat, hat,
        show (w : Sf) • g₁ x₁ = (w : Sf) • g₁ x₂ from hw]
    obtain ⟨t, ht⟩ := IsLocalizedModule.exists_of_eq (S := T) (f := g₁) ha
    refine ⟨⟨(t : S), algebraMap_mem_primeCompl T Sf Q' t⟩ * a, ?_⟩
    change ((t : S) * (a : S)) • x₁ = ((t : S) * (a : S)) • x₂
    rw [mul_smul, mul_smul]
    exact ht

/-- If the localization of `α` at every prime ideal `q` of `S` with `f ∉ q` is universally injective
over `R`, then so is the localization of `α` away from the image of `f ∈ R`. -/
private theorem universallyInjective_localizedModule_away_of_forall_primes
    {R S : Type u} [CommRing R] [CommRing S] [Algebra R S]
    {M M' : Type w} [AddCommGroup M] [Module S M] [Module R M] [IsScalarTower R S M]
    [AddCommGroup M'] [Module S M'] [Module R M'] [IsScalarTower R S M']
    (α : M →ₗ[S] M') (f : R)
    (h : ∀ (q : Ideal S) [q.IsPrime], f ∉ q.comap (algebraMap R S) →
      UniversallyInjective.{max u w} (A := R) (localizedMapR α q)) :
    UniversallyInjective.{max u w} (A := R)
      ((LocalizedModule.map (Submonoid.powers (algebraMap R S f)) α).restrictScalars R) := by
  let T := Submonoid.powers (algebraMap R S f)
  refine ((universallyInjective_localizedModule_tfae (LocalizedModule.map T α)).out 2 1).mp ?_
  intro Q' _ Q _ _
  let q := Q'.comap (algebraMap S (Localization T))
  have hf : f ∉ q.comap (algebraMap R S) :=
    algebraMap_mem_primeCompl T _ Q' ⟨algebraMap R S f, Submonoid.mem_powers _⟩
  have := isLocalizedModule_comp_atPrime T (Localization T) Q' (LocalizedModule.mkLinearMap T M)
    (LocalizedModule.mkLinearMap Q'.primeCompl (LocalizedModule T M))
  have := isLocalizedModule_comp_atPrime T (Localization T) Q' (LocalizedModule.mkLinearMap T M')
    (LocalizedModule.mkLinearMap Q'.primeCompl (LocalizedModule T M'))
  exact injective_rTensor_of_le (le_refl q.primeCompl) (LocalizedModule.mkLinearMap q.primeCompl M)
    (LocalizedModule.mkLinearMap q.primeCompl M')
    ((LocalizedModule.mkLinearMap Q'.primeCompl (LocalizedModule T M)).restrictScalars S ∘ₗ
      LocalizedModule.mkLinearMap T M)
    ((LocalizedModule.mkLinearMap Q'.primeCompl (LocalizedModule T M')).restrictScalars S ∘ₗ
      LocalizedModule.mkLinearMap T M') (α := α)
    (β₁ := (LocalizedModule.map q.primeCompl α).restrictScalars S)
    (by simp [LocalizedModule.mkLinearMap_apply])
    (β := ((LocalizedModule.map Q'.primeCompl (LocalizedModule.map T α)).restrictScalars
      (Localization T)).restrictScalars S)
    (by simp [LocalizedModule.mkLinearMap_apply]) Q (h q hf Q)

/-- Spreading out over the base: if `R → S` is flat of finite presentation and `U ⊆ Spec S` is
open and contains a prime lying over `r`, then some `f ∉ r` has the property that every prime of
`R` not containing `f` is in the image of `U`. -/
private theorem PrimeSpectrum.exists_notMem_forall_exists_mem_comap_of_isOpen
    {R S : Type u} [CommRing R] [CommRing S] [Algebra R S]
    [Algebra.FinitePresentation R S] [Module.Flat R S]
    (U : Set (PrimeSpectrum S)) (hU : IsOpen U) (r : Ideal R) [r.IsPrime]
    (q : PrimeSpectrum S) (hqU : q ∈ U) (hq : q.asIdeal.comap (algebraMap R S) = r) :
    ∃ f ∈ r.primeCompl, ∀ r' : Ideal R, r'.IsPrime → f ∉ r' →
      ∃ q' ∈ U, q'.asIdeal.comap (algebraMap R S) = r' := by
  have := Algebra.HasGoingDown.of_flat (R := R) (S := S)
  have hV : IsOpen (comap (algebraMap R S) '' U) :=
    isOpenMap_comap_of_hasGoingDown_of_finitePresentation U hU
  have hp : (⟨r, ‹r.IsPrime›⟩ : PrimeSpectrum R) ∈ comap (algebraMap R S) '' U :=
    ⟨q, hqU, PrimeSpectrum.ext (by rw [comap_asIdeal, hq])⟩
  obtain ⟨v, ⟨f, hf⟩, hpv, hvV⟩ :=
    isTopologicalBasis_basic_opens.exists_subset_of_mem_open hp hV
  subst hf
  refine ⟨f, (mem_basicOpen f _).1 hpv, fun r' hr' hfr' => ?_⟩
  obtain ⟨q', hq'U, hq'⟩ := hvV ((mem_basicOpen f (⟨r', hr'⟩ : PrimeSpectrum R)).2 hfr')
  exact ⟨q', hq'U, by rw [← comap_asIdeal, hq']⟩

/-- A commutative square whose two vertical maps and whose bottom map are bijective has a
bijective top map. -/
private theorem bijective_of_comm_square {A B C D : Type*} (u : A → B) (l : A → C) (r : B → D)
    (v : C → D) (hl : Function.Bijective l) (hr : Function.Bijective r)
    (hv : Function.Bijective v) (h : ∀ a, r (u a) = v (l a)) : Function.Bijective u := by
  refine (hr.of_comp_iff' u).mp ?_
  rw [show r ∘ u = v ∘ l from funext h]
  exact hv.comp hl

section Auxiliary

variable {S : Type u} [CommRing S] (p : Ideal S) [p.IsPrime]

/-- Every element of `p.primeCompl` acts invertibly on `X ⊗[S] p.ResidueField`, so this module
is already a localization of itself at `p.primeCompl`. -/
private theorem isLocalizedModule_id_rTensor_residueField (X : Type*) [AddCommGroup X]
    [Module S X] :
    IsLocalizedModule p.primeCompl
      (LinearMap.id : X ⊗[S] p.ResidueField →ₗ[S] X ⊗[S] p.ResidueField) where
  map_units s := by
    have := isLocalizedModule_id p.primeCompl p.ResidueField (Localization.AtPrime p)
    have h : IsUnit (algebraMap S (Module.End S p.ResidueField) s) :=
      IsLocalizedModule.map_units (LinearMap.id : p.ResidueField →ₗ[S] p.ResidueField) s
    have := h.map (Module.End.lTensorAlgHom S p.ResidueField X)
    rwa [AlgHom.commutes] at this
  surj x := ⟨(x, 1), one_smul _ _⟩
  exists_of_eq h := ⟨1, congrArg _ h⟩

/-- Base changing the localization map `X → X_p` to the residue field of `p` gives a bijection. -/
private theorem bijective_rTensor_residueField_mkLinearMap
    (X : Type*) [AddCommGroup X] [Module S X] :
    Function.Bijective (LinearMap.rTensor p.ResidueField
      (LocalizedModule.mkLinearMap p.primeCompl X)) := by
  have h₁ := isLocalizedModule_id_rTensor_residueField p X
  have h₂ : IsLocalizedModule p.primeCompl (LinearMap.rTensor p.ResidueField
      (LocalizedModule.mkLinearMap p.primeCompl X)) :=
    inferInstanceAs (IsLocalizedModule p.primeCompl
      (TensorProduct.AlgebraTensorModule.rTensor S p.ResidueField
        (LocalizedModule.mkLinearMap p.primeCompl X)))
  set e := IsLocalizedModule.linearEquiv p.primeCompl
    (LinearMap.id : X ⊗[S] p.ResidueField →ₗ[S] X ⊗[S] p.ResidueField)
    (LinearMap.rTensor p.ResidueField (LocalizedModule.mkLinearMap p.primeCompl X))
  have hfun : (LinearMap.rTensor p.ResidueField (LocalizedModule.mkLinearMap p.primeCompl X) :
      X ⊗[S] p.ResidueField → _) = e :=
    funext fun x ↦ (IsLocalizedModule.linearEquiv_apply p.primeCompl _ _ x).symm
  rw [hfun]
  exact e.bijective

end Auxiliary

/-- If the localization of `α` at a prime `p` is bijective, then so is its base change to the
residue field of `p`. -/
theorem LinearMap.bijective_rTensor_residueField_of_bijective_localizedMap
    {S : Type u} [CommRing S] (p : Ideal S) [p.IsPrime]
    {M : Type v} [AddCommGroup M] [Module S M] {M' : Type w} [AddCommGroup M'] [Module S M']
    (α : M →ₗ[S] M') (h : Function.Bijective (LocalizedModule.map p.primeCompl α)) :
    Function.Bijective (LinearMap.rTensor p.ResidueField α) := by
  set K := p.ResidueField
  set αp := (LocalizedModule.map p.primeCompl α).restrictScalars S with hαp
  refine bijective_of_comm_square _
    (LinearMap.rTensor K (LocalizedModule.mkLinearMap p.primeCompl M))
    (LinearMap.rTensor K (LocalizedModule.mkLinearMap p.primeCompl M'))
    (LinearMap.rTensor K αp)
    (bijective_rTensor_residueField_mkLinearMap p M)
    (bijective_rTensor_residueField_mkLinearMap p M') ?_ ?_
  · have hb : Function.Bijective αp := h
    have : (LinearMap.rTensor K αp : _ → _) = (LinearEquiv.ofBijective αp hb).rTensor K := rfl
    rw [this]
    exact (LinearEquiv.ofBijective αp hb).rTensor K |>.bijective
  · intro a
    have hcomp : (LinearMap.rTensor K (LocalizedModule.mkLinearMap p.primeCompl M')) ∘ₗ
        (LinearMap.rTensor K α) = (LinearMap.rTensor K αp) ∘ₗ
          (LinearMap.rTensor K (LocalizedModule.mkLinearMap p.primeCompl M)) := by
      rw [← LinearMap.rTensor_comp, ← LinearMap.rTensor_comp]
      congr 1
      ext x
      simp [hαp]
    exact LinearMap.congr_fun hcomp a

/-- An element `x / s` of a localized module lies in `I • ⊤` if `x / 1` does. -/
private theorem mk_mem_smul_top {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    (W : Submonoid R) (I : Ideal R) {x : M}
    (hx : LocalizedModule.mk x 1 ∈ I • (⊤ : Submodule R (LocalizedModule W M))) (s : W) :
    LocalizedModule.mk x s ∈ I • (⊤ : Submodule R (LocalizedModule W M)) := by
  rw [← Ideal.mem_map_smul_top_iff (R' := Localization W)] at hx ⊢
  have h : LocalizedModule.mk x s = Localization.mk (1 : R) s • LocalizedModule.mk x 1 := by
    rw [LocalizedModule.mk_smul_mk, one_smul, mul_one]
  exact h ▸ Submodule.smul_mem _ _ hx

/-- Let `r` be the prime ideal of `R` below `q` and assume that `p = rS` is prime.  The map
`N → κ(p) ⊗ N` extends to `N_q`, and it is zero on `r N_q`. -/
private theorem exists_linearMap_residueField_tensorProduct (R S : Type u) [CommRing R]
    [CommRing S] [Algebra R S] (q : Ideal S) [q.IsPrime]
    [(Ideal.map (algebraMap R S) (q.under R)).IsPrime]
    (N : Type w) [AddCommGroup N] [Module S N] [Module R N] [IsScalarTower R S N] :
    ∃ g : LocalizedModule q.primeCompl N →ₗ[S]
        (Ideal.map (algebraMap R S) (q.under R)).ResidueField ⊗[S] N,
      (∀ m, g (LocalizedModule.mk m 1) = 1 ⊗ₜ m) ∧
        ∀ y ∈ (q.under R) • (⊤ : Submodule R (LocalizedModule q.primeCompl N)), g y = 0 := by
  set K := (Ideal.map (algebraMap R S) (q.under R)).ResidueField
  have hunit (s : q.primeCompl) : IsUnit (algebraMap S (Module.End S (K ⊗[S] N)) (s : S)) := by
    have hs : IsUnit (algebraMap S K (s : S)) := isUnit_iff_ne_zero.mpr fun h ↦
      s.2 (Ideal.map_comap_le (Ideal.algebraMap_residueField_eq_zero.mp h))
    have h : algebraMap S (Module.End S (K ⊗[S] N)) (s : S) =
        Module.toModuleEnd S (K ⊗[S] N) (algebraMap S K (s : S)) :=
      LinearMap.ext fun z ↦ (IsScalarTower.algebraMap_smul K (s : S) z).symm
    exact h ▸ hs.map _
  refine ⟨LocalizedModule.lift q.primeCompl (TensorProduct.mk S K N 1) hunit, fun m ↦
    LinearMap.congr_fun (LocalizedModule.lift_comp q.primeCompl (TensorProduct.mk S K N 1) hunit) m,
    fun y hy ↦ Submodule.smul_induction_on hy (fun c hc y _ ↦ ?_) fun a b ha hb ↦ by
      rw [map_add, ha, hb, add_zero]⟩
  have hc' : algebraMap S K (algebraMap R S c) = 0 :=
    Ideal.algebraMap_residueField_eq_zero.mpr (Ideal.mem_map_of_mem _ hc)
  rw [← IsScalarTower.algebraMap_smul S c y, map_smul, ← IsScalarTower.algebraMap_smul K, hc',
    zero_smul]

/-- Let `r` be the prime ideal of `R` below `q`, assume that `p = rS` is prime and let `α : Sⁿ → N`
be injective over the residue field of `p`.  If the image of `z ∈ (Sⁿ)_r` in `N_q` lies in `r N_q`,
then `z` lies in `r (Sⁿ)_r`. -/
private theorem mem_smul_top_of_map_mem_smul_top (R S : Type u) [CommRing R] [CommRing S]
    [Algebra R S] (q : Ideal S) [q.IsPrime] [(Ideal.map (algebraMap R S) (q.under R)).IsPrime]
    (N : Type w) [AddCommGroup N] [Module S N] [Module R N] [IsScalarTower R S N]
    (n : ℕ) (alpha : (Fin n → S) →ₗ[S] N)
    (halpha : Function.Injective
      (alpha.rTensor (Ideal.map (algebraMap R S) (q.under R)).ResidueField))
    (u : LocalizedModule (q.under R).primeCompl (Fin n → S) →ₗ[R] LocalizedModule q.primeCompl N)
    (hu : ∀ x, u (LocalizedModule.mk x 1) = LocalizedModule.mk (alpha x) 1)
    (z : LocalizedModule (q.under R).primeCompl (Fin n → S))
    (hz : u z ∈ (q.under R) • (⊤ : Submodule R (LocalizedModule q.primeCompl N))) :
    z ∈ (q.under R) • (⊤ : Submodule R (LocalizedModule (q.under R).primeCompl (Fin n → S))) := by
  obtain ⟨g, hg, hg'⟩ := exists_linearMap_residueField_tensorProduct R S q N
  induction z using LocalizedModule.induction_on with
  | h x s =>
    refine mk_mem_smul_top _ _ ?_ s
    have hs : (s : R) • (LocalizedModule.mk x s :
        LocalizedModule (q.under R).primeCompl (Fin n → S)) = LocalizedModule.mk x 1 := by
      rw [LocalizedModule.smul'_mk]
      simpa [Submonoid.smul_def] using LocalizedModule.mk_cancel s x
    have h₀ : (1 : (Ideal.map (algebraMap R S) (q.under R)).ResidueField) ⊗ₜ[S] alpha x = 0 := by
      rw [← hg, ← hu, ← hs, map_smul]
      exact hg' _ (Submodule.smul_mem _ _ hz)
    have hx : (1 : (Ideal.map (algebraMap R S) (q.under R)).ResidueField) ⊗ₜ[S] x = 0 := by
      apply (LinearMap.lTensor_inj_iff_rTensor_inj _ alpha).mpr halpha
      simpa using h₀
    have h := Submodule.mem_map_of_mem
      (f := LocalizedModule.mkLinearMap (q.under R).primeCompl (Fin n → S))
      ((Ideal.mem_map_smul_top_iff (R' := S) (q.under R) x).mp
        (Module.mem_smul_top_of_tmul_zero S (Ideal.map (algebraMap R S) (q.under R)) n x hx))
    rw [Submodule.map_smul''] at h
    exact Submodule.smul_mono le_rfl le_top h

/-- Let `r` be a prime ideal of `R` and `S` a flat `R`-algebra of finite presentation with
geometrically integral fibres.  The localization of `Sⁿ` at `r` is projective over `R_r`. -/
private theorem projective_localizedModule_fin (R S : Type u) [CommRing R] [CommRing S]
    [Algebra R S] [Algebra.FinitePresentation R S] [Module.Flat R S]
    [GeometricallyIntegral (Spec.map (ofHom (algebraMap R S)))] (r : Ideal R) [r.IsPrime] (n : ℕ) :
    Module.Projective (Localization.AtPrime r) (LocalizedModule r.primeCompl (Fin n → S)) := by
  have : Module.Projective R S := Algebra.projective_of_geometricallyIntegral_fibres
    (Algebra.isGeometricallyIntegral_tensorProduct_residueField R S)
  have : Module.Projective R (Fin n → S) := Module.Projective.of_equiv'
    (DFinsupp.linearEquivFunOnFintype : (Π₀ _ : Fin n, S) ≃ₗ[R] (Fin n → S))
  exact Module.Projective.of_equiv'
    (LocalizedModule.equivTensorProduct r.primeCompl (Fin n → S)).symm

/-- Let `R → S` be a flat ring map of finite presentation with geometrically integral fibres,
let `q ⊆ S` be a prime lying over `r = q ∩ R`, write `p = rS` for the generic point of the fibre
over `r`, let `N` be a finite `S`-module and let `alpha : S^{⊕ n} → N` become injective over
`κ(p)`. If `N_q` is flat over `R` then `alpha_r : S_r^{⊕ n} → N_r` is universally injective as a
map of `R`-modules. -/
@[stacks 05IA "the implication (1) ⟹ (3), the universal injectivity of `α_𝔯` over `R_𝔯`"]
theorem Module.universallyInjective_localizedMap_of_flat_localizedModule
    (R S : Type u) [CommRing R] [CommRing S] [Algebra R S]
    [Algebra.FinitePresentation R S] [Module.Flat R S]
    [GeometricallyIntegral (Spec.map (ofHom (algebraMap R S)))]
    (q : Ideal S) [q.IsPrime]
    (N : Type w) [AddCommGroup N] [Module S N] [Module R N] [IsScalarTower R S N]
    [Module.Finite S N] (n : ℕ) (alpha : (Fin n → S) →ₗ[S] N)
    (halpha : letI := Ideal.isPrime_map_of_geometricallyIntegral R S (q.under R)
      Function.Injective (alpha.rTensor
        (Ideal.map (algebraMap R S) (q.under R)).ResidueField))
    (hflat : Module.Flat R (LocalizedModule q.primeCompl N))
    (Q : Type (max u w)) [AddCommGroup Q] [Module R Q] :
    Function.Injective (((LocalizedModule.map (q.under R).primeCompl
      (alpha.restrictScalars R)).restrictScalars R).rTensor Q) := by
  let r := q.under R
  have hp := Ideal.isPrime_map_of_geometricallyIntegral R S r
  have := projective_localizedModule_fin R S r n
  have hid := isLocalizedModule_id r.primeCompl (LocalizedModule q.primeCompl N)
    (Localization.AtPrime r)
  have : Module.Flat (Localization.AtPrime r) (LocalizedModule q.primeCompl N) :=
    Module.Flat.of_isLocalizedModule (Localization.AtPrime r) r.primeCompl LinearMap.id
  let g : LocalizedModule r.primeCompl N →ₗ[R] LocalizedModule q.primeCompl N :=
    IsLocalizedModule.lift r.primeCompl (LocalizedModule.mkLinearMap r.primeCompl N)
      ((LocalizedModule.mkLinearMap q.primeCompl N).restrictScalars R) (IsLocalizedModule.map_units
        (LinearMap.id : LocalizedModule q.primeCompl N →ₗ[R] LocalizedModule q.primeCompl N))
  let u := g ∘ₗ (LocalizedModule.map r.primeCompl (alpha.restrictScalars R)).restrictScalars R
  have hu (x) : u (LocalizedModule.mk x 1) = LocalizedModule.mk (alpha x) 1 := by
    have h : g (LocalizedModule.mk (alpha x) 1) = LocalizedModule.mk (alpha x) 1 :=
      IsLocalizedModule.lift_apply r.primeCompl (LocalizedModule.mkLinearMap r.primeCompl N) _ _ _
    simpa [u, LocalizedModule.map_mk] using h
  have hmapQ := Module.Flat.rTensor_injective_of_projective_of_injective_mapQ_maximalIdeal
    (LinearMap.extendScalarsOfIsLocalization r.primeCompl (Localization.AtPrime r) u) (by
      rw [injective_iff_map_eq_zero]
      intro z hz
      obtain ⟨z, rfl⟩ := Submodule.mkQ_surjective _ z
      rw [Submodule.mkQ_apply, Submodule.mapQ_apply, Submodule.Quotient.mk_eq_zero] at hz
      rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
      rw [← IsLocalization.AtPrime.map_eq_maximalIdeal r (Localization.AtPrime r),
        Ideal.mem_map_smul_top_iff] at hz ⊢
      exact mem_smul_top_of_map_mem_smul_top R S q N n alpha halpha u hu z hz)
  have h := (LinearMap.rTensor_injective_iff_extendScalarsOfIsLocalization r.primeCompl
    (Localization.AtPrime r) (LocalizedModule.mkLinearMap r.primeCompl Q) u).mpr (hmapQ _)
  rw [LinearMap.rTensor_comp] at h
  exact .of_comp h

/-- Let `r` be the prime ideal of `R` below `q` and `p = rS`, a prime ideal.  If `α : Sⁿ → N` is
bijective over the residue field of `p` and `N_q` is flat over `R`, then `α_p` is bijective. -/
private theorem bijective_localizedMap_of_bijective_residueField
    (R S : Type u) [CommRing R] [CommRing S] [Algebra R S]
    [Algebra.FinitePresentation R S] [Module.Flat R S]
    [GeometricallyIntegral (Spec.map (ofHom (algebraMap R S)))] (q : Ideal S) [q.IsPrime]
    (N : Type u) [AddCommGroup N] [Module S N] [Module R N] [IsScalarTower R S N]
    [Module.Finite S N] (n : ℕ) (alpha : (Fin n → S) →ₗ[S] N)
    [(Ideal.map (algebraMap R S) (q.under R)).IsPrime] (halpha : Function.Bijective
      (alpha.rTensor (Ideal.map (algebraMap R S) (q.under R)).ResidueField))
    (hflat : Module.Flat R (LocalizedModule q.primeCompl N)) :
    Function.Bijective
      (LocalizedModule.map (Ideal.map (algebraMap R S) (q.under R)).primeCompl alpha) := by
  refine ⟨Module.injective_of_rTensor_injective ((LocalizedModule.map
      (Ideal.map (algebraMap R S) (q.under R)).primeCompl alpha).restrictScalars R) ?_,
    Module.localized_surjective_of_residue_surjective S _ _ N alpha halpha.2⟩
  refine Module.injective_rTensor_localizedMap_atPrime_of_under alpha _ ?_
  have h : ((Ideal.map (algebraMap R S) (q.under R)).under R).primeCompl =
      (q.under R).primeCompl :=
    SetLike.ext' (congrArg (fun I : Ideal R ↦ (I : Set R)ᶜ)
      (Ideal.comap_map_of_geometricallyIrreducible R S _))
  rw [h]
  exact Module.universallyInjective_localizedMap_of_flat_localizedModule R S q N n alpha
    halpha.1 hflat

/-- If `N_q` is flat over `R` and `α_q` is bijective, then the localization of `α : Sⁿ → N` at the
prime ideal of `R` below `q` is universally injective. -/
private theorem universallyInjective_localizedMapR_of_bijective_localizedMap
    (R S : Type u) [CommRing R] [CommRing S] [Algebra R S]
    [Algebra.FinitePresentation R S] [Module.Flat R S]
    [GeometricallyIntegral (Spec.map (ofHom (algebraMap R S)))] (q : PrimeSpectrum S)
    (N : Type u) [AddCommGroup N] [Module S N] [Module R N] [IsScalarTower R S N]
    [Module.FinitePresentation S N] (n : ℕ) (alpha : (Fin n → S) →ₗ[S] N)
    (hflat : Module.Flat R (LocalizedModule q.asIdeal.primeCompl N))
    (hbij : Function.Bijective (LocalizedModule.map q.asIdeal.primeCompl alpha)) :
    UniversallyInjective.{u} (A := R)
      (localizedMapR (alpha.restrictScalars R) (q.asIdeal.under R)) := by
  have hp := Ideal.isPrime_map_of_geometricallyIntegral R S (q.asIdeal.under R)
  have hle : (⟨Ideal.map (algebraMap R S) (q.asIdeal.under R), hp⟩ : PrimeSpectrum S) ≤ q :=
    Ideal.map_comap_le (f := algebraMap R S)
  have h : Function.Bijective (LocalizedModule.map
      (Ideal.map (algebraMap R S) (q.asIdeal.under R)).primeCompl alpha) :=
    ((PrimeSpectrum.le_iff_specializes _ _).mp hle).mem_open
      (LinearMap.isOpen_setOf_localizedMap_atPrime_bijective alpha) hbij
  exact Module.universallyInjective_localizedMap_of_flat_localizedModule R S q.asIdeal N n alpha
    (LinearMap.bijective_rTensor_residueField_of_bijective_localizedMap _ alpha h).1 hflat

/-- In the situation of `Module.universallyInjective_localizedMap_of_flat_localizedModule`, with
`N` finitely presented and `alpha` an isomorphism over `κ(p)`, there is an `f ∈ R`, `f ∉ r`, such
that `alpha_f : S_f^{⊕ n} → N_f` is universally injective as a map of `R`-modules. -/
@[stacks 05IA "the first half of the implication (1) ⟹ (2), the universal injectivity of `α_f`"]
theorem Module.exists_universallyInjective_localizedModule_away_of_flat_localizedModule
    (R S : Type u) [CommRing R] [CommRing S] [Algebra R S]
    [Algebra.FinitePresentation R S] [Module.Flat R S]
    [GeometricallyIntegral (Spec.map (ofHom (algebraMap R S)))]
    (r : Ideal R) [r.IsPrime] (q : Ideal S) [q.IsPrime] (hq : q.under R = r)
    (N : Type u) [AddCommGroup N] [Module S N] [Module R N] [IsScalarTower R S N]
    [Module.FinitePresentation S N] (n : ℕ) (alpha : (Fin n → S) →ₗ[S] N)
    (halpha : letI := Ideal.isPrime_map_of_geometricallyIntegral R S r
      Function.Bijective (alpha.rTensor (Ideal.map (algebraMap R S) r).ResidueField))
    (hflat : Module.Flat R (LocalizedModule q.primeCompl N)) :
    ∃ f ∈ r.primeCompl, ∀ (Q : Type u) [AddCommGroup Q] [Module R Q],
        Function.Injective (((LocalizedModule.map (Submonoid.powers f)
          (alpha.restrictScalars R)).restrictScalars R).rTensor Q) := by
  subst hq
  have hp := Ideal.isPrime_map_of_geometricallyIntegral R S (q.under R)
  let p : PrimeSpectrum S := ⟨Ideal.map (algebraMap R S) (q.under R), hp⟩
  have hflat' : IsOpen {q' : PrimeSpectrum S |
      Module.Flat R (LocalizedModule.AtPrime q'.asIdeal N)} :=
    Module.isOpen_setOf_flat_localizedModule_atPrime
  have hle : p ≤ ⟨q, ‹_›⟩ := Ideal.map_comap_le (f := algebraMap R S)
  obtain ⟨f, hfr, hf⟩ := PrimeSpectrum.exists_notMem_forall_exists_mem_comap_of_isOpen _
    (hflat'.inter (LinearMap.isOpen_setOf_localizedMap_atPrime_bijective alpha)) (q.under R) p
    ⟨((PrimeSpectrum.le_iff_specializes _ _).mp hle).mem_open hflat' hflat,
      bijective_localizedMap_of_bijective_residueField R S q N n alpha halpha hflat⟩
    (Ideal.comap_map_of_geometricallyIrreducible R S _)
  refine ⟨f, hfr, universallyInjective_localizedModule_away_of_forall_primes (R := R) (S := R)
    (alpha.restrictScalars R) f fun r' hr' hfr' ↦ ?_⟩
  obtain ⟨q', ⟨h₁, h₂⟩, rfl⟩ := hf r' hr' hfr'
  exact universallyInjective_localizedMapR_of_bijective_localizedMap R S q' N n alpha h₁ h₂

/-- In the situation of `Module.universallyInjective_localizedMap_of_flat_localizedModule` the
localization of `Coker(alpha)` at `q` is flat over `R`. -/
@[stacks 05IA "the flatness of `Coker(α)_𝔮`, the second half of conditions (3) to (6)"]
theorem Module.flat_localizedModule_coker_of_flat_localizedModule
    (R S : Type u) [CommRing R] [CommRing S] [Algebra R S]
    [Algebra.FinitePresentation R S] [Module.Flat R S]
    [GeometricallyIntegral (Spec.map (ofHom (algebraMap R S)))]
    (q : Ideal S) [q.IsPrime]
    (N : Type u) [AddCommGroup N] [Module S N] [Module R N] [IsScalarTower R S N]
    [Module.Finite S N] (n : ℕ) (alpha : (Fin n → S) →ₗ[S] N)
    (halpha : letI := Ideal.isPrime_map_of_geometricallyIntegral R S (q.under R)
      Function.Injective (alpha.rTensor
        (Ideal.map (algebraMap R S) (q.under R)).ResidueField))
    (hflat : Module.Flat R (LocalizedModule q.primeCompl N)) :
    Module.Flat R (LocalizedModule q.primeCompl (N ⧸ LinearMap.range alpha)) := by
  have hex : Function.Exact ((LocalizedModule.map q.primeCompl alpha).restrictScalars R)
      ((LocalizedModule.map q.primeCompl (LinearMap.range alpha).mkQ).restrictScalars R) :=
    LocalizedModule.map_exact q.primeCompl alpha (LinearMap.range alpha).mkQ
      alpha.exact_map_mkQ_range
  have hsurj : Function.Surjective
      ((LocalizedModule.map q.primeCompl (LinearMap.range alpha).mkQ).restrictScalars R) :=
    LocalizedModule.map_surjective _ _ (Submodule.mkQ_surjective (LinearMap.range alpha))
  exact (Module.flat_of_middle_flat_of_rTensor_injective _ _ hsurj hex
    (Module.injective_rTensor_localizedMap_atPrime_of_under alpha q
      (Module.universallyInjective_localizedMap_of_flat_localizedModule R S q N n alpha
        halpha hflat))).2
