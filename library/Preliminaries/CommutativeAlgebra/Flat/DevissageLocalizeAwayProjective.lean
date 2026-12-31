/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/Flat/DevissageLocalizeAwayProjective.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import SchemeTheory.Schemes.PseudoCoherentRelative.TildeExact
public import Preliminaries.CommutativeAlgebra.Flat.DevissageBaseChange
public import Preliminaries.CommutativeAlgebra.Flat.DevissageFibrePrime
public import Preliminaries.CommutativeAlgebra.Flat.DevissageLocalize
public import Preliminaries.CommutativeAlgebra.Flat.UniversallyInjectiveLocalize
public import SchemeTheory.MoreOnFlatness.FinitelyPresented.FreeMapSpreadingOut
public import SchemeTheory.MoreOnFlatness.Flat.DevissageProjectiveStages
public import SchemeTheory.MoreOnFlatness.Flat.EtaleNeighborhoodProjectiveSections

/-!
# Projectivity of a flat module with a complete dévissage

Let `S` be an `R`-algebra of finite presentation, let `N` be an `S`-module of finite presentation,
flat over `R`, and let `q` be a prime of `S`.

## Main definitions

* `Module.CompleteDevissage.localizeAway`: the localization of a complete dévissage over `r` at an
  element `a ∉ r` of `R`.
* `Module.CompleteDevissage.localizeAwayCanonical`: the same for `Localization.Away a` and
  `LocalizedModule`.

## Main results

* `Module.CompleteDevissage.flat_localizedModule_stage_of_under`: if `N_q` is flat over `R`, then so
  are the localizations of the modules of the stages.
* `Module.NonemptyCompleteDevissageAt.exists_away_injective_alpha`: the maps `α i` are injective
  after inversion of some `a ∉ q ∩ R`.
* `Module.NonemptyCompleteDevissageAt.exists_away_projective`: if `N/S/R` has a complete dévissage
  at `q`, then `N_a` is projective over `R_a` for some `a ∉ q ∩ R`.

## References

* [Stacks Project, Tag 05IB](https://stacks.math.columbia.edu/tag/05IB)
* [Stacks Project, Tag 05IA](https://stacks.math.columbia.edu/tag/05IA)
* [Stacks Project, Tag 05I3](https://stacks.math.columbia.edu/tag/05I3)
* [Stacks Project, Tag 05I4](https://stacks.math.columbia.edu/tag/05I4)
* [Stacks Project, Tag 05HY](https://stacks.math.columbia.edu/tag/05HY)
-/

@[expose] public section

open AlgebraicGeometry CommRingCat

universe u v w

/-! ### Injectivity of a localized map, transported between localizations -/

namespace DCAG.Flatness

/-- If the localization of `alpha : X → M` at `T ⊆ R` is injective, then every element of `X`
annihilated by `alpha` is annihilated by some element of `T`. -/
theorem exists_smul_eq_zero_of_injective_localizedModule_map
    {R B : Type*} [CommRing R] [CommRing B] [Algebra R B]
    {X M : Type*} [AddCommGroup X] [Module R X] [Module B X] [IsScalarTower R B X]
    [AddCommGroup M] [Module R M] [Module B M] [IsScalarTower R B M]
    (T : Submonoid R) (alpha : X →ₗ[B] M)
    (hinj : Function.Injective (LocalizedModule.map T (alpha.restrictScalars R)))
    (x : X) (hx : alpha x = 0) :
    ∃ t ∈ T, (algebraMap R B t) • x = 0 := by
  have h0 : LocalizedModule.map T (alpha.restrictScalars R)
      (LocalizedModule.mkLinearMap T X x) = 0 := by
    simp [LocalizedModule.mkLinearMap_apply, hx]
  have h1 := hinj (h0.trans (map_zero _).symm)
  obtain ⟨t, ht⟩ := (IsLocalizedModule.eq_zero_iff T (LocalizedModule.mkLinearMap T X)).mp h1
  exact ⟨t, t.2, by rw [algebraMap_smul]; exact ht⟩

/-- Let `α : X → M` be a map of `B`-modules whose kernel is annihilated elementwise by a submonoid
`T` of `R`, and let `α'` be its localization at a submonoid `T'` of `B`. If every element of `T` has
a multiple in `T'`, then `α'` is injective. -/
theorem injective_of_isLocalizedModule_of_exists_mul
    {R B : Type*} [CommRing R] [CommRing B] [Algebra R B]
    {X M X' M' : Type*} [AddCommGroup X] [Module B X] [AddCommGroup M] [Module B M]
    [AddCommGroup X'] [Module B X'] [AddCommGroup M'] [Module B M']
    {T : Submonoid R} {T' : Submonoid B}
    (hTT' : ∀ t ∈ T, ∃ u : B, algebraMap R B t * u ∈ T')
    (gX : X →ₗ[B] X') [IsLocalizedModule T' gX]
    (gM : M →ₗ[B] M') [IsLocalizedModule T' gM]
    (alpha : X →ₗ[B] M) (alpha' : X' →ₗ[B] M')
    (halpha : ∀ x, alpha' (gX x) = gM (alpha x))
    (hker : ∀ x : X, alpha x = 0 → ∃ t ∈ T, (algebraMap R B t) • x = 0) :
    Function.Injective alpha' := by
  rw [injective_iff_map_eq_zero]
  intro x' hx'
  obtain ⟨⟨x, s⟩, hs⟩ := IsLocalizedModule.surj T' gX x'
  have hs' : (s : B) • x' = gX x := hs
  have h1 : gM (alpha x) = 0 := by
    rw [← halpha, ← hs', map_smul, hx', smul_zero]
  obtain ⟨s', hs'0⟩ := (IsLocalizedModule.eq_zero_iff T' gM).mp h1
  have h2 : alpha ((s' : B) • x) = 0 := by rw [map_smul]; exact hs'0
  obtain ⟨t, htT, ht⟩ := hker _ h2
  obtain ⟨u, hu⟩ := hTT' t htT
  have h3 : ((algebraMap R B t * u) * (s' : B)) • x = 0 := by
    calc ((algebraMap R B t * u) * (s' : B)) • x
        = u • ((algebraMap R B t) • ((s' : B) • x)) := by
          rw [smul_smul, smul_smul]; ring_nf
      _ = 0 := by rw [ht, smul_zero]
  have hw : ((algebraMap R B t * u) * (s' : B)) * (s : B) ∈ T' :=
    mul_mem (mul_mem hu s'.2) s.2
  have h4 : (⟨_, hw⟩ : T') • x' = (⟨_, hw⟩ : T') • (0 : X') := by
    rw [smul_zero, Submonoid.smul_def]
    calc ((algebraMap R B t * u) * (s' : B) * (s : B)) • x'
        = ((algebraMap R B t * u) * (s' : B)) • ((s : B) • x') := by rw [smul_smul]
      _ = gX (((algebraMap R B t * u) * (s' : B)) • x) := by rw [hs', map_smul]
      _ = 0 := by rw [h3, map_zero]
  exact IsLocalizedModule.smul_injective gX _ h4

end DCAG.Flatness

/-! ### Stagewise flatness over a general base -/

/-- A smooth algebra whose fibres are geometrically irreducible has geometrically integral fibres:
smoothness supplies geometric reducedness. -/
theorem AlgebraicGeometry.geometricallyIntegral_of_smooth_of_geometricallyIrreducible
    (R B : Type u) [CommRing R] [CommRing B] [Algebra R B] [Algebra.Smooth R B]
    [GeometricallyIrreducible (Spec.map (ofHom (algebraMap R B)))] :
    GeometricallyIntegral (Spec.map (ofHom (algebraMap R B))) :=
  have : AlgebraicGeometry.Smooth (Spec.map (ofHom (algebraMap R B))) :=
    (HasRingHomProperty.Spec_iff (P := @AlgebraicGeometry.Smooth)).2
      (RingHom.smooth_algebraMap.2 inferInstance)
  have : GeometricallyReduced (Spec.map (ofHom (algebraMap R B))) :=
    geometricallyReduced_of_smooth _
  GeometricallyIntegral.of_geometricallyReduced_of_geometricallyIrreducible _

/-- Precomposing a map out of `Fin n →₀ B` with the inverse of `Finsupp.linearEquivFunOnFinite`
preserves bijectivity of its base change to an algebra `k`, in the `rTensor` form. -/
private theorem rTensor_comp_funOnFinite_symm_bijective
    {B M : Type*} [CommRing B] [AddCommGroup M] [Module B M] (k : Type*) [CommRing k] [Algebra B k]
    {n : ℕ} (alpha : (Fin n →₀ B) →ₗ[B] M) (h : Function.Bijective (alpha.baseChange k)) :
    Function.Bijective
      ((alpha ∘ₗ (Finsupp.linearEquivFunOnFinite B B (Fin n)).symm.toLinearMap).rTensor k) := by
  set e := Finsupp.linearEquivFunOnFinite B B (Fin n) with he
  rw [← LinearMap.lTensor_bij_iff_rTensor_bij, ← LinearMap.baseChange_eq_lTensor,
    LinearMap.baseChange_comp]
  refine h.comp ?_
  rw [LinearMap.baseChange_eq_lTensor, LinearMap.lTensor_bij_iff_rTensor_bij,
    ← LinearEquiv.coe_rTensor _ e.symm]
  exact (e.symm.rTensor _).bijective

/-- Let `B` be flat and of finite presentation over `R` with geometrically integral fibres. If the
localization of `M` at `q` is flat over `R` and `α : B^n → M` is bijective over the residue field of
the fibre prime, then the localization at `q` of the cokernel of `α` is flat over `R`. -/
theorem Module.flat_localizedModule_coker_finsupp_of_flat_localizedModule
    (R B : Type u) [CommRing R] [CommRing B] [Algebra R B]
    [Algebra.FinitePresentation R B] [Module.Flat R B]
    [GeometricallyIntegral (Spec.map (ofHom (algebraMap R B)))]
    (q : Ideal B) [q.IsPrime]
    (M : Type u) [AddCommGroup M] [Module B M] [Module R M] [IsScalarTower R B M]
    [Module.Finite B M]
    (p : Ideal B) [p.IsPrime] (hp : p = Ideal.map (algebraMap R B) (q.under R))
    (n : ℕ) (alpha : (Fin n →₀ B) →ₗ[B] M)
    (halpha : Function.Bijective (alpha.baseChange p.ResidueField))
    (hflat : Module.Flat R (LocalizedModule q.primeCompl M)) :
    Module.Flat R (LocalizedModule q.primeCompl (M ⧸ LinearMap.range alpha)) := by
  classical
  subst hp
  set e : (Fin n →₀ B) ≃ₗ[B] (Fin n → B) := Finsupp.linearEquivFunOnFinite B B (Fin n) with he
  have hbase := (rTensor_comp_funOnFinite_symm_bijective _ alpha halpha).1
  have hrange : LinearMap.range (alpha ∘ₗ e.symm.toLinearMap) = LinearMap.range alpha :=
    LinearMap.range_comp_of_range_eq_top _ (LinearMap.range_eq_top.mpr e.symm.surjective)
  have h := Module.flat_localizedModule_coker_of_flat_localizedModule R B q M n
    (alpha ∘ₗ e.symm.toLinearMap) hbase hflat
  rwa [hrange] at h

namespace Module.CompleteDevissage

section Flatness

/-- Let `φ : A → B` be finite and let `P` be the only prime of `B` over the prime `p` of `A`. The
localizations of a `B`-module at `p` and at `P` are flat over `R` at the same time. -/
private theorem flat_localizedModule_iff_of_unique_prime_over {R : Type u} {A : Type v} {B : Type u}
    [CommRing R] [CommRing A] [CommRing B] [Algebra R A] [Algebra R B] (φ : A →ₐ[R] B)
    (hφ : φ.toRingHom.Finite) (M : Type u) [AddCommGroup M] [Module B M] (p : Ideal A) [p.IsPrime]
    (P : Ideal B) [P.IsPrime] (hP : P.comap φ.toRingHom = p)
    (huniq : ∀ P' : Ideal B, P'.IsPrime → P'.comap φ.toRingHom = p → P' = P) :
    letI : Module A M := Module.compHom M φ.toRingHom
    letI : Module R M := Module.compHom M (algebraMap R B)
    letI : IsScalarTower R A M := Module.isScalarTower_compHom R A B M φ
    letI : IsScalarTower R B M := .of_algebraMap_smul fun _ _ ↦ rfl
    Module.Flat R (LocalizedModule p.primeCompl M) ↔
      Module.Flat R (LocalizedModule P.primeCompl M) := by
  let : Module A M := Module.compHom M φ.toRingHom
  let : Module R M := Module.compHom M (algebraMap R B)
  have : IsScalarTower R A M := Module.isScalarTower_compHom R A B M φ
  have : IsScalarTower R B M := .of_algebraMap_smul fun _ _ ↦ rfl
  let := φ.toRingHom.toAlgebra
  have : IsScalarTower R A B := .of_algebraMap_eq fun x ↦ (φ.commutes x).symm
  have : IsScalarTower A B M := .of_algebraMap_smul fun _ _ ↦ rfl
  have : Module.Finite A B := RingHom.finite_algebraMap.mp hφ
  have : Algebra.IsIntegral A B := .of_finite _ _
  exact Module.flat_localizedModule_atPrime_under_iff_of_unique_prime_over M p P hP huniq

/-- Let `φ : A → B` be surjective. The localizations of a `B`-module at a prime `P` of `B` and at
its preimage in `A` are flat over `R` at the same time. -/
private theorem flat_localizedModule_iff_of_surjective {R : Type u} {A : Type v} {B : Type u}
    [CommRing R] [CommRing A] [CommRing B] [Algebra R A] [Algebra R B] (φ : A →ₐ[R] B)
    (hφ : Function.Surjective φ) (M : Type u) [AddCommGroup M] [Module B M] (p : Ideal A)
    [p.IsPrime] (P : Ideal B) [P.IsPrime] (hP : P.comap φ.toRingHom = p) :
    letI : Module A M := Module.compHom M φ.toRingHom
    letI : Module R M := Module.compHom M (algebraMap R B)
    letI : IsScalarTower R A M := Module.isScalarTower_compHom R A B M φ
    letI : IsScalarTower R B M := .of_algebraMap_smul fun _ _ ↦ rfl
    Module.Flat R (LocalizedModule p.primeCompl M) ↔
      Module.Flat R (LocalizedModule P.primeCompl M) :=
  flat_localizedModule_iff_of_unique_prime_over φ (.of_surjective _ hφ) M p P hP fun _ _ h ↦
    Ideal.comap_injective_of_surjective φ.toRingHom hφ (h.trans hP.symm)

variable {R : Type u} {S : Type v} {N : Type u} [CommRing R] [CommRing S] [Algebra R S]
  [Algebra.FiniteType R S] [AddCommGroup N] [Module S N] [Module.Finite S N]
  {r : Ideal R} [r.IsPrime]

/-- Let a complete dévissage over `r` have primes `p i` of `B i` over `r`, each with a unique prime
of `A i` above it, compatible with a prime `q` of `S`. If `N_q` is flat over `R`, then `(M i)_{p i}`
is flat over `R` for all `i`. -/
theorem flat_localizedModule_stage_of_under [Module R N] [IsScalarTower R S N]
    (D : CompleteDevissage R S N r)
    (q : Ideal S) [q.IsPrime]
    (p : ∀ i, Ideal (D.B i)) (hp : ∀ i, (p i).IsPrime)
    (hp_under : ∀ i, (p i).comap (algebraMap R (D.B i)) = r)
    (P : ∀ i, Ideal (D.A i)) (hP : ∀ i, (P i).IsPrime)
    (hP_under : ∀ i, (P i).comap (D.toLeft i).toRingHom = p i)
    (hP_uniq : ∀ i (P' : Ideal (D.A i)), P'.IsPrime →
      P'.comap (D.toLeft i).toRingHom = p i → P' = P i)
    (h_initial : (P 0).comap D.toA₀.toRingHom = q)
    (h_transition : ∀ j : Fin D.stepCount,
      (P j.succ).comap (D.toRight j).toRingHom = p j.castSucc)
    (hflat : Module.Flat R (LocalizedModule q.primeCompl N))
    (i : Fin (D.stepCount + 1)) :
    letI : Module (D.B i) (D.M i) := Module.compHom (D.M i) (D.toLeft i).toRingHom
    letI : Module R (D.M i) := Module.compHom (D.M i) (algebraMap R (D.A i))
    letI : IsScalarTower R (D.B i) (D.M i) :=
      Module.isScalarTower_compHom R (D.B i) (D.A i) (D.M i) (D.toLeft i)
    Module.Flat R (LocalizedModule (p i).primeCompl (D.M i)) := by
  let modB (j) : Module (D.B j) (D.M j) := Module.compHom (D.M j) (D.toLeft j).toRingHom
  let modR (j) : Module R (D.M j) := Module.compHom (D.M j) (algebraMap R (D.A j))
  have tower (j) : IsScalarTower R (D.B j) (D.M j) :=
    Module.isScalarTower_compHom R (D.B j) (D.A j) (D.M j) (D.toLeft j)
  have h (j) := flat_localizedModule_iff_of_unique_prime_over (D.toLeft j) (D.left_finite j)
    (D.M j) (p j) (P j) (hP_under j) (hP_uniq j)
  induction i using Fin.induction with
  | zero =>
    let : Module S (D.M 0) := Module.compHom (D.M 0) D.toA₀.toRingHom
    have : IsScalarTower R S (D.M 0) := Module.isScalarTower_compHom R S (D.A 0) (D.M 0) D.toA₀
    exact (h 0).mpr ((flat_localizedModule_iff_of_surjective D.toA₀ D.initial_surjective (D.M 0) q
      (P 0) h_initial).mp ((Module.flat_localizedModule_congr _ D.initialEquiv).mp hflat))
  | succ j ih =>
    have := AlgebraicGeometry.geometricallyIntegral_of_smooth_of_geometricallyIrreducible R
      (D.B j.castSucc)
    have hcoker := Module.flat_localizedModule_coker_finsupp_of_flat_localizedModule
      R (D.B j.castSucc) (p j.castSucc) (D.M j.castSucc) (Ideal.map (algebraMap R _) r)
      (by rw [Ideal.under_def, hp_under j.castSucc]) (D.multiplicity j.castSucc)
      (D.alpha j.castSucc) (D.fiber_bijective j.castSucc) ih
    let : Module (D.B j.castSucc) (D.M j.succ) :=
      Module.compHom (D.M j.succ) (D.toRight j).toRingHom
    have : IsScalarTower R (D.B j.castSucc) (D.M j.succ) :=
      Module.isScalarTower_compHom R (D.B j.castSucc) (D.A j.succ) (D.M j.succ) (D.toRight j)
    exact (h j.succ).mpr ((flat_localizedModule_iff_of_surjective (D.toRight j)
      (D.transition_surjective j) (D.M j.succ) (p j.castSucc) (P j.succ) (h_transition j)).mp
        ((Module.flat_localizedModule_congr _ (D.cokerEquiv j)).mp hcoker))

end Flatness

/-! ### The away-localized stage data -/

variable {R : Type u} {S : Type v} {N : Type w} [CommRing R] [CommRing S] [Algebra R S]
  [Algebra.FiniteType R S] [AddCommGroup N] [Module S N] [Module.Finite S N] {r : Ideal R}
  [r.IsPrime] (D : CompleteDevissage R S N r) (a : R)

/-- The localization of the upper algebra at stage `i` of a dévissage, away from `a`. -/
abbrev locAwayA (i : Fin (D.stepCount + 1)) : Type u :=
  Localization (Algebra.algebraMapSubmonoid (D.A i) (Submonoid.powers a))

/-- The localization of the lower algebra at stage `i` of a dévissage, away from `a`. -/
abbrev locAwayB (i : Fin (D.stepCount + 1)) : Type u :=
  Localization (Algebra.algebraMapSubmonoid (D.B i) (Submonoid.powers a))

/-- The localization of the module at stage `i` of a dévissage, away from `a`. -/
abbrev locAwayM (i : Fin (D.stepCount + 1)) : Type max u w :=
  LocalizedModule (Algebra.algebraMapSubmonoid (D.A i) (Submonoid.powers a)) (D.M i)

/-- The localization away from `a` of the map from the lower to the upper algebra at stage `i`. -/
noncomputable def locAwayToLeft (i : Fin (D.stepCount + 1)) :
    D.locAwayB a i →ₐ[Localization.Away a] D.locAwayA a i :=
  IsLocalization.mapₐ (Submonoid.powers a) (Localization.Away a) (D.locAwayB a i)
    (D.locAwayA a i) (D.toLeft i)

/-- The localization away from `a` of the map from a lower algebra to the next upper algebra. -/
noncomputable def locAwayToRight (i : Fin D.stepCount) :
    D.locAwayB a i.castSucc →ₐ[Localization.Away a] D.locAwayA a i.succ :=
  IsLocalization.mapₐ (Submonoid.powers a) (Localization.Away a) (D.locAwayB a i.castSucc)
    (D.locAwayA a i.succ) (D.toRight i)

/-- The localized map `B i → A i` on the image of `B i`. -/
@[simp]
theorem locAwayToLeft_algebraMap (i : Fin (D.stepCount + 1)) (b : D.B i) :
    D.locAwayToLeft a i (algebraMap (D.B i) (D.locAwayB a i) b)
      = algebraMap (D.A i) (D.locAwayA a i) (D.toLeft i b) :=
  IsLocalization.map_eq (Algebra.algebraMapSubmonoid_le_comap (Submonoid.powers a) (D.toLeft i)) b

/-- The localized map `B i → A (i + 1)` on the image of `B i`. -/
@[simp]
theorem locAwayToRight_algebraMap (i : Fin D.stepCount) (b : D.B i.castSucc) :
    D.locAwayToRight a i (algebraMap (D.B i.castSucc) (D.locAwayB a i.castSucc) b)
      = algebraMap (D.A i.succ) (D.locAwayA a i.succ) (D.toRight i b) :=
  IsLocalization.map_eq
    (Algebra.algebraMapSubmonoid_le_comap (Submonoid.powers a) (D.toRight i)) b

/-- The away-localized lower algebra at a stage acts on the away-localized module through the
away-localized `toLeft`. -/
noncomputable instance moduleLocAwayBLocAwayM (i : Fin (D.stepCount + 1)) :
    Module (D.locAwayB a i) (D.locAwayM a i) :=
  Module.compHom (D.locAwayM a i) (D.locAwayToLeft a i).toRingHom

/-- The away-localized upper algebra at a stage is an algebra over the away-localized lower
one. -/
noncomputable instance algebraLocAwayBLocAwayA (i : Fin (D.stepCount + 1)) :
    Algebra (D.locAwayB a i) (D.locAwayA a i) := (D.locAwayToLeft a i).toRingHom.toAlgebra

instance isScalarTowerLocAwayBLocAwayALocAwayM (i : Fin (D.stepCount + 1)) :
    IsScalarTower (D.locAwayB a i) (D.locAwayA a i) (D.locAwayM a i) :=
  ⟨fun b x m ↦ by
    change (D.locAwayToLeft a i b * x) • m = D.locAwayToLeft a i b • (x • m); rw [mul_smul]⟩

instance isScalarTowerBLocAwayBLocAwayA (i : Fin (D.stepCount + 1)) :
    IsScalarTower (D.B i) (D.locAwayB a i) (D.locAwayA a i) :=
  IsScalarTower.of_algebraMap_eq fun b ↦ by
    rw [IsScalarTower.algebraMap_apply (D.B i) (D.A i) (D.locAwayA a i)]
    exact (D.locAwayToLeft_algebraMap a i b).symm

instance isScalarTowerBLocAwayBLocAwayM (i : Fin (D.stepCount + 1)) :
    IsScalarTower (D.B i) (D.locAwayB a i) (D.locAwayM a i) :=
  IsScalarTower.of_algebraMap_smul fun b x ↦ by
    rw [← IsScalarTower.algebraMap_smul (D.locAwayA a i)
        (algebraMap (D.B i) (D.locAwayB a i) b) x,
      ← IsScalarTower.algebraMap_apply (D.B i) (D.locAwayB a i) (D.locAwayA a i),
      IsScalarTower.algebraMap_apply (D.B i) (D.A i) (D.locAwayA a i),
      IsScalarTower.algebraMap_smul (D.locAwayA a i) (algebraMap (D.B i) (D.A i) b) x,
      IsScalarTower.algebraMap_smul (D.A i) b x]

/-- The away-localization map of the module at stage `i`, as a map of modules over the lower
algebra. -/
noncomputable def locAwayMk (i : Fin (D.stepCount + 1)) : D.M i →ₗ[D.B i] D.locAwayM a i :=
  (LocalizedModule.mkLinearMap
    (Algebra.algebraMapSubmonoid (D.A i) (Submonoid.powers a)) (D.M i)).restrictScalars (D.B i)

/-- The localization map of `M i` on elements. -/
@[simp]
theorem locAwayMk_apply (i : Fin (D.stepCount + 1)) (m : D.M i) :
    D.locAwayMk a i m = LocalizedModule.mk m 1 := rfl

instance isLocalizedModule_locAwayMk (i : Fin (D.stepCount + 1)) :
    IsLocalizedModule (Algebra.algebraMapSubmonoid (D.B i) (Submonoid.powers a))
      (D.locAwayMk a i) := by
  have : IsLocalizedModule (Algebra.algebraMapSubmonoid (D.A i)
      (Algebra.algebraMapSubmonoid (D.B i) (Submonoid.powers a)))
      (LocalizedModule.mkLinearMap
        (Algebra.algebraMapSubmonoid (D.A i) (Submonoid.powers a)) (D.M i)) := by
    rw [Algebra.algebraMapSubmonoid_map_map (A := D.B i)]; infer_instance
  exact IsLocalizedModule.restrictScalars _ _

/-- The localization away from `a` of the map of a dévissage stage. -/
noncomputable def locAwayAlpha (i : Fin (D.stepCount + 1)) :
    (Fin (D.multiplicity i) →₀ D.locAwayB a i) →ₗ[D.locAwayB a i] D.locAwayM a i :=
  IsLocalizedModule.mapExtendScalars
    (Algebra.algebraMapSubmonoid (D.B i) (Submonoid.powers a))
    (Finsupp.mapRange.linearMap (Algebra.linearMap (D.B i) (D.locAwayB a i))) (D.locAwayMk a i)
    (D.locAwayB a i) (D.alpha i)

/-- The away-localized map of a stage is the away-localization of the map of that stage. -/
theorem locAwayAlpha_mapRange (i : Fin (D.stepCount + 1))
    (x : Fin (D.multiplicity i) →₀ D.B i) :
    D.locAwayAlpha a i
        (Finsupp.mapRange.linearMap (Algebra.linearMap (D.B i) (D.locAwayB a i)) x)
      = D.locAwayMk a i (D.alpha i x) := by
  rw [locAwayAlpha, IsLocalizedModule.mapExtendScalars_apply_apply, IsLocalizedModule.map_apply]

/-! ### The away-localized transition data -/

/-- The away-localized lower algebra at a stage acts on the next stage's away-localized module
through the away-localized `toRight`. -/
noncomputable instance moduleLocAwayBLocAwayMsucc (i : Fin D.stepCount) :
    Module (D.locAwayB a i.castSucc) (D.locAwayM a i.succ) :=
  Module.compHom (D.locAwayM a i.succ) (D.locAwayToRight a i).toRingHom

/-- The next stage's away-localized upper algebra is an algebra over the away-localized lower
one. -/
noncomputable instance algebraLocAwayBLocAwayAsucc (i : Fin D.stepCount) :
    Algebra (D.locAwayB a i.castSucc) (D.locAwayA a i.succ) :=
  (D.locAwayToRight a i).toRingHom.toAlgebra

instance isScalarTowerLocAwayBLocAwayALocAwayMsucc (i : Fin D.stepCount) :
    IsScalarTower (D.locAwayB a i.castSucc) (D.locAwayA a i.succ) (D.locAwayM a i.succ) :=
  ⟨fun b x m ↦ by
    change (D.locAwayToRight a i b * x) • m = D.locAwayToRight a i b • (x • m); rw [mul_smul]⟩

instance isScalarTowerBLocAwayBLocAwayAsucc (i : Fin D.stepCount) :
    IsScalarTower (D.B i.castSucc) (D.locAwayB a i.castSucc) (D.locAwayA a i.succ) :=
  IsScalarTower.of_algebraMap_eq fun b ↦ by
    rw [IsScalarTower.algebraMap_apply (D.B i.castSucc) (D.A i.succ) (D.locAwayA a i.succ)]
    exact (D.locAwayToRight_algebraMap a i b).symm

instance isScalarTowerBLocAwayBLocAwayMsucc (i : Fin D.stepCount) :
    IsScalarTower (D.B i.castSucc) (D.locAwayB a i.castSucc) (D.locAwayM a i.succ) :=
  IsScalarTower.of_algebraMap_smul fun b x ↦ by
    rw [← IsScalarTower.algebraMap_smul (D.locAwayA a i.succ)
        (algebraMap (D.B i.castSucc) (D.locAwayB a i.castSucc) b) x,
      ← IsScalarTower.algebraMap_apply (D.B i.castSucc) (D.locAwayB a i.castSucc)
        (D.locAwayA a i.succ),
      IsScalarTower.algebraMap_apply (D.B i.castSucc) (D.A i.succ) (D.locAwayA a i.succ),
      IsScalarTower.algebraMap_smul (D.locAwayA a i.succ)
        (algebraMap (D.B i.castSucc) (D.A i.succ) b) x,
      IsScalarTower.algebraMap_smul (D.A i.succ) b x]

/-- The away-localization map of the next stage's module, as a map of modules over the lower
algebra of the current stage. -/
noncomputable def locAwayMkSucc (i : Fin D.stepCount) :
    D.M i.succ →ₗ[D.B i.castSucc] D.locAwayM a i.succ :=
  (LocalizedModule.mkLinearMap
    (Algebra.algebraMapSubmonoid (D.A i.succ) (Submonoid.powers a))
    (D.M i.succ)).restrictScalars (D.B i.castSucc)

instance isLocalizedModule_locAwayMkSucc (i : Fin D.stepCount) :
    IsLocalizedModule (Algebra.algebraMapSubmonoid (D.B i.castSucc) (Submonoid.powers a))
      (D.locAwayMkSucc a i) := by
  have : IsLocalizedModule (Algebra.algebraMapSubmonoid (D.A i.succ)
      (Algebra.algebraMapSubmonoid (D.B i.castSucc) (Submonoid.powers a)))
      (LocalizedModule.mkLinearMap
        (Algebra.algebraMapSubmonoid (D.A i.succ) (Submonoid.powers a)) (D.M i.succ)) := by
    rw [Algebra.algebraMapSubmonoid_map_map (A := D.B i.castSucc)]; infer_instance
  exact IsLocalizedModule.restrictScalars _ _

/-- The image of the map of a stage lands in the kernel of the away-localized quotient map. -/
theorem range_alpha_le_ker_locAway (i : Fin (D.stepCount + 1)) :
    LinearMap.range (D.alpha i) ≤ LinearMap.ker
      (((LinearMap.range (D.locAwayAlpha a i)).mkQ).restrictScalars (D.B i) ∘ₗ
        D.locAwayMk a i) := by
  rintro y ⟨x, rfl⟩
  simp only [LinearMap.mem_ker, LinearMap.coe_comp, LinearMap.coe_restrictScalars,
    Function.comp_apply, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  exact ⟨Finsupp.mapRange.linearMap (Algebra.linearMap (D.B i) (D.locAwayB a i)) x,
    D.locAwayAlpha_mapRange a i x⟩

/-- The map on cokernels induced by the away-localization map of a stage. -/
noncomputable def locAwayCokerMap (i : Fin (D.stepCount + 1)) :
    (D.M i ⧸ LinearMap.range (D.alpha i)) →ₗ[D.B i]
      (D.locAwayM a i ⧸ LinearMap.range (D.locAwayAlpha a i)) :=
  Submodule.liftQ _ _ (D.range_alpha_le_ker_locAway a i)

instance isLocalizedModule_locAwayCokerMap (i : Fin (D.stepCount + 1)) :
    IsLocalizedModule (Algebra.algebraMapSubmonoid (D.B i) (Submonoid.powers a))
      (D.locAwayCokerMap a i) :=
  DCAG.Flatness.isLocalizedModule_of_quotient_range
    (Algebra.algebraMapSubmonoid (D.B i) (Submonoid.powers a))
    (Finsupp.mapRange.linearMap (Algebra.linearMap (D.B i) (D.locAwayB a i))) (D.locAwayMk a i)
    (D.alpha i) (D.locAwayAlpha a i) (D.locAwayAlpha_mapRange a i) (D.locAwayCokerMap a i)
    fun _ ↦ rfl

/-- The cokernel identification of a stage, away-localized. -/
noncomputable def locAwayCokerEquiv (i : Fin D.stepCount) :
    (D.locAwayM a i.castSucc ⧸ LinearMap.range (D.locAwayAlpha a i.castSucc))
      ≃ₗ[D.locAwayB a i.castSucc] D.locAwayM a i.succ :=
  IsLocalizedModule.mapEquiv
    (Algebra.algebraMapSubmonoid (D.B i.castSucc) (Submonoid.powers a))
    (D.locAwayCokerMap a i.castSucc) (D.locAwayMkSucc a i) (D.locAwayB a i.castSucc)
    (D.cokerEquiv i)

/-- This is `Module.CompleteDevissage.disjoint_map` shrunk along
`Submonoid.powers a ≤ r.primeCompl`. -/
theorem disjoint_map_powers (ha : a ∈ r.primeCompl) (i : Fin (D.stepCount + 1)) :
    Disjoint
      ((Algebra.algebraMapSubmonoid (D.B i) (Submonoid.powers a) : Submonoid (D.B i)) :
        Set (D.B i))
      ((Ideal.map (algebraMap R (D.B i)) r : Ideal (D.B i)) : Set (D.B i)) :=
  Set.disjoint_of_subset_left
    (fun _ hx ↦ by
      obtain ⟨y, hy, rfl⟩ := hx
      exact ⟨y, r.primeCompl.powers_le.mpr ha hy, rfl⟩)
    (D.disjoint_map i)

/-- The fibre prime of a stage stays prime in the away-localized stage. -/
theorem isPrime_map_locAwayB (ha : a ∈ r.primeCompl) (i : Fin (D.stepCount + 1)) :
    (Ideal.map (algebraMap (Localization.Away a) (D.locAwayB a i))
      (Ideal.map (algebraMap R (Localization.Away a)) r)).IsPrime :=
  DCAG.Flatness.isPrime_map_algebraMap_of_disjoint (Submonoid.powers a) r
    (Localization.Away a) (D.locAwayB a i) (D.disjoint_map_powers a ha i)

/-- The localized map `B i → A i` is finite. -/
theorem finite_locAwayToLeft (i : Fin (D.stepCount + 1)) :
    (D.locAwayToLeft a i).toRingHom.Finite :=
  RingHom.finite_algebraMap.mpr (DCAG.Flatness.finite_of_isLocalization (Submonoid.powers a)
    (A := D.A i) (B := D.B i) _ _)

instance finite_locAwayM (i : Fin (D.stepCount + 1)) :
    Module.Finite (D.locAwayA a i) (D.locAwayM a i) :=
  .of_isLocalizedModule (Algebra.algebraMapSubmonoid (D.A i) (Submonoid.powers a))
    (LocalizedModule.mkLinearMap _ (D.M i))

/-- The localized map of a stage is bijective over the residue field of the fibre prime. -/
theorem bijective_baseChange_locAwayAlpha (ha : a ∈ r.primeCompl) (i : Fin (D.stepCount + 1)) :
    haveI := D.isPrime_map_locAwayB a ha i
    Function.Bijective ((D.locAwayAlpha a i).baseChange (Ideal.ResidueField (Ideal.map
      (algebraMap (Localization.Away a) (D.locAwayB a i))
        (Ideal.map (algebraMap R (Localization.Away a)) r)))) :=
  letI : Module (D.B i) (D.M i) := Module.compHom (D.M i) (D.toLeft i).toRingHom
  haveI := D.isPrime_map_locAwayB a ha i
  DCAG.Flatness.fiber_bijective_of_isLocalization (D.alpha i)
    (Algebra.algebraMapSubmonoid (D.B i) (Submonoid.powers a)) (D.locAwayMk a i) _
    (D.locAwayAlpha_mapRange a i) _ _
    (DCAG.Flatness.map_algebraMap_eq_comap_of_disjoint (Submonoid.powers a) r _ _
      (D.disjoint_map_powers a ha i))
    (D.fiber_bijective i)

/-- The localized map of the last stage is surjective. -/
theorem surjective_locAwayAlpha_last :
    Function.Surjective (D.locAwayAlpha a (Fin.last D.stepCount)) :=
  letI : Module (D.B (Fin.last D.stepCount)) (D.M (Fin.last D.stepCount)) :=
    Module.compHom _ (D.toLeft _).toRingHom
  DCAG.Flatness.surjective_of_isLocalization
    (Algebra.algebraMapSubmonoid (D.B (Fin.last D.stepCount)) (Submonoid.powers a)) _
    (D.locAwayMk a _) _ _ (D.locAwayAlpha_mapRange a _) D.final_surjective

/-- The base prime stays prime after inverting an element outside it. -/
theorem isPrime_map_algebraMap_powers {R : Type u} [CommRing R] {r : Ideal R}
    [r.IsPrime] {a : R} (ha : a ∈ r.primeCompl) :
    (Ideal.map (algebraMap R (Localization.Away a)) r).IsPrime :=
  IsLocalization.isPrime_of_isPrime_disjoint (Submonoid.powers a) (Localization.Away a) r ‹_›
    (Set.disjoint_left.mpr fun _ hx hx' ↦ by
      obtain ⟨k, rfl⟩ := hx
      exact r.primeCompl.pow_mem ha k hx')

/-! ### The away-localized initial data -/

/-- The away-localization map of the first stage's module, as a map of modules over the original
algebra. -/
noncomputable def locAwayMk₀ : D.M 0 →ₗ[S] D.locAwayM a 0 :=
  (LocalizedModule.mkLinearMap (Algebra.algebraMapSubmonoid (D.A 0) (Submonoid.powers a))
    (D.M 0)).restrictScalars S

instance isLocalizedModule_locAwayMk₀ :
    IsLocalizedModule (Algebra.algebraMapSubmonoid S (Submonoid.powers a)) (D.locAwayMk₀ a) := by
  have : IsLocalizedModule (Algebra.algebraMapSubmonoid (D.A 0)
      (Algebra.algebraMapSubmonoid S (Submonoid.powers a)))
      (LocalizedModule.mkLinearMap
        (Algebra.algebraMapSubmonoid (D.A 0) (Submonoid.powers a)) (D.M 0)) := by
    rw [Algebra.algebraMapSubmonoid_map_map (A := S)]; infer_instance
  exact IsLocalizedModule.restrictScalars _ _

section Initial

variable (S' : Type v) [CommRing S'] [Algebra R S'] [Algebra S S'] [IsScalarTower R S S']
  [IsLocalization (Algebra.algebraMapSubmonoid S (Submonoid.powers a)) S']
  [Algebra (Localization.Away a) S'] [IsScalarTower R (Localization.Away a) S']

/-- The away-localization of the map from the original algebra to the first upper algebra. -/
noncomputable def locAwayToA₀ : S' →ₐ[Localization.Away a] D.locAwayA a 0 :=
  IsLocalization.mapₐ (Submonoid.powers a) (Localization.Away a) S' (D.locAwayA a 0) D.toA₀

/-- The localized map `S → A 0` on the image of `S`. -/
@[simp]
theorem locAwayToA₀_algebraMap (s : S) :
    D.locAwayToA₀ a S' (algebraMap S S' s) = algebraMap (D.A 0) (D.locAwayA a 0) (D.toA₀ s) :=
  IsLocalization.map_eq (Algebra.algebraMapSubmonoid_le_comap (Submonoid.powers a) D.toA₀) s

/-- The away-localized original algebra acts on the first away-localized module through the
away-localized initial map. -/
noncomputable instance moduleS'LocAwayM₀ : Module S' (D.locAwayM a 0) :=
  Module.compHom (D.locAwayM a 0) (D.locAwayToA₀ a S').toRingHom

/-- The first away-localized upper algebra is an algebra over the away-localized original
algebra. -/
noncomputable instance algebraS'LocAwayA₀ : Algebra S' (D.locAwayA a 0) :=
  (D.locAwayToA₀ a S').toRingHom.toAlgebra

instance isScalarTowerS'LocAwayA₀LocAwayM₀ :
    IsScalarTower S' (D.locAwayA a 0) (D.locAwayM a 0) :=
  ⟨fun b x m ↦ by
    change (D.locAwayToA₀ a S' b * x) • m = D.locAwayToA₀ a S' b • (x • m); rw [mul_smul]⟩

instance isScalarTowerSS'LocAwayA₀ : IsScalarTower S S' (D.locAwayA a 0) :=
  IsScalarTower.of_algebraMap_eq fun s ↦ by
    rw [IsScalarTower.algebraMap_apply S (D.A 0) (D.locAwayA a 0)]
    exact (D.locAwayToA₀_algebraMap a S' s).symm

instance isScalarTowerSS'LocAwayM₀ : IsScalarTower S S' (D.locAwayM a 0) :=
  IsScalarTower.of_algebraMap_smul fun s x ↦ by
    rw [← IsScalarTower.algebraMap_smul (D.locAwayA a 0) (algebraMap S S' s) x,
      ← IsScalarTower.algebraMap_apply S S' (D.locAwayA a 0),
      IsScalarTower.algebraMap_apply S (D.A 0) (D.locAwayA a 0),
      IsScalarTower.algebraMap_smul (D.locAwayA a 0) (algebraMap S (D.A 0) s) x,
      IsScalarTower.algebraMap_smul (D.A 0) s x]

variable (N' : Type max u w) [AddCommGroup N'] [Module S N'] [Module S' N']
  [IsScalarTower S S' N'] [Module.Finite S' N'] (gN : N →ₗ[S] N')
  [IsLocalizedModule (Algebra.algebraMapSubmonoid S (Submonoid.powers a)) gN]
  [Algebra.FiniteType (Localization.Away a) S']

open DCAG.Flatness in
/-- The localization of a complete dévissage of `N/S/R` over `r` at an element `a ∉ r`: a complete
dévissage of `N'/S'/R_a` over `rR_a`, where `S'` and `N'` are localizations of `S` and `N`. -/
noncomputable def localizeAway (ha : a ∈ r.primeCompl)
    [(Ideal.map (algebraMap R (Localization.Away a)) r).IsPrime] :
    CompleteDevissage (Localization.Away a) S' N'
      (Ideal.map (algebraMap R (Localization.Away a)) r) where
  stepCount := D.stepCount
  A := D.locAwayA a
  B := D.locAwayB a
  M := D.locAwayM a
  toA₀ := D.locAwayToA₀ a S'
  toLeft := D.locAwayToLeft a
  toRight := D.locAwayToRight a
  multiplicity := D.multiplicity
  alpha := D.locAwayAlpha a
  finiteM i := D.finite_locAwayM a i
  initial_surjective := IsLocalization.mapₐ_surjective_of_surjective (Submonoid.powers a)
    (Localization.Away a) S' (D.locAwayA a 0) D.toA₀ D.initial_surjective
  initial_finitePresentation := finitePresentation_mapₐ_of_isLocalization (Submonoid.powers a)
    D.toA₀ D.initial_surjective D.initial_finitePresentation (Localization.Away a) S' _
  transition_surjective i := IsLocalization.mapₐ_surjective_of_surjective (Submonoid.powers a)
    (Localization.Away a) (D.locAwayB a i.castSucc) (D.locAwayA a i.succ) (D.toRight i)
    (D.transition_surjective i)
  transition_finitePresentation i := finitePresentation_mapₐ_of_isLocalization (Submonoid.powers a)
    (D.toRight i) (D.transition_surjective i) (D.transition_finitePresentation i)
    (Localization.Away a) (D.locAwayB a i.castSucc) (D.locAwayA a i.succ)
  left_finite i := D.finite_locAwayToLeft a i
  smooth i := smooth_of_isLocalization (D.B i) (Submonoid.powers a) _ _
  geometricallyIrreducibleFibers i :=
    geometricallyIrreducible_of_isLocalization (D.B i) (Submonoid.powers a) _ _
  initialEquiv := IsLocalizedModule.mapEquiv (Algebra.algebraMapSubmonoid S (Submonoid.powers a))
    gN (D.locAwayMk₀ a) S' D.initialEquiv
  cokerEquiv := D.locAwayCokerEquiv a
  map_isPrime i := D.isPrime_map_locAwayB a ha i
  fiber_bijective i := D.bijective_baseChange_locAwayAlpha a ha i
  final_surjective := D.surjective_locAwayAlpha_last a

/-- Localization does not change the number of stages. -/
@[simp]
theorem stepCount_localizeAway (ha : a ∈ r.primeCompl)
    [(Ideal.map (algebraMap R (Localization.Away a)) r).IsPrime] :
    (D.localizeAway a S' N' gN ha).stepCount = D.stepCount := rfl

end Initial

/-- `Module.CompleteDevissage.localizeAway` for the localizations `Localization` and
`LocalizedModule`. -/
noncomputable def localizeAwayCanonical {R S N : Type u} [CommRing R] [CommRing S]
    [Algebra R S] [Algebra.FiniteType R S] [AddCommGroup N] [Module S N] [Module.Finite S N]
    {r : Ideal R} [r.IsPrime] (D : CompleteDevissage R S N r) (a : R) (ha : a ∈ r.primeCompl)
    [(Ideal.map (algebraMap R (Localization.Away a)) r).IsPrime] :
    CompleteDevissage (Localization.Away a)
      (Localization (Algebra.algebraMapSubmonoid S (Submonoid.powers a)))
      (LocalizedModule (Algebra.algebraMapSubmonoid S (Submonoid.powers a)) N)
      (Ideal.map (algebraMap R (Localization.Away a)) r) :=
  letI : Module.Finite (Localization (Algebra.algebraMapSubmonoid S (Submonoid.powers a)))
      (LocalizedModule (Algebra.algebraMapSubmonoid S (Submonoid.powers a)) N) :=
    Module.Finite.of_isLocalizedModule (Algebra.algebraMapSubmonoid S (Submonoid.powers a))
      (LocalizedModule.mkLinearMap _ N)
  D.localizeAway a _ _
    (LocalizedModule.mkLinearMap (Algebra.algebraMapSubmonoid S (Submonoid.powers a)) N) ha

end Module.CompleteDevissage

/-! ### Projectivity after inversion of one element -/

namespace Module.CompleteDevissage

variable {R S N : Type u} [CommRing R] [CommRing S] [Algebra R S]
  [Algebra.FinitePresentation R S] [AddCommGroup N] [Module S N] [Module R N]
  [IsScalarTower R S N] [Module.FinitePresentation S N] {r : Ideal R} [r.IsPrime]

/-- Let `M_p` be flat over `R` for a prime `p` of `B` over `r` and let `α : B^n → M` be bijective
over the residue field of `rB`. For some `f ∉ r`, every element of `Ker α` is annihilated by a power
of `f`. -/
private theorem exists_powers_smul_eq_zero_of_flat_localizedModule {R B M : Type u} [CommRing R]
    [CommRing B] [Algebra R B] [Algebra.Smooth R B]
    [GeometricallyIntegral (Spec.map (ofHom (algebraMap R B)))] [AddCommGroup M] [Module B M]
    [Module R M] [IsScalarTower R B M] [Module.FinitePresentation B M] (r : Ideal R) [r.IsPrime]
    (p : Ideal B) [p.IsPrime] (hp : p.under R = r) [(Ideal.map (algebraMap R B) r).IsPrime] {n : ℕ}
    (α : (Fin n →₀ B) →ₗ[B] M)
    (hα : Function.Bijective (α.baseChange (Ideal.map (algebraMap R B) r).ResidueField))
    (hflat : Module.Flat R (LocalizedModule p.primeCompl M)) :
    ∃ f ∈ r.primeCompl, ∀ x, α x = 0 → ∃ t ∈ Submonoid.powers f, algebraMap R B t • x = 0 := by
  let e := Finsupp.linearEquivFunOnFinite B B (Fin n)
  obtain ⟨f, hf, huniv⟩ :=
    Module.exists_universallyInjective_localizedModule_away_of_flat_localizedModule R B r p hp M n
      (α ∘ₗ e.symm.toLinearMap) (rTensor_comp_funOnFinite_symm_bijective _ α hα) hflat
  refine ⟨f, hf, fun x hx ↦ ?_⟩
  obtain ⟨t, htm, ht⟩ := DCAG.Flatness.exists_smul_eq_zero_of_injective_localizedModule_map
    (Submonoid.powers f) (α ∘ₗ e.symm.toLinearMap)
    (Module.injective_of_rTensor_injective (LinearMap.restrictScalars R _) huniv) (e x)
    (by simpa using hx)
  exact ⟨t, htm, e.injective (by rw [map_smul, ht, map_zero])⟩

omit [Module R N] [IsScalarTower R S N] in
/-- Let `N` be of finite presentation over an algebra `S` of finite presentation, with a complete
dévissage over `r`. If each `B i` has a prime over `r` at which `M i` is flat over `R`, then all
maps `α i` are injective after inversion of some `a ∉ r`. -/
theorem exists_away_injective_alpha_of_flat_localizedModule
    (D : CompleteDevissage R S N r)
    (p : ∀ i, Ideal (D.B i)) (hp : ∀ i, (p i).IsPrime) (hp_under : ∀ i, (p i).under R = r)
    (hfl : ∀ i, letI : Module (D.B i) (D.M i) :=
        Module.compHom (D.M i) (D.toLeft i).toRingHom
      letI : Module R (D.M i) := Module.compHom (D.M i) (algebraMap R (D.A i))
      letI : IsScalarTower R (D.B i) (D.M i) :=
        Module.isScalarTower_compHom R (D.B i) (D.A i) (D.M i) (D.toLeft i)
      Module.Flat R (LocalizedModule (p i).primeCompl (D.M i))) :
    ∃ a ∈ r.primeCompl, ∀ i, Function.Injective (D.locAwayAlpha a i) := by
  classical
  have hfp (i) := (D.finitePresentation_iff_all_stages.mp
    (D.finitePresentation_iff_initial_over_lower.mp
      (D.finitePresentation_iff_initial_over_upper.mp ‹_›)) i).2
  let modB (i) : Module (D.B i) (D.M i) := Module.compHom (D.M i) (D.toLeft i).toRingHom
  let modR (i) : Module R (D.M i) := Module.compHom (D.M i) (algebraMap R (D.A i))
  have tower (i) : IsScalarTower R (D.B i) (D.M i) :=
    Module.isScalarTower_compHom R (D.B i) (D.A i) (D.M i) (D.toLeft i)
  have hstage (i) : ∃ f ∈ r.primeCompl, ∀ x, D.alpha i x = 0 →
      ∃ t ∈ Submonoid.powers f, algebraMap R (D.B i) t • x = 0 :=
    have := AlgebraicGeometry.geometricallyIntegral_of_smooth_of_geometricallyIrreducible R (D.B i)
    have := hfp i
    exists_powers_smul_eq_zero_of_flat_localizedModule r (p i) (hp_under i) (D.alpha i)
      (D.fiber_bijective i) (hfl i)
  choose f hf hker using hstage
  refine ⟨∏ i, f i, Submonoid.prod_mem _ fun i _ ↦ hf i, fun i ↦ ?_⟩
  have hab : f i * ∏ j ∈ Finset.univ.erase i, f j = ∏ j, f j :=
    Finset.mul_prod_erase Finset.univ f (Finset.mem_univ i)
  have hTT' : ∀ t ∈ Submonoid.powers (f i), ∃ u : D.B i,
      algebraMap R (D.B i) t * u ∈
        Algebra.algebraMapSubmonoid (D.B i) (Submonoid.powers (∏ j, f j)) := by
    rintro t ⟨k, rfl⟩
    refine ⟨algebraMap R (D.B i) ((∏ j ∈ Finset.univ.erase i, f j) ^ k), ?_⟩
    rw [← map_mul, ← mul_pow, hab]
    exact Submonoid.mem_map_of_mem _ ⟨k, rfl⟩
  exact DCAG.Flatness.injective_of_isLocalizedModule_of_exists_mul hTT'
    (Finsupp.mapRange.linearMap (Algebra.linearMap (D.B i) (D.locAwayB (∏ j, f j) i)))
    (D.locAwayMk (∏ j, f j) i) (D.alpha i)
    ((D.locAwayAlpha (∏ j, f j) i).restrictScalars (D.B i))
    (D.locAwayAlpha_mapRange (∏ j, f j) i) (hker i)

end Module.CompleteDevissage

namespace Module.NonemptyCompleteDevissageAt

variable {R S N : Type u} [CommRing R] [CommRing S] [Algebra R S]
  [Algebra.FinitePresentation R S] [AddCommGroup N] [Module S N] [Module R N]
  [IsScalarTower R S N] [Module.FinitePresentation S N] [Module.Flat R N]
  {q : Ideal S} [q.IsPrime]

/-- Let `N` be flat over `R` and of finite presentation over an algebra `S` of finite presentation,
with a complete dévissage at `q`. Then all maps `α i` are injective after inversion of some
`a ∉ q ∩ R`. -/
theorem exists_away_injective_alpha (E : NonemptyCompleteDevissageAt R S N q) :
    ∃ a ∈ (q.under R).primeCompl, ∀ i,
      Function.Injective (E.toCompleteDevissage.locAwayAlpha a i) :=
  E.toCompleteDevissage.exists_away_injective_alpha_of_flat_localizedModule E.lowerPrime
    E.lowerPrime_isPrime (fun i ↦ ((E.lowerPrime_liesOver i).over).symm)
    (E.toCompleteDevissage.flat_localizedModule_stage_of_under q E.lowerPrime
      E.lowerPrime_isPrime (fun i ↦ ((E.lowerPrime_liesOver i).over).symm)
      E.upperPrime E.upperPrime_isPrime E.upperPrime_under E.upperPrime_unique
      E.initial_under E.transition_under
      (DCAG.UniversalInjectivity.flat_localizedModule q.primeCompl))

omit [Module.Flat R N] in
/-- If all maps `α i` are injective after inversion of `a ∉ q ∩ R`, then `N_a` is projective over
`R_a`. -/
private theorem projective_localizedModule_powers_of_injective
    (E : NonemptyCompleteDevissageAt R S N q) (a : R) (ha : a ∈ (Ideal.under R q).primeCompl)
    (hinj : ∀ (i : Fin (E.toCompleteDevissage.stepCount + 1)),
    Function.Injective ⇑(E.toCompleteDevissage.locAwayAlpha a i))
    [(Ideal.map (algebraMap R (Localization.Away a)) (Ideal.under R q)).IsPrime] :
    Projective (Localization.Away a) (LocalizedModule (Submonoid.powers a) N) := by
  let : Module (Localization.Away a)
      (LocalizedModule (Algebra.algebraMapSubmonoid S (Submonoid.powers a)) N) :=
    Module.compHom _ (algebraMap (Localization.Away a)
      (Localization (Algebra.algebraMapSubmonoid S (Submonoid.powers a))))
  have : IsScalarTower (Localization.Away a)
      (Localization (Algebra.algebraMapSubmonoid S (Submonoid.powers a)))
      (LocalizedModule (Algebra.algebraMapSubmonoid S (Submonoid.powers a)) N) :=
    IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl
  have : IsScalarTower R (Localization.Away a)
      (LocalizedModule (Algebra.algebraMapSubmonoid S (Submonoid.powers a)) N) :=
    IsScalarTower.of_algebraMap_smul fun x m ↦ by
      change algebraMap (Localization.Away a)
          (Localization (Algebra.algebraMapSubmonoid S (Submonoid.powers a)))
          (algebraMap R (Localization.Away a) x) • m = x • m
      rw [← IsScalarTower.algebraMap_apply R (Localization.Away a)
          (Localization (Algebra.algebraMapSubmonoid S (Submonoid.powers a))),
        IsScalarTower.algebraMap_smul
          (Localization (Algebra.algebraMapSubmonoid S (Submonoid.powers a)))]
  have : IsLocalizedModule (Submonoid.powers a)
      ((LocalizedModule.mkLinearMap
        (Algebra.algebraMapSubmonoid S (Submonoid.powers a)) N).restrictScalars R) :=
    IsLocalizedModule.restrictScalars _ _
  have := (E.toCompleteDevissage.localizeAwayCanonical a ha).projective_of_injective_alpha hinj
  exact Module.Projective.of_equiv'
    (LinearEquiv.extendScalarsOfIsLocalization (Submonoid.powers a) (Localization.Away a)
      (IsLocalizedModule.linearEquiv (Submonoid.powers a)
        (LocalizedModule.mkLinearMap (Submonoid.powers a) N)
        ((LocalizedModule.mkLinearMap
          (Algebra.algebraMapSubmonoid S (Submonoid.powers a)) N).restrictScalars R))).symm

/-- Let `N` be flat over `R` and of finite presentation over an algebra `S` of finite presentation,
with a complete dévissage at `q`. Then `N_a` is projective over `R_a` for some `a ∉ q ∩ R`. -/
theorem exists_away_projective (E : NonemptyCompleteDevissageAt R S N q) :
    ∃ a ∈ (q.under R).primeCompl,
      Module.Projective (Localization.Away a) (LocalizedModule (Submonoid.powers a) N) := by
  obtain ⟨a, ha, hinj⟩ := E.exists_away_injective_alpha
  refine ⟨a, ha, ?_⟩
  have :=
    Module.CompleteDevissage.isPrime_map_algebraMap_powers (r := q.under R) (a := a) ha
  exact projective_localizedModule_powers_of_injective E a ha hinj

end Module.NonemptyCompleteDevissageAt
