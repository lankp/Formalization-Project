/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/Ideal/WeaklyAssociatedPrime/FlatFibre.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.CommutativeAlgebra.Localization.Ideal
public import Preliminaries.CommutativeAlgebra.Flat.Nilpotent
public import Preliminaries.CommutativeAlgebra.Flat.FibrewiseCriterionEssFPBase
public import Preliminaries.CommutativeAlgebra.Flat.FibreCriterionNilpotent
public import Preliminaries.CommutativeAlgebra.Ideal.WeaklyAssociatedPrime.FlatTensorProduct

/-!
# Weakly associated primes of a flat module and its closed fibre

Let `R` be a local ring with maximal ideal `𝔪`, let `R → S` be essentially of finite presentation,
`N` a finitely presented `S`-module flat over `R`, and `M` an `R`-module.

## Main results

* `isStrictlyAssociatedPrime_quotient_of_isWeaklyAssociatedPrime_tensorProduct`: a prime of `S` over
  `𝔪` that is weakly associated to `N ⊗[R] M` is associated to `N ⧸ 𝔪N`.
* `finite_isWeaklyAssociatedPrime_map_maximalIdeal_le`: only finitely many primes of `S` over `𝔪`
  are weakly associated to `N`.
* `finite_weaklyAssociatedPrimes_of_flat_of_finitePresentation`: a finitely presented module that is
  flat over a base ring with finitely many weakly associated primes has finitely many weakly
  associated primes.
* `Module.Flat.of_isLocalizedModule_tower`: flatness over a base ring passes to localizations of an
  algebra.

## Implementation notes

The tensor product is written `N ⊗[R] M`, since Mathlib puts the `S`-module structure on the left
factor. The closed fibre is `N ⧸ 𝔪S • ⊤`.  "Associated" means: the annihilator of an element.

## References

* [Stacks Project, Tag 00LA](https://stacks.math.columbia.edu/tag/00LA)
* [Stacks Project, Tag 00LC](https://stacks.math.columbia.edu/tag/00LC)
* [Stacks Project, Tag 0547](https://stacks.math.columbia.edu/tag/0547)
* [Stacks Project, Tag 05AF](https://stacks.math.columbia.edu/tag/05AF)
* [Stacks Project, Tag 05DF](https://stacks.math.columbia.edu/tag/05DF)
* [Stacks Project, Tag 05I5](https://stacks.math.columbia.edu/tag/05I5)
* [Stacks Project, Tag 05IG](https://stacks.math.columbia.edu/tag/05IG)
* [Stacks Project, Tag 05II](https://stacks.math.columbia.edu/tag/05II)
* [Stacks Project, Tag 05IJ](https://stacks.math.columbia.edu/tag/05IJ)
* [Stacks Project, Tag 05IK](https://stacks.math.columbia.edu/tag/05IK)
-/

@[expose] public section

open TensorProduct

universe u v w t

/-- Flatness over a base ring survives localization at a multiplicative subset of an
intermediate algebra:  if `N` is an `S`-module flat over `R` and `T ⊆ S` is a submonoid, then
the localization `T⁻¹N` is again flat over `R`. -/
theorem Module.Flat.of_isLocalizedModule_tower
    {R : Type u} [CommRing R] {S : Type v} [CommRing S] [Algebra R S]
    {N : Type w} [AddCommGroup N] [Module S N] [Module R N] [IsScalarTower R S N]
    [Module.Flat R N] (T : Submonoid S) {N' : Type t} [AddCommGroup N'] [Module S N']
    [Module R N'] [IsScalarTower R S N'] (g : N →ₗ[S] N') [IsLocalizedModule T g] :
    Module.Flat R N' := by
  rw [Module.Flat.iff_lTensor_preserves_injective_linearMap]
  intro X Y _ _ _ _ f hf
  have h1 : Function.Injective (TensorProduct.AlgebraTensorModule.lTensor S N f) :=
    Module.Flat.lTensor_preserves_injective_linearMap (M := N) f hf
  have h2 := IsLocalizedModule.map_injective T
    (TensorProduct.AlgebraTensorModule.rTensor R X g)
    (TensorProduct.AlgebraTensorModule.rTensor R Y g)
    (TensorProduct.AlgebraTensorModule.lTensor S N f) h1
  rw [IsLocalizedModule.map_lTensor] at h2
  intro a b hab
  exact h2 (by simpa using hab)

namespace DCAG.WeaklyAssociatedPrimes

open IsLocalRing

section Localized

variable {S : Type v} [CommRing S]
  {N : Type w} [AddCommGroup N] [Module S N]

/-- Localizing the submodule `IN` of `N` at a submonoid `T ⊆ S` gives the submodule
`(IS_T)(T⁻¹N)` of `T⁻¹N`. -/
private theorem localized'_ideal_smul_top (T : Submonoid S) (I : Ideal S) :
    Submodule.localized' (Localization T) T (LocalizedModule.mkLinearMap T N)
        (I • (⊤ : Submodule S N))
      = Ideal.map (algebraMap S (Localization T)) I •
          (⊤ : Submodule (Localization T) (LocalizedModule T N)) := by
  rw [Submodule.localized'_smul, Submodule.localized'_top]
  congr 1
  exact Submodule.localized'_eq_span _ _ _ _

/-- Reading the localization of `IN` as `(IS_T)(T⁻¹N)`. -/
private noncomputable def quotLocalizedEquiv (T : Submonoid S) (I : Ideal S) :
    (LocalizedModule T N ⧸ Submodule.localized' (Localization T) T
        (LocalizedModule.mkLinearMap T N) (I • (⊤ : Submodule S N))) ≃ₗ[S]
      (LocalizedModule T N ⧸ (Ideal.map (algebraMap S (Localization T)) I •
        (⊤ : Submodule (Localization T) (LocalizedModule T N)))) :=
  (Submodule.quotEquivOfEq _ _ (localized'_ideal_smul_top T I)).restrictScalars S

/-- The quotient `T⁻¹N / (IS_T)(T⁻¹N)` is the localization at `T` of `N / IN`. -/
private theorem exists_isLocalizedModule_quot (T : Submonoid S) (I : Ideal S) :
    ∃ θ : (N ⧸ (I • (⊤ : Submodule S N))) →ₗ[S]
        (LocalizedModule T N ⧸ (Ideal.map (algebraMap S (Localization T)) I •
          (⊤ : Submodule (Localization T) (LocalizedModule T N)))),
      IsLocalizedModule T θ :=
  ⟨_, IsLocalizedModule.of_linearEquiv T
    (Submodule.toLocalizedQuotient' (Localization T) T (LocalizedModule.mkLinearMap T N)
      (I • (⊤ : Submodule S N)))
    (quotLocalizedEquiv T I)⟩

/-- An ideal annihilates the quotient it is divided out of. -/
private theorem smul_eq_zero_of_mem_ideal {I : Ideal S} {a : S} (ha : a ∈ I)
    (x : N ⧸ (I • (⊤ : Submodule S N))) : a • x = 0 := by
  obtain ⟨n, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  exact (Submodule.Quotient.mk_eq_zero _).mpr (Submodule.smul_mem_smul ha Submodule.mem_top)

end Localized

/-- A prime `q` containing an ideal `I` for which `S / I` is Noetherian is generated modulo `I`
by finitely many of its own elements. -/
private theorem exists_finset_subset_le_sup_span {S : Type v} [CommRing S] (I : Ideal S)
    [IsNoetherianRing (S ⧸ I)] (q : Ideal S) (hIq : I ≤ q) :
    ∃ G : Finset S, (∀ g ∈ G, g ∈ q) ∧ q ≤ I ⊔ Ideal.span (G : Set S) := by
  classical
  obtain ⟨T, hT⟩ := IsNoetherian.noetherian (q.map (Ideal.Quotient.mk I))
  have hex : ∀ t ∈ T, ∃ s : S, s ∈ q ∧ Ideal.Quotient.mk I s = t := fun t ht ↦
    (Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective).mp
      (hT ▸ Ideal.subset_span ht)
  choose! σ hσq hσ using hex
  refine ⟨T.image σ, Finset.forall_mem_image.mpr hσq, ?_⟩
  have hGimg : (Ideal.Quotient.mk I) '' (↑(T.image σ) : Set S) = (↑T : Set (S ⧸ I)) := by
    rw [Finset.coe_image, Set.image_image]
    exact (Set.image_congr hσ).trans (Set.image_id' _)
  have h2 : q.map (Ideal.Quotient.mk I) ≤
      Ideal.map (Ideal.Quotient.mk I) (I ⊔ Ideal.span (↑(T.image σ) : Set S)) := by
    rw [Ideal.map_sup, Ideal.map_span, hGimg]
    exact le_sup_of_le_right hT.ge
  have h3 := Ideal.comap_mono (f := Ideal.Quotient.mk I) h2
  rwa [Ideal.comap_map_of_surjective _ Ideal.Quotient.mk_surjective,
    Ideal.comap_map_of_surjective _ Ideal.Quotient.mk_surjective,
    ← RingHom.ker_eq_comap_bot, Ideal.mk_ker, sup_eq_left.mpr hIq,
    sup_eq_left.mpr (le_sup_left : I ≤ _)] at h3

/-- Weak association of a prime to a module only depends on the module up to isomorphism. -/
private theorem isWeaklyAssociatedPrime_of_linearEquiv {A : Type*} [CommRing A]
    {X Y : Type*} [AddCommGroup X] [Module A X] [AddCommGroup Y] [Module A Y]
    (e : X ≃ₗ[A] Y) {p : Ideal A} (h : IsWeaklyAssociatedPrime A X p) :
    IsWeaklyAssociatedPrime A Y p := by
  obtain ⟨x, hx⟩ := h
  refine ⟨e x, ?_⟩
  have hann : (A ∙ e x).annihilator = (A ∙ x).annihilator := by
    ext r
    simp only [Submodule.mem_annihilator_span_singleton, ← e.map_smul,
      map_eq_zero_iff _ e.injective]
  rwa [hann]

/-- Association of a prime to a module only depends on the module up to isomorphism. -/
private theorem isStrictlyAssociatedPrime_of_linearEquiv {A : Type*} [CommRing A]
    {X Y : Type*} [AddCommGroup X] [Module A X] [AddCommGroup Y] [Module A Y]
    (e : X ≃ₗ[A] Y) {p : Ideal A} (h : IsStrictlyAssociatedPrime A X p) :
    IsStrictlyAssociatedPrime A Y p := by
  obtain ⟨hp, x, hx⟩ := h
  refine ⟨hp, e x, ?_⟩
  rw [← hx]
  ext r
  simp only [Submodule.mem_colon_span_singleton, Submodule.mem_bot, ← e.map_smul,
    map_eq_zero_iff _ e.injective]

private theorem mem_of_smul_smul_eq_zero_of_colon_eq_maximalIdeal {S : Type v} [CommRing S]
    {P Q : Type*} [AddCommGroup P] [Module S P] [AddCommGroup Q] [Module S Q]
    {q : Ideal S} [q.IsPrime] [Module (Localization.AtPrime q) Q]
    [IsScalarTower S (Localization.AtPrime q) Q] (θ : P →ₗ[S] Q) {h : P}
    (hann : (⊥ : Submodule (Localization.AtPrime q) Q).colon
      (Submodule.span (Localization.AtPrime q) {θ h}) = maximalIdeal (Localization.AtPrime q))
    {v : S} (hvq : v ∉ q) {r : S} (hr0 : r • v • h = 0) : r ∈ q := by
  have hmem : algebraMap S (Localization.AtPrime q) (r * v) ∈
      maximalIdeal (Localization.AtPrime q) := by
    rw [← hann, Submodule.mem_colon_span_singleton, Submodule.mem_bot, algebraMap_smul,
      mul_smul, ← map_smul, ← map_smul, hr0, map_zero]
  rw [map_mul] at hmem
  rcases (maximalIdeal.isMaximal (Localization.AtPrime q)).isPrime.mem_or_mem hmem with h₁ | h₂
  · exact (IsLocalization.AtPrime.to_map_mem_maximal_iff _ q _).mp h₁
  · exact absurd ((IsLocalization.AtPrime.to_map_mem_maximal_iff _ q _).mp h₂) hvq

/-- If `θ h ∈ Q = P_q` has annihilator `q S_q`, then every `g ∈ q` kills a multiple `u • h` with
`u ∉ q`. -/
private theorem exists_smul_smul_eq_zero_of_colon_eq_maximalIdeal {S : Type*} [CommRing S]
    {P Q : Type*} [AddCommGroup P] [Module S P] [AddCommGroup Q] [Module S Q]
    {q : Ideal S} [q.IsPrime] [Module (Localization.AtPrime q) Q]
    [IsScalarTower S (Localization.AtPrime q) Q] (θ : P →ₗ[S] Q)
    [IsLocalizedModule q.primeCompl θ] {h : P}
    (hann : (⊥ : Submodule (Localization.AtPrime q) Q).colon
      (Submodule.span (Localization.AtPrime q) {θ h}) = maximalIdeal (Localization.AtPrime q))
    {g : S} (hg : g ∈ q) : ∃ u : q.primeCompl, (u : S) • (g • h) = 0 := by
  refine (IsLocalizedModule.eq_zero_iff q.primeCompl θ).mp ?_
  have hgB := (IsLocalization.AtPrime.to_map_mem_maximal_iff (Localization.AtPrime q) q g).mpr hg
  rw [← hann] at hgB
  have hz := Submodule.mem_colon_span_singleton.mp hgB
  rw [Submodule.mem_bot] at hz
  rwa [map_smul, ← algebraMap_smul (Localization.AtPrime q) g (θ h)]

/-- Strict association descends along a localization at a prime `q`: if `q S_q` is associated
to `P_q` and an ideal `I ≤ q` with `S / I` Noetherian kills `P`, then `q` is associated to `P`. -/
theorem isStrictlyAssociatedPrime_of_isLocalizedModule_atPrime {S : Type v} [CommRing S]
    {P Q : Type*} [AddCommGroup P] [Module S P] [AddCommGroup Q] [Module S Q]
    {q : Ideal S} [q.IsPrime] [Module (Localization.AtPrime q) Q]
    [IsScalarTower S (Localization.AtPrime q) Q] (I : Ideal S) [IsNoetherianRing (S ⧸ I)]
    (hIq : I ≤ q) (hI : ∀ a ∈ I, ∀ x : P, a • x = 0) (θ : P →ₗ[S] Q)
    [IsLocalizedModule q.primeCompl θ]
    (hQ : IsStrictlyAssociatedPrime (Localization.AtPrime q) Q (maximalIdeal _)) :
    IsStrictlyAssociatedPrime S P q := by
  obtain ⟨-, x, hx⟩ := hQ
  obtain ⟨⟨h, s⟩, hs0⟩ := IsLocalizedModule.surj q.primeCompl θ x
  have hs : (s : S) • x = θ h := hs0
  have hspan : (Localization.AtPrime q ∙ θ h) = (Localization.AtPrime q ∙ x) := by
    rw [← hs, ← algebraMap_smul (Localization.AtPrime q) (s : S) x]
    exact Submodule.span_singleton_smul_eq (IsLocalization.map_units _ s) x
  rw [← hspan] at hx
  obtain ⟨G, hGq, hqG⟩ := exists_finset_subset_le_sup_span I q hIq
  choose! u hu using fun g (hg : g ∈ G) ↦
    exists_smul_smul_eq_zero_of_colon_eq_maximalIdeal θ hx (hGq g hg)
  set v : S := ∏ g ∈ G, (u g : S) with hv
  have hvq : v ∉ q := fun hmem ↦ by
    obtain ⟨g, hg, hgq⟩ := Ideal.IsPrime.prod_mem_iff.mp hmem
    exact (u g).2 hgq
  refine ⟨inferInstance, v • h, le_antisymm (fun r hr ↦ ?_) (hqG.trans (sup_le ?_ ?_))⟩
  · exact mem_of_smul_smul_eq_zero_of_colon_eq_maximalIdeal θ hx hvq (by
      simpa only [Submodule.mem_colon_span_singleton, Submodule.mem_bot] using hr)
  · exact fun a ha ↦ Submodule.mem_colon_span_singleton.mpr ((Submodule.mem_bot _).mpr (hI a ha _))
  · rw [Ideal.span_le]
    intro g hg
    refine Submodule.mem_colon_span_singleton.mpr ?_
    rw [Submodule.mem_bot]
    obtain ⟨c, hc⟩ : (u g : S) ∣ v := by
      rw [hv]
      exact Finset.dvd_prod_of_mem _ (Finset.mem_coe.mp hg)
    rw [smul_smul, hc, show g * ((u g : S) * c) = c * ((u g : S) * g) by ring, mul_smul,
      ← smul_smul, hu g (Finset.mem_coe.mp hg), smul_zero]

section GeneralPrime

variable {R : Type u} {S : Type v} [CommRing R] [CommRing S] [IsLocalRing R] [Algebra R S]
  {N : Type w} [AddCommGroup N] [Module S N] [Module R N] [IsScalarTower R S N]
  {M : Type t} [AddCommGroup M] [Module R M]

/-- Localizing at a prime lying over the maximal ideal of a local base keeps the structure
map local. -/
private theorem isLocalHom_algebraMap_atPrime (q : Ideal S) [q.IsPrime]
    (hIq : Ideal.map (algebraMap R S) (maximalIdeal R) ≤ q) :
    IsLocalHom (algebraMap R (Localization.AtPrime q)) := by
  refine ⟨fun a ha ↦ ?_⟩
  by_contra hna
  have h1 : algebraMap R S a ∈ q :=
    hIq (Ideal.mem_map_of_mem _ ((IsLocalRing.mem_maximalIdeal a).mpr hna))
  have h2 : algebraMap R (Localization.AtPrime q) a ∈ maximalIdeal (Localization.AtPrime q) := by
    rw [IsScalarTower.algebraMap_apply R S (Localization.AtPrime q)]
    exact (IsLocalization.AtPrime.to_map_mem_maximal_iff _ q _).mpr h1
  exact (IsLocalRing.mem_maximalIdeal _).mp h2 ha

private theorem isStrictlyAssociatedPrime_quotient_of_flat_localizedModule
    [Module.FinitePresentation S N]
    [IsNoetherianRing (S ⧸ Ideal.map (algebraMap R S) (maximalIdeal R))]
    (hS : (algebraMap R S).EssentiallyOfFinitePresentation) {q : Ideal S} [q.IsPrime]
    (hIq : Ideal.map (algebraMap R S) (maximalIdeal R) ≤ q)
    (hq : IsWeaklyAssociatedPrime S (N ⊗[R] M) q)
    (hIB : Ideal.map (algebraMap R (Localization.AtPrime q)) (maximalIdeal R) =
      Ideal.map (algebraMap S (Localization.AtPrime q))
        (Ideal.map (algebraMap R S) (maximalIdeal R)))
    [IsLocalHom (algebraMap R (Localization.AtPrime q))]
    [Module.Flat R (LocalizedModule q.primeCompl N)] :
    IsStrictlyAssociatedPrime S
      (N ⧸ (Ideal.map (algebraMap R S) (maximalIdeal R) • (⊤ : Submodule S N))) q := by
  classical
  have : IsNoetherianRing (Localization.AtPrime q ⧸
      Ideal.map (algebraMap R (Localization.AtPrime q)) (maximalIdeal R)) := by
    rw [hIB]
    exact IsLocalization.isNoetherianRing
      (Algebra.algebraMapSubmonoid (S ⧸ Ideal.map (algebraMap R S) (maximalIdeal R))
        q.primeCompl) _ inferInstance
  have hRB : (algebraMap R (Localization.AtPrime q)).EssentiallyOfFinitePresentation := by
    rw [IsScalarTower.algebraMap_eq R S (Localization.AtPrime q)]
    exact RingHom.EssentiallyOfFinitePresentation.comp hS
      (RingHom.EssentiallyOfFinitePresentation.of_isLocalization (C := S) q.primeCompl)
  have hqB : IsWeaklyAssociatedPrime (Localization.AtPrime q)
      (LocalizedModule q.primeCompl N ⊗[R] M)
      (maximalIdeal (Localization.AtPrime q)) :=
    isWeaklyAssociatedPrime_of_linearEquiv
      ((IsLocalizedModule.linearEquiv q.primeCompl
        (LocalizedModule.mkLinearMap q.primeCompl (N ⊗[R] M))
        (TensorProduct.AlgebraTensorModule.rTensor R M
          (LocalizedModule.mkLinearMap q.primeCompl N))).extendScalarsOfIsLocalization
            q.primeCompl (Localization.AtPrime q))
      ((isWeaklyAssociatedPrime_iff_localization (M := N ⊗[R] M) q).mp hq)
  have hB' :=
    isStrictlyAssociatedPrime_maximalIdeal_quotient_of_isWeaklyAssociatedPrime_tensorProduct
    (R := R) (S := Localization.AtPrime q) (N := LocalizedModule q.primeCompl N) (M := M)
    hRB hqB
  obtain ⟨θ, hθ⟩ := exists_isLocalizedModule_quot (N := N) q.primeCompl
    (Ideal.map (algebraMap R S) (maximalIdeal R))
  exact isStrictlyAssociatedPrime_of_isLocalizedModule_atPrime
    (Ideal.map (algebraMap R S) (maximalIdeal R)) hIq (fun _ ha ↦ smul_eq_zero_of_mem_ideal ha)
    θ (isStrictlyAssociatedPrime_of_linearEquiv (Submodule.quotEquivOfEq _ _ (by rw [hIB])) hB')

/-- Let `R` be a local ring with maximal ideal `𝔪`, let `R → S` be essentially of finite
presentation with `S ⧸ 𝔪S` Noetherian, `N` a finitely presented `S`-module flat over `R`, and `M` an
`R`-module. Then a prime of `S` containing `𝔪S` that is weakly associated to `N ⊗[R] M` is the
annihilator of an element of `N ⧸ 𝔪N`. -/
theorem isStrictlyAssociatedPrime_quotient_of_isWeaklyAssociatedPrime_tensorProduct
    [Module.FinitePresentation S N] [Module.Flat R N]
    [IsNoetherianRing (S ⧸ Ideal.map (algebraMap R S) (maximalIdeal R))]
    (hS : (algebraMap R S).EssentiallyOfFinitePresentation)
    {q : Ideal S} [q.IsPrime]
    (hIq : Ideal.map (algebraMap R S) (maximalIdeal R) ≤ q)
    (hq : IsWeaklyAssociatedPrime S (N ⊗[R] M) q) :
    IsStrictlyAssociatedPrime S
      (N ⧸ (Ideal.map (algebraMap R S) (maximalIdeal R) • (⊤ : Submodule S N))) q := by
  classical
  have hIB : Ideal.map (algebraMap R (Localization.AtPrime q)) (maximalIdeal R) =
      Ideal.map (algebraMap S (Localization.AtPrime q))
        (Ideal.map (algebraMap R S) (maximalIdeal R)) := by
    rw [Ideal.map_map, ← IsScalarTower.algebraMap_eq]
  have : IsLocalHom (algebraMap R (Localization.AtPrime q)) :=
    isLocalHom_algebraMap_atPrime q hIq
  have : Module.Flat R (LocalizedModule q.primeCompl N) :=
    Module.Flat.of_isLocalizedModule_tower q.primeCompl
      (LocalizedModule.mkLinearMap q.primeCompl N)
  exact isStrictlyAssociatedPrime_quotient_of_flat_localizedModule hS
    hIq hq hIB

end GeneralPrime

section Finiteness

/-- The closed fibre ring of a finite type algebra over a local ring is Noetherian:  it is of
finite type over the residue field. -/
private theorem isNoetherianRing_quotient_map_maximalIdeal
    {A : Type*} [CommRing A] [IsLocalRing A] {B : Type*} [CommRing B] [Algebra A B]
    [Algebra.FiniteType A B] :
    IsNoetherianRing (B ⧸ Ideal.map (algebraMap A B) (maximalIdeal A)) := by
  set I : Ideal B := Ideal.map (algebraMap A B) (maximalIdeal A)
  have hker : ∀ a ∈ maximalIdeal A, algebraMap A (B ⧸ I) a = 0 := by
    intro a ha
    change Ideal.Quotient.mk I (algebraMap A B a) = 0
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_map_of_mem _ ha)
  have : Algebra.FiniteType A (B ⧸ I) :=
    Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ A I) Ideal.Quotient.mk_surjective
  let : Algebra (ResidueField A) (B ⧸ I) :=
    (Ideal.Quotient.lift (maximalIdeal A) (algebraMap A (B ⧸ I)) hker).toAlgebra
  have : IsScalarTower A (ResidueField A) (B ⧸ I) :=
    IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have : Algebra.FiniteType (ResidueField A) (B ⧸ I) :=
    Algebra.FiniteType.of_restrictScalars_finiteType A (ResidueField A) (B ⧸ I)
  exact Algebra.FiniteType.isNoetherianRing (ResidueField A) (B ⧸ I)

/-- Strict association passes to the quotient by an ideal contained in the prime, for a module
on which that ideal acts through the quotient. -/
private theorem isStrictlyAssociatedPrime_quotient_ring {B : Type*} [CommRing B]
    {F : Type*} [AddCommGroup F] [Module B F] {I : Ideal B}
    [Module (B ⧸ I) F] [IsScalarTower B (B ⧸ I) F]
    {J : Ideal B} (hIJ : I ≤ J) (h : IsStrictlyAssociatedPrime B F J) :
    IsStrictlyAssociatedPrime (B ⧸ I) F (Ideal.map (Ideal.Quotient.mk I) J) := by
  obtain ⟨hJ, y, hy⟩ := h
  refine ⟨Ideal.isPrime_map_quotientMk_of_isPrime hIJ, y, ?_⟩
  ext b
  obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective b
  rw [Submodule.mem_colon_span_singleton, Submodule.mem_bot, ← Ideal.mem_comap,
    Ideal.comap_map_mk hIJ, ← Ideal.Quotient.algebraMap_eq, IsScalarTower.algebraMap_smul]
  simpa only [Submodule.mem_colon_span_singleton, Submodule.mem_bot] using SetLike.ext_iff.mp hy s

/-- Let `A` be a local ring with maximal ideal `𝔪`, `B` an `A`-algebra of finite type and
essentially of finite presentation, and `N` a finitely presented `B`-module flat over `A`. Then only
finitely many primes of `B` that contain `𝔪B` are weakly associated to `N`. -/
theorem finite_isWeaklyAssociatedPrime_map_maximalIdeal_le
    {A : Type u} [CommRing A] [IsLocalRing A] {B : Type v} [CommRing B] [Algebra A B]
    [Algebra.FiniteType A B] (hAB : (algebraMap A B).EssentiallyOfFinitePresentation)
    {N : Type w} [AddCommGroup N] [Module B N] [Module A N] [IsScalarTower A B N]
    [Module.FinitePresentation B N] [Module.Flat A N] :
    {J : Ideal B | IsWeaklyAssociatedPrime B N J ∧
      Ideal.map (algebraMap A B) (maximalIdeal A) ≤ J}.Finite := by
  classical
  set I : Ideal B := Ideal.map (algebraMap A B) (maximalIdeal A)
  have : IsNoetherianRing (B ⧸ I) := isNoetherianRing_quotient_map_maximalIdeal
  have hfin : (associatedPrimes (B ⧸ I) (N ⧸ (I • (⊤ : Submodule B N)))).Finite :=
    associatedPrimes.finite _ _
  refine Set.Finite.of_finite_image (f := fun J : Ideal B ↦ Ideal.map (Ideal.Quotient.mk I) J)
    (hfin.subset ?_) ?_
  · rintro K ⟨J, ⟨hJw, hJI⟩, rfl⟩
    have hJp : J.IsPrime := hJw.isPrime B N
    have hwt : IsWeaklyAssociatedPrime B (N ⊗[A] A) J :=
      isWeaklyAssociatedPrime_of_linearEquiv
        (TensorProduct.AlgebraTensorModule.rid A B N).symm hJw
    have hass : IsStrictlyAssociatedPrime B (N ⧸ (I • (⊤ : Submodule B N))) J :=
      isStrictlyAssociatedPrime_quotient_of_isWeaklyAssociatedPrime_tensorProduct hAB hJI hwt
    exact IsStrictlyAssociatedPrime.isAssociatedPrime
      (isStrictlyAssociatedPrime_quotient_ring hJI hass)
  · intro J₁ h₁ J₂ h₂ heq
    have h := congrArg (Ideal.comap (Ideal.Quotient.mk I)) heq
    rwa [Ideal.comap_map_mk h₁.2, Ideal.comap_map_mk h₂.2] at h

section Localized

variable {R : Type u} [CommRing R] {S : Type v} [CommRing S] [Algebra R S]
  {N : Type w} [AddCommGroup N] [Module S N] [Module R N] [IsScalarTower R S N]

/-- Let `S` be of finite presentation over `R`, and `S_𝔭` its localization at the image of `R ∖ 𝔭`.
Then `S_𝔭` is of finite type and essentially of finite presentation over `R_𝔭`. -/
private theorem finiteType_and_essentiallyOfFinitePresentation_localization
    [Algebra.FinitePresentation R S] (p : Ideal R) [p.IsPrime] :
    Algebra.FiniteType (Localization.AtPrime p)
        (Localization (Algebra.algebraMapSubmonoid S p.primeCompl)) ∧
      RingHom.EssentiallyOfFinitePresentation (algebraMap (Localization.AtPrime p)
        (Localization (Algebra.algebraMapSubmonoid S p.primeCompl))) := by
  set A := Localization.AtPrime p
  set Sig := Algebra.algebraMapSubmonoid S p.primeCompl
  set B := Localization Sig
  let C := A ⊗[R] S
  let : Algebra S C := Algebra.TensorProduct.rightAlgebra
  have : IsLocalization Sig C := IsLocalization.tensorRight A p.primeCompl
  let φ : C →ₐ[A] B := Algebra.TensorProduct.lift (Algebra.ofId A B)
    (IsScalarTower.toAlgHom R S B) fun _ _ ↦ Commute.all _ _
  let : Algebra C B := φ.toRingHom.toAlgebra
  have : IsScalarTower S C B := IsScalarTower.of_algebraMap_eq fun s ↦ by
    change _ = φ (1 ⊗ₜ s)
    rw [Algebra.TensorProduct.lift_tmul]
    simp
  have : IsScalarTower A C B := IsScalarTower.of_algebraMap_eq fun r ↦ (φ.commutes r).symm
  have hloc := IsLocalization.isLocalization_of_submonoid_le C B Sig Sig le_rfl
  have hunit : Submonoid.map (algebraMap S C) Sig ≤ IsUnit.submonoid C := by
    rintro _ ⟨s, hs, rfl⟩
    exact IsLocalization.map_units C ⟨s, hs⟩
  let e : C ≃ₐ[C] B := IsLocalization.atUnits C _ hunit
  have : Algebra.FinitePresentation A C := Algebra.FinitePresentation.baseChange A
  exact ⟨Algebra.FiniteType.of_surjective (e.restrictScalars A).toAlgHom e.surjective,
    RingHom.EssentiallyOfFinitePresentation.of_isLocalization (C := C)
      (Submonoid.map (algebraMap S C) Sig)⟩

/-- A prime of `S` weakly associated to `N` and disjoint from `Σ` extends to a prime of `S_Σ`
weakly associated to `N_Σ` ([Stacks, Tag 05C9]). -/
theorem isWeaklyAssociatedPrime_map_localization_of_disjoint (Sig : Submonoid S) {q : Ideal S}
    (hq : IsWeaklyAssociatedPrime S N q) (hdisj : Disjoint (Sig : Set S) (q : Set S)) :
    IsWeaklyAssociatedPrime (Localization Sig) (LocalizedModule Sig N)
      (Ideal.map (algebraMap S (Localization Sig)) q) := by
  have hqp : q.IsPrime := hq.isPrime S N
  have hrange : (⟨q, hqp⟩ : PrimeSpectrum S) ∈ Set.range (localizationComap Sig) := by
    rw [PrimeSpectrum.localization_comap_range (Localization Sig) Sig]
    exact hdisj
  obtain ⟨P, hP, hPeq⟩ : (⟨q, hqp⟩ : PrimeSpectrum S) ∈
      localizationComap Sig '' weakAss (Localization Sig) (LocalizedModule Sig N) := by
    rw [← weakAss_localizedModule_eq_image Sig,
      ← weakAss_inter_image_eq_weakAss_localizedModule Sig]
    exact ⟨hq, hrange⟩
  have hPq : P.asIdeal.comap (algebraMap S (Localization Sig)) = q :=
    congrArg PrimeSpectrum.asIdeal hPeq
  have hmapP : Ideal.map (algebraMap S (Localization Sig)) q = P.asIdeal := by
    rw [← hPq]
    exact IsLocalization.map_under Sig (Localization Sig) P.asIdeal
  rwa [hmapP]

/-- A prime `q` over `𝔭` is disjoint from the image of `R ∖ 𝔭`. -/
private theorem disjoint_algebraMapSubmonoid_primeCompl {p : Ideal R} [p.IsPrime] {q : Ideal S}
    (hq : q.comap (algebraMap R S) = p) :
    Disjoint (Algebra.algebraMapSubmonoid S p.primeCompl : Set S) (q : Set S) := by
  rw [Set.disjoint_left]
  rintro _ ⟨r, hr, rfl⟩ hx
  exact hr (hq ▸ Ideal.mem_comap.mpr hx)

/-- If `q` lies over `𝔭`, then `q S_𝔭` contains `𝔭 S_𝔭`. -/
private theorem map_maximalIdeal_le_map {p : Ideal R} [p.IsPrime] {q : Ideal S}
    (hq : q.comap (algebraMap R S) = p) :
    (maximalIdeal (Localization.AtPrime p)).map (algebraMap (Localization.AtPrime p)
        (Localization (Algebra.algebraMapSubmonoid S p.primeCompl))) ≤
      q.map (algebraMap S (Localization (Algebra.algebraMapSubmonoid S p.primeCompl))) := by
  rw [← Localization.AtPrime.map_eq_maximalIdeal, Ideal.map_map, ← IsScalarTower.algebraMap_eq,
    IsScalarTower.algebraMap_eq R S, ← Ideal.map_map]
  exact Ideal.map_mono (Ideal.map_le_iff_le_comap.mpr hq.ge)

omit [Module R N] [IsScalarTower R S N] in
/-- Let `S_𝔭` be of finite type and essentially of finite presentation over `R_𝔭`, and `N_𝔭` flat
over `R_𝔭`. Then only finitely many primes of `S` that are weakly associated to `N` lie over `𝔭`. -/
private theorem finite_isWeaklyAssociatedPrime_comap_eq_of_flat_localizedModule
    [Module.FinitePresentation S N] (p : Ideal R) [p.IsPrime]
    [Algebra.FiniteType (Localization.AtPrime p)
      (Localization (Algebra.algebraMapSubmonoid S p.primeCompl))]
    (hefp : (algebraMap (Localization.AtPrime p) (Localization
      (Algebra.algebraMapSubmonoid S p.primeCompl))).EssentiallyOfFinitePresentation)
    [Module (Localization.AtPrime p)
      (LocalizedModule (Algebra.algebraMapSubmonoid S p.primeCompl) N)]
    [IsScalarTower (Localization.AtPrime p)
      (Localization (Algebra.algebraMapSubmonoid S p.primeCompl))
      (LocalizedModule (Algebra.algebraMapSubmonoid S p.primeCompl) N)]
    [Module.Flat (Localization.AtPrime p)
      (LocalizedModule (Algebra.algebraMapSubmonoid S p.primeCompl) N)] :
    {q : Ideal S | IsWeaklyAssociatedPrime S N q ∧ q.comap (algebraMap R S) = p}.Finite := by
  refine Set.Finite.of_finite_image (f := Ideal.map (algebraMap S (Localization
    (Algebra.algebraMapSubmonoid S p.primeCompl))))
    ((finite_isWeaklyAssociatedPrime_map_maximalIdeal_le
      (N := LocalizedModule (Algebra.algebraMapSubmonoid S p.primeCompl) N) hefp).subset ?_) ?_
  · rintro _ ⟨q, ⟨hq, hqp⟩, rfl⟩
    exact ⟨isWeaklyAssociatedPrime_map_localization_of_disjoint _ hq
      (disjoint_algebraMapSubmonoid_primeCompl hqp), map_maximalIdeal_le_map hqp⟩
  · intro q₁ h₁ q₂ h₂ heq
    rw [← IsLocalization.under_map_of_isPrime_disjoint _ (Localization
        (Algebra.algebraMapSubmonoid S p.primeCompl)) (h₁.1.isPrime S N)
        (disjoint_algebraMapSubmonoid_primeCompl h₁.2),
      ← IsLocalization.under_map_of_isPrime_disjoint _ (Localization
        (Algebra.algebraMapSubmonoid S p.primeCompl)) (h₂.1.isPrime S N)
        (disjoint_algebraMapSubmonoid_primeCompl h₂.2)]
    exact congrArg (Ideal.comap _) heq

/-- Only finitely many primes of `S` that are weakly associated to `N` lie over a given prime of
`R`. -/
private theorem finite_isWeaklyAssociatedPrime_comap_eq
    [Algebra.FinitePresentation R S] [Module.FinitePresentation S N] [Module.Flat R N]
    (p : Ideal R) [p.IsPrime] :
    {q : Ideal S | IsWeaklyAssociatedPrime S N q ∧ q.comap (algebraMap R S) = p}.Finite := by
  classical
  obtain ⟨hft, hefp⟩ := finiteType_and_essentiallyOfFinitePresentation_localization (S := S) p
  set Sig := Algebra.algebraMapSubmonoid S p.primeCompl
  let : Module (Localization.AtPrime p) (LocalizedModule Sig N) :=
    Module.compHom _ (algebraMap (Localization.AtPrime p) (Localization Sig))
  have : IsScalarTower (Localization.AtPrime p) (Localization Sig) (LocalizedModule Sig N) :=
    IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl
  have : IsScalarTower R (Localization.AtPrime p) (LocalizedModule Sig N) :=
    IsScalarTower.of_algebraMap_smul fun r x ↦ by
      change (algebraMap (Localization.AtPrime p) (Localization Sig)
        (algebraMap R (Localization.AtPrime p) r)) • x = r • x
      rw [← IsScalarTower.algebraMap_apply R (Localization.AtPrime p) (Localization Sig),
        IsScalarTower.algebraMap_apply R S (Localization Sig),
        IsScalarTower.algebraMap_smul, algebraMap_smul]
  have : Module.Flat R (LocalizedModule Sig N) :=
    Module.Flat.of_isLocalizedModule_tower Sig (LocalizedModule.mkLinearMap Sig N)
  have : Module.Flat (Localization.AtPrime p) (LocalizedModule Sig N) :=
    (Module.flat_iff_of_isLocalization (Localization.AtPrime p) p.primeCompl
      (LocalizedModule Sig N)).mpr ‹_›
  exact finite_isWeaklyAssociatedPrime_comap_eq_of_flat_localizedModule p hefp

/-- Let `S` be an `R`-algebra of finite presentation and `N` a finitely presented `S`-module flat
over `R`. If `R` has finitely many weakly associated primes, then so has `N`. -/
theorem finite_weaklyAssociatedPrimes_of_flat_of_finitePresentation
    [Algebra.FinitePresentation R S] [Module.FinitePresentation S N] [Module.Flat R N]
    (hR : (weaklyAssociatedPrimes R R).Finite) : (weaklyAssociatedPrimes S N).Finite := by
  have hcover : weaklyAssociatedPrimes S N ⊆
      ⋃ p ∈ weaklyAssociatedPrimes R R,
        {q : Ideal S | IsWeaklyAssociatedPrime S N q ∧ q.comap (algebraMap R S) = p} := by
    intro q hq
    have hcon : IsWeaklyAssociatedPrime R R (q.comap (algebraMap R S)) :=
      isWeaklyAssociatedPrime_comap_tensorProduct (N := N) (M := R) hR
        (isWeaklyAssociatedPrime_of_linearEquiv
          (TensorProduct.AlgebraTensorModule.rid R S N).symm hq)
    exact Set.mem_biUnion hcon ⟨hq, rfl⟩
  refine (hR.biUnion fun p hp ↦ ?_).subset hcover
  have : p.IsPrime := hp.isPrime R R
  exact finite_isWeaklyAssociatedPrime_comap_eq (N := N) p

end Localized

end Finiteness

end DCAG.WeaklyAssociatedPrimes
