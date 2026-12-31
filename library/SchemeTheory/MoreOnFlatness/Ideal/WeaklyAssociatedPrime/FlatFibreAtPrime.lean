/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/Ideal/WeaklyAssociatedPrime/FlatFibreAtPrime.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs.
-/
module

public import Mathlib.Order.CompletePartialOrder
public import Preliminaries.CommutativeAlgebra.Ideal.SymbolicPower
public import Preliminaries.CommutativeAlgebra.Ideal.WeaklyAssociatedPrime.FlatFibre
public import Preliminaries.CommutativeAlgebra.Ideal.WeaklyAssociatedPrime.LinearEquiv
public import SchemeTheory.MoreOnFlatness.EssentialFinitePresentation

/-!
# Weakly associated primes of a flat tensor product and the fibre

Let `R → S` be of finite presentation, `N` an `S`-module of finite presentation, flat over
`R`, and `M` an `R`-module.  Let `q` be a prime ideal of `S` over the prime ideal `p` of `R`, and
`S_p` the localization of `S` at the image of the complement of `p`.

## Main definitions

* `DCAG.WeaklyAssociatedPrimes.fibreIdeal`: the ideal `p S_p`.
* `DCAG.WeaklyAssociatedPrimes.fibreAlgEquiv`: the fibre ring is `S_p / p S_p`.
* `DCAG.WeaklyAssociatedPrimes.fibreQuotLinearEquiv`: the fibre of `N` is `N_p / p N_p`.

## Main results

* `isAssociatedPrimeStacks_fibre_of_isWeaklyAssociatedPrime_tensorProduct`:
  if `q` is weakly associated to `N ⊗[R] M`, then the prime ideal of the fibre ring given by `q` is
  associated to the fibre of `N`.
* `DCAG.WeaklyAssociatedPrimes.essentiallyOfFinitePresentation_localization`: the map `R_p → S_p` is
  essentially of finite presentation.

## References

* [Stacks Project, Tag 00LA](https://stacks.math.columbia.edu/tag/00LA)
* [Stacks Project, Tag 0547](https://stacks.math.columbia.edu/tag/0547)
* [Stacks Project, Tag 05C9](https://stacks.math.columbia.edu/tag/05C9)
* [Stacks Project, Tag 05IG](https://stacks.math.columbia.edu/tag/05IG)
-/

@[expose] public section

open TensorProduct

universe u v w t

namespace DCAG.WeaklyAssociatedPrimes

open IsLocalRing

attribute [local instance] Algebra.TensorProduct.rightAlgebra

section Transport

variable {A : Type*} [CommRing A] {B : Type*} [CommRing B]
  {X : Type*} [AddCommGroup X] [Module A X] {Y : Type*} [AddCommGroup Y] [Module B Y]

/-- Semilinear isomorphisms carry associated primes to associated primes. -/
theorem isAssociatedPrimeStacks_of_semilinearEquiv (e : A ≃+* B) (φ : X ≃+ Y)
    (hφ : ∀ (a : A) (x : X), φ (a • x) = e a • φ x) {J : Ideal A}
    (h : IsStrictlyAssociatedPrime A X J) : IsStrictlyAssociatedPrime B Y (J.map e) := by
  obtain ⟨hJ, x, hx⟩ := h
  refine ⟨Ideal.map_isPrime_of_equiv e, φ x, ?_⟩
  rw [← hx]
  ext b
  simp only [Submodule.mem_colon_span_singleton, Submodule.mem_bot, Ideal.mem_map_iff_of_surjective
    _ e.surjective]
  constructor
  · intro hb
    refine ⟨e.symm b, φ.injective ?_, by simp⟩
    rw [hφ, map_zero, e.apply_symm_apply, hb]
  · rintro ⟨a, ha, rfl⟩
    rw [← hφ, ha, map_zero]

/-- Isomorphic modules have the same associated primes. -/
theorem isAssociatedPrimeStacks_of_linearEquiv {X Y : Type*} [AddCommGroup X] [Module A X]
    [AddCommGroup Y] [Module A Y] (e : X ≃ₗ[A] Y) {J : Ideal A}
    (h : IsStrictlyAssociatedPrime A X J) : IsStrictlyAssociatedPrime A Y J := by
  have := isAssociatedPrimeStacks_of_semilinearEquiv (RingEquiv.refl A) e.toAddEquiv
    (fun a x => e.map_smul a x) h
  rwa [show J.map (RingEquiv.refl A) = J from Ideal.map_id J] at this

/-- Let `X` be a module over `A ⧸ I`.  An associated prime of `X` over `A` that contains `I` gives
an associated prime over `A ⧸ I`. -/
theorem isAssociatedPrimeStacks_quotient (I : Ideal A) {J : Ideal A} (hIJ : I ≤ J)
    (h : IsStrictlyAssociatedPrime A X J) [Module (A ⧸ I) X] [IsScalarTower A (A ⧸ I) X] :
    IsStrictlyAssociatedPrime (A ⧸ I) X (J.map (Ideal.Quotient.mk I)) := by
  obtain ⟨hJ, x, hx⟩ := h
  refine ⟨Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective
    (by rwa [Ideal.mk_ker]), x, ?_⟩
  ext b
  obtain ⟨c, rfl⟩ := Ideal.Quotient.mk_surjective b
  rw [Submodule.mem_colon_span_singleton, Submodule.mem_bot, Ideal.mem_quotient_iff_mem hIJ,
    ← hx, Submodule.mem_colon_span_singleton, Submodule.mem_bot,
    ← Ideal.Quotient.algebraMap_eq, IsScalarTower.algebraMap_smul]

end Transport

/-- Let the prime ideal `q` be weakly associated to `X` and not meet `T`.  Then the extension of `q`
to the localization at `T` is weakly associated to the localization of `X`. -/
theorem isWeaklyAssociatedPrime_map_localization {S : Type v} [CommRing S]
    {X : Type*} [AddCommGroup X] [Module S X] (T : Submonoid S) {q : Ideal S} [q.IsPrime]
    (hd : Disjoint (T : Set S) (q : Set S)) (h : IsWeaklyAssociatedPrime S X q) :
    IsWeaklyAssociatedPrime (Localization T) (LocalizedModule T X)
      (q.map (algebraMap S (Localization T))) := by
  set P : PrimeSpectrum S := ⟨q, inferInstance⟩ with hP
  have hq : P ∈ weakAss S X := h
  have hrange : P ∈ Set.range (localizationComap T) := by
    rwa [PrimeSpectrum.localization_comap_range (Localization T) T]
  have h2 : P ∈ weakAss S (LocalizedModule T X) :=
    (weakAss_inter_image_eq_weakAss_localizedModule T).subset ⟨hq, hrange⟩
  rw [weakAss_localizedModule_eq_image T] at h2
  obtain ⟨Q, hQ, hQe⟩ := h2
  have hmap : q.map (algebraMap S (Localization T)) = Q.asIdeal := by
    rw [show q = (localizationComap T Q).asIdeal from congrArg PrimeSpectrum.asIdeal hQe.symm]
    exact IsLocalization.map_under T _ Q.asIdeal
  rw [hmap]
  exact hQ

section AtPrime

variable {R : Type u} [CommRing R] {S : Type v} [CommRing S] [Algebra R S]
  {N : Type w} [AddCommGroup N] [Module S N] [Module R N] [IsScalarTower R S N]
  {M : Type t} [AddCommGroup M] [Module R M]

variable (S) in
/-- The image in `S` of the complement of the prime ideal `p` of `R`. -/
abbrev primeComplImage (p : Ideal R) [p.IsPrime] : Submonoid S :=
  Algebra.algebraMapSubmonoid S p.primeCompl

variable (p : Ideal R) [p.IsPrime]

/-- The `R_p`-module structure of `N_p`, by restriction of scalars from `S_p`. -/
noncomputable local instance moduleLocalizationLocalizedModule :
    Module (Localization p.primeCompl) (LocalizedModule (primeComplImage S p) N) :=
  Module.compHom _ (algebraMap (Localization p.primeCompl)
    (Localization (primeComplImage S p)))

/-- The scalar actions of `R_p` and `S_p` on `N_p` are compatible. -/
local instance isScalarTowerLocalizationLocalizedModule :
    IsScalarTower (Localization p.primeCompl) (Localization (primeComplImage S p))
      (LocalizedModule (primeComplImage S p) N) :=
  IsScalarTower.of_algebraMap_smul fun _ _ => rfl

/-- The scalar actions of `R` and `R_p` on `N_p` are compatible. -/
local instance isScalarTowerBaseLocalizationLocalizedModule :
    IsScalarTower R (Localization p.primeCompl) (LocalizedModule (primeComplImage S p) N) :=
  IsScalarTower.of_algebraMap_smul fun r x => by
    change (algebraMap (Localization p.primeCompl) (Localization (primeComplImage S p)))
      (algebraMap R (Localization p.primeCompl) r) • x = r • x
    rw [← IsScalarTower.algebraMap_apply, IsScalarTower.algebraMap_apply R S _,
      algebraMap_smul, algebraMap_smul]

/-- If `N` is flat over `R`, then `N_p` is flat over `R_p`. -/
local instance flatLocalizationLocalizedModule [Module.Flat R N] :
    Module.Flat (Localization p.primeCompl) (LocalizedModule (primeComplImage S p) N) := by
  have h : Module.Flat R (LocalizedModule (primeComplImage S p) N) :=
    Module.Flat.of_isLocalizedModule_tower (primeComplImage S p)
      (LocalizedModule.mkLinearMap (primeComplImage S p) N)
  exact (Module.flat_iff_of_isLocalization (Localization p.primeCompl) p.primeCompl _).mpr h

variable (N M) in
/-- The isomorphism `N_p ⊗[R_p] M_p ≃ N_p ⊗[R] M`. -/
noncomputable def cancelBaseChangeLocalization :
    (LocalizedModule (primeComplImage S p) N) ⊗[Localization p.primeCompl]
        (Localization p.primeCompl ⊗[R] M) ≃ₗ[Localization (primeComplImage S p)]
      (LocalizedModule (primeComplImage S p) N) ⊗[R] M :=
  TensorProduct.AlgebraTensorModule.cancelBaseChange R (Localization p.primeCompl)
    (Localization (primeComplImage S p)) (LocalizedModule (primeComplImage S p) N) M

/-- If `S` is of finite presentation over `R`, then the closed fibre of `R_p → S_p` is Noetherian.
-/
local instance isNoetherianRing_quotient_maximalIdeal_localization
    [Algebra.FinitePresentation R S] :
    IsNoetherianRing (Localization (primeComplImage S p) ⧸
      Ideal.map (algebraMap (Localization p.primeCompl) (Localization (primeComplImage S p)))
        (maximalIdeal (Localization p.primeCompl))) := by
  have : Algebra.FinitePresentation p.ResidueField (p.Fiber S) :=
    Algebra.FinitePresentation.baseChange _
  have : IsNoetherianRing (p.Fiber S) :=
    Algebra.FiniteType.isNoetherianRing p.ResidueField (p.Fiber S)
  exact isNoetherianRing_of_ringEquiv _ (Ideal.Fiber.algEquivQuotient p).toRingEquiv

/-- If `S` is of finite presentation over `R`, then `R_p → S_p` is essentially of finite
presentation. -/
theorem essentiallyOfFinitePresentation_localization [Algebra.FinitePresentation R S] :
    (algebraMap (Localization p.primeCompl)
      (Localization (primeComplImage S p))).EssentiallyOfFinitePresentation := by
  have : IsLocalization (primeComplImage S p) (Localization p.primeCompl ⊗[R] S) :=
    IsLocalization.tensorRight _ p.primeCompl
  let φ : Localization p.primeCompl ⊗[R] S →ₐ[Localization p.primeCompl]
      Localization (primeComplImage S p) :=
    Algebra.TensorProduct.lift (Algebra.ofId _ _)
      (IsScalarTower.toAlgHom R S (Localization (primeComplImage S p)))
      fun _ _ => Commute.all _ _
  let _ : Algebra (Localization p.primeCompl ⊗[R] S) (Localization (primeComplImage S p)) :=
    φ.toRingHom.toAlgebra
  have htow : IsScalarTower S (Localization p.primeCompl ⊗[R] S)
      (Localization (primeComplImage S p)) :=
    IsScalarTower.of_algebraMap_eq fun s => by
      change _ = φ (1 ⊗ₜ s)
      simp [φ]
  have : IsScalarTower (Localization p.primeCompl) (Localization p.primeCompl ⊗[R] S)
      (Localization (primeComplImage S p)) :=
    IsScalarTower.of_algebraMap_eq fun r => (φ.commutes r).symm
  have : Algebra.FinitePresentation (Localization p.primeCompl)
      (Localization p.primeCompl ⊗[R] S) := Algebra.FinitePresentation.baseChange _
  have := IsLocalization.isLocalization_of_submonoid_le (Localization p.primeCompl ⊗[R] S)
    (Localization (primeComplImage S p)) (primeComplImage S p) (primeComplImage S p) le_rfl
  exact RingHom.EssentiallyOfFinitePresentation.of_isLocalization
    (C := Localization p.primeCompl ⊗[R] S)
    ((primeComplImage S p).map (algebraMap S (Localization p.primeCompl ⊗[R] S)))

variable (S) in
/-- The ideal `p S_p` of `S_p`. -/
noncomputable def fibreIdeal (p : Ideal R) [p.IsPrime] :
    Ideal (Localization (primeComplImage S p)) :=
  Ideal.map (algebraMap (Localization p.primeCompl) (Localization (primeComplImage S p)))
    (maximalIdeal (Localization p.primeCompl))

/-- If `q` lies over `p`, then `p S_p ≤ q S_p`. -/
theorem fibreIdeal_le_map (q : Ideal S) [q.IsPrime] [q.LiesOver p] :
    fibreIdeal S p ≤ q.map (algebraMap S (Localization (primeComplImage S p))) := by
  rw [fibreIdeal, ← IsLocalization.AtPrime.map_eq_maximalIdeal p (Localization p.primeCompl),
    Ideal.map_map, ← IsScalarTower.algebraMap_eq, IsScalarTower.algebraMap_eq R S
      (Localization (primeComplImage S p)), ← Ideal.map_map]
  exact Ideal.map_mono (Ideal.map_le_iff_le_comap.mpr (q.over_def p).le)

/-- Let `N` be flat over `R`.  If `q` over `p` is weakly associated to `N ⊗[R] M`, then `q S_p` is
associated to `N_p / p N_p`. -/
theorem isAssociatedPrimeStacks_fibreIdeal_of_isWeaklyAssociatedPrime_tensorProduct
    [Algebra.FinitePresentation R S] [Module.FinitePresentation S N] [Module.Flat R N]
    {q : Ideal S} [q.IsPrime] [q.LiesOver p]
    (hq : IsWeaklyAssociatedPrime S (N ⊗[R] M) q) :
    IsStrictlyAssociatedPrime (Localization (primeComplImage S p))
      (LocalizedModule (primeComplImage S p) N ⧸
        (fibreIdeal S p • (⊤ : Submodule (Localization (primeComplImage S p))
          (LocalizedModule (primeComplImage S p) N))))
      (q.map (algebraMap S (Localization (primeComplImage S p)))) := by
  have hdisj : Disjoint ((primeComplImage S p : Submonoid S) : Set S) (q : Set S) :=
    Ideal.disjoint_primeCompl_of_liesOver q p
  have hprime : (q.map (algebraMap S (Localization (primeComplImage S p)))).IsPrime :=
    IsLocalization.AtPrime.isPrime_map_of_liesOver S p
      (Localization (primeComplImage S p)) q
  have hle := fibreIdeal_le_map p q
  have e1 : LocalizedModule (primeComplImage S p) (N ⊗[R] M)
      ≃ₗ[Localization (primeComplImage S p)]
      (LocalizedModule (primeComplImage S p) N) ⊗[R] M :=
    (IsLocalizedModule.linearEquiv (primeComplImage S p)
      (LocalizedModule.mkLinearMap (primeComplImage S p) (N ⊗[R] M))
      (TensorProduct.AlgebraTensorModule.rTensor R M
        (LocalizedModule.mkLinearMap (primeComplImage S p) N))).extendScalarsOfIsLocalization
          (primeComplImage S p) (Localization (primeComplImage S p))
  have h2 : IsWeaklyAssociatedPrime (Localization (primeComplImage S p))
      ((LocalizedModule (primeComplImage S p) N) ⊗[Localization p.primeCompl]
        (Localization p.primeCompl ⊗[R] M))
      (q.map (algebraMap S (Localization (primeComplImage S p)))) :=
    (LinearEquiv.isWeaklyAssociatedPrime_iff
      (e1.trans (cancelBaseChangeLocalization N M p).symm) _).mp
        (isWeaklyAssociatedPrime_map_localization _ hdisj hq)
  exact isStrictlyAssociatedPrime_quotient_of_isWeaklyAssociatedPrime_tensorProduct
    (essentiallyOfFinitePresentation_localization p) hle h2

/-- The fibre ring of `S` over `p` is `S_p / p S_p`. -/
noncomputable def fibreAlgEquiv :
    p.Fiber S ≃ₐ[S] (Localization (primeComplImage S p) ⧸ fibreIdeal S p) :=
  Ideal.Fiber.algEquivQuotient p

variable (N) in
/-- The base change of `N` to `S_p / p S_p` is `N_p / p N_p`. -/
noncomputable def fibreQuotLinearEquiv :
    ((Localization (primeComplImage S p) ⧸ fibreIdeal S p) ⊗[S] N)
      ≃ₗ[Localization (primeComplImage S p) ⧸ fibreIdeal S p]
      (LocalizedModule (primeComplImage S p) N ⧸
        (fibreIdeal S p • (⊤ : Submodule (Localization (primeComplImage S p))
          (LocalizedModule (primeComplImage S p) N)))) :=
  (TensorProduct.AlgebraTensorModule.cancelBaseChange S (Localization (primeComplImage S p))
      (Localization (primeComplImage S p) ⧸ fibreIdeal S p)
      (Localization (primeComplImage S p) ⧸ fibreIdeal S p) N).symm ≪≫ₗ
    ((TensorProduct.congr (LinearEquiv.refl (Localization (primeComplImage S p)) _)
        ((isLocalizedModule_iff_isBaseChange (primeComplImage S p)
            (Localization (primeComplImage S p))
            (LocalizedModule.mkLinearMap (primeComplImage S p) N)).mp
          inferInstance).equiv).extendScalarsOfSurjective Ideal.Quotient.mk_surjective) ≪≫ₗ
    ((TensorProduct.quotTensorEquivQuotSMul (LocalizedModule (primeComplImage S p) N)
      (fibreIdeal S p)).extendScalarsOfSurjective Ideal.Quotient.mk_surjective)

/-- Extending an ideal of `S` to `S_p` and then to `S_p / p S_p` is extending it to `S_p / p S_p`.
-/
theorem map_mk_map_algebraMap (q : Ideal S) :
    (q.map (algebraMap S (Localization (primeComplImage S p)))).map
        (Ideal.Quotient.mk (fibreIdeal S p))
      = Ideal.map (algebraMap S (Localization (primeComplImage S p) ⧸ fibreIdeal S p)) q := by
  rw [Ideal.map_map, ← Ideal.Quotient.algebraMap_eq, ← IsScalarTower.algebraMap_eq]

/-- Let `S` be of finite presentation over `R`, `N` an `S`-module of finite presentation, flat over
`R`, and `q` a prime ideal of `S` over `p`.  If `q` is weakly associated to `N ⊗[R] M`, then its
extension to the fibre ring is associated to the fibre of `N`. -/
theorem isAssociatedPrimeStacks_fibre_of_isWeaklyAssociatedPrime_tensorProduct
    [Algebra.FinitePresentation R S] [Module.FinitePresentation S N] [Module.Flat R N]
    (q : Ideal S) [q.IsPrime] [q.LiesOver p]
    (hq : IsWeaklyAssociatedPrime S (N ⊗[R] M) q) :
    IsStrictlyAssociatedPrime (Localization (primeComplImage S p) ⧸ fibreIdeal S p)
      ((Localization (primeComplImage S p) ⧸ fibreIdeal S p) ⊗[S] N)
      (Ideal.map (algebraMap S (Localization (primeComplImage S p) ⧸ fibreIdeal S p)) q) := by
  have h4 : IsStrictlyAssociatedPrime (Localization (primeComplImage S p) ⧸ fibreIdeal S p)
      (LocalizedModule (primeComplImage S p) N ⧸
        (fibreIdeal S p • (⊤ : Submodule (Localization (primeComplImage S p))
          (LocalizedModule (primeComplImage S p) N))))
      ((q.map (algebraMap S (Localization (primeComplImage S p)))).map
        (Ideal.Quotient.mk (fibreIdeal S p))) :=
    isAssociatedPrimeStacks_quotient (fibreIdeal S p) (fibreIdeal_le_map p q)
      (isAssociatedPrimeStacks_fibreIdeal_of_isWeaklyAssociatedPrime_tensorProduct (M := M) p hq)
  rw [← map_mk_map_algebraMap p q]
  exact isAssociatedPrimeStacks_of_linearEquiv (fibreQuotLinearEquiv N p).symm h4

end AtPrime

end DCAG.WeaklyAssociatedPrimes
