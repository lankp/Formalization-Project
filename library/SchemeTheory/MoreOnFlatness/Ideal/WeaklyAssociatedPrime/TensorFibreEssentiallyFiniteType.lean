/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/Ideal/WeaklyAssociatedPrime/TensorFibreEssentiallyFiniteType.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs.
-/
module

public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.QuasicoherentClosure
public import Preliminaries.CommutativeAlgebra.Ideal.WeaklyAssociatedPrime.TensorFibreFiniteType
public import Preliminaries.ModulesOnSites.Presheaf.WellPowered
public import Preliminaries.ModulesOnSites.Sheaf.GlobalPresentationOfPresentation
public import Preliminaries.ModulesOnSites.Sheaf.RingedPoint
public import Preliminaries.MoreOnAlgebra.Concatenation.QuasiRegularAppend
public import Preliminaries.MoreOnAlgebra.WeaklyEtale.Flat
public import SchemeTheory.Descent.FlatBaseChange
public import SchemeTheory.Descent.GermSourceAndTarget.Flat
public import SchemeTheory.Divisors.ZeroSchemeExactSequence
public import SchemeTheory.GroupoidSchemes.Modules.CoherentPullbackPushforward
public import SchemeTheory.LimitsOfSchemes.AffineTilde
public import SchemeTheory.MoreOnFlatness.Etale.ElementaryNeighborhood.ProjectiveSectionsFlatAtPoint
public import SchemeTheory.MoreOnFlatness.EtaleLocalization.EtalePullback
public import SchemeTheory.MoreOnFlatness.EtaleLocalization.PullbackOpen
public import SchemeTheory.MoreOnFlatness.Ideal.WeaklyAssociatedPrime.FlatFibreAtPrime
public import SchemeTheory.MoreOnFlatness.PureModules.UniversalInjectivity
public import SchemeTheory.MorphismsOfSchemes.Birational.DenseOpenIso
public import SchemeTheory.MorphismsOfSchemes.Flat.StalkFinitePresentationAffine
public import SchemeTheory.PropertiesOfSchemes.IntegralApproximation.Basic
public import SchemeTheory.PropertiesOfSchemes.ResolutionsAndBounds.FiniteTypeGeneration
public import SchemeTheory.PropertiesOfSchemes.ResolutionsAndBounds.GraphKernelRestriction

/-!
# Finite type models of algebras essentially of finite type

Let `S` be an `R`-algebra essentially of finite type and `N₀` a finite `S`-module.  They are
localizations of an `R`-algebra `T` of finite type and of a finite `T`-module `P`.  Flatness and the
weakly associated primes of a tensor product may be read on `T` and `P`.

## Main results

* `DCAG.WeaklyAssociatedPrimes.exists_finite_type_model`: such `T` and `P` exist.
* `DCAG.WeaklyAssociatedPrimes.flat_localizedModule_of_finiteTypeModel`: if a localization of `N₀`
  is flat over `R`, then `P` is flat over `R` at the corresponding prime ideals.
* `DCAG.WeaklyAssociatedPrimes.isWeaklyAssociatedPrime_tensorProduct_iff_of_finiteTypeModel`: the
  weakly associated primes of the tensor product of a localization of `N₀` with an `R`-module are
  those of the tensor product with `P`.

## References

* [Stacks Project, Tag 05IG](https://stacks.math.columbia.edu/tag/05IG)
* [Stacks Project, Tag 05II](https://stacks.math.columbia.edu/tag/05II)
-/

@[expose] public section

open TensorProduct

universe u v w x

namespace DCAG.WeaklyAssociatedPrimes

/-- A localization at a submonoid containing `U` of a localization at `U` is a localization at the
larger submonoid. -/
theorem isLocalizedModule_comp_of_le
    {R : Type*} [CommSemiring R] {U W : Submonoid R} (hUW : U ≤ W)
    {M M₁ M₂ : Type*} [AddCommMonoid M] [Module R M]
    [AddCommMonoid M₁] [Module R M₁] [AddCommMonoid M₂] [Module R M₂]
    (f : M →ₗ[R] M₁) [IsLocalizedModule U f]
    (g : M₁ →ₗ[R] M₂) [IsLocalizedModule W g] :
    IsLocalizedModule W (g.comp f) where
  map_units := IsLocalizedModule.map_units g
  surj y := by
    obtain ⟨⟨y₁, w⟩, hw⟩ := IsLocalizedModule.surj W g y
    obtain ⟨⟨x, u⟩, hu⟩ := IsLocalizedModule.surj U f y₁
    refine ⟨⟨x, ⟨(u : R) * (w : R), mul_mem (hUW u.2) w.2⟩⟩, ?_⟩
    simp only [Submonoid.smul_def, LinearMap.coe_comp, Function.comp_apply] at hw hu ⊢
    rw [mul_smul, hw, ← map_smul, hu]
  exists_of_eq {x₁ x₂} heq := by
    simp only [LinearMap.coe_comp, Function.comp_apply] at heq
    obtain ⟨w, hw⟩ := IsLocalizedModule.exists_of_eq (S := W) (f := g) heq
    simp only [Submonoid.smul_def] at hw
    obtain ⟨u, hu⟩ := IsLocalizedModule.exists_of_eq (S := U) (f := f)
      (x₁ := (w : R) • x₁) (x₂ := (w : R) • x₂) (by
        rw [map_smul, map_smul]
        exact hw)
    simp only [Submonoid.smul_def] at hu
    exact ⟨⟨(u : R) * (w : R), mul_mem (hUW u.2) w.2⟩, by
      simp only [Submonoid.smul_def]
      rw [mul_smul, mul_smul, hu]⟩

/-- A prime ideal that does not meet `U` is weakly associated to a module if and only if it is
weakly associated to its localization at `U`. -/
theorem isWeaklyAssociatedPrime_iff_of_isLocalizedModule_disjoint
    {R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] (U : Submonoid R) (f : M →ₗ[R] N)
    [IsLocalizedModule U f] (p : Ideal R) (hp : p.IsPrime)
    (hdisj : Disjoint (U : Set R) (p : Set R)) :
    IsWeaklyAssociatedPrime R N p ↔ IsWeaklyAssociatedPrime R M p := by
  let e := IsLocalizedModule.iso U f
  have he := AlgebraicGeometry.isWeaklyAssociatedPrime_iff_of_semilinearEquiv (RingEquiv.refl R)
    e.toAddEquiv (by intro r m; exact e.map_smul r m) p
  simp only [show (RingEquiv.refl R).toRingHom = RingHom.id R from rfl, Ideal.map_id] at he
  rw [← he]
  have h := Set.ext_iff.mp (weakAss_inter_image_eq_weakAss_localizedModule U (M := M))
    ⟨p, hp⟩
  rw [PrimeSpectrum.localization_comap_range (Localization U) U] at h
  exact h.symm.trans (and_iff_left hdisj)

/-- Let `S` and the `S`-module `N₀` be localizations of an `R`-algebra `T` and a `T`-module `P`, and
let a localization of `N₀` at elements outside the prime ideal `q` of `S` be flat over `R`.  Then
`P` is flat over `R` at the inverse image of `q`. -/
theorem flat_localizedModule_of_finiteTypeModel
    {R T S : Type u} [CommRing R] [CommRing T] [CommRing S]
    [Algebra R T] [Algebra R S] [Algebra T S] [IsScalarTower R T S]
    (U : Submonoid T) [IsLocalization U S]
    {P N₀ N : Type*} [AddCommGroup P] [Module T P] [Module R P] [IsScalarTower R T P]
    [AddCommGroup N₀] [Module S N₀] [Module T N₀] [IsScalarTower T S N₀]
    [AddCommGroup N] [Module S N] [Module R N] [IsScalarTower R S N]
    [Module.Flat R N]
    (φ : P →ₗ[T] N₀) [IsLocalizedModule U φ]
    (V : Submonoid S) (f : N₀ →ₗ[S] N) [IsLocalizedModule V f]
    (q : Ideal S) [q.IsPrime] (hV : V ≤ q.primeCompl) :
    Module.Flat R (LocalizedModule (q.comap (algebraMap T S)).primeCompl P) := by
  let qT := q.comap (algebraMap T S)
  let Q := Localization.AtPrime q
  let L₀ := LocalizedModule q.primeCompl N₀
  let L := LocalizedModule q.primeCompl N
  have : IsLocalization qT.primeCompl Q :=
    IsLocalization.isLocalization_isLocalization_atPrime_isLocalization U Q q
  have : IsScalarTower T Q L₀ := IsScalarTower.of_algebraMap_smul fun r m => by
    rw [IsScalarTower.algebraMap_apply T S Q, algebraMap_smul]
    exact algebraMap_smul S r m
  let g₀ : N₀ →ₗ[S] L₀ := LocalizedModule.mkLinearMap _ _
  let g : N →ₗ[S] L := LocalizedModule.mkLinearMap _ _
  have hφ := IsLocalizedModule.isBaseChange U S φ
  have hg₀ := IsLocalizedModule.isBaseChange q.primeCompl Q g₀
  have : IsLocalizedModule qT.primeCompl ((g₀.restrictScalars T).comp φ) :=
    (isLocalizedModule_iff_isBaseChange qT.primeCompl Q _).mpr (hφ.comp hg₀)
  let e₀ : LocalizedModule qT.primeCompl P ≃ₗ[T] L₀ :=
    IsLocalizedModule.linearEquiv qT.primeCompl (LocalizedModule.mkLinearMap _ _)
      ((g₀.restrictScalars T).comp φ)
  have : IsLocalizedModule q.primeCompl (g.comp f) :=
    isLocalizedModule_comp_of_le hV f g
  let e : L₀ ≃ₗ[S] L := IsLocalizedModule.linearEquiv q.primeCompl g₀ (g.comp f)
  have : Module.Flat R L := Module.Flat.of_isLocalizedModule_of_tower q.primeCompl g
  let : Module R L₀ := Module.compHom _ (algebraMap R S)
  have : IsScalarTower R S L₀ := IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  have hL₀ : Module.Flat R L₀ := Module.Flat.of_linearEquiv (e.restrictScalars R)
  have : IsScalarTower R T L₀ := IsScalarTower.of_algebraMap_smul fun r m => by
    rw [← algebraMap_smul S (algebraMap R T r), ← IsScalarTower.algebraMap_apply R T S,
      algebraMap_smul]
  exact (Module.Flat.equiv_iff (e₀.restrictScalars R)).mpr hL₀

/-- An `R`-algebra `S` essentially of finite type and a finite `S`-module are localizations of an
`R`-algebra `T` of finite type and of a finite `T`-module. -/
theorem exists_finite_type_model
    {R S : Type u} [CommRing R] [CommRing S] [Algebra R S]
    (hfinite : IsEssentiallyOfFiniteType R S (algebraMap R S))
    (N₀ : Type w) [AddCommGroup N₀] [Module S N₀] [Module.Finite S N₀] :
    ∃ (T : Type u) (hT : CommRing T) (aRT : Algebra R T)
      (_hFT : Algebra.FiniteType R T) (U : Submonoid T) (aTS : Algebra T S),
      letI : CommRing T := hT
      letI : Algebra R T := aRT
      letI : Algebra T S := aTS
      letI : Algebra R S := (algebraMap R S).toAlgebra
      ∃ (_hTower : IsScalarTower R T S) (_hLoc : IsLocalization U S)
        (P : Type u) (_hPAdd : AddCommGroup P) (_hPT : Module T P)
        (_hPfin : Module.Finite T P),
        letI : Module T N₀ := Module.compHom N₀ (algebraMap T S)
        letI : IsScalarTower T S N₀ := IsScalarTower.of_algebraMap_smul fun _ _ => rfl
        ∃ φ : P →ₗ[T] N₀, IsLocalizedModule U φ := by
  let : Algebra R S := (algebraMap R S).toAlgebra
  rcases hfinite with ⟨T, hT, aRT, hFT, U, aTS, hTower, hLoc⟩
  let : CommRing T := hT
  let : Algebra R T := aRT
  have : Algebra.FiniteType R T := hFT
  let : Algebra T S := aTS
  have : IsScalarTower R T S := hTower
  have : IsLocalization U S := hLoc
  let : Module T N₀ := Module.compHom N₀ (algebraMap T S)
  have : IsScalarTower T S N₀ := IsScalarTower.of_algebraMap_smul fun r _ => rfl
  have : IsLocalizedModule U (LinearMap.id : N₀ →ₗ[T] N₀) :=
    isLocalizedModule_id U N₀ S
  obtain ⟨P, hPAdd, hPT, φ, hPfin, hφ, _⟩ :=
    Module.exists_finite_isLocalizedModule_comp U S (LinearMap.id : N₀ →ₗ[T] N₀)
  exact ⟨T, hT, aRT, hFT, U, aTS, hTower, hLoc, P, hPAdd, hPT, hPfin, φ, hφ⟩

/-- The weakly associated primes of the tensor products with the residue fields of equal prime
ideals agree. -/
theorem isWeaklyAssociatedPrime_tensorResidueField_congr
    {R S N : Type*} [CommRing R] [CommRing S] [Algebra R S]
    [AddCommGroup N] [Module S N] [Module R N] [IsScalarTower R S N]
    {p₁ p₂ : Ideal R} [p₁.IsPrime] [p₂.IsPrime]
    (h : p₁ = p₂) (q : Ideal S) :
    IsWeaklyAssociatedPrime S (N ⊗[R] p₁.ResidueField) q ↔
      IsWeaklyAssociatedPrime S (N ⊗[R] p₂.ResidueField) q := by
  subst p₂
  rfl

/-- Let `S` and the `S`-module `N₀` be localizations of an `R`-algebra `A` and an `A`-module `P`,
and `N` a localization of `N₀` at a submonoid that does not meet the prime ideal `q` of `S`.  Then
`q` is weakly associated to `N ⊗[R] M` if and only if its inverse image is weakly associated to
`P ⊗[R] M`. -/
theorem isWeaklyAssociatedPrime_tensorProduct_iff_of_finiteTypeModel
    {R A S P N₀ N M : Type*} [CommRing R] [CommRing A] [CommRing S]
    [Algebra R A] [Algebra R S] [Algebra A S] [IsScalarTower R A S]
    [AddCommGroup P] [Module A P] [Module R P] [IsScalarTower R A P]
    [AddCommGroup N₀] [Module S N₀] [Module A N₀] [Module R N₀]
    [IsScalarTower A S N₀] [IsScalarTower R A N₀] [IsScalarTower R S N₀]
    [AddCommGroup N] [Module S N] [Module R N] [IsScalarTower R S N]
    [AddCommGroup M] [Module R M]
    (U : Submonoid A) [IsLocalization U S]
    (φ : P →ₗ[A] N₀) [IsLocalizedModule U φ]
    (V : Submonoid S) (f : N₀ →ₗ[S] N) [IsLocalizedModule V f]
    (q : Ideal S) [q.IsPrime] (hdisj : Disjoint (V : Set S) (q : Set S)) :
    IsWeaklyAssociatedPrime S (N ⊗[R] M) q ↔
      IsWeaklyAssociatedPrime A (P ⊗[R] M) (q.comap (algebraMap A S)) := by
  let ψ := TensorProduct.AlgebraTensorModule.map f (LinearMap.id : M →ₗ[R] M)
  let ψ₀ := TensorProduct.AlgebraTensorModule.map φ (LinearMap.id : M →ₗ[R] M)
  have : IsLocalizedModule V ψ :=
    isLocalizedModule_tensorRight (S := Localization V) V f
  have : IsLocalizedModule U ψ₀ := isLocalizedModule_tensorRight (S := S) U φ
  exact (isWeaklyAssociatedPrime_iff_of_isLocalizedModule_disjoint V ψ q inferInstance hdisj).trans
    (isWeaklyAssociatedPrime_iff_comap U ψ₀ q)

end DCAG.WeaklyAssociatedPrimes
