/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/Ideal/WeaklyAssociatedPrime/TensorFibreEssentiallyFiniteType.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Module.Shrink
public import Mathlib.LinearAlgebra.TensorProduct.Finiteness
public import Mathlib.RingTheory.Localization.BaseChange
public import Preliminaries.CommutativeAlgebra.EssentialFiniteness.Defs
public import Preliminaries.CommutativeAlgebra.Flat.SyzygyFreeLocus
public import Preliminaries.CommutativeAlgebra.Ideal.WeaklyAssociatedPrime.Defs
public import Preliminaries.CommutativeAlgebra.Ideal.WeaklyAssociatedPrime.TensorFibreFiniteType
public import Mathlib.RingTheory.Unramified.LocalRing
public import Mathlib.RingTheory.Etale.Locus
public import Preliminaries.Tags.StacksAttribute
public import SchemeTheory.Divisors.AssociatedPoints.AffineComparison
public import SchemeTheory.Divisors.AssociatedPoints.WeaklyAssociated
public import SchemeTheory.MoreOnFlatness.EtaleLocalization.EtalePullback
public import SchemeTheory.Schemes.QuasiCoherent.AffineTilde
public import SchemeTheory.MoreOnFlatness.Etale.ElementaryNeighborhood.ProjectiveSectionsFlatAtPoint
public import Mathlib.RingTheory.TensorProduct.Finite
public import SchemeTheory.MoreOnFlatness.Devissage.Complete.Existence
public import SchemeTheory.MoreOnFlatness.Devissage.Complete.SpecTranslation
public import Mathlib.RingTheory.Etale.Basic
public import Mathlib.RingTheory.LocalRing.ResidueField.Ideal
public import SchemeTheory.PropertiesOfSchemes.QuasicoherentPullbackScheme
public import SchemeTheory.MoreOnFlatness.Devissage.Complete.AlgebraicFlatness
public import SchemeTheory.LimitsOfSchemes.AffineTilde
public import SchemeTheory.PropertiesOfSchemes.TildeFiniteness
public import SchemeTheory.Schemes.Smooth.TildeTransport
public import Preliminaries.CommutativeAlgebra.Ideal.AssociatedPrime.FlatBaseChange
public import Mathlib.LinearAlgebra.TensorProduct.Quotient
public import Mathlib.RingTheory.Flat.Basic
public import Mathlib.RingTheory.Ideal.AssociatedPrime.Basic
public import Mathlib.RingTheory.IsTensorProduct
public import SchemeTheory.MoreOnFlatness.Ideal.WeaklyAssociatedPrime.FlatFibreAtPrime
public import Mathlib
public import Preliminaries.CommutativeAlgebra.MittagLeffler.Projective
public import Preliminaries.CommutativeAlgebra.Matrix.DeterminantalRank.ExteriorRank
public import Preliminaries.CommutativeAlgebra.Matrix.DeterminantalRank.ComplexRank
public import Mathlib.Algebra.Lie.OfAssociative
public import Mathlib.AlgebraicTopology.SimplexCategory.Basic
public import Mathlib.LinearAlgebra.ExteriorPower.Basis
public import Mathlib.RingTheory.PicardGroup
public import Mathlib.Algebra.Order.Floor.Extended
public import Mathlib.Algebra.Order.Interval.Basic
public import Mathlib.Algebra.Order.Ring.Star
public import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
public import Mathlib.Analysis.SpecialFunctions.Bernstein
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Combinatorics.Enumerative.DyckWord
public import Mathlib.Combinatorics.SimpleGraph.Triangle.Removal
public import Mathlib.Algebra.Order.Star.Int
public import Mathlib.Data.NNRat.Floor
public import Mathlib.Data.Nat.Choose.Multinomial
public import Mathlib.Geometry.Euclidean.Altitude
public import Mathlib.NumberTheory.Chebyshev
public import Mathlib.NumberTheory.Height.NumberField
public import Mathlib.NumberTheory.Height.Projectivization
public import Mathlib.NumberTheory.LucasLehmer
public import Mathlib.NumberTheory.SelbergSieve
public import Mathlib.RingTheory.PiTensorProduct
public import Mathlib.RingTheory.Radical.NatInt
public import Mathlib.RingTheory.WittVector.IsPoly
public import Mathlib.Tactic.ENatToNat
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
public import Preliminaries.CommutativeAlgebra.Flat.UniversallyInjective
public import Preliminaries.CommutativeAlgebra.Ideal.AssociatedPrime.Functoriality
public import Preliminaries.CommutativeAlgebra.Localization.Glueing.Functions
public import Preliminaries.CommutativeAlgebra.UniversallyExact
public import Preliminaries.CommutativeAlgebra.Ideal.WeaklyAssociatedPrime.FlatFibre
public import Mathlib.Algebra.Module.Projective
public import Mathlib.RingTheory.Regular.IsSMulRegular
public import SchemeTheory.MoreOnFlatness.PureModules.UniversalInjectivity
public import Preliminaries.CommutativeAlgebra.Ideal.AssociatedPrime.WeaklyAssociated
public import Preliminaries.CommutativeAlgebra.Ideal.WeaklyAssociatedPrime.Functoriality
public import Preliminaries.CommutativeAlgebra.Ideal.AssociatedPrime.WeaklyAssociatedFieldExtension

/-!
# Weakly associated primes of a flat tensor product over an essentially finite type algebra

Let `R → S` be a ring map essentially of finite type, let `N` be a localization of a finite
`S`-module which is flat over `R`, and let `M` be an `R`-module. This file proves, for a prime
`q` of `S` lying over `p`,

`q ∈ WeakAss_S(N ⊗_R M) ↔ (p ∈ WeakAss_R(M) and q ∈ WeakAss_S(N ⊗_R κ(p)))`,

and reads the result off as the set equality of [Stacks, Tag 05II]. The equivalence rests on
the finite type case
`DCAG.WeaklyAssociatedPrimes.isWeaklyAssociatedPrime_tensorProduct_iff_of_finiteType`, taken
here against the statement `DCAG.WeaklyAssociatedPrimes.TensorFibreFormula05IG` of
[Stacks, Tag 05IG], which `DCAG.WeaklyAssociatedPrimes.tensorFibreFormula05IG` proves.

The passage from the finite type case is the translation the source leaves out. A ring
essentially of finite type is a localization of a finite type algebra `A`, and a finite module
over it is the localization of a finite `A`-module; both sides of the equivalence are unchanged
by that localization, so the statement over `S` follows from the statement over `A`. The
flatness hypothesis is the one thing that has to be carried across: flatness over `R` of the
localization of the model at the contracted prime is `flat_localizedModule_of_finiteTypeModel`.

## Main results

* `isWeaklyAssociatedPrime_tensorProduct_iff_fibre_of_essentiallyOfFiniteType`, in
  `DCAG.WeaklyAssociatedPrimes`, is the pointwise equivalence.
* `weaklyAssociatedPrimes_tensorProduct_eq_fibrewise_assStacks_of_small`, in the same namespace,
  is the set equality of [Stacks, Tag 05II]. The module `M` lives in any universe: a weakly
  associated prime of `N ⊗[R] M`, or of `M`, is already one of `N ⊗[R] M'`, or of `M'`, for a
  finite submodule `M'` of `M`, flatness of `N` making `N ⊗[R] M' → N ⊗[R] M` injective.

## References

* [Stacks Project, Tag 05II](https://stacks.math.columbia.edu/tag/05II)
* [Stacks Project, Tag 05IG](https://stacks.math.columbia.edu/tag/05IG)
-/

@[expose] public section

open TensorProduct

universe u v w x

namespace DCAG.WeaklyAssociatedPrimes

/-- Alias of `AlgebraicGeometry.isWeaklyAssociatedPrime_iff_of_semilinearEquiv`. -/
alias isWeaklyAssociatedPrime_iff_of_semilinearEquiv :=
  AlgebraicGeometry.isWeaklyAssociatedPrime_iff_of_semilinearEquiv

/-- A localization at a larger submonoid of a localization at a smaller one is a localization at
the larger submonoid. -/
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

/-- A prime disjoint from the submonoid is weakly associated to a localized module exactly when
it is weakly associated to the module itself. -/
theorem isWeaklyAssociatedPrime_iff_of_isLocalizedModule_disjoint
    {R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] (U : Submonoid R) (f : M →ₗ[R] N)
    [IsLocalizedModule U f] (p : Ideal R) (hp : p.IsPrime)
    (hdisj : Disjoint (U : Set R) (p : Set R)) :
    IsWeaklyAssociatedPrime R N p ↔ IsWeaklyAssociatedPrime R M p := by
  let e := IsLocalizedModule.iso U f
  have he := isWeaklyAssociatedPrime_iff_of_semilinearEquiv (RingEquiv.refl R)
    e.toAddEquiv (by intro r m; exact e.map_smul r m) p
  simp only [show (RingEquiv.refl R).toRingHom = RingHom.id R from rfl, Ideal.map_id] at he
  rw [← he]
  have h := Set.ext_iff.mp (weakAss_inter_image_eq_weakAss_localizedModule U (M := M))
    ⟨p, hp⟩
  rw [PrimeSpectrum.localization_comap_range (Localization U) U] at h
  exact h.symm.trans (and_iff_left hdisj)

/-- If a module flat over `R` is the localization of a module over a localization `S` of a finite
type `R`-algebra `T`, then the localization at a prime of the `T`-model is again flat over `R`. -/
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
  let : Algebra T Q := inferInstance
  let : IsScalarTower T S Q := inferInstance
  let : IsLocalization qT.primeCompl Q :=
    IsLocalization.isLocalization_isLocalization_atPrime_isLocalization U Q q
  let : Module T L₀ := inferInstance
  let : IsScalarTower T S L₀ := inferInstance
  let : IsScalarTower T Q L₀ := IsScalarTower.of_algebraMap_smul fun r m => by
    rw [IsScalarTower.algebraMap_apply T S Q, algebraMap_smul]
    exact algebraMap_smul S r m
  let g₀ : N₀ →ₗ[S] L₀ := LocalizedModule.mkLinearMap _ _
  let g : N →ₗ[S] L := LocalizedModule.mkLinearMap _ _
  have hφ := IsLocalizedModule.isBaseChange U S φ
  have hg₀ := IsLocalizedModule.isBaseChange q.primeCompl Q g₀
  let : IsLocalizedModule qT.primeCompl ((g₀.restrictScalars T).comp φ) :=
    (isLocalizedModule_iff_isBaseChange qT.primeCompl Q _).mpr (hφ.comp hg₀)
  let e₀ : LocalizedModule qT.primeCompl P ≃ₗ[T] L₀ :=
    IsLocalizedModule.linearEquiv qT.primeCompl (LocalizedModule.mkLinearMap _ _)
      ((g₀.restrictScalars T).comp φ)
  let : IsLocalizedModule q.primeCompl (g.comp f) :=
    isLocalizedModule_comp_of_le hV f g
  let e : L₀ ≃ₗ[S] L := IsLocalizedModule.linearEquiv q.primeCompl g₀ (g.comp f)
  let : Module R L := inferInstance
  let : IsScalarTower R S L := inferInstance
  let : Module.Flat R L := Module.Flat.of_isLocalizedModule_of_tower q.primeCompl g
  let : Module R L₀ := Module.compHom _ (algebraMap R S)
  let : IsScalarTower R S L₀ := IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  have hL₀ : Module.Flat R L₀ := Module.Flat.of_linearEquiv (e.restrictScalars R)
  let : IsScalarTower R T L₀ := IsScalarTower.of_algebraMap_smul fun r m => by
    rw [← algebraMap_smul S (algebraMap R T r), ← IsScalarTower.algebraMap_apply R T S,
      algebraMap_smul]
  exact (Module.Flat.equiv_iff (e₀.restrictScalars R)).mpr hL₀

/-- A finite module over a ring essentially of finite type over `R` is the localization of a
finite module over a finite type `R`-algebra. -/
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
  classical
  let : Algebra R S := (algebraMap R S).toAlgebra
  rcases hfinite with ⟨T, hT, aRT, hFT, U, aTS, hTower, hLoc⟩
  let : CommRing T := hT
  let : Algebra R T := aRT
  let : Algebra.FiniteType R T := hFT
  let : Algebra T S := aTS
  let : IsScalarTower R T S := hTower
  let : IsLocalization U S := hLoc
  let : Module T N₀ := Module.compHom N₀ (algebraMap T S)
  let : IsScalarTower T S N₀ := IsScalarTower.of_algebraMap_smul fun r _ => rfl
  let : IsLocalizedModule U (LinearMap.id : N₀ →ₗ[T] N₀) :=
    isLocalizedModule_id U N₀ S
  obtain ⟨P, hPAdd, hPT, φ, hPfin, hφ, _⟩ :=
    Module.exists_finite_isLocalizedModule_comp U S (LinearMap.id : N₀ →ₗ[T] N₀)
  exact ⟨T, hT, aRT, hFT, U, aTS, hTower, hLoc, P, hPAdd, hPT, hPfin, φ, hφ⟩

/-- The fibre condition only depends on the prime of the base through its residue field. -/
theorem isWeaklyAssociatedPrime_tensorResidueField_congr
    {R S N : Type*} [CommRing R] [CommRing S] [Algebra R S]
    [AddCommGroup N] [Module S N] [Module R N] [IsScalarTower R S N]
    {p₁ p₂ : Ideal R} [p₁.IsPrime] [p₂.IsPrime]
    (h : p₁ = p₂) (q : Ideal S) :
    IsWeaklyAssociatedPrime S (N ⊗[R] p₁.ResidueField) q ↔
      IsWeaklyAssociatedPrime S (N ⊗[R] p₂.ResidueField) q := by
  subst p₂
  rfl

/-- Weak association of a prime to `N ⊗[R] M` is detected on a finite type model: it holds exactly
when the contracted prime is weakly associated to the tensor product of the model with `M`. -/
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
  let : IsLocalizedModule V ψ :=
    isLocalizedModule_tensorRight (S := Localization V) V f
  let : IsLocalizedModule U ψ₀ := isLocalizedModule_tensorRight (S := S) U φ
  exact (isWeaklyAssociatedPrime_iff_of_isLocalizedModule_disjoint V ψ q inferInstance hdisj).trans
    (isWeaklyAssociatedPrime_iff_of_isLocalization U ψ₀ q inferInstance)

end DCAG.WeaklyAssociatedPrimes

end
