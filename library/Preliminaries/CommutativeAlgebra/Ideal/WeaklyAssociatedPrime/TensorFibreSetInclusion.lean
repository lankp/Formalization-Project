/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/Ideal/WeaklyAssociatedPrime/TensorFibreSetInclusion.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Preliminaries.MoreOnAlgebra.Flat.ClosedSubset.FlatAlongZeroLocus
public import Preliminaries.CommutativeAlgebra.Flat.ClosedSubset.DirectedColimit
public import SchemeTheory.MoreOnFlatness.Ideal.WeaklyAssociatedPrime.TensorFibreEssentiallyFiniteType
public import SchemeTheory.MorphismsOfSchemes.Flat.StalkFinitePresentationAffine

/-!
# Weakly associated primes of a flat tensor product and of the fibre

Let `R → S` be a ring map, `N` an `S`-module flat over `R`, `M` an `R`-module, and `q` a prime of
`S` over `p`. If `q` is weakly associated to `N ⊗ M`, then it is weakly associated to `N ⊗ κ(p)`.

## Main results

* `isWeaklyAssociatedPrime_tensorResidueField_of_isWeaklyAssociatedPrime_tensorProduct`: the
  statement for `S` and `N` of finite presentation.
* `isWeaklyAssociatedPrime_tensorResidueField_of_finite`, `…_of_finiteType`, `…_of_finiteTypeModel`,
  `…_of_essentiallyOfFiniteType`: the statement for `N` finite, for `S` of finite type, and for
  localizations of these.

## References

* [Stacks Project, Tag 05II](https://stacks.math.columbia.edu/tag/05II)
* [Stacks Project, Tag 05IG](https://stacks.math.columbia.edu/tag/05IG)
* [Stacks Project, Tag 05I7](https://stacks.math.columbia.edu/tag/05I7)
* [Stacks Project, Tag 00LA](https://stacks.math.columbia.edu/tag/00LA)
-/

@[expose] public section

open TensorProduct

universe u v w t

namespace DCAG.WeaklyAssociatedPrimes

attribute [local instance] Algebra.TensorProduct.rightAlgebra

section Bridge

variable {R : Type u} [CommRing R] {S : Type u} [CommRing S] [Algebra R S]
  {N : Type u} [AddCommGroup N] [Module S N] [Module R N] [IsScalarTower R S N]
  {M : Type u} [AddCommGroup M] [Module R M]

variable (p : Ideal R) [p.IsPrime]

/-- The fibre ring `S_𝔭 / 𝔭 S_𝔭` is `S ⊗_R κ(𝔭)` as an `S`-algebra. -/
noncomputable def tensorResidueFieldAlgEquivFibre :
    (S ⊗[R] p.ResidueField) ≃ₐ[S]
      (Localization (primeComplImage S p) ⧸ fibreIdeal S p) :=
  (Algebra.TensorProduct.commRight R S p.ResidueField).trans (fibreAlgEquiv p)

variable (N) in
/-- The fibre module `(S_𝔭 / 𝔭 S_𝔭) ⊗_S N` is `N ⊗_R κ(𝔭)` as an `S`-module. -/
noncomputable def fibreTensorLinearEquiv :
    ((Localization (primeComplImage S p) ⧸ fibreIdeal S p) ⊗[S] N) ≃ₗ[S]
      N ⊗[R] p.ResidueField :=
  (TensorProduct.congr (tensorResidueFieldAlgEquivFibre p).symm.toLinearEquiv
      (LinearEquiv.refl S N)).trans
    ((TensorProduct.comm S _ _).trans
      (TensorProduct.AlgebraTensorModule.cancelBaseChange R S S N p.ResidueField))

/-- Every element of the fibre ring `S_𝔭 / 𝔭 S_𝔭` is a fraction with numerator and denominator
coming from `S`. -/
theorem exists_fraction_quotient_localization
    (b : Localization (primeComplImage S p) ⧸ fibreIdeal S p) :
    ∃ a d : S, IsUnit (algebraMap S (Localization (primeComplImage S p) ⧸ fibreIdeal S p) d) ∧
      algebraMap S (Localization (primeComplImage S p) ⧸ fibreIdeal S p) d * b =
        algebraMap S (Localization (primeComplImage S p) ⧸ fibreIdeal S p) a := by
  have halg := (Ideal.Quotient.mk_comp_algebraMap (R₁ := S) (fibreIdeal S p)).symm
  obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective b
  obtain ⟨⟨a, d⟩, rfl⟩ := IsLocalization.mk'_surjective (primeComplImage S p) y
  refine ⟨a, (d : S), ?_, ?_⟩
  · rw [halg]
    exact (IsLocalization.map_units (Localization (primeComplImage S p)) d).map
      (Ideal.Quotient.mk (fibreIdeal S p))
  · rw [halg]
    simp only [RingHom.coe_comp, Function.comp_apply, ← map_mul]
    rw [mul_comm, IsLocalization.mk'_spec]

/-- The extension of a prime of `S` lying over `𝔭` to the fibre ring `S_𝔭 / 𝔭 S_𝔭` contracts
back to it. -/
theorem comap_map_algebraMap_quotient_localization (q : Ideal S) [q.IsPrime] [q.LiesOver p] :
    (Ideal.map (algebraMap S (Localization (primeComplImage S p) ⧸ fibreIdeal S p)) q).comap
        (algebraMap S (Localization (primeComplImage S p) ⧸ fibreIdeal S p)) = q := by
  have hdisj : Disjoint ((primeComplImage S p : Submonoid S) : Set S) (q : Set S) :=
    Ideal.disjoint_primeCompl_of_liesOver q p
  have halg := (Ideal.Quotient.mk_comp_algebraMap (R₁ := S) (fibreIdeal S p)).symm
  have hker : Ideal.map (algebraMap S (Localization (primeComplImage S p))) q ⊔
      Ideal.comap (Ideal.Quotient.mk (fibreIdeal S p)) (⊥ : Ideal _) =
        Ideal.map (algebraMap S (Localization (primeComplImage S p))) q := by
    rw [show Ideal.comap (Ideal.Quotient.mk (fibreIdeal S p)) (⊥ : Ideal _) = fibreIdeal S p from
      Ideal.mk_ker]
    exact sup_eq_left.mpr (fibreIdeal_le_map p q)
  rw [← map_mk_map_algebraMap p q, halg, ← Ideal.comap_comap,
    Ideal.comap_map_of_surjective _ Ideal.Quotient.mk_surjective, hker]
  have h := IsLocalization.under_map_of_isPrime_disjoint (primeComplImage S p)
    (Localization (primeComplImage S p)) (show q.IsPrime from inferInstance) hdisj
  rwa [Ideal.under_def] at h

/-- Let `S` be an `R`-algebra of finite presentation, `N` a finitely presented `S`-module flat over
`R`, and `q` a prime of `S` over `p`. If `q` is weakly associated to `N ⊗[R] M`, then it is weakly
associated to `N ⊗[R] κ(p)`. -/
theorem isWeaklyAssociatedPrime_tensorResidueField_of_isWeaklyAssociatedPrime_tensorProduct
    [Algebra.FinitePresentation R S] [Module.FinitePresentation S N] [Module.Flat R N]
    (q : Ideal S) [q.IsPrime] [q.LiesOver p]
    (hq : IsWeaklyAssociatedPrime S (N ⊗[R] M) q) :
    IsWeaklyAssociatedPrime S (N ⊗[R] p.ResidueField) q := by
  have : Algebra.FinitePresentation p.ResidueField (p.Fiber S) :=
    Algebra.FinitePresentation.baseChange _
  have : IsNoetherianRing (p.Fiber S) :=
    Algebra.FiniteType.isNoetherianRing p.ResidueField (p.Fiber S)
  have hnoeth : IsNoetherianRing (Localization (primeComplImage S p) ⧸ fibreIdeal S p) :=
    isNoetherianRing_of_ringEquiv _ (fibreAlgEquiv p).toRingEquiv
  have h2 : IsWeaklyAssociatedPrime (Localization (primeComplImage S p) ⧸ fibreIdeal S p)
      ((Localization (primeComplImage S p) ⧸ fibreIdeal S p) ⊗[S] N)
      (Ideal.map (algebraMap S (Localization (primeComplImage S p) ⧸ fibreIdeal S p)) q) :=
    (isWeaklyAssociatedPrime_iff_isStrictlyAssociatedPrime _).mpr
      (isAssociatedPrimeStacks_fibre_of_isWeaklyAssociatedPrime_tensorProduct (M := M) p q hq)
  have h3 := isWeaklyAssociatedPrime_comap_of_fractions
    (A := S) (B := Localization (primeComplImage S p) ⧸ fibreIdeal S p)
    (L := (Localization (primeComplImage S p) ⧸ fibreIdeal S p) ⊗[S] N)
    (exists_fraction_quotient_localization p) h2
  rw [comap_map_algebraMap_quotient_localization p q] at h3
  exact (LinearEquiv.isWeaklyAssociatedPrime_iff (fibreTensorLinearEquiv N p) _).mp h3

end Bridge

/-! ### The closed fibre over a local base -/

section ClosedFibre

variable {R B : Type u} [CommRing R] [CommRing B] [IsLocalRing R] [Algebra R B]
  (N : Type u) [AddCommGroup N] [Module B N] [Module R N] [IsScalarTower R B N]

/-- For a local ring `R` with maximal ideal `𝔪`, the isomorphism `N ⊗[R] κ(𝔪) ≃ N ⧸ 𝔪N` of
`B`-modules. -/
noncomputable def closedFibreTensorResidueFieldLinearEquiv :
    (N ⊗[R] (IsLocalRing.maximalIdeal R).ResidueField) ≃ₗ[B]
      (N ⧸ (Ideal.map (algebraMap R B) (IsLocalRing.maximalIdeal R) •
        (⊤ : Submodule B N))) :=
  letI : (IsLocalRing.maximalIdeal R).IsMaximal := IsLocalRing.maximalIdeal.isMaximal R
  letI eB : (B ⧸ Ideal.map (algebraMap R B) (IsLocalRing.maximalIdeal R)) ≃ₐ[B]
      (B ⊗[R] (IsLocalRing.maximalIdeal R).ResidueField) :=
    (Algebra.TensorProduct.quotIdealMapEquivTensorQuot B (IsLocalRing.maximalIdeal R)).trans
      (Algebra.TensorProduct.congr (AlgEquiv.refl : B ≃ₐ[B] B)
        (AlgEquiv.ofBijective
          (IsScalarTower.toAlgHom R (R ⧸ IsLocalRing.maximalIdeal R)
            (IsLocalRing.maximalIdeal R).ResidueField)
          (IsLocalRing.maximalIdeal R).bijective_algebraMap_quotient_residueField))
  (TensorProduct.AlgebraTensorModule.cancelBaseChange R B B N
      (IsLocalRing.maximalIdeal R).ResidueField).symm ≪≫ₗ
    TensorProduct.congr (LinearEquiv.refl B N) eB.symm.toLinearEquiv ≪≫ₗ
      TensorProduct.comm B N _ ≪≫ₗ
        TensorProduct.quotTensorEquivQuotSMul N
          (Ideal.map (algebraMap R B) (IsLocalRing.maximalIdeal R))

end ClosedFibre

/-! ### The set of primes of the fibres -/

/-- A localized module is flat over `R` if a module isomorphic to it is. -/
private theorem flat_localizedModule_of_isLocalizedModule {R A P Q : Type*} [CommRing R]
    [CommRing A] [Algebra R A] [AddCommGroup P] [Module A P] [Module R P] [IsScalarTower R A P]
    [AddCommGroup Q] [Module A Q] [Module R Q] [IsScalarTower R A Q] (U : Submonoid A)
    (f : P →ₗ[A] Q) [IsLocalizedModule U f] [Module.Flat R Q] :
    Module.Flat R (LocalizedModule U P) :=
  Module.Flat.of_linearEquiv
    ((IsLocalizedModule.linearEquiv U (LocalizedModule.mkLinearMap U P) f).restrictScalars R)

/-- Weak association of `q` to `P ⊗[R] X` depends only on the localization of `P` at `q`. -/
private theorem isWeaklyAssociatedPrime_tensorProduct_iff_maximalIdeal {R A P Q X : Type*}
    [CommRing R] [CommRing A] [Algebra R A] [AddCommGroup P] [Module A P] [Module R P]
    [IsScalarTower R A P] (q : Ideal A) [q.IsPrime] [AddCommGroup Q] [Module A Q] [Module R Q]
    [IsScalarTower R A Q] [Module (Localization.AtPrime q) Q]
    [IsScalarTower A (Localization.AtPrime q) Q] [IsScalarTower R (Localization.AtPrime q) Q]
    [AddCommGroup X] [Module R X] (f : P →ₗ[A] Q) [IsLocalizedModule q.primeCompl f] :
    IsWeaklyAssociatedPrime A (P ⊗[R] X) q ↔
      IsWeaklyAssociatedPrime (Localization.AtPrime q) (Q ⊗[R] X)
        (IsLocalRing.maximalIdeal (Localization.AtPrime q)) := by
  rw [isWeaklyAssociatedPrime_tensorProduct_iff_comap q.primeCompl f,
    show (IsLocalRing.maximalIdeal (Localization.AtPrime q)).comap (algebraMap A _) = q from
      Localization.AtPrime.under_maximalIdeal]

/-- Let `A` be an `R`-algebra of finite presentation, and `P` a finite `A`-module that is flat over
`R` at the prime `q`. Then `P` has the same localization at `q` as a finitely presented module `P'`
such that `P'_g` is flat over `R` for some `g ∉ q`. -/
private theorem exists_flat_localizedModule_away {R A : Type u} [CommRing R] [CommRing A]
    [Algebra R A] [Algebra.FinitePresentation R A] {P : Type u} [AddCommGroup P] [Module A P]
    [Module R P] [IsScalarTower R A P] [Module.Finite A P] (q : Ideal A) [q.IsPrime]
    (hflat : Module.Flat R (LocalizedModule q.primeCompl P)) :
    ∃ (P' : Type u) (_ : AddCommGroup P') (_ : Module A P') (_ : Module R P')
      (_ : IsScalarTower R A P') (φ : P' →ₗ[A] P) (g : A), g ∉ q ∧ Module.FinitePresentation A P' ∧
      IsLocalizedModule q.primeCompl (LocalizedModule.mkLinearMap q.primeCompl P ∘ₗ φ) ∧
      Module.Flat R (LocalizedModule.Away g P') := by
  obtain ⟨P', _, _, φ, _, _, hP'⟩ := Module.exists_finite_isLocalizedModule_comp_atPrime (R := A) q
    (Localization.AtPrime q) (LocalizedModule.mkLinearMap q.primeCompl P)
  let : Module R P' := Module.compHom P' (algebraMap R A)
  have : IsScalarTower R A P' := .of_algebraMap_smul fun _ _ ↦ rfl
  have : Module.FinitePresentation A P' :=
    hP' (DCAG.Flatness.finitePresentation_isLocalizedModule_of_flat R A P ⟨q, inferInstance⟩
      (LocalizedModule.mkLinearMap q.primeCompl P) hflat)
  have hq : (⟨q, inferInstance⟩ : PrimeSpectrum A) ∈ {q' : PrimeSpectrum A |
      Module.Flat R (LocalizedModule.AtPrime q'.asIdeal P')} :=
    flat_localizedModule_of_isLocalizedModule q.primeCompl
      (LocalizedModule.mkLinearMap q.primeCompl P ∘ₗ φ)
  obtain ⟨_, ⟨g, rfl⟩, hgq, hg⟩ :=
    PrimeSpectrum.isTopologicalBasis_basic_opens.exists_subset_of_mem_open hq
    (Module.isOpen_setOf_flat_localizedModule_atPrime (R := R) (S := A) (M := P'))
  exact ⟨P', _, _, _, ‹_›, φ, g, hgq, ‹_›, ‹_›,
    DCAG.Flatness.OpenFlatLocus.flat_localizedModule_away_of_forall_flat_atPrime g
      fun _ h ↦ hg h⟩

/-- Let `A` be an `R`-algebra of finite presentation, `P` a finite `A`-module, and `q` a prime of
`A` over `p` at which `P` is flat over `R`. If `q` is weakly associated to `P ⊗[R] M`, then it is
weakly associated to `P ⊗[R] κ(p)`. -/
theorem isWeaklyAssociatedPrime_tensorResidueField_of_finite
    {R A : Type u} [CommRing R] [CommRing A] [Algebra R A] [Algebra.FinitePresentation R A]
    {P : Type u} [AddCommGroup P] [Module A P] [Module R P] [IsScalarTower R A P]
    [Module.Finite A P]
    {M : Type u} [AddCommGroup M] [Module R M]
    (p : Ideal R) [p.IsPrime] (q : Ideal A) [q.IsPrime] [q.LiesOver p]
    (hflat : Module.Flat R (LocalizedModule q.primeCompl P))
    (hq : IsWeaklyAssociatedPrime A (P ⊗[R] M) q) :
    IsWeaklyAssociatedPrime A (P ⊗[R] p.ResidueField) q := by
  obtain ⟨P', _, _, _, _, φ, g, hgq, _, _, _⟩ := exists_flat_localizedModule_away q hflat
  have : Algebra.FinitePresentation A (Localization.Away g) :=
    IsLocalization.Away.finitePresentation g
  have : Algebra.FinitePresentation R (Localization.Away g) := .trans R A _
  have hdisj : Disjoint (Submonoid.powers g : Set A) (q : Set A) := by
    rw [Ideal.disjoint_powers_iff_notMem _ (Ideal.IsPrime.isRadical ‹_›)]
    exact hgq
  set q' := q.map (algebraMap A (Localization.Away g))
  have : q'.IsPrime :=
    IsLocalization.isPrime_of_isPrime_disjoint (Submonoid.powers g) _ q inferInstance hdisj
  have hq' : q'.comap (algebraMap A (Localization.Away g)) = q :=
    IsLocalization.under_map_of_isPrime_disjoint (Submonoid.powers g) _ inferInstance hdisj
  -- both sides only depend on the localization of `P` at `q`
  have h (X : Type u) [AddCommGroup X] [Module R X] :
      IsWeaklyAssociatedPrime (Localization.Away g) (LocalizedModule.Away g P' ⊗[R] X) q' ↔
        IsWeaklyAssociatedPrime A (P ⊗[R] X) q := by
    rw [isWeaklyAssociatedPrime_tensorProduct_iff_comap (.powers g)
      (LocalizedModule.mkLinearMap (.powers g) P'), hq',
      isWeaklyAssociatedPrime_tensorProduct_iff_maximalIdeal q
        (LocalizedModule.mkLinearMap q.primeCompl P ∘ₗ φ),
      ← isWeaklyAssociatedPrime_tensorProduct_iff_maximalIdeal q
        (LocalizedModule.mkLinearMap q.primeCompl P)]
  have : q'.LiesOver q := ⟨hq'.symm⟩
  have : q'.LiesOver p := .trans _ q _
  exact (h p.ResidueField).1
    (isWeaklyAssociatedPrime_tensorResidueField_of_isWeaklyAssociatedPrime_tensorProduct
      (M := M) p q' ((h M).2 hq))

/-- Let `A` be an `R`-algebra of finite type, `P` a finite `A`-module, and `q` a prime of `A` over
`p` at which `P` is flat over `R`. If `q` is weakly associated to `P ⊗[R] M`, then it is weakly
associated to `P ⊗[R] κ(p)`. -/
theorem isWeaklyAssociatedPrime_tensorResidueField_of_finiteType
    {R A : Type u} [CommRing R] [CommRing A] [Algebra R A] [Algebra.FiniteType R A]
    {P : Type u} [AddCommGroup P] [Module A P] [Module R P] [IsScalarTower R A P]
    [Module.Finite A P]
    {M : Type u} [AddCommGroup M] [Module R M]
    (p : Ideal R) [p.IsPrime] (q : Ideal A) [q.IsPrime] [q.LiesOver p]
    (hflat : Module.Flat R (LocalizedModule q.primeCompl P))
    (hq : IsWeaklyAssociatedPrime A (P ⊗[R] M) q) :
    IsWeaklyAssociatedPrime A (P ⊗[R] p.ResidueField) q := by
  obtain ⟨n, π, hπ⟩ := Algebra.FiniteType.iff_quotient_mvPolynomial''.mp ‹Algebra.FiniteType R A›
  set A₀ := MvPolynomial (Fin n) R with hA₀
  let : Algebra A₀ A := π.toRingHom.toAlgebra
  have hsurj : Function.Surjective (algebraMap A₀ A) := hπ
  have : IsScalarTower R A₀ A := IsScalarTower.of_algebraMap_eq fun r ↦ (π.commutes r).symm
  let : Module A₀ P := Module.compHom P (algebraMap A₀ A)
  have : IsScalarTower A₀ A P := IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl
  have : IsScalarTower R A₀ P := IsScalarTower.of_algebraMap_smul fun r x ↦ by
    rw [← algebraMap_smul A (algebraMap R A₀ r) x, ← IsScalarTower.algebraMap_apply R A₀ A,
      algebraMap_smul]
  have : Module.Finite A₀ A := .of_surjective (Algebra.linearMap A₀ A) hsurj
  have : Module.Finite A₀ P := .trans A P
  set q₀ : Ideal A₀ := q.comap (algebraMap A₀ A) with hq₀
  have : q₀.IsPrime := Ideal.comap_isPrime _ _
  have : q₀.LiesOver p := Ideal.LiesOver.of_eq_comap p π hq₀
  have hsub : Algebra.algebraMapSubmonoid A q₀.primeCompl = q.primeCompl :=
    Ideal.algebraMapSubmonoid_primeCompl_of_liesOver_surjective q q₀ hsurj
  have hup : IsLocalizedModule (Algebra.algebraMapSubmonoid A q₀.primeCompl)
      (LocalizedModule.mkLinearMap q.primeCompl P) := by
    rw [hsub]; infer_instance
  have hloc0 : IsLocalizedModule q₀.primeCompl
      ((LocalizedModule.mkLinearMap q.primeCompl P).restrictScalars A₀) :=
    IsLocalizedModule.restrictScalars (A := A) q₀.primeCompl _
  have hflat₀ : Module.Flat R (LocalizedModule q₀.primeCompl P) :=
    flat_localizedModule_of_isLocalizedModule q₀.primeCompl
      ((LocalizedModule.mkLinearMap q.primeCompl P).restrictScalars A₀)
  exact (isWeaklyAssociatedPrime_comap_iff_of_surjective (A := A₀) (B := A) hsurj
      (L := P ⊗[R] p.ResidueField) q).mpr
    (isWeaklyAssociatedPrime_tensorResidueField_of_finite (A := A₀) (P := P) (M := M) p q₀ hflat₀
      ((isWeaklyAssociatedPrime_comap_iff_of_surjective (A := A₀) (B := A) hsurj q).mp hq))

/-- Let `S` be a localization of an `R`-algebra `A` of finite type, and `N`, flat over `R`, a
localization of a finite module over `S`. Let `q` be a prime of `S` over `p` that is disjoint from
the submonoid of the second localization. If `q` is weakly associated to `N ⊗[R] M`, then it is
weakly associated to `N ⊗[R] κ(p)`. -/
theorem isWeaklyAssociatedPrime_tensorResidueField_of_finiteTypeModel
    (R A S : Type u) [CommRing R] [CommRing A] [CommRing S]
    [Algebra R A] [Algebra R S] [Algebra A S] [IsScalarTower R A S]
    [Algebra.FiniteType R A]
    (P M : Type u) (N₀ : Type w) (N : Type t)
    [AddCommGroup P] [Module A P] [Module R P]
    [IsScalarTower R A P] [Module.Finite A P]
    [AddCommGroup N₀] [Module S N₀] [Module A N₀] [Module R N₀]
    [IsScalarTower A S N₀] [IsScalarTower R A N₀] [IsScalarTower R S N₀]
    [AddCommGroup N] [Module S N] [Module R N] [IsScalarTower R S N]
    [Module.Flat R N]
    [AddCommGroup M] [Module R M]
    (U : Submonoid A) [IsLocalization U S]
    (φ : P →ₗ[A] N₀) [IsLocalizedModule U φ]
    (V : Submonoid S) (f : N₀ →ₗ[S] N) [IsLocalizedModule V f]
    (q : Ideal S) [q.IsPrime] (hV : V ≤ q.primeCompl)
    (hq : IsWeaklyAssociatedPrime S (N ⊗[R] M) q) :
    IsWeaklyAssociatedPrime S (N ⊗[R] (q.comap (algebraMap R S)).ResidueField) q := by
  let qA : Ideal A := q.comap (algebraMap A S)
  let : qA.IsPrime := Ideal.IsPrime.comap _
  let p : Ideal R := q.comap (algebraMap R S)
  let : p.IsPrime := Ideal.IsPrime.comap _
  have hdisj : Disjoint (V : Set S) (q : Set S) :=
    Set.disjoint_left.mpr fun s hs hq ↦ hV hs hq
  have hflatA := flat_localizedModule_of_finiteTypeModel (R := R) (T := A) (S := S) U φ V f q hV
  have : q.LiesOver p := ⟨rfl⟩
  have : q.LiesOver qA := ⟨rfl⟩
  have : qA.LiesOver p := .tower_bot q qA p
  have hM := isWeaklyAssociatedPrime_tensorProduct_iff_of_finiteTypeModel
    (R := R) (A := A) (S := S) (P := P) (N₀ := N₀) (N := N) (M := M)
    U φ V f q hdisj
  have hK := isWeaklyAssociatedPrime_tensorProduct_iff_of_finiteTypeModel
    (R := R) (A := A) (S := S) (P := P) (N₀ := N₀) (N := N)
    (M := p.ResidueField) U φ V f q hdisj
  exact hK.mpr (isWeaklyAssociatedPrime_tensorResidueField_of_finiteType
    (A := A) (P := P) (M := M) p qA hflatA (hM.mp hq))

/-- Let `S` be essentially of finite type over `R`, and `N`, flat over `R`, a localization of a
finite `S`-module. Let `q` be a prime of `S` over `p` that is disjoint from the submonoid. If `q` is
weakly associated to `N ⊗[R] M`, then it is weakly associated to `N ⊗[R] κ(p)`. -/
theorem isWeaklyAssociatedPrime_tensorResidueField_of_essentiallyOfFiniteType
    (R S : Type u) (M : Type u) (N₀ : Type w) (N : Type t)
    [CommRing R] [CommRing S] [Algebra R S]
    [AddCommGroup M] [Module R M]
    [AddCommGroup N₀] [Module S N₀] [Module.Finite S N₀]
    [AddCommGroup N] [Module S N] [Module R N] [IsScalarTower R S N]
    [Module.Flat R N]
    (hfinite : IsEssentiallyOfFiniteType R S (algebraMap R S))
    (V : Submonoid S) (f : N₀ →ₗ[S] N) [IsLocalizedModule V f]
    (q : Ideal S) [q.IsPrime]
    (hdisj : Disjoint (V : Set S) (q : Set S))
    (hq : IsWeaklyAssociatedPrime S (N ⊗[R] M) q) :
    IsWeaklyAssociatedPrime S (N ⊗[R] (q.comap (algebraMap R S)).ResidueField) q := by
  obtain ⟨A, hA, aRA, hFT, U, aAS, hTower, hLoc,
    P, hPAdd, hPA, hPfin, φ, hφ⟩ := exists_finite_type_model hfinite N₀
  let : CommRing A := hA
  let : Algebra R A := aRA
  let : Algebra.FiniteType R A := hFT
  let : Algebra A S := aAS
  have hcomp : (algebraMap A S).comp (algebraMap R A) = algebraMap R S := by
    ext r
    let : Algebra R S := (algebraMap R S).toAlgebra
    let : IsScalarTower R A S := hTower
    exact (IsScalarTower.algebraMap_apply R A S r).symm
  let : IsScalarTower R A S := IsScalarTower.of_algebraMap_eq' hcomp.symm
  let : IsLocalization U S := hLoc
  let : AddCommGroup P := hPAdd
  let : Module A P := hPA
  let : Module.Finite A P := hPfin
  let : Module R P := Module.compHom P (algebraMap R A)
  let : IsScalarTower R A P := IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl
  let : Module A N₀ := Module.compHom N₀ (algebraMap A S)
  let : IsScalarTower A S N₀ := IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl
  let : Module R N₀ := Module.compHom N₀ (algebraMap R A)
  let : IsScalarTower R A N₀ := IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl
  let : IsScalarTower R S N₀ := IsScalarTower.of_algebraMap_smul fun r m ↦ by
    change algebraMap R S r • m = algebraMap A S (algebraMap R A r) • m
    simp [← hcomp]
  let : IsLocalizedModule U φ := hφ
  have hV : V ≤ q.primeCompl := fun s hs ↦ Set.disjoint_left.mp hdisj hs
  exact isWeaklyAssociatedPrime_tensorResidueField_of_finiteTypeModel
    R A S P M N₀ N U φ V f q hV hq

/-- Let `S` be essentially of finite type over `R`, `N` a finite `S`-module flat over `R`, and `q` a
prime of `S` over `p`. If `q` is weakly associated to `N ⊗[R] M`, then it is weakly associated to
`N ⊗[R] κ(p)`. -/
theorem isWeaklyAssociatedPrime_tensorResidueField_of_finiteModule
    (R S M N : Type u) [CommRing R] [CommRing S] [Algebra R S]
    [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module S N] [Module R N] [IsScalarTower R S N]
    [Module.Finite S N] [Module.Flat R N]
    (hfinite : IsEssentiallyOfFiniteType R S (algebraMap R S))
    (q : Ideal S) [q.IsPrime]
    (hq : IsWeaklyAssociatedPrime S (N ⊗[R] M) q) :
    IsWeaklyAssociatedPrime S (N ⊗[R] (q.comap (algebraMap R S)).ResidueField) q := by
  have hunits : (⊥ : Submonoid S) ≤ IsUnit.submonoid S := fun s hs ↦ by
    rw [Submonoid.mem_bot] at hs
    subst hs
    exact isUnit_one
  have : IsLocalization (⊥ : Submonoid S) S := IsLocalization.self hunits
  have : IsLocalizedModule (⊥ : Submonoid S) (LinearMap.id : N →ₗ[S] N) :=
    isLocalizedModule_id (⊥ : Submonoid S) N S
  have hdisj : Disjoint ((⊥ : Submonoid S) : Set S) (q : Set S) :=
    Set.disjoint_left.mpr fun s hs hsq ↦ by
      rw [SetLike.mem_coe, Submonoid.mem_bot] at hs
      subst hs
      exact (show q.IsPrime from inferInstance).ne_top ((Ideal.eq_top_iff_one q).mpr hsq)
  exact isWeaklyAssociatedPrime_tensorResidueField_of_essentiallyOfFiniteType
    R S M N N hfinite (⊥ : Submonoid S) LinearMap.id q hdisj hq

end DCAG.WeaklyAssociatedPrimes
