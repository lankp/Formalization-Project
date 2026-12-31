/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/MoreMorphisms/RelativeAssassin/FibrewiseContainment.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules, docstrings and
proofs.
-/
module

public import Preliminaries.ModulesOnSites.Sheaf.Abelian
public import Preliminaries.ModulesOnSites.Topologies.ModuleTypesOnSite
public import Preliminaries.SheavesOfModules.SectionsColimit.Basic
public import Preliminaries.SheavesOnSpaces.ClosedImmersion.RingedSpaceComorphism
public import SchemeTheory.Descent.FpqcLocalAtTarget
public import SchemeTheory.Divisors.Descent.LocalOnTarget.RegularImmersion
public import SchemeTheory.Divisors.FlatBaseChange
public import SchemeTheory.Divisors.KoszulRegularIdealSheaf.Algebra
public import SchemeTheory.Divisors.Norm.NonvanishingLocus
public import SchemeTheory.MoreOnFlatness.EtaleLocalization.PullbackOpen
public import SchemeTheory.MoreOnMorphisms.FibrewiseDense
public import SchemeTheory.MoreOnMorphisms.RelativeAssassin.FiberBaseChange
public import SchemeTheory.MorphismsOfSchemes.Affine.FiberMaximalSpectrum
public import SchemeTheory.MorphismsOfSchemes.AssociatedPointsPullback
public import SchemeTheory.MorphismsOfSchemes.Closure.ImmersionImage
public import SchemeTheory.MorphismsOfSchemes.UniversalHomeomorphism.Reduction
public import SchemeTheory.PropertiesOfSchemes.FiniteTypePullbackScheme

/-!
# Fibrewise containment of associated points in an open subscheme

## Main results

* `DCAG.Divisors.exists_open_associatedPoints_fiber_subset`: if the associated points of `F` in the
  generic fibre are in the open `U`, so are those in the fibres over a nonempty open of the base.

## References

* [Stacks Project, Tag 05KP](05KP)
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry TensorProduct

universe u

namespace DCAG.Divisors

attribute [local instance] Algebra.TensorProduct.rightAlgebra

section Algebraic

variable {A B N : Type u} [CommRing A] [CommRing B] [Algebra A B]
  [AddCommGroup N] [Module B N] [Module A N] [IsScalarTower A B N]
  {K : Type u} [CommRing K] [Algebra A K]

/-- Let `0` be the only element of `M` annihilated by all `g j`.  Then a prime that contains all `g
j` is not the annihilator of an element of `M`. -/
private theorem false_of_forall_mem_colon_eq {R : Type*} [CommRing R] {M : Type*} [AddCommGroup M]
    [Module R M] {ι : Type*} (g : ι → R) (hinj : ∀ ξ : M, (∀ j, g j • ξ = 0) → ξ = 0)
    {P : Ideal R} (hP : P.IsPrime) {w : M} (hw : (⊥ : Submodule R M).colon {w} = P)
    (hg : ∀ j, g j ∈ P) : False := by
  have hw0 : w = 0 := hinj w fun j ↦
    Submodule.mem_bot R |>.mp (Submodule.mem_colon_singleton.mp (hw ▸ hg j))
  rw [hw0, Submodule.colon_singleton_zero] at hw
  exact hP.ne_top hw.symm

/-- Let `M` be a module over a Noetherian ring.  The element `0` is the only one annihilated by all
`g j` if and only if no associated prime of `M` contains all `g j`. -/
theorem forall_smul_eq_zero_imp_eq_zero_iff {R : Type*} [CommRing R] [IsNoetherianRing R]
    {M : Type*} [AddCommGroup M] [Module R M] {ι : Type*} (g : ι → R) :
    (∀ ξ : M, (∀ j, g j • ξ = 0) → ξ = 0) ↔
      ∀ p : Ideal R, IsStrictlyAssociatedPrime R M p → ∃ j, g j ∉ p := by
  constructor
  · rintro hinj p ⟨hp, w, hw⟩
    by_contra hcon
    push Not at hcon
    exact false_of_forall_mem_colon_eq g hinj hp (Submodule.colon_span.symm.trans hw) hcon
  · intro hall ξ hξ
    by_contra hne
    have hnt : Nontrivial (Submodule.span R {ξ}) :=
      ⟨⟨⟨ξ, Submodule.mem_span_singleton_self ξ⟩, 0, by simpa using hne⟩⟩
    obtain ⟨p, hp⟩ := associatedPrimes.nonempty R (Submodule.span R {ξ})
    have hpM : p ∈ associatedPrimes R M :=
      associatedPrimes.subset_of_injective
        (f := (Submodule.span R {ξ}).subtype) Subtype.val_injective hp
    obtain ⟨j, hj⟩ := hall p ((isAssociatedPrimeStacks_iff_mem_associatedPrimes p).mpr hpM)
    obtain ⟨-, w, hwspan⟩ :=
      (isAssociatedPrimeStacks_iff_mem_associatedPrimes (M := Submodule.span R {ξ}) p).mpr hp
    obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.mp w.2
    refine hj ?_
    rw [← hwspan]
    refine Submodule.mem_colon_span_singleton.mpr (Submodule.mem_bot R |>.mpr ?_)
    refine Subtype.ext ?_
    simpa using (show g j • (w : M) = 0 by rw [← hr, smul_comm, hξ j, smul_zero])

/-- The isomorphism `(B ⊗[A] K) ⊗[B] N ≃ N ⊗[A] K`. -/
noncomputable def fiberBaseChangeEquiv (K : Type u) [CommRing K] [Algebra A K] :
    (B ⊗[A] K) ⊗[B] N ≃ₗ[B] N ⊗[A] K :=
  (TensorProduct.comm B _ N).trans (AlgebraTensorModule.cancelBaseChange A B B N K)

/-- An isomorphism of the right factor is compatible with the action of `B` on `N ⊗[A] K`. -/
theorem congrRight_smul {K' : Type u} [CommRing K'] [Algebra A K'] (ψ : K ≃ₗ[A] K') (b : B)
    (ξ : N ⊗[A] K) :
    TensorProduct.congr (LinearEquiv.refl A N) ψ (b • ξ)
      = b • TensorProduct.congr (LinearEquiv.refl A N) ψ ξ := by
  induction ξ using TensorProduct.inductionOn with
  | tmul n c => simp [TensorProduct.smul_tmul']
  | add x y hx hy => simp [hx, hy]

/-- A prime `q` of `B` over `p` that is the annihilator of an element of `N ⊗ κ(p)` is in the
relative assassin of `N`. -/
theorem mem_relativeAssassin_of_comap_eq {q : PrimeSpectrum B} {p : PrimeSpectrum A}
    (hp : PrimeSpectrum.comap (algebraMap A B) q = p)
    (m : N ⊗[A] p.asIdeal.ResidueField)
    (hm : (⊥ : Submodule B (N ⊗[A] p.asIdeal.ResidueField)).colon {m} = q.asIdeal) :
    q ∈ Module.relativeAssassin A B N := by
  subst hp
  exact ⟨m, hm⟩

variable [IsDomain A]

/-- A prime of `B ⊗ κ(0)` lies over the prime `0` of `A`. -/
private theorem comap_comap_eq_bot (P : Ideal (B ⊗[A] (⊥ : Ideal A).ResidueField)) [P.IsPrime] :
    (P.comap (algebraMap B _)).comap (algebraMap A B) = ⊥ := by
  rw [Ideal.comap_comap, ← IsScalarTower.algebraMap_eq A B,
    IsScalarTower.algebraMap_eq A (⊥ : Ideal A).ResidueField, ← Ideal.comap_comap,
    Ideal.eq_bot_of_prime (P.comap (algebraMap (⊥ : Ideal A).ResidueField _))]
  exact Ideal.ext fun a ↦ Ideal.mem_bot.trans Ideal.algebraMap_residueField_eq_zero

/-- The inverse image in `B` of an associated prime of the generic fibre of `N` is in the relative
assassin of `N`. -/
private theorem comap_mem_relativeAssassin {P : Ideal (B ⊗[A] (⊥ : Ideal A).ResidueField)}
    (hP : IsStrictlyAssociatedPrime (B ⊗[A] (⊥ : Ideal A).ResidueField)
      ((B ⊗[A] (⊥ : Ideal A).ResidueField) ⊗[B] N) P) :
    (⟨P.comap (algebraMap B _), have := hP.1; Ideal.comap_isPrime _ _⟩ : PrimeSpectrum B) ∈
      Module.relativeAssassin A B N := by
  obtain ⟨hP, z, hz⟩ := hP
  let e := fiberBaseChangeEquiv (A := A) (B := B) (N := N) (⊥ : Ideal A).ResidueField
  refine mem_relativeAssassin_of_comap_eq (p := ⟨⊥, Ideal.isPrime_bot⟩)
    (PrimeSpectrum.ext (comap_comap_eq_bot P)) (e z) (Ideal.ext fun b ↦ ?_)
  rw [Submodule.mem_colon_singleton, Submodule.mem_bot, Ideal.mem_comap, ← hz,
    Submodule.mem_colon_span_singleton, Submodule.mem_bot, ← e.map_smul, algebraMap_smul _ b z]
  exact map_eq_zero_iff _ e.injective

variable [Algebra.FiniteType A B]

/-- Let no prime of the relative assassin of `N` over the generic point of `A` contain all `g j`.
Then `0` is the only element of the generic fibre of `N` annihilated by all `g j`. -/
theorem forall_smul_eq_zero_of_generic_relativeAssassin {m : ℕ} (g : Fin m → B)
    (hgen : ∀ q ∈ Module.relativeAssassin A B N,
      PrimeSpectrum.comap (algebraMap A B) q = ⟨⊥, Ideal.isPrime_bot⟩ → ∃ j, g j ∉ q.asIdeal) :
    ∀ ξ : N ⊗[A] (⊥ : Ideal A).ResidueField, (∀ j, g j • ξ = 0) → ξ = 0 := by
  have : IsNoetherianRing ((⊥ : Ideal A).ResidueField ⊗[A] B) :=
    Algebra.FiniteType.isNoetherianRing (⊥ : Ideal A).ResidueField _
  have : IsNoetherianRing (B ⊗[A] (⊥ : Ideal A).ResidueField) :=
    isNoetherianRing_of_ringEquiv _
      (Algebra.TensorProduct.comm A (⊥ : Ideal A).ResidueField B).toRingEquiv
  have key : ∀ z : (B ⊗[A] (⊥ : Ideal A).ResidueField) ⊗[B] N,
      (∀ j, algebraMap B (B ⊗[A] (⊥ : Ideal A).ResidueField) (g j) • z = 0) → z = 0 :=
    (forall_smul_eq_zero_imp_eq_zero_iff _).mpr fun P hP ↦
      have := hP.1
      hgen _ (comap_mem_relativeAssassin hP) (PrimeSpectrum.ext (comap_comap_eq_bot P))
  intro ξ hξ
  let e := fiberBaseChangeEquiv (A := A) (B := B) (N := N) (⊥ : Ideal A).ResidueField
  exact e.symm.map_eq_zero_iff.mp (key _ fun j ↦ by
    rw [algebraMap_smul, ← e.symm.map_smul, hξ j, map_zero])

/-- Let `B` be of finite type over a domain `A`, and `N` a finite `B`-module.  Let no prime of the
relative assassin of `N` over the generic point of `A` contain all `g j`.  Then there is `h ≠ 0` in
`A` such that the same holds for the primes over the points of `D(h)`. -/
theorem exists_ne_zero_forall_relativeAssassin_exists_notMem [Module.Finite B N] {m : ℕ}
    (g : Fin m → B)
    (hgen : ∀ q ∈ Module.relativeAssassin A B N,
      PrimeSpectrum.comap (algebraMap A B) q = ⟨⊥, Ideal.isPrime_bot⟩ → ∃ j, g j ∉ q.asIdeal) :
    ∃ h : A, h ≠ 0 ∧ ∀ q ∈ Module.relativeAssassin A B N,
      h ∉ (PrimeSpectrum.comap (algebraMap A B) q).asIdeal → ∃ j, g j ∉ q.asIdeal := by
  have hfield : (⊥ : Ideal A).ResidueField ≃ₐ[A] FractionRing A :=
    IsLocalization.algEquiv (nonZeroDivisors A) _ _
  let e := TensorProduct.congr (LinearEquiv.refl A N) hfield.symm.toLinearEquiv
  have hinj : Function.Injective (LinearMap.lTensor (FractionRing A)
      ((Module.smulTuple (N := N) g).restrictScalars A)) :=
    (Module.injective_lTensor_smulTuple_iff g).mpr fun ξ hξ ↦ e.map_eq_zero_iff.mp
      (forall_smul_eq_zero_of_generic_relativeAssassin g hgen (e ξ) fun j ↦ by
        rw [← congrRight_smul, hξ j, map_zero])
  obtain ⟨h, hh0, hall⟩ := Algebra.exists_ne_zero_forall_injective_lTensor _ hinj
  refine ⟨h, hh0, fun q hq hhq ↦ ?_⟩
  by_contra hcon
  push Not at hcon
  have hunit : IsUnit (algebraMap A
      (PrimeSpectrum.comap (algebraMap A B) q).asIdeal.ResidueField h) :=
    isUnit_iff_ne_zero.mpr fun h0 ↦ hhq (Ideal.algebraMap_residueField_eq_zero.mp h0)
  obtain ⟨ξ, hξ⟩ := hq
  exact false_of_forall_mem_colon_eq g
    ((Module.injective_lTensor_smulTuple_iff g).mp (hall _ hunit)) q.2 hξ hcon

end Algebraic

section Geometric

/-- The associated points of `F` in the fibre over `y` are in `U` if and only if the points over `y`
of the relative assassin of `F` are in `U`. -/
theorem associatedPoints_fiber_subset_iff_forall_relativeAssassin {X Y : Scheme.{u}}
    (f : X ⟶ Y) (F : X.Modules) (U : X.Opens) (y : Y) :
    associatedPoints ((Scheme.Modules.pullback (f.fiberι y)).obj F) ⊆
        (f.fiberι y) ⁻¹' (U : Set X) ↔
      ∀ x ∈ relativeAssassin f F, f x = y → x ∈ U := by
  constructor
  · intro hsub x hx hxy
    obtain ⟨z, hz⟩ : x ∈ Set.range (f.fiberι y) := by rwa [f.range_fiberι]
    simpa [hz] using
      hsub ((mem_associatedPoints_fiber_iff_mem_relativeAssassin f F y z).mpr (hz ▸ hx))
  · intro h z hz
    exact h _ ((mem_associatedPoints_fiber_iff_mem_relativeAssassin f F y z).mp hz)
      (f.apply_fiberι y z)

/-- For affine opens `V` of `Y` and `W` of `X` over `V`, let the points of `U ∩ W` over `η` be
covered by the basic opens of the `g j`, and let the points of the relative assassin of `F` over `η`
be in `U`.  Then no prime of the relative assassin of `Γ(F, W)` over the prime of `η` contains all
`g j`. -/
private theorem exists_notMem_of_comap_eq_primeIdealOf {X Y : Scheme.{u}} (f : X ⟶ Y)
    (F : X.Modules) [F.IsQuasicoherent] {V : Y.Opens} (hV : IsAffineOpen V) {W : X.Opens}
    (hW : IsAffineOpen W) (hWV : W ≤ f ⁻¹ᵁ V) (U : X.Opens) {η : Y} (hηV : η ∈ V)
    (hgen : ∀ x ∈ relativeAssassin f F, f x = η → x ∈ U)
    {m : ℕ} (g : Fin m → Γ(X, W))
    (hgcov : ∀ x ∈ W, x ∈ U → f x = η → ∃ j, x ∈ X.basicOpen (g j)) :
    letI : Algebra Γ(Y, V) Γ(X, W) := (f.appLE V W hWV).hom.toAlgebra
    letI : Module Γ(Y, V) Γ(F, W) := Module.compHom Γ(F, W) (f.appLE V W hWV).hom
    haveI := IsScalarTower.of_compHom Γ(Y, V) Γ(X, W) Γ(F, W)
    ∀ q ∈ Module.relativeAssassin Γ(Y, V) Γ(X, W) Γ(F, W),
      PrimeSpectrum.comap (algebraMap Γ(Y, V) Γ(X, W)) q = hV.primeIdealOf ⟨η, hηV⟩ →
      ∃ j, g j ∉ q.asIdeal := by
  let _ : Algebra Γ(Y, V) Γ(X, W) := (f.appLE V W hWV).hom.toAlgebra
  let _ : Module Γ(Y, V) Γ(F, W) := Module.compHom Γ(F, W) (f.appLE V W hWV).hom
  have := IsScalarTower.of_compHom Γ(Y, V) Γ(X, W) Γ(F, W)
  intro q hq hq0
  obtain ⟨⟨x, hx⟩, rfl⟩ := hW.primeIdealOf_surjective q
  have hxass : x ∈ relativeAssassin f F :=
    mem_relativeAssassin_of_mem_relativeAssassin_sections f F W V hW hV hWV hx hq
  have hfx : f x = η := congrArg Subtype.val (hV.primeIdealOf_injective
    ((IsAffineOpen.comap_primeIdealOf_appLE V hV W hW hWV hx).symm.trans hq0))
  obtain ⟨j, hj⟩ := hgcov x hx (hgen x hxass hfx) hfx
  exact ⟨j, (IsAffineOpen.mem_basicOpen_iff_notMem_primeIdealOf hW (g j) ⟨x, hx⟩).mp hj⟩

/-- Let `V` be an affine open of `Y` with `Γ(Y, V)` a domain and `η` its generic point, and `W` an
affine open of `X` over `V`.  Let the points of `U ∩ W` over `η` be covered by basic opens in `U`,
and let the points of the relative assassin of `F` over `η` be in `U`.  Then there is `a ≠ 0` in
`Γ(Y, V)` such that the points of the relative assassin in `W` over `D(a)` are in `U`. -/
theorem exists_ne_zero_forall_mem_of_chart {X Y : Scheme.{u}} (f : X ⟶ Y) (F : X.Modules)
    [F.IsQuasicoherent] {V : Y.Opens} (hV : IsAffineOpen V) {W : X.Opens} (hW : IsAffineOpen W)
    (hWV : W ≤ f ⁻¹ᵁ V) (U : X.Opens) {η : Y} (hηV : η ∈ V)
    (hfib : ∀ s : Y, IsLocallyNoetherian (f.fiber s)) (hdom : IsDomain Γ(Y, V))
    (hbot : (hV.primeIdealOf ⟨η, hηV⟩).asIdeal = ⊥)
    (hFT : (f.appLE V W hWV).hom.FiniteType)
    (hfin : Module.Finite Γ(X, W) Γ(F, W))
    (hgen : ∀ x ∈ relativeAssassin f F, f x = η → x ∈ U)
    {m : ℕ} (g : Fin m → Γ(X, W)) (hgU : ∀ j, X.basicOpen (g j) ≤ U)
    (hgcov : ∀ x ∈ W, x ∈ U → f x = η → ∃ j, x ∈ X.basicOpen (g j)) :
    ∃ a : Γ(Y, V), a ≠ 0 ∧ ∀ y ∈ Y.basicOpen a,
      ∀ x ∈ relativeAssassin f F, f x = y → x ∈ W → x ∈ U := by
  let : Algebra Γ(Y, V) Γ(X, W) := (f.appLE V W hWV).hom.toAlgebra
  let : Module Γ(Y, V) Γ(F, W) := Module.compHom Γ(F, W) (f.appLE V W hWV).hom
  have : IsScalarTower Γ(Y, V) Γ(X, W) Γ(F, W) :=
    IsScalarTower.of_compHom Γ(Y, V) Γ(X, W) Γ(F, W)
  have : Algebra.FiniteType Γ(Y, V) Γ(X, W) := hFT
  have hη : hV.primeIdealOf ⟨η, hηV⟩ = ⟨⊥, Ideal.isPrime_bot⟩ := PrimeSpectrum.ext hbot
  obtain ⟨a, ha0, hall⟩ := exists_ne_zero_forall_relativeAssassin_exists_notMem (A := Γ(Y, V))
    (N := Γ(F, W)) g fun q hq hq0 ↦ exists_notMem_of_comap_eq_primeIdealOf f F hV hW hWV U hηV
      hgen g hgcov q hq (hq0.trans hη.symm)
  refine ⟨a, ha0, fun y hy x hx hxy hxW ↦ ?_⟩
  have hq := (mem_relativeAssassin_sections_iff_of_locallyNoetherian_fibers
    f F W V hW hV hWV hfib hxW).mpr hx
  have hay : a ∉ (hV.primeIdealOf ⟨f x, hWV hxW⟩).asIdeal :=
    (IsAffineOpen.mem_basicOpen_iff_notMem_primeIdealOf hV a ⟨f x, hWV hxW⟩).mp (hxy ▸ hy)
  rw [← IsAffineOpen.comap_primeIdealOf_appLE V hV W hW hWV hxW] at hay
  obtain ⟨j, hj⟩ := hall _ hq hay
  exact hgU j ((IsAffineOpen.mem_basicOpen_iff_notMem_primeIdealOf hW (g j) ⟨x, hxW⟩).mpr hj)

/-- In an affine open of an integral scheme, the prime ideal of the generic point is `0`. -/
theorem primeIdealOf_eq_bot_of_isGenericPoint {Y : Scheme.{u}} [IsIntegral Y] {V : Y.Opens}
    (hV : IsAffineOpen V) {η : Y} (hη : IsGenericPoint η Set.univ) (hηV : η ∈ V) :
    (hV.primeIdealOf ⟨η, hηV⟩).asIdeal = ⊥ := by
  have hneV : Nonempty V := ⟨⟨η, hηV⟩⟩
  have hdom : IsDomain Γ(Y, V) := IsIntegral.component_integral V
  have hηg : η = genericPoint Y := hη.eq (genericPoint_spec Y)
  have h2 : IsGenericPoint (⟨⊥, Ideal.isPrime_bot⟩ : PrimeSpectrum Γ(Y, V)) Set.univ := by
    have hcl : closure {(⟨⊥, Ideal.isPrime_bot⟩ : PrimeSpectrum Γ(Y, V))} = Set.univ := by
      rw [PrimeSpectrum.closure_singleton]
      simp
    exact hcl
  have h1 : hV.primeIdealOf ⟨η, hηV⟩ = genericPoint (Spec Γ(Y, V)) := by
    subst hηg
    exact hV.primeIdealOf_genericPoint
  rw [h1, congrArg PrimeSpectrum.asIdeal ((genericPoint_spec (Spec Γ(Y, V))).eq h2)]

/-- Let `f` be of finite type, `V` an affine open of `Y` with `Γ(Y, V)` a domain and `η` its generic
point, and `W` an affine open of `X` over `V`.  Let the points of the relative assassin of `F` over
`η` be in `U`.  Then there is `a ≠ 0` in `Γ(Y, V)` such that those in `W` over `D(a)` are in `U`. -/
theorem exists_ne_zero_forall_mem_of_affine_le {X Y : Scheme.{u}} (f : X ⟶ Y) (F : X.Modules)
    [LocallyOfFiniteType f] [QuasiCompact f] [F.IsQuasicoherent] [F.IsFiniteType]
    (U : X.Opens) {V : Y.Opens} (hV : IsAffineOpen V) {η : Y} (hηV : η ∈ V)
    (hdom : IsDomain Γ(Y, V)) (hbot : (hV.primeIdealOf ⟨η, hηV⟩).asIdeal = ⊥)
    (hgen : ∀ x ∈ relativeAssassin f F, f x = η → x ∈ U) {W : X.Opens} (hW : IsAffineOpen W)
    (hWV : W ≤ f ⁻¹ᵁ V) :
    ∃ a : Γ(Y, V), a ≠ 0 ∧ ∀ y ∈ Y.basicOpen a,
      ∀ x ∈ relativeAssassin f F, f x = y → x ∈ W → x ∈ U := by
  have hfib : ∀ s : Y, IsLocallyNoetherian (f.fiber s) := fun s ↦
    isLocallyNoetherian_fiber_of_locallyOfFiniteType f s
  have hnoeth : IsLocallyNoetherian (f.fiber η) := hfib η
  have : IsNoetherian (f.fiber η) := ⟨⟩
  set S : Set X := f.fiberι η '' ((f.fiberι η) ⁻¹' ((U : Set X) ∩ (W : Set X)))
  have hS : IsCompact S :=
    (TopologicalSpace.NoetherianSpace.isCompact _).image (f.fiberι η).continuous
  have hcov : S ⊆ ⋃ r : {r : Γ(X, W) // X.basicOpen r ≤ U}, (X.basicOpen r.1 : Set X) := by
    rintro x ⟨z, hz, rfl⟩
    obtain ⟨r, hrU, hxr⟩ := hW.exists_basicOpen_le (V := U) ⟨_, hz.1⟩ hz.2
    exact Set.mem_iUnion.mpr ⟨⟨r, hrU⟩, hxr⟩
  obtain ⟨t, ht⟩ := hS.elim_finite_subcover
    (fun r : {r : Γ(X, W) // X.basicOpen r ≤ U} ↦ (X.basicOpen r.1 : Set X))
    (fun r ↦ (X.basicOpen r.1).isOpen) hcov
  refine exists_ne_zero_forall_mem_of_chart f F hV hW hWV U hηV hfib hdom hbot
    (f.finiteType_appLE hV hW hWV) (moduleFinite_sections_on_affine F W hW) hgen
    (fun j : Fin t.card ↦ ((t.equivFin.symm j : {r : Γ(X, W) // X.basicOpen r ≤ U})).1)
    (fun j ↦ (t.equivFin.symm j : {r : Γ(X, W) // X.basicOpen r ≤ U}).2) ?_
  intro x hxW hxU hxη
  obtain ⟨z, hz⟩ : x ∈ Set.range (f.fiberι η) := by rwa [f.range_fiberι]
  have hxS : x ∈ S := ⟨z, by rw [Set.mem_preimage, hz]; exact ⟨hxU, hxW⟩, hz⟩
  obtain ⟨r, hr, hxr⟩ := Set.mem_iUnion₂.mp (ht hxS)
  exact ⟨t.equivFin ⟨r, hr⟩, by simpa using hxr⟩

/-- Let `f` be of finite type with integral target, and let the points of the relative assassin of
`F` over the generic point be in `U`.  Then so are those over an open neighbourhood of the generic
point. -/
theorem exists_mem_open_forall_relativeAssassin_of_isIntegral {X Y : Scheme.{u}} (f : X ⟶ Y)
    (F : X.Modules) [LocallyOfFiniteType f] [QuasiCompact f] [F.IsQuasicoherent]
    [F.IsFiniteType] [IsIntegral Y] (U : X.Opens) {η : Y} (hη : IsGenericPoint η Set.univ)
    (hgen : ∀ x ∈ relativeAssassin f F, f x = η → x ∈ U) :
    ∃ V : Y.Opens, η ∈ V ∧ ∀ y ∈ V, ∀ x ∈ relativeAssassin f F, f x = y → x ∈ U := by
  obtain ⟨_, ⟨V, hV, rfl⟩, hηV, -⟩ :=
    Y.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ η) isOpen_univ
  have : Nonempty V := ⟨⟨η, hηV⟩⟩
  have hbot := primeIdealOf_eq_bot_of_isGenericPoint hV hη hηV
  obtain ⟨t, ht, hU⟩ := isCompact_and_isOpen_iff_finite_and_eq_biUnion_affineOpens.mp
    ⟨f.isCompact_preimage hV.isCompact, (f ⁻¹ᵁ V).isOpen⟩
  have := ht.to_subtype
  have hchart (W : t) : ∃ a : Γ(Y, V), a ≠ 0 ∧ ∀ y ∈ Y.basicOpen a,
      ∀ x ∈ relativeAssassin f F, f x = y → x ∈ W.1.1 → x ∈ U :=
    exists_ne_zero_forall_mem_of_affine_le f F U hV hηV (IsIntegral.component_integral V) hbot
      hgen W.1.2 fun _ hx ↦ hU.ge (Set.mem_biUnion W.2 hx)
  choose a ha0 ha using hchart
  refine ⟨⟨(V : Set Y) ∩ ⋂ W, (Y.basicOpen (a W) : Set Y),
      V.isOpen.inter (isOpen_iInter_of_finite fun W ↦ (Y.basicOpen (a W)).isOpen)⟩,
    ⟨hηV, Set.mem_iInter.mpr fun W ↦
      (IsAffineOpen.mem_basicOpen_iff_notMem_primeIdealOf hV (a W) ⟨η, hηV⟩).mpr
      (by rw [hbot]; simpa using ha0 W)⟩, ?_⟩
  rintro y ⟨hyV, hy⟩ x hx rfl
  obtain ⟨W, hW, hxW⟩ := Set.mem_iUnion₂.mp (hU.le hyV)
  exact ha ⟨W, hW⟩ _ (Set.mem_iInter.mp hy ⟨W, hW⟩) x hx rfl hxW

/-- Let `f : X ⟶ Y` be of finite type with `Y` irreducible, `F` a quasi-coherent module of finite
type on `X`, and `U` an open of `X`.  If the associated points of `F` in the generic fibre are in
`U`, so are those in the fibres over a nonempty open of `Y`. -/
@[stacks 05KP]
theorem exists_open_associatedPoints_fiber_subset {X Y : Scheme.{u}} (f : X ⟶ Y)
    (F : X.Modules) [LocallyOfFiniteType f] [QuasiCompact f] [F.IsQuasicoherent]
    [F.IsFiniteType] [IrreducibleSpace Y] (U : X.Opens) (η : Y)
    (hη : IsGenericPoint η Set.univ)
    (hηU : associatedPoints ((Scheme.Modules.pullback (f.fiberι η)).obj F) ⊆
      (f.fiberι η) ⁻¹' (U : Set X)) :
    ∃ V : Y.Opens, (V : Set Y).Nonempty ∧ ∀ y ∈ V,
      associatedPoints ((Scheme.Modules.pullback (f.fiberι y)).obj F) ⊆
        (f.fiberι y) ⁻¹' (U : Set X) := by
  let r := Y.nilradical.subschemeι
  have hr : UniversalHomeomorphism r := inferInstance
  have hb : IsHomeomorph r := hr.universally_isHomeomorph _ _ _ IsPullback.of_id_snd
  let e : Y.nilradical.subscheme ≃ₜ Y := hb.homeomorph r
  have : IsReduced Y.nilradical.subscheme := isReduced_nilradical_subscheme Y
  have : IrreducibleSpace Y.nilradical.subscheme := e.irreducibleSpace_iff.mpr inferInstance
  have : IsIntegral Y.nilradical.subscheme :=
    isIntegral_of_irreducibleSpace_of_isReduced Y.nilradical.subscheme
  obtain ⟨η, rfl⟩ := e.surjective η
  have hη' : IsGenericPoint η Set.univ := by
    simpa [e.symm.surjective.range_eq] using hη.image e.symm.continuous
  have key (y : Y.nilradical.subscheme) :=
    (DCAG.RelativeAssassin.associatedPoints_fiber_subset_preimage_iff_baseChange f F U r y).trans
      (associatedPoints_fiber_subset_iff_forall_relativeAssassin (Limits.pullback.snd f r)
        ((Scheme.Modules.pullback (Limits.pullback.fst f r)).obj F)
        (Limits.pullback.fst f r ⁻¹ᵁ U) y)
  obtain ⟨V, hηV, hV⟩ :=
    exists_mem_open_forall_relativeAssassin_of_isIntegral _ _ _ hη' ((key η).mp hηU)
  refine ⟨⟨r '' (V : Set Y.nilradical.subscheme), hb.isOpenMap _ V.isOpen⟩, ⟨r η, η, hηV, rfl⟩, ?_⟩
  rintro _ ⟨y, hy, rfl⟩
  exact (key y).mpr (hV y hy)

end Geometric

end DCAG.Divisors
