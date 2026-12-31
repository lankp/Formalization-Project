/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Divisors/AssociatedPoints/AffineComparison.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library.
-/
module

public import Mathlib.RingTheory.Ideal.AssociatedPrime.Localization
public import Mathlib.AlgebraicGeometry.Noetherian
public import SchemeTheory.Divisors.Flatness.WeaklyAssociated
public import SchemeTheory.Schemes.Points.ModuleStalkSpecialization

/-!
# Associated points on an affine open

For a quasi-coherent sheaf `F` and an affine open `U`, the associated points of `F` in `U` are
compared with the associated primes of the `Γ(X, U)`-module `Γ(F, U)`.

## Main results

* `AlgebraicGeometry.isAssociatedPoint_of_isAssociatedPrime_sections`: an associated prime gives an
  associated point.
* `AlgebraicGeometry.isAssociatedPrime_sections_of_isAssociatedPoint_of_fg`: the converse, for a
  finitely generated prime.
* `AlgebraicGeometry.isAssociatedPrime_sections_iff_isAssociatedPoint_of_isLocallyNoetherian`: the
  equivalence on a locally Noetherian scheme.
* `AlgebraicGeometry.isWeaklyAssociatedPrime_iff_isWeaklyAssociatedPoint`: the equivalence for
  weakly associated points, on every scheme.

## References

* [Stacks Project, Tag 02OK](https://stacks.math.columbia.edu/tag/02OK)
* [Stacks Project, Tag 056M](https://stacks.math.columbia.edu/tag/056M)
-/

@[expose] public section

open CategoryTheory Opposite TopologicalSpace
open DCAG.ModuleStalkSpecialization (germₗ isLocalizedModule_germₗ sectionsStalkModule)

universe u

namespace AlgebraicGeometry

/-- If a prime is associated to a module, then the maximal ideal of the local ring at that prime is
associated to the localized module. -/
private lemma isAssociatedPrimeStacks_maximalIdeal_of_isLocalizedModule {R S M N : Type*}
    [CommRing R] [CommRing S]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] [Algebra R S] [IsLocalRing S]
    [Module S N] [tower : IsScalarTower R S N] (p : Ideal R) [p.IsPrime]
    [IsLocalization.AtPrime S p] (f : M →ₗ[R] N) [loc : IsLocalizedModule p.primeCompl f]
    (h : IsStrictlyAssociatedPrime R M p) :
    IsStrictlyAssociatedPrime S N (IsLocalRing.maximalIdeal S) := by
  obtain ⟨hp, m, hm⟩ := h
  have hann (a : R) : a • m = 0 ↔ a ∈ p := by
    rw [← hm, Submodule.mem_colon_span_singleton, Submodule.mem_bot]
  refine ⟨(IsLocalRing.maximalIdeal.isMaximal _).isPrime, f m, ?_⟩
  ext z
  obtain ⟨r, s, rfl⟩ := IsLocalization.exists_mk'_eq p.primeCompl z
  rw [Submodule.mem_colon_span_singleton, Submodule.mem_bot,
    IsLocalization.AtPrime.mk'_mem_maximal_iff S p r s,
    ← IsLocalizedModule.mk'_one p.primeCompl f m,
    IsLocalizedModule.mk'_smul_mk' S f r m s 1, IsLocalizedModule.mk'_eq_zero' f]
  exact ⟨fun ⟨g, hg⟩ ↦ (hp.mem_or_mem ((hann _).1 ((mul_smul g.1 r m).trans hg))).resolve_left g.2,
    fun hr ↦ ⟨1, (one_smul _ _).trans ((hann r).2 hr)⟩⟩

/-- If the maximal ideal of the local ring at a finitely generated prime is associated to the
localized module, then the prime is associated to the module. -/
private lemma isAssociatedPrimeStacks_of_isLocalizedModule_of_fg {R S M N : Type*}
    [CommRing R] [CommRing S]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] [Algebra R S] [IsLocalRing S]
    [Module S N] [tower : IsScalarTower R S N] (p : Ideal R) [p.IsPrime]
    [IsLocalization.AtPrime S p] (f : M →ₗ[R] N) [loc : IsLocalizedModule p.primeCompl f]
    (hfg : p.FG) (h : IsStrictlyAssociatedPrime S N (IsLocalRing.maximalIdeal S)) :
    IsStrictlyAssociatedPrime R M p := by
  obtain ⟨-, n, hn⟩ := h
  obtain ⟨⟨m, s⟩, rfl⟩ := IsLocalizedModule.mk'_surjective p.primeCompl f n
  have hann (a : R) : f (a • m) = 0 ↔ a ∈ p := by
    rw [← IsLocalization.AtPrime.to_map_mem_maximal_iff S p a, ← hn,
      Submodule.mem_colon_span_singleton, Submodule.mem_bot, algebraMap_smul,
      Function.uncurry_apply_pair, ← IsLocalizedModule.mk'_smul, IsLocalizedModule.mk'_eq_zero]
  have : Module.Finite R p := Module.Finite.iff_fg.2 hfg
  obtain ⟨v, hv⟩ := Module.Finite.exists_smul_of_comp_eq_of_isLocalizedModule p.primeCompl f
    ((LinearMap.toSpanSingleton R M m).comp p.subtype) 0
    (LinearMap.ext fun a ↦ ((hann a.1).2 a.2).trans (map_zero f).symm)
  refine ⟨inferInstance, v.1 • m, le_antisymm (fun r hr ↦ ?_) fun r hr ↦ ?_⟩
  · have hz : (r * v.1) • m = 0 :=
      (mul_smul r v.1 m).trans (Submodule.mem_colon_span_singleton.mp hr)
    exact ((inferInstance : p.IsPrime).mem_or_mem ((hann _).1 (by rw [hz, map_zero]))).resolve_right
      v.2
  · exact Submodule.mem_colon_span_singleton.mpr ((smul_comm r v.1 m).trans
      ((LinearMap.congr_fun hv ⟨r, hr⟩).trans (smul_zero v)))

/-- An associated prime of the sections of a quasi-coherent sheaf on an affine open gives an
associated point of the sheaf. -/
@[stacks 02OK "part (1)"]
theorem isAssociatedPoint_of_isAssociatedPrime_sections {X : Scheme.{u}} (F : X.Modules)
    [F.IsQuasicoherent] (U : X.Opens) (hU : IsAffineOpen U) {x : X} (hx : x ∈ U)
    (h : IsStrictlyAssociatedPrime Γ(X, U) Γ(F, U) (hU.primeIdealOf ⟨x, hx⟩).asIdeal) :
    DCAG.Divisors.IsAssociatedPoint F x := by
  let p := (hU.primeIdealOf ⟨x, hx⟩).asIdeal
  let : Module (X.presheaf.stalk x) (F.presheaf.stalk x) :=
    PresheafOfModules.instModuleCarrierStalkCommRingCatCarrierAbPresheafOpensCarrier
      (R := X.presheaf) F.val x
  let : Algebra Γ(X, U) (X.presheaf.stalk x) := (X.presheaf.germ U x hx).hom.toAlgebra
  let : IsLocalization.AtPrime (X.presheaf.stalk x) p := hU.isLocalization_stalk ⟨x, hx⟩
  let : IsLocalRing (X.presheaf.stalk x) := IsLocalization.AtPrime.isLocalRing _ p
  let : Module Γ(X, U) (F.presheaf.stalk x) := sectionsStalkModule F hx
  have : IsScalarTower Γ(X, U) (X.presheaf.stalk x) (F.presheaf.stalk x) :=
    IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl
  have : IsLocalizedModule p.primeCompl (germₗ F hx) := isLocalizedModule_germₗ F hU hx
  exact isAssociatedPrimeStacks_maximalIdeal_of_isLocalizedModule (S := X.presheaf.stalk x)
    (N := F.presheaf.stalk x) p (germₗ F hx) h

/-- If the prime corresponding to an associated point is finitely generated, then it is associated
to the module of sections on the affine open. -/
@[stacks 02OK "part (2)"]
theorem isAssociatedPrime_sections_of_isAssociatedPoint_of_fg {X : Scheme.{u}} (F : X.Modules)
    [F.IsQuasicoherent] (U : X.Opens) (hU : IsAffineOpen U) {x : X} (hx : x ∈ U)
    (hfg : (hU.primeIdealOf ⟨x, hx⟩).asIdeal.FG) (h : DCAG.Divisors.IsAssociatedPoint F x) :
    IsStrictlyAssociatedPrime Γ(X, U) Γ(F, U) (hU.primeIdealOf ⟨x, hx⟩).asIdeal := by
  let p := (hU.primeIdealOf ⟨x, hx⟩).asIdeal
  let : Module (X.presheaf.stalk x) (F.presheaf.stalk x) :=
    PresheafOfModules.instModuleCarrierStalkCommRingCatCarrierAbPresheafOpensCarrier
      (R := X.presheaf) F.val x
  let : Algebra Γ(X, U) (X.presheaf.stalk x) := (X.presheaf.germ U x hx).hom.toAlgebra
  let : IsLocalization.AtPrime (X.presheaf.stalk x) p := hU.isLocalization_stalk ⟨x, hx⟩
  let : IsLocalRing (X.presheaf.stalk x) := IsLocalization.AtPrime.isLocalRing _ p
  let : Module Γ(X, U) (F.presheaf.stalk x) := sectionsStalkModule F hx
  change IsStrictlyAssociatedPrime Γ(X, U) Γ(F, U) p
  exact isAssociatedPrimeStacks_of_isLocalizedModule_of_fg
    (tower := IsScalarTower.of_algebraMap_smul (fun _ _ ↦ rfl)) p (germₗ F hx)
    (loc := isLocalizedModule_germₗ F hU hx) hfg h

/-- On a locally Noetherian scheme, the prime corresponding to a point of an affine open is
associated to the module of sections exactly when the point is associated to the sheaf. -/
@[stacks 02OK "locally Noetherian case", ega "IV 3.1.2" "more general"]
theorem isAssociatedPrime_sections_iff_isAssociatedPoint_of_isLocallyNoetherian
    {X : Scheme.{u}} [IsLocallyNoetherian X] (F : X.Modules) [F.IsQuasicoherent] (U : X.Opens)
    (hU : IsAffineOpen U) {x : X} (hx : x ∈ U) :
    IsStrictlyAssociatedPrime Γ(X, U) Γ(F, U) (hU.primeIdealOf ⟨x, hx⟩).asIdeal ↔
      DCAG.Divisors.IsAssociatedPoint F x := by
  have : IsNoetherianRing Γ(X, U) := IsLocallyNoetherian.component_noetherian ⟨U, hU⟩
  exact ⟨isAssociatedPoint_of_isAssociatedPrime_sections F U hU hx,
    isAssociatedPrime_sections_of_isAssociatedPoint_of_fg F U hU hx
      (Ideal.FG.of_isNoetherianRing _)⟩

/-- Weak association of the maximal ideal of a localization at a prime is weak association of
that prime for the original module. -/
private theorem isWeaklyAssociatedPrime_iff_of_isLocalization_atPrime {R S : Type*}
    [CommRing R] [CommRing S] [Algebra R S] {M M' : Type*} [AddCommGroup M] [Module R M]
    [AddCommGroup M'] [Module R M'] [Module S M'] [tower : IsScalarTower R S M'] (p : Ideal R)
    [p.IsPrime] [IsLocalization.AtPrime S p] [IsLocalRing S] (g : M →ₗ[R] M')
    [loc : IsLocalizedModule p.primeCompl g] :
    IsWeaklyAssociatedPrime R M p ↔
      IsWeaklyAssociatedPrime S M' (IsLocalRing.maximalIdeal S) := by
  rw [isWeaklyAssociatedPrime_iff_comap p.primeCompl g,
    show (IsLocalRing.maximalIdeal S).comap (algebraMap R S) = p from
      IsLocalization.AtPrime.under_maximalIdeal S p]

/-- On an affine open, a point is weakly associated to a quasi-coherent sheaf if and only if its
corresponding prime ideal is weakly associated to the module of sections. -/
@[stacks 056M]
theorem isWeaklyAssociatedPrime_iff_isWeaklyAssociatedPoint {X : Scheme.{u}} (F : X.Modules)
    [F.IsQuasicoherent] (U : X.Opens) (hU : IsAffineOpen U) (x : X) (hx : x ∈ U) :
    IsWeaklyAssociatedPrime Γ(X, U) Γ(F, U) (hU.primeIdealOf ⟨x, hx⟩).asIdeal ↔
      DCAG.Divisors.IsWeaklyAssociatedPoint F x := by
  let p := (hU.primeIdealOf ⟨x, hx⟩).asIdeal
  let : Module (X.presheaf.stalk x) (F.presheaf.stalk x) :=
    PresheafOfModules.instModuleCarrierStalkCommRingCatCarrierAbPresheafOpensCarrier
      (R := X.presheaf) F.val x
  let : Algebra Γ(X, U) (X.presheaf.stalk x) := (X.presheaf.germ U x hx).hom.toAlgebra
  let : IsLocalization.AtPrime (X.presheaf.stalk x) p := hU.isLocalization_stalk ⟨x, hx⟩
  let : IsLocalRing (X.presheaf.stalk x) := IsLocalization.AtPrime.isLocalRing _ p
  let : Module Γ(X, U) (F.presheaf.stalk x) := sectionsStalkModule F hx
  change IsWeaklyAssociatedPrime Γ(X, U) Γ(F, U) p ↔
    IsWeaklyAssociatedPrime (X.presheaf.stalk x) (F.presheaf.stalk x) (IsLocalRing.maximalIdeal _)
  exact isWeaklyAssociatedPrime_iff_of_isLocalization_atPrime
    (tower := IsScalarTower.of_algebraMap_smul (fun _ _ ↦ rfl)) p (germₗ F hx)
    (loc := isLocalizedModule_germₗ F hU hx)

end AlgebraicGeometry
