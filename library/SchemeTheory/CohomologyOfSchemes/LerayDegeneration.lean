/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Mathlib.CategoryTheory.Functor.Derived.PointwiseRightDerived
public import Mathlib.CategoryTheory.Limits.Final
public import Mathlib.CategoryTheory.Localization.CalculusOfFractions
public import Preliminaries.CohomologyOfSheaves.Leray.Assembled
public import Preliminaries.CohomologyOfSheaves.ModuleComparison.SectionsOverAnOpen
public import Preliminaries.DerivedCategories.DefinedAt
public import Preliminaries.DerivedCategories.DerivedCategory.AcyclicObjects
public import Preliminaries.DerivedCategories.DerivedCategory.RightDerivedFunctorInjective.AcyclicResolutions
public import Preliminaries.DerivedCategories.DerivedCategory.RightDerivedFunctorInjective.DeltaFunctor
public import Preliminaries.DerivedCategories.DerivedCategory.RightDerivedFunctorInjective.Exactness
public import Preliminaries.DerivedCategories.DerivedCategory.RightDerivedFunctorInjective.Leray
public import Preliminaries.DerivedCategories.Functors.RightDerivedPlusAdditive
public import Preliminaries.HomologicalAlgebra.Homology.SpectralSequence.Tower
public import Preliminaries.HomologicalAlgebra.SpectralSequence.Degeneration
public import Preliminaries.MoreOnAlgebra.DerivedIndexing.Basic
public import SchemeTheory.CohomologyOfSchemes.AffineCohomologyComparison.Basic
public import SchemeTheory.CohomologyOfSchemes.AffineCohomologyVanishing.Basic
public import SchemeTheory.CohomologyOfSchemes.Cech.AffineVanishing
public import SchemeTheory.Schemes.ModuleGlobalSections
public import SchemeTheory.Varieties.EulerChar.Cohomology
public import SchemeTheory.Varieties.EulerCharIso.SchemeIso

/-!
# The Leray spectral sequence when the higher direct images vanish

Let $f \colon X \to S$ be a morphism of schemes and $N$ an $\mathcal{O}_X$-module with
$R^qf_*N = 0$ for $q > 0$.  The Leray spectral sequence
$E_2^{p,q} = H^p(S, R^qf_*N) \Longrightarrow H^{p+q}(X, N)$ ([Stacks, Tag 01F2]) has only its row
$q = 0$ non-zero, so it degenerates at $E_2$ and $H^n(X, N) \cong H^n(S, f_*N)$.  This applies to an
affine morphism and a quasi-coherent module.

## Main results

* `AlgebraicGeometry.degeneratesAt_leray`: the degeneration.
* `AlgebraicGeometry.nonempty_iso_rightDerived_pushforward_of_isZero`: the isomorphism
  $H^n(X, N) \cong H^n(S, f_*N)$, linear over $\Gamma(S, \mathcal{O}_S)$.
* `AlgebraicGeometry.nonempty_iso_cohomologyOverField_pushforward_of_isZero`: the same for schemes
  over a field $k$, linear over $k$.
* `AlgebraicGeometry.isZero_rightDerived_pushforward_of_isAffine`: for $X$ affine, $f$ affine and
  $N$ quasi-coherent, $H^p(S, f_*N) = 0$ for $p > 0$.

## Implementation notes

The spectral sequence is AxiomMath's `DCAG.Cohomology.LerayCard.leraySpectralSequence`.  The
derived categories are the standard model.  Here the isomorphisms come from the degeneration of the
spectral sequence; AxiomMath's `DCAG.Cohomology.AffineComparison.cohomologyIsoPushforward` and
`AlgebraicGeometry.cohomologyOverFieldPushforwardIsoOfIsZero` give isomorphisms between the same
modules from the acyclicity of the direct image.

## References

* [Stacks, Tags 01F2, 01XC, 01XB]
-/

public section

open CategoryTheory CategoryTheory.Limits Opposite

universe u

attribute [local instance] HasDerivedCategory.standard
attribute [local instance 2000] HomotopyCategory.Plus.instHasPointwiseRightDerivedFunctorQuasiIso

namespace AlgebraicGeometry

section Degeneration

variable {X S : Scheme.{u}} (f : X ⟶ S) (N : X.Modules)

/-- The second page of the Leray spectral sequence of a module $N$ is
$E_2^{p,q} \cong H^p(S, R^qf_*N)$ ([Stacks, Tag 01F2]). -/
theorem nonempty_iso_leray_page_two (p q : ℤ) :
    Nonempty (((((DCAG.Cohomology.LerayCard.leraySpectralSequence f.toLRSHom.toShHom).sequence.obj
        ((DerivedCategory.Plus.singleFunctor X.Modules 0).obj N))).page 2).X (p, q) ≅
      ((moduleGlobalSections S).rightDerivedPlus p).obj
        (((Scheme.Modules.pushforward f).rightDerivedPlus q).obj N)) :=
  ⟨((DCAG.Cohomology.LerayCard.leraySpectralSequence f.toLRSHom.toShHom).pageTwoIso p q).app
    ((DerivedCategory.Plus.singleFunctor X.Modules 0).obj N)⟩

/-- The Leray spectral sequence of a module $N$ abuts to $H^n(X, N)$, the right derived functors of
$\Gamma(S, f_*-)$ at $N$ ([Stacks, Tag 01F2]). -/
theorem abutsTo_leray_single :
    SpectralSequence.AbutsTo
      ((DCAG.Cohomology.LerayCard.leraySpectralSequence f.toLRSHom.toShHom).sequence.obj
        ((DerivedCategory.Plus.singleFunctor X.Modules 0).obj N))
      (fun n ↦
        ((Scheme.Modules.pushforward f ⋙ moduleGlobalSections S).rightDerivedPlus n).obj N) :=
  ((DCAG.Cohomology.LerayCard.leraySpectralSequence f.toLRSHom.toShHom).abuts _).of_iso fun n ↦
    (DerivedCategory.Plus.homologyFunctor _ n).mapIso
      ((DCAG.Cohomology.LerayModules.abutmentIso f.toLRSHom.toShHom).symm.app
        ((DerivedCategory.Plus.singleFunctor X.Modules 0).obj N))

variable (hN : ∀ q : ℕ, 0 < q →
  IsZero (((Scheme.Modules.pushforward f).rightDerivedPlus (q : ℤ)).obj N))
include hN

/-- If $R^qf_*N = 0$ for $q > 0$, the second page of the Leray spectral sequence of $N$ has only its
row $q = 0$ non-zero. -/
theorem isZero_leray_page_two (p q : ℤ) (hq : q ≠ 0) :
    IsZero (((((DCAG.Cohomology.LerayCard.leraySpectralSequence f.toLRSHom.toShHom).sequence.obj
        ((DerivedCategory.Plus.singleFunctor X.Modules 0).obj N))).page 2).X (p, q)) := by
  obtain ⟨e⟩ := nonempty_iso_leray_page_two f N p q
  refine IsZero.of_iso ?_ e
  refine ((moduleGlobalSections S).rightDerivedPlus p).map_isZero ?_
  rcases lt_or_gt_of_ne hq with h | h
  · exact Functor.isZero_rightDerivedPlus_of_neg _ N q h
  · lift q to ℕ using h.le
    exact hN q (by lia)

/-- If $R^qf_*N = 0$ for $q > 0$, the Leray spectral sequence of $N$ degenerates at $E_2$. -/
theorem degeneratesAt_leray :
    ((DCAG.Cohomology.LerayCard.leraySpectralSequence f.toLRSHom.toShHom).sequence.obj
        ((DerivedCategory.Plus.singleFunctor X.Modules 0).obj N)).DegeneratesAt 2 le_rfl := by
  refine SpectralSequence.degeneratesAt_of_isZero_page {pq | pq.2 = 0} le_rfl
    (fun pq hpq ↦ isZero_leray_page_two f N hN pq.1 pq.2 hpq) fun pq hpq s hs h ↦ ?_
  have h1 : pq.2 = 0 := hpq
  have h2 : pq.2 + (1 - s) = 0 := h
  lia

/-- If $R^qf_*N = 0$ for $q > 0$, then $H^n(X, N) \cong H^n(S, f_*N)$ over
$\Gamma(S, \mathcal{O}_S)$, by the degeneration of the Leray spectral sequence
$H^p(S, R^qf_*N) \Longrightarrow H^{p+q}(X, N)$ ([Stacks, Tag 01F2]). -/
theorem nonempty_iso_rightDerived_pushforward_of_isZero (n : ℕ) :
    Nonempty ((ModuleCat.restrictScalars f.appTop.hom).obj
        (((moduleGlobalSections X).rightDerived n).obj N) ≅
      ((moduleGlobalSections S).rightDerived n).obj ((Scheme.Modules.pushforward f).obj N)) := by
  obtain ⟨e⟩ := (abutsTo_leray_single f N).nonempty_iso_page le_rfl (degeneratesAt_leray f N hN)
    n n 0 (add_zero _) fun p q h hp ↦ isZero_leray_page_two f N hN p q (by lia)
  obtain ⟨e'⟩ := nonempty_iso_leray_page_two f N n 0
  exact ⟨DCAG.Cohomology.AffineComparison.restrictScalarsRightDerivedIso f N n ≪≫
    (DCAG.DerivedIndexing.rightDerivedIso _ n).app N ≪≫ e ≪≫ e' ≪≫
    ((moduleGlobalSections S).rightDerivedPlus n).mapIso
      (((DCAG.DerivedIndexing.rightDerivedIso (Scheme.Modules.pushforward f) 0).symm ≪≫
        (Scheme.Modules.pushforward f).rightDerivedZeroIsoSelf).app N) ≪≫
    (DCAG.DerivedIndexing.rightDerivedIso _ n).symm.app _⟩

end Degeneration

section Field

variable (k : Type u) [Field k] {Y Z : Scheme.{u}} (π : Y ⟶ Z)

/-- Let $\pi \colon Y \to Z$ be a morphism of schemes, $Z$ a scheme over a field $k$ and $M$ an
$\mathcal{O}_Y$-module with $R^q\pi_*M = 0$ for $q > 0$.  Then $H^n(Y, M) \cong H^n(Z, \pi_*M)$ over
$k$, by the degeneration of the Leray spectral sequence ([Stacks, Tag 01F2]). -/
theorem nonempty_iso_cohomologyOverField_pushforward_of_isZero (g : Z ⟶ Spec (.of k))
    (M : Y.Modules)
    (hM : ∀ q : ℕ, 0 < q →
      IsZero (((Scheme.Modules.pushforward π).rightDerivedPlus (q : ℤ)).obj M)) (n : ℕ) :
    Nonempty (cohomologyOverField k (π ≫ g) M n ≅
      cohomologyOverField k g ((Scheme.Modules.pushforward π).obj M) n) := by
  obtain ⟨e⟩ := nonempty_iso_rightDerived_pushforward_of_isZero π M hM n
  exact ⟨ModuleCat.restrictScalarsComp'App
      ((Scheme.ΓSpecIso (.of k)).inv ≫ g.appLE ⊤ ⊤ (by simp)).hom
      (π.app (⊤ : Z.Opens)).hom
      ((Scheme.ΓSpecIso (.of k)).inv ≫ (π ≫ g).appLE ⊤ ⊤ (by simp)).hom
      (by
        rw [← CommRingCat.hom_comp]
        refine congrArg CommRingCat.Hom.hom ?_
        rw [Category.assoc, Scheme.Hom.appLE_comp_top π g (by simp) (by simp)]
        rfl) _ ≪≫
    (ModuleCat.restrictScalars
      ((Scheme.ΓSpecIso (.of k)).inv ≫ g.appLE ⊤ ⊤ (by simp)).hom).mapIso e⟩

end Field

section Affine

variable {X S : Scheme.{u}} (f : X ⟶ S) [IsAffineHom f] (N : X.Modules) [N.IsQuasicoherent]

/-- For an affine morphism $f \colon X \to S$ and a quasi-coherent module $N$ on $X$,
$H^n(X, N) \cong H^n(S, f_*N)$: the higher direct images vanish
(`DCAG.Cohomology.Affine.isZero_rightDerived_pushforward_of_isAffineHom`, [Stacks, Tag 01XC]), and
the Leray spectral sequence degenerates. -/
theorem nonempty_iso_rightDerived_pushforward_of_isAffineHom (n : ℕ) :
    Nonempty ((ModuleCat.restrictScalars f.appTop.hom).obj
        (((moduleGlobalSections X).rightDerived n).obj N) ≅
      ((moduleGlobalSections S).rightDerived n).obj ((Scheme.Modules.pushforward f).obj N)) :=
  nonempty_iso_rightDerived_pushforward_of_isZero f N (fun q hq ↦
    DCAG.Cohomology.Affine.isZero_rightDerived_pushforward_of_isAffineHom f N q (by lia)) n

/-- For an affine morphism $f \colon X \to S$ from an affine scheme and a quasi-coherent module $N$
on $X$, $H^p(S, f_*N) \cong H^p(X, N)$ vanishes for $p > 0$ ([Stacks, Tag 01XB]). -/
theorem isZero_rightDerived_pushforward_of_isAffine [IsAffine X] (p : ℕ) (hp : 0 < p) :
    IsZero (((moduleGlobalSections S).rightDerived p).obj
      ((Scheme.Modules.pushforward f).obj N)) := by
  obtain ⟨e⟩ := nonempty_iso_rightDerived_pushforward_of_isAffineHom f N p
  refine IsZero.of_iso (Functor.map_isZero _ ?_) e.symm
  exact (DCAG.Cohomology.ModuleComparison.isZero_rightDerived_evaluation_iff_isZero_hgroup
    (R := X.ringCatSheaf) (U := ⊤) p N).2
      (DCAG.Cohomology.Cech.isZero_hgroup_of_isAffineOpen X N ⊤ (isAffineOpen_top X) p hp)

end Affine

end AlgebraicGeometry
