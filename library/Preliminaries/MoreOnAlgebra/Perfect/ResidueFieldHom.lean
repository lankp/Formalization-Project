/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Preliminaries.CohomologyOnSites.DerivedTensor.LeftKFlatResolutions
public import Mathlib
public import Preliminaries.CommutativeAlgebra.Homology.FiniteFreeComplex.ReductionModNonzerodivisor
public import Preliminaries.CommutativeAlgebra.Homology.FiniteFreeComplex.TrivialIsoOfExact
public import Preliminaries.MoreOnAlgebra.DerivedCategory.MapHomologyIso
public import Preliminaries.MoreOnAlgebra.LiftAcyclicComplex
public import Preliminaries.MoreOnAlgebra.Perfect.BaseChange
public import Preliminaries.MoreOnAlgebra.Perfect.MinimalRepresentative
public import Preliminaries.MoreOnAlgebra.Projective.Nakayama
public import Preliminaries.MoreOnAlgebra.Projective.StablyFreeLift
public import Preliminaries.MoreOnAlgebra.PseudoCoherent.Local
public import Preliminaries.MoreOnAlgebra.PseudoCoherent.Relative.Defs
public import Preliminaries.MoreOnAlgebra.Ext.FreeOfExt
public import Preliminaries.MoreOnAlgebra.Perfect.Local

/-!
# Perfectness of a complex and its morphisms to the residue fields

Let $R$ be a commutative ring and $E$ a pseudo-coherent, bounded below object of $D(R)$.  If for
every prime $\mathfrak p$ the groups $\operatorname{Hom}(E, \kappa(\mathfrak p)[m])$ vanish for
$m \gg 0$, then $E$ is perfect.

## Main results

* `CochainComplex.subsingleton_ext_opcycles`: for a bounded above complex $L$ of projective modules
  and $K = \operatorname{coker}(L^{a-1} \to L^a)$, $\operatorname{Ext}^1(K, W) = 0$ if every
  morphism from $L$ to $W[1-a]$ in the derived category is zero.
* `DCAG.Perfect.isPerfect_of_forall_subsingleton_hom_residueField`: the theorem above.

## Implementation notes

Let $L$ be a bounded above complex of finite free modules that represents $E$, and let $a$ be small
enough: $L$ is exact in degrees less than $a$ and
$\operatorname{Hom}(E, \kappa(\mathfrak p)[1-a]) = 0$.  Then $E$ is represented by the complex
$0 \to K \to L^{a+1} \to L^{a+2} \to \dots$ with $K = \operatorname{coker}(L^{a-1} \to L^a)$, and
$\operatorname{Ext}^1(K, \kappa(\mathfrak p)) = 0$.  So $K$ is free in a neighborhood of
$\mathfrak p$, and $E$ is perfect there.

## References

* [AJS23] L. Alonso Tarrío, A. Jeremías López, F. Sancho de Salas, *Relative perfect complexes*,
  Theorem 2.3.
* [Stacks Project, Tag 066Y](https://stacks.math.columbia.edu/tag/066Y)

## Tags

perfect complex, pseudo-coherent complex, residue field, extension group
-/

public section

universe u

open CategoryTheory Limits TensorProduct

attribute [local instance] HasDerivedCategory.standard

namespace CochainComplex

variable {R : Type u} [CommRing R]

/-- Let $L$ be a K-projective complex such that every morphism in the derived category from $L$ to
$W$, placed in degree $a - 1$, is zero.  Then a cocycle $L^{a-1} \to W$ is a coboundary. -/
private theorem exists_d_comp_eq_of_subsingleton_hom (L : CochainComplex (ModuleCat.{u} R) ℤ)
    (a : ℤ) [L.IsKProjective] (W : ModuleCat.{u} R)
    (h : Subsingleton (DerivedCategory.Q.obj L ⟶
      DerivedCategory.Q.obj ((singleFunctor (ModuleCat.{u} R) (a - 1)).obj W)))
    (φ₀ : L.X (a - 1) ⟶ W)
    (hφ₀ : ∀ i, (ComplexShape.up ℤ).Rel i (a - 1) → L.d i (a - 1) ≫ φ₀ = 0) :
    ∃ t : L.X a ⟶ W, L.d (a - 1) a ≫ t = φ₀ := by
  let S := (singleFunctor (ModuleCat.{u} R) (a - 1)).obj W
  let φ : L ⟶ S := HomologicalComplex.mkHomToSingle φ₀ hφ₀
  have hφ : (HomotopyCategory.quotient _ _).map φ = 0 := by
    apply (IsKProjective.Qh_map_bijective L ((HomotopyCategory.quotient _ _).obj S)).injective
    apply (cancel_mono ((DerivedCategory.quotientCompQhIso (ModuleCat.{u} R)).hom.app S)).1
    simpa only [Functor.comp_map, Functor.map_zero, zero_comp, comp_zero, h.elim (_ : _ ⟶ _) 0]
      using (DerivedCategory.quotientCompQhIso (ModuleCat.{u} R)).hom.naturality φ
  obtain ⟨τ⟩ := (HomotopyCategory.quotient_map_eq_zero_iff φ).1 hφ
  let t : L.X a ⟶ W := τ.hom a (a - 1) ≫
    (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) (a - 1) W).hom
  refine ⟨t, ?_⟩
  have hprev : prevD (a - 1) τ.hom = 0 := by
    rw [prevD_eq τ.hom (show (ComplexShape.up ℤ).Rel (a - 2) (a - 1) by simp; lia)]
    simp [S]
  have hc := τ.comm (a - 1)
  rw [hprev, HomologicalComplex.zero_f, add_zero, add_zero,
    dNext_eq τ.hom (show (ComplexShape.up ℤ).Rel (a - 1) a by simp)] at hc
  calc L.d (a - 1) a ≫ t
    _ = φ.f (a - 1) ≫ (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) (a - 1) W).hom := by
      rw [hc, Category.assoc]
    _ = φ₀ := by simp [φ, HomologicalComplex.mkHomToSingle_f]

/-- Let $L$ be a bounded above complex of projective modules, $K$ the cokernel of
$L^{a-1} \to L^a$ and $W$ a module.  If every morphism in the derived category from $L$ to $W$,
placed in degree $a - 1$, is zero, then $\operatorname{Ext}^1(K, W) = 0$. -/
theorem subsingleton_ext_opcycles (L : CochainComplex (ModuleCat.{u} R) ℤ) (a b : ℤ)
    [L.IsStrictlyLE b] [∀ i, Projective (L.X i)] (W : ModuleCat.{u} R)
    (h : Subsingleton (DerivedCategory.Q.obj L ⟶
      DerivedCategory.Q.obj ((singleFunctor (ModuleCat.{u} R) (a - 1)).obj W))) :
    Subsingleton (Abelian.Ext (L.opcycles a) W 1) := by
  have : L.IsKProjective := isKProjective_of_projective L b
  have hq : Function.Surjective (L.pOpcycles a).hom :=
    (ModuleCat.epi_iff_surjective (L.pOpcycles a)).1 inferInstance
  have hex : Function.Exact (L.d (a - 1) a).hom (L.pOpcycles a).hom :=
    DCAG.Perfect.exact_d_pOpcycles L (a - 1) a (by simp)
  have : Module.Projective R (L.X a) := (IsProjective.iff_projective _).2 inferInstance
  refine (ModuleCat.subsingleton_ext_one_iff_of_surjective W hq).2 fun f ↦ ?_
  -- the cocycle `L^{a-1} ⟶ W` given by `f`
  let d : L.X (a - 1) →ₗ[R] LinearMap.ker (L.pOpcycles a).hom :=
    (L.d (a - 1) a).hom.codRestrict _ fun x ↦ (hex _).2 ⟨x, rfl⟩
  let φ₀ : L.X (a - 1) ⟶ W := ModuleCat.ofHom (f ∘ₗ d)
  have hφ₀ : ∀ i, (ComplexShape.up ℤ).Rel i (a - 1) → L.d i (a - 1) ≫ φ₀ = 0 := fun i _ ↦ by
    ext x
    have hx : d (L.d i (a - 1) x) = 0 := Subtype.ext (by
      change (L.d i (a - 1) ≫ L.d (a - 1) a) x = 0
      rw [L.d_comp_d]
      rfl)
    exact (congrArg f hx).trans (map_zero f)
  obtain ⟨t, ht⟩ := exists_d_comp_eq_of_subsingleton_hom L a W h φ₀ hφ₀
  refine ⟨t.hom, LinearMap.ext fun ⟨y, hy⟩ ↦ ?_⟩
  obtain ⟨x, rfl⟩ := (hex y).1 hy
  exact ConcreteCategory.congr_hom ht x

end CochainComplex

namespace DCAG.Perfect

variable {R : Type u} [CommRing R]

private theorem finitePresentation_opcycles (L : CochainComplex (ModuleCat.{u} R) ℤ) (a : ℤ)
    [∀ j, Module.Finite R (L.X j)] [∀ j, Module.Free R (L.X j)] :
    Module.FinitePresentation R (L.opcycles a) := by
  have hq : Function.Surjective (L.pOpcycles a).hom :=
    (ModuleCat.epi_iff_surjective (L.pOpcycles a)).1 inferInstance
  exact Module.finitePresentation_of_free_of_surjective _ hq (by
    rw [(exact_d_pOpcycles L (a - 1) a (by simp)).linearMap_ker_eq, LinearMap.range_eq_map]
    exact Module.Finite.fg_top.map _)

/-- The shift $M[1-a]$ is the class of the complex `M` in degree $a-1$. -/
private noncomputable def singleFunctorShiftIsoQ (M : ModuleCat.{u} R) (a : ℤ) :
    ((DerivedCategory.singleFunctor (ModuleCat.{u} R) 0).obj M)⟦1 - a⟧ ≅
      DerivedCategory.Q.obj ((CochainComplex.singleFunctor (ModuleCat.{u} R) (a - 1)).obj M) :=
  ((DerivedCategory.singleFunctors (ModuleCat.{u} R)).shiftIso (1 - a) (a - 1) 0
    (by lia)).app M ≪≫ (DerivedCategory.singleFunctorIsoCompQ (ModuleCat.{u} R) (a - 1)).app M

/-- Let $E$ be a pseudo-coherent, bounded below object of $D(R)$ and $\mathfrak p$ a prime such that
$\operatorname{Hom}(E, \kappa(\mathfrak p)[m]) = 0$ for $m \gg 0$.  Then $E$ is perfect in a
neighborhood of $\mathfrak p$. -/
theorem exists_isPerfect_localizationAway_of_subsingleton_hom_residueField
    {E : DerivedCategory (ModuleCat.{u} R)} (hE : PseudoCoherence.IsPseudoCoherent E) {a₀ : ℤ}
    (ha₀ : E.IsGE a₀) (p : PrimeSpectrum R)
    (h : ∃ c : ℤ, ∀ m : ℤ, c ≤ m → Subsingleton (E ⟶
      ((DerivedCategory.singleFunctor (ModuleCat.{u} R) 0).obj
        (ModuleCat.of R p.asIdeal.ResidueField))⟦m⟧)) :
    ∃ f ∉ p.asIdeal,
      IsPerfect ((PseudoCoherence.localizationAwayFunctorAux.{u, u} f).obj E) := by
  obtain ⟨L, hL, ⟨e⟩⟩ := hE
  obtain ⟨b, hb⟩ := hL.upperBound
  obtain ⟨c, hc⟩ := h
  have hfin (j : ℤ) : Module.Finite R (L.X j) := (hL.finiteFree j).1
  have hfree (j : ℤ) : Module.Free R (L.X j) := (hL.finiteFree j).2
  have (j : ℤ) : Projective (L.X j) := ModuleCat.projective_of_categoryTheory_projective _
  -- a small degree `a`
  obtain ⟨a, haa₀, hac⟩ : ∃ a : ℤ, a ≤ a₀ ∧ c ≤ 1 - a :=
    ⟨min a₀ (1 - c), min_le_left _ _, by lia⟩
  let κ := ModuleCat.of R p.asIdeal.ResidueField
  have := hc (1 - a) hac
  have hext := L.subsingleton_ext_opcycles a b κ (e.symm.homCongr
    (singleFunctorShiftIsoQ κ a)).symm.subsingleton
  -- the cokernel is free in a neighborhood of `p`
  have := finitePresentation_opcycles L a
  obtain ⟨f, hpf, hproj⟩ :=
    ModuleCat.exists_projective_localizationAway_of_subsingleton_ext p hext
  obtain ⟨Q, hge, hle, hQfin, hQproj, ⟨eQ⟩⟩ :=
    localized_upper_representative.{u, u} f L a b hb hfin hfree hproj
  -- the localization of `E` is its own truncation
  let F := PseudoCoherence.localizationAwayFunctorAux.{u, u} f
  have hFge : (F.obj E).IsGE a := (DerivedCategory.isGE_iff _ _).2 fun j hj ↦
    PseudoCoherence.localizationAway_homology_isZero f E j
      ((DerivedCategory.isGE_iff E a₀).1 ha₀ j (by lia))
  have := (DerivedCategory.TStructure.t.isGE_iff_isIso_truncGEπ_app a _).1 hFge
  exact ⟨f, hpf, Q, a, max a b, hge, hle, hQfin, hQproj,
    ⟨asIso ((DerivedCategory.TStructure.t.truncGEπ a).app (F.obj E)) ≪≫
      (DerivedCategory.TStructure.t.truncGE a).mapIso (F.mapIso e.symm) ≪≫ eQ⟩⟩

/-- **[AJS23, Theorem 2.3], (vi) ⇒ (i)**, for an affine scheme: let $E$ be a pseudo-coherent,
bounded below object of $D(R)$.  If for every prime $\mathfrak p$ the groups
$\operatorname{Hom}(E, \kappa(\mathfrak p)[m])$ vanish for $m \gg 0$, then $E$ is perfect. -/
theorem isPerfect_of_forall_subsingleton_hom_residueField
    {E : DerivedCategory (ModuleCat.{u} R)} (hE : PseudoCoherence.IsPseudoCoherent E) {a : ℤ}
    (ha : E.IsGE a) (h : ∀ p : PrimeSpectrum R, ∃ c : ℤ, ∀ m : ℤ, c ≤ m → Subsingleton (E ⟶
      ((DerivedCategory.singleFunctor (ModuleCat.{u} R) 0).obj
        (ModuleCat.of R p.asIdeal.ResidueField))⟦m⟧)) :
    IsPerfect E := by
  choose f hf hperf using fun p ↦
    exists_isPerfect_localizationAway_of_subsingleton_hom_residueField hE ha p (h p)
  have hspan : Ideal.span (Set.range f) = ⊤ := by
    by_contra hne
    obtain ⟨m, hm, hle⟩ := Ideal.exists_le_maximal _ hne
    exact hf ⟨m, hm.isPrime⟩ (hle (Ideal.subset_span ⟨_, rfl⟩))
  obtain ⟨t, hts, ht⟩ := (Ideal.span_eq_top_iff_finite _).1 hspan
  refine isPerfect_of_localizationSpan.{u, u} ((↑) : t → R) (by simpa using ht) E fun i ↦ ?_
  obtain ⟨p, hp⟩ := hts i.2
  rw [← hp]
  exact hperf p

end DCAG.Perfect
