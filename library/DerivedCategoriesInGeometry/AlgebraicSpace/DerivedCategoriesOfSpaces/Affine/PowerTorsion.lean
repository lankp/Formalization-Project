/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Affine.DerivedRestrictScalars
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Affine.ZeroLocus
public import Preliminaries.CommutativeAlgebra.Support.Finite
import Preliminaries.MoreOnAlgebra.Tor.BaseChangeTensorIso

/-!
# Complexes supported in the zero locus of an ideal of a ring

Let `X` be an affine scheme with ring of global functions `A`, regarded as an algebraic space, and
let `I ⊆ A` be a finitely generated ideal.  Under the equivalence `D(A) ≌ D_qc(X)` the complexes
supported in `V(I)` correspond to the complexes whose cohomology modules are `I`-power torsion.  For
a Noetherian local ring and its maximal ideal, the bounded coherent ones among them correspond to
the complexes whose cohomology modules have finite length.

## Main results

* `DCAG.AlgebraicSpace.Affine.supp_subset_zeroLocusPoints_iff`: finitely generated ideals.
* `DCAG.AlgebraicSpace.Affine.supp_subset_zeroLocusPoints_maximalIdeal_iff`: maximal ideals.

## References

* [Lan26m] P. Lank, Lemma 2.6 (3).
* [Stacks] The Stacks Project, Tag 00L5.

## Tags

affine scheme, support, torsion module, finite length
-/

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space
open AlgebraicGeometry.BigFppfOver
open DCAG.CategoricalPreliminaries DCAG.Mates
open DCAG.IntegralTransform DCAG.DerivedCategoryComparisons

namespace DCAG.AlgebraicSpace.Affine

universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian
attribute [-instance] DCAG.Cohomology.SiteModules.moduleSheavesAbelian
  DCAG.Cohomology.SiteModules.moduleSheavesGrothendieck

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S} (U : BigFppfOver B S hS)
  [IsAffine ((toScheme B S hS).obj U)]

/-- An element `r` acts nilpotently on every element of `N` if and only if `N_r = 0`. -/
private theorem subsingleton_localizedModule_powers_iff {R : Type*} [CommRing R] {N : Type*}
    [AddCommGroup N] [Module R N] (r : R) :
    Subsingleton (LocalizedModule (Submonoid.powers r) N) ↔ ∀ x : N, ∃ n : ℕ, r ^ n • x = 0 := by
  simp [LocalizedModule.subsingleton_iff, Submonoid.mem_powers_iff]

/-- If powers of the elements of a finite set `s` annihilate `x`, then so does a power of the ideal
that `s` generates. -/
private theorem exists_pow_smul_eq_zero_of_forall_mem {R : Type*} [CommRing R] {N : Type*}
    [AddCommGroup N] [Module R N] (s : Finset R) (x : N) (h : ∀ r ∈ s, ∃ n : ℕ, r ^ n • x = 0) :
    ∃ n : ℕ, ∀ a ∈ Ideal.span (s : Set R) ^ n, a • x = 0 := by
  have hs : Ideal.span (s : Set R) ≤ Ideal.radical (LinearMap.toSpanSingleton R N x).ker :=
    Ideal.span_le.2 fun r hr ↦ (h r hr).imp fun n hn ↦ by simpa using hn
  obtain ⟨n, hn⟩ := Ideal.exists_pow_le_of_le_radical_of_fg hs ⟨s, rfl⟩
  exact ⟨n, fun a ha ↦ by simpa using hn ha⟩

/-- Let the ring `A'` of `U'` be the localization of the ring `A` of `U` at the powers of `r`.
Then the restriction of the object that corresponds to `M ∈ D(A)` to `U'` is zero if and only if
`H^i(M)_r = 0` for all `i`. -/
private theorem isZero_pull_schemeSpaceMap_iff {U' : BigFppfOver B S hS}
    [IsAffine ((toScheme B S hS).obj U')] (g : U' ⟶ U) (r : Γ((toScheme B S hS).obj U, ⊤))
    (h : letI := (representedAffineCommRingCatHom B S hS g).hom.toAlgebra
      IsLocalization.Away r Γ((toScheme B S hS).obj U', ⊤))
    (M : DerivedCategory (ModuleCat.{u} Γ((toScheme B S hS).obj U, ⊤))) :
    IsZero ((pull (schemeSpaceMap g)).obj ((derivedAssociated U).obj M)) ↔
      ∀ i : ℤ, Subsingleton (LocalizedModule (Submonoid.powers r)
        ((DerivedCategory.homologyFunctor (ModuleCat.{u} _) i).obj M)) := by
  let := (representedAffineCommRingCatHom B S hS g).hom.toAlgebra
  have h₁ : IsZero ((derivedAssociated U').obj ((derivedExtendScalars g).obj M)) ↔
      IsZero ((derivedExtendScalars g).obj M) :=
    isZero_obj_iff_of_isEquivalenceOn (isEquivalenceOn_dqc_and_isIso_unit_and_isIso_counit U').1
      trivial
  refine ((derivedAssociatedPullIso g).app M).isZero_iff.trans <| h₁.trans <|
    (DerivedCategory.isZero_iff_forall_isZero_homology _).trans (forall_congr' fun i ↦ ?_)
  rw [ModuleCat.isZero_iff_subsingleton]
  exact (((CochainComplex.DerivedTensor.derivedExtensionScalarsLocalizationHomologyIso.{u, u, u}
    (A := Γ((toScheme B S hS).obj U', ⊤)) (Submonoid.powers r) i).app
      M).toLinearEquiv.toEquiv).subsingleton_congr

/-- Let `E ∈ D_qc(X)` correspond to `M ∈ D(A)`, and let `r ∈ A`.  Then `E` is supported in `V(r)`,
that is, zero on `D(r) = Spec(A_r)`, if and only if `H^i(M)_r = 0` for all `i`. -/
private theorem supp_subset_zeroLocusPoints_span_singleton_iff (r : Γ((toScheme B S hS).obj U, ⊤))
    {M : DerivedCategory (ModuleCat.{u} Γ((toScheme B S hS).obj U, ⊤))} {E : D B S hS (space U)}
    (e : (derivedAssociated U).obj M ≅ E) :
    supp (space U) E ⊆ zeroLocusPoints U (Ideal.span {r}) ↔
      ∀ i : ℤ, Subsingleton (LocalizedModule (Submonoid.powers r)
        ((DerivedCategory.homologyFunctor (ModuleCat.{u} _) i).obj M)) := by
  let V := ((toScheme B S hS).obj U).basicOpen r
  let g := opensObjectι B S hS U V
  have : IsAffine ((toScheme B S hS).obj (opensObject B S hS U V)) :=
    inferInstanceAs (IsAffine V.toScheme)
  have hg := Γ_restrict_isLocalization ((toScheme B S hS).obj U) r
  have hj : Space.IsOpenImmersion B S hS (schemeSpaceMap g).hom :=
    presheaf_yoneda_map_of_inverseImage B S hS inferInstance _
      (inferInstanceAs (_root_.AlgebraicGeometry.IsOpenImmersion V.ι))
  exact (cohomologySupportedOn_iff_supp_subset _ _ _).symm.trans <|
    (cohomologySupportedOn_iff_isZero_pull (schemeSpaceMap g) hj
      (range_ptsMap_schemeSpaceMap_of_isLocalizationAway g r hg) E).trans <|
      ((pull (schemeSpaceMap g)).mapIso e).isZero_iff.symm.trans
        (isZero_pull_schemeSpaceMap_iff U g r hg M)

/-- **Lemma 2.6** (`lem:sites-affine`), (3): let `I ⊆ A` be a finitely generated ideal, and let
`E ∈ D_qc(X)` correspond to `M ∈ D(A)`. Then `supp(E) ⊆ V(I)` if and only if every element of every
`H^i(M)` is annihilated by a power of `I`.

Source statement: "Let $I \subseteq A$ be a finitely generated ideal. Suppose that
$E \in D_{\operatorname{qc}}(X)$ corresponds to $M$. Then $E$ is supported in $V(I)$ if, and only
if, every element of every $H^i(M)$ is annihilated by a power of $I$. [...]" -/
@[paper Lan26m "lem:sites-affine-support"]
theorem supp_subset_zeroLocusPoints_iff (I : Ideal Γ((toScheme B S hS).obj U, ⊤)) (hI : I.FG)
    {M : DerivedCategory (ModuleCat.{u} Γ((toScheme B S hS).obj U, ⊤))} {E : D B S hS (space U)}
    (e : (derivedAssociated U).obj M ≅ E) :
    supp (space U) E ⊆ zeroLocusPoints U I ↔
      ∀ (i : ℤ) (x : (DerivedCategory.homologyFunctor
        (ModuleCat.{u} Γ((toScheme B S hS).obj U, ⊤)) i).obj M),
        ∃ n : ℕ, ∀ a ∈ I ^ n, a • x = 0 := by
  obtain ⟨s, rfl⟩ := hI
  have h₁ : supp (space U) E ⊆ zeroLocusPoints U (Ideal.span (s : Set _)) ↔
      ∀ r ∈ s, supp (space U) E ⊆ zeroLocusPoints U (Ideal.span {r}) :=
    ⟨fun h r hr p hp ↦ (mem_zeroLocusPoints_span_iff _ p).1 (h hp) r hr,
      fun h p hp ↦ (mem_zeroLocusPoints_span_iff _ p).2 fun r hr ↦ h r hr hp⟩
  rw [h₁]
  simp only [supp_subset_zeroLocusPoints_span_singleton_iff U _ e,
    subsingleton_localizedModule_powers_iff]
  exact ⟨fun h i x ↦ exists_pow_smul_eq_zero_of_forall_mem s x fun r hr ↦ h r hr i x,
    fun h r hr i x ↦ (h i x).imp fun n hn ↦
      hn _ (Ideal.pow_mem_pow (Ideal.subset_span hr) n)⟩

/-- **Lemma 2.6** (`lem:sites-affine`), (3), finite length: let `A` be a Noetherian local ring with
maximal ideal `𝔪`, and let `E ∈ D^b_coh(X)` correspond to `M ∈ D(A)`. Then `supp(E) ⊆ V(𝔪)` if and
only if the modules `H^i(M)` have finite length.

Source statement: "If $A$ is a Noetherian local ring with maximal ideal $I$ and
$E \in D^b_{\operatorname{coh}}(X)$, then this holds if, and only if, the modules $H^i(M)$ have
finite length." -/
@[paper Lan26m "lem:sites-affine-support" "(finite length)"]
theorem supp_subset_zeroLocusPoints_maximalIdeal_iff
    [IsNoetherianRing Γ((toScheme B S hS).obj U, ⊤)] [IsLocalRing Γ((toScheme B S hS).obj U, ⊤)]
    {M : DerivedCategory (ModuleCat.{u} Γ((toScheme B S hS).obj U, ⊤))} {E : D B S hS (space U)}
    (e : (derivedAssociated U).obj M ≅ E)
    (hE : DerivedCategoryB.derivedCategoryBBounded (coh (space U)) E) :
    supp (space U) E ⊆
        zeroLocusPoints U (IsLocalRing.maximalIdeal Γ((toScheme B S hS).obj U, ⊤)) ↔
      ∀ i : ℤ, IsFiniteLength Γ((toScheme B S hS).obj U, ⊤) ((DerivedCategory.homologyFunctor
        (ModuleCat.{u} Γ((toScheme B S hS).obj U, ⊤)) i).obj M) := by
  have := (DirectImageLocalization.isWeakSerre_coh (space U)).isClosedUnderIsomorphisms
  rw [← cohomologySupportedOn_iff_supp_subset]
  refine Iff.trans ⟨cohomologySupportedOn_of_iso e.symm, cohomologySupportedOn_of_iso e⟩
    ((cohomologySupportedOn_iff U _ (IsNoetherian.noetherian _) M).trans
      (forall_congr' fun i ↦ ?_))
  have : Module.Finite Γ((toScheme B S hS).obj U, ⊤) ((DerivedCategory.homologyFunctor
      (ModuleCat.{u} Γ((toScheme B S hS).obj U, ⊤)) i).obj M) :=
    (coh_associated_iff U _).1 ((coh (space U)).prop_of_iso
      ((DerivedCategory.homologyFunctor (Space.Modules.{u, u} B S hS (space U).1
        (space U).2) i).mapIso e.symm ≪≫ homologyIso U M i) (hE.2 i))
  rw [isIPowerTorsion_iff_support_subset _ _ _ (IsNoetherian.noetherian _),
    PrimeSpectrum.zeroLocus_eq_singleton]
  refine ⟨isFiniteLength_of_support_subset, fun h ↦ ?_⟩
  obtain _ | _ := subsingleton_or_nontrivial ((DerivedCategory.homologyFunctor
      (ModuleCat.{u} Γ((toScheme B S hS).obj U, ⊤)) i).obj M)
  · exact (Module.support_eq_empty_iff.2 inferInstance).le.trans (Set.empty_subset _)
  · exact (support_of_isFiniteLength h).le

end DCAG.AlgebraicSpace.Affine
