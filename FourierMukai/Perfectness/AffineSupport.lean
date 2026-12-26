/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
import FourierMukai.AlgebraicSpace.Points.DerivedFibreSupport
import FourierMukai.Perfectness.AffineRingMaps
import FourierMukai.Perfectness.Characterization
import StacksFrontier.AlgebraicGeometry.Spaces.AffineDerivedSectionsShiftedHom

/-!
# Supports on an affine space and annihilators of cohomology

Let `T = Spec R` be an affine object of the site with `R` Noetherian.  An object `K` of
`D^b_coh(T)` has bounded, finitely generated derived sections, and at a prime `p` that contains the
annihilator of their cohomology the derived fibre of `K` is not zero.  Hence the derived fibre at
`p` of every object whose support contains that of `K` is not zero either.

## Main definitions

* `DerivedCategory.homologyAnnihilator`: the ideal of the elements that kill the cohomology of an
  object of `D(R)`.

## Main results

* `FourierMukai.Perfectness.isZero_pull_residueHom_iff`: the derived fibre at a prime.
* `FourierMukai.Perfectness.not_isZero_pull_residueHom_of_supp_subset`: derived fibres and
  supports.

## References

* [Nee92] A. Neeman, *The chromatic tower for D(R)*, Lemma 1.2.
* [Stacks Project](https://stacks.math.columbia.edu), Tag 08IK.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space

universe w u

section Algebra

variable {R : Type u} [CommRing R]

/-- The ideal of the elements of `R` that kill the cohomology of an object of `D(R)`. -/
def DerivedCategory.homologyAnnihilator [HasDerivedCategory.{w} (ModuleCat.{u} R)]
    (N : DerivedCategory (ModuleCat.{u} R)) : Ideal R :=
  ⨅ i : ℤ, Module.annihilator R ((DerivedCategory.homologyFunctor (ModuleCat.{u} R) i).obj N)

theorem DerivedCategory.mem_homologyAnnihilator_iff [HasDerivedCategory.{w} (ModuleCat.{u} R)]
    {N : DerivedCategory (ModuleCat.{u} R)} {r : R} :
    r ∈ N.homologyAnnihilator ↔
      ∀ i, ∀ y : (DerivedCategory.homologyFunctor (ModuleCat.{u} R) i).obj N, r • y = 0 := by
  simp only [homologyAnnihilator, Ideal.mem_iInf, Module.mem_annihilator]

/-- A prime that contains the annihilator of the cohomology of a bounded object contains the
annihilator of one of the cohomology modules. -/
theorem DerivedCategory.exists_annihilator_le_of_homologyAnnihilator_le
    [HasDerivedCategory.{w} (ModuleCat.{u} R)] (N : DerivedCategory (ModuleCat.{u} R)) (a b : ℤ)
    [N.IsGE a] [N.IsLE b] (p : Ideal R) [hp : p.IsPrime] (h : N.homologyAnnihilator ≤ p) :
    ∃ i, Module.annihilator R
      ((DerivedCategory.homologyFunctor (ModuleCat.{u} R) i).obj N) ≤ p := by
  have hle : (Finset.Icc a b).inf (fun i ↦ Module.annihilator R
      ((DerivedCategory.homologyFunctor (ModuleCat.{u} R) i).obj N)) ≤ N.homologyAnnihilator := by
    refine le_iInf fun i ↦ ?_
    by_cases hi : i ∈ Finset.Icc a b
    · exact Finset.inf_le hi
    · have hz : IsZero ((DerivedCategory.homologyFunctor (ModuleCat.{u} R) i).obj N) := by
        rcases lt_or_ge i a with h' | h'
        · exact N.isZero_of_isGE a i h'
        · exact N.isZero_of_isLE b i (not_le.1 fun h'' ↦ hi (Finset.mem_Icc.2 ⟨h', h''⟩))
      have := ModuleCat.subsingleton_of_isZero hz
      rw [Module.annihilator_eq_top_iff.2 this]
      exact le_top
  obtain ⟨i, -, hi⟩ := (Ideal.IsPrime.inf_le' hp).1 (hle.trans h)
  exact ⟨i, hi⟩

end Algebra

namespace FourierMukai.Perfectness

open CochainComplex.DerivedExtensionScalars
open FourierMukai.AlgebraicSpace FourierMukai.AlgebraicSpace.DerivedNakayama

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian
attribute [-instance] Stacks.Cohomology.SiteModules.moduleSheavesAbelian
  Stacks.Cohomology.SiteModules.moduleSheavesGrothendieck

/-- **Derived fibres at the primes that contain the annihilator**: let `N` be a bounded object of
`D(R)` with finitely generated cohomology.  At a prime `p` that contains the annihilator of the
cohomology, `N ⊗^L κ(p) ≠ 0`. -/
theorem not_isZero_extendScalars_of_homologyAnnihilator_le {R : Type u} [CommRing R]
    [IsNoetherianRing R] (N : DerivedCategory (ModuleCat.{u} R)) (a b : ℤ) [N.IsGE a] [N.IsLE b]
    (hN : FGHomology N) (p : Ideal R) [p.IsPrime] (h : N.homologyAnnihilator ≤ p) :
    ¬ IsZero ((totalDerivedExtensionScalars.{u, u, u} (algebraMap R p.ResidueField)).functor.obj
      N) := by
  rw [isZero_extendScalars_residueField_iff p hN]
  intro hz
  obtain ⟨i, hi⟩ := N.exists_annihilator_le_of_homologyAnnihilator_le a b p h
  have := hN i
  have hmem : (⟨p, inferInstance⟩ : PrimeSpectrum R) ∈ Module.support R
      ((DerivedCategory.homologyFunctor (ModuleCat.{u} R) i).obj N) :=
    Module.mem_support_iff_of_finite.2 hi
  obtain ⟨y, hy⟩ := (mem_support_iff_exists_forall_notMem _).1 hmem
  obtain ⟨s, hs, hs0⟩ := hz i y
  exact hy s hs hs0

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}
  (T : BigFppfOver B S hS) [IsAffine ((BigFppfOver.toScheme B S hS).obj T)]

/-- **The derived fibre at a prime** `p` of `R`, for `T = Spec R` affine and `K ∈ D_qc(T)`:
the inverse image of `K` to the residue field of `p` vanishes if and only if
`RΓ(T, K) ⊗^L κ(p)` does. -/
theorem isZero_pull_residueHom_iff {K : D B S hS (AlgebraicGeometry.yonedaSpace B S hS T)}
    (hK : Dqc _ K) (p : Ideal Γ((BigFppfOver.toScheme B S hS).obj T, ⊤)) [p.IsPrime] :
    IsZero ((pull (representedSpaceMap B S hS (residueHom T p))).obj K) ↔
      IsZero ((totalDerivedExtensionScalars.{u, u, u} (algebraMap _ p.ResidueField)).functor.obj
        ((representedAffineDerivedSections B S hS T).obj K)) := by
  have := isIso_representedAffineDerivedAdjunction_counit_app B S hS T K hK
  let N := (representedAffineDerivedSections B S hS T).obj K
  let e : (pull (representedSpaceMap B S hS (residueHom T p))).obj K ≅ _ :=
    (pull (representedSpaceMap B S hS (residueHom T p))).mapIso
      (asIso ((representedAffineDerivedAdjunction B S hS T).counit.app K)).symm ≪≫
        (representedAffineDerivedBaseChangeIso B S hS (residueHom T p)).app N
  refine e.isZero_iff.trans ((isZero_representedAffineDerivedAssociated_iff _ _).trans ?_)
  exact (congrArg (fun φ ↦ IsZero ((totalDerivedExtensionScalars.{u, u, u} φ).functor.obj N))
    (representedAffineCommRingCatHom_specOverHom T (contains_spec_residueField T p)
      (algebraMap _ p.ResidueField))).to_iff.trans
        (isZero_totalDerivedExtensionScalars_comp_ringEquiv _ _ _)

variable [IsNoetherianRing Γ((BigFppfOver.toScheme B S hS).obj T, ⊤)]

/-- The space of an affine object of the site with Noetherian ring is Noetherian. -/
theorem isNoetherianSpace_yonedaSpace :
    IsNoetherianSpace B.contains_terminal (AlgebraicGeometry.yonedaSpace B S hS T) :=
  isNoetherian_yoneda_of_isAffine B S hS (T := T) B.contains_terminal

/-- The derived sections of an object of `D^b_coh(T)` have finitely generated cohomology. -/
theorem fgHomology_sections {K : D B S hS (AlgebraicGeometry.yonedaSpace B S hS T)}
    (hK : DbCoh _ K) : FGHomology ((representedAffineDerivedSections B S hS T).obj K) :=
  fun i ↦ ((StacksDraft.PseudoCoherence.pseudoCoherent_iff_boundedAbove_finite_homology _ i
    PUnit.{u + 1}).1.1
      (isPseudoCoherentFrom_representedAffineDerivedSections B S hS T K hK.2 i)).2 i le_rfl

omit [IsNoetherianRing Γ((BigFppfOver.toScheme B S hS).obj T, ⊤)] in
/-- The derived sections of an object of `D^b_coh(T)` are bounded. -/
theorem exists_isGE_isLE_sections {K : D B S hS (AlgebraicGeometry.yonedaSpace B S hS T)}
    (hK : DbCoh _ K) : ∃ a b : ℤ, ((representedAffineDerivedSections B S hS T).obj K).IsGE a ∧
      ((representedAffineDerivedSections B S hS T).obj K).IsLE b := by
  obtain ⟨⟨a, b, ha, hb⟩, hq⟩ := (dbqc_iff K).1 hK.1
  refine ⟨a, b, (DerivedCategory.isGE_iff _ _).2 fun i hi ↦ ?_,
    (DerivedCategory.isLE_iff _ _).2 fun i hi ↦ ?_⟩
  · exact ((representedAffineSections B S hS T).map_isZero (K.isZero_of_isGE a i hi)).of_iso
      (representedAffineDerivedSectionsHomologyIso B S hS T K hq i)
  · exact ((representedAffineSections B S hS T).map_isZero (K.isZero_of_isLE b i hi)).of_iso
      (representedAffineDerivedSectionsHomologyIso B S hS T K hq i)

/-- **Derived fibres and supports**: let `K` and `P` be objects of `D^b_coh(T)` with
`Supp(K) ⊆ Supp(P)`.  At a prime `p` that contains the annihilator of the cohomology of
`RΓ(T, K)`, the derived fibre of `P` is not zero. -/
theorem not_isZero_pull_residueHom_of_supp_subset
    {K P : D B S hS (AlgebraicGeometry.yonedaSpace B S hS T)} (hK : DbCoh _ K) (hP : DbCoh _ P)
    (hKP : supp _ K ⊆ supp _ P) (p : Ideal Γ((BigFppfOver.toScheme B S hS).obj T, ⊤)) [p.IsPrime]
    (hp : ((representedAffineDerivedSections B S hS T).obj K).homologyAnnihilator ≤ p) :
    ¬ IsZero ((pull (representedSpaceMap B S hS (residueHom T p))).obj P) := by
  have hX := isNoetherianSpace_yonedaSpace (hS := hS) T
  obtain ⟨a, b, _, _⟩ := exists_isGE_isLE_sections T hK
  let x := specOverPoint T (contains_spec_residueField T p) (algebraMap _ p.ResidueField)
  have hx (E : D B S hS (AlgebraicGeometry.yonedaSpace B S hS T)) : IsZero ((pull x.hom).obj E) ↔
      IsZero ((pull (representedSpaceMap B S hS (residueHom T p))).obj E) :=
    (congrArg (fun f ↦ IsZero ((pull f).obj E)) (specOverPoint_hom T _ _)).to_iff
  have hKp : ¬ IsZero ((pull x.hom).obj K) := fun h ↦ by
    have h' := (isZero_pull_residueHom_iff T hK.1.2 p).1 ((hx K).1 h)
    exact not_isZero_extendScalars_of_homologyAnnihilator_le _ a b (fgHomology_sections T hK) p hp
      h'
  have hsupp {E : D B S hS (AlgebraicGeometry.yonedaSpace B S hS T)} (hE : DbCoh _ E) :
      supp _ E = AlgebraicSpace.derivedFibreSupport _ E :=
    supp_eq_derivedFibreSupport B.contains_terminal _ hX E hE.1.2 fun j ↦
      ⟨hE.1.2 j, ((isPseudoCoherent_iff_of_isNoetherian B S hS _ _ B.contains_terminal hX E
        hE.1.2).1 hE.2).2 j⟩
  have h₁ : x.point ∈ supp _ P := hKP (by rw [hsupp hK]; exact ⟨x, rfl, hKp⟩)
  rw [hsupp hP, AlgebraicSpace.derivedFibreSupport_eq P hP.1.2] at h₁
  exact fun h ↦ h₁ x rfl ((hx P).2 h)

end FourierMukai.Perfectness
