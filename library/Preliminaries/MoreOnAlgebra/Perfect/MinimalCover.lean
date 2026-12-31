/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

import Preliminaries.CohomologyOnSites.DerivedTensor.LeftKFlatResolutions
import Mathlib
import Preliminaries.CommutativeAlgebra.Homology.FiniteFreeComplex.ReductionModNonzerodivisor
import Preliminaries.CommutativeAlgebra.Homology.FiniteFreeComplex.TrivialIsoOfExact
import Preliminaries.MoreOnAlgebra.DerivedCategory.MapHomologyIso
import Preliminaries.MoreOnAlgebra.LiftAcyclicComplex
import Preliminaries.MoreOnAlgebra.Perfect.BaseChange
import Preliminaries.MoreOnAlgebra.Perfect.MinimalRepresentative
import Preliminaries.MoreOnAlgebra.Projective.Nakayama
import Preliminaries.MoreOnAlgebra.Projective.StablyFreeLift
import Preliminaries.MoreOnAlgebra.PseudoCoherent.Local
import Preliminaries.MoreOnAlgebra.PseudoCoherent.Relative.Defs
public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.LinearAlgebra.FreeModule.Basic
public import Mathlib.RingTheory.LocalRing.MaximalIdeal.Basic
public import Mathlib.RingTheory.Noetherian.Defs
public import Preliminaries.DerivedCategories.CoverOfTheLowestTerm
public import Preliminaries.DerivedCategories.DerivedCategory.SerreSubcategory
import Preliminaries.HomologicalAlgebra.TruncGECokernel
import Preliminaries.MoreOnAlgebra.Perfect.Local
import Preliminaries.MoreOnAlgebra.PseudoCoherent.Coherent
import Preliminaries.MoreOnAlgebra.Resolution.MinimalResolutionOfGenerators

/-!
# A minimal free cover of the lowest term of a complex

Let `R` be a Noetherian local ring with maximal ideal `𝔫` and let `N ∈ D^{≥ n}(R)` be bounded with
finite cohomology.  Then there is a distinguished triangle `M[-n] ⟶ A ⟶ N ⟶ M[-n+1]` in which `A` is
a bounded complex of finite free modules in degrees at least `n` and `M` is a submodule of `𝔫 Aⁿ`
which the differential kills.

## Main results

* `HomologicalComplex.shortExact_bottomCover`: the complex `F ⟶ Kⁿ⁺¹ ⟶ Kⁿ⁺² ⟶ ⋯` for a surjection
  `F ⟶ Kⁿ` onto the lowest term of `K`, as an extension of `K` by the kernel.
* `DCAG.Perfect.exists_triangle_range_le_maximalIdeal_smul`: the triangle above.

## References

* [Lan26m] P. Lank, the proof of Theorem 6.6.
* [Stacks Project](https://stacks.math.columbia.edu), Tags 064Q, 066E, 0152.

## Tags

local ring, minimal cover, derived category, finite free complex
-/

public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated HomologicalComplex

universe u

attribute [local instance 10000] HasDerivedCategory.standard

namespace HomologicalComplex

variable {C : Type*} [Category* C] [Abelian C] (K : CochainComplex C ℤ) (n : ℤ)
  (hd : ∀ i, (ComplexShape.up ℤ).Rel i n → K.d i n = 0) {F : C} (q : F ⟶ K.X n)

/-- In degree `n` the morphism from the complex `F ⟶ Kⁿ⁺¹ ⟶ ⋯` to `K` is `q : F ⟶ Kⁿ`. -/
@[reassoc]
theorem bottomCoverXIsoSelf_inv_comp :
    (K.bottomCoverXIsoSelf n hd q).inv ≫ (K.bottomCoverι n hd q).f n = q := by
  rw [Iso.inv_comp_eq, ← cancel_mono ((K.toBottomSingle n hd).f n), Category.assoc]
  refine (congrArg (fun φ : K.bottomCover n hd q ⟶ _ ↦ φ.f n) pullback.condition).trans ?_
  simp [HomologicalComplex.bottomCoverXIsoSelf, single_map_f_self]

/-- A morphism `i : M ⟶ F` with `i ≫ q = 0`, read as a morphism to the term of degree `n` of the
complex `F ⟶ Kⁿ⁺¹ ⟶ ⋯`, is killed by the differential. -/
theorem comp_bottomCover_d {M : C} (i : M ⟶ F) (hi : i ≫ q = 0) (j : ℤ) (hj : j ≠ n) :
    (i ≫ (K.bottomCoverXIsoSelf n hd q).inv) ≫ (K.bottomCover n hd q).d n j = 0 := by
  have := isIso_bottomCoverι_f K n hd q j hj
  rw [← cancel_mono ((K.bottomCoverι n hd q).f j), zero_comp, Category.assoc, ← Hom.comm,
    Category.assoc, reassoc_of% bottomCoverXIsoSelf_inv_comp K n hd q, reassoc_of% hi, zero_comp]

/-- Let `q : F ⟶ Kⁿ` be an epimorphism with kernel `i : M ⟶ F`.  Then `M`, placed in degree `n`, is
the kernel of the epimorphism from the complex `F ⟶ Kⁿ⁺¹ ⟶ ⋯` to `K`. -/
theorem shortExact_bottomCover [Epi q] {M : C} (i : M ⟶ F) [Mono i] (hi : i ≫ q = 0)
    (hq : (ShortComplex.mk i q hi).Exact) :
    ∃ h, (ShortComplex.mk (mkHomFromSingle (i ≫ (K.bottomCoverXIsoSelf n hd q).inv)
      fun j hj ↦ comp_bottomCover_d K n hd q i hi j (by simp at hj; lia))
        (K.bottomCoverι n hd q) h).ShortExact := by
  refine ⟨from_single_hom_ext (by simp [bottomCoverXIsoSelf_inv_comp, hi]), ?_⟩
  refine shortExact_of_degreewise_shortExact _ fun j ↦ ?_
  obtain rfl | hj := eq_or_ne j n
  · refine ShortComplex.shortExact_of_iso (S₁ := ShortComplex.mk i q hi)
      (ShortComplex.isoMk (singleObjXSelf (ComplexShape.up ℤ) j M).symm
        (K.bottomCoverXIsoSelf j hd q).symm (Iso.refl _) ?_ ?_) (ShortComplex.ShortExact.mk hq)
    · simp
    · exact (bottomCoverXIsoSelf_inv_comp K j hd q).trans (Category.comp_id _).symm
  · have hz : IsZero (((single C (ComplexShape.up ℤ) n).obj M).X j) :=
      isZero_single_obj_X _ _ _ _ hj
    have := isIso_bottomCoverι_f K n hd q j hj
    have hm : Mono ((mkHomFromSingle (i ≫ (K.bottomCoverXIsoSelf n hd q).inv)
      fun j hj ↦ comp_bottomCover_d K n hd q i hi j (by simp at hj; lia)).f j) :=
      ⟨fun _ _ _ ↦ hz.eq_of_tgt _ _⟩
    refine ShortComplex.ShortExact.mk' ((ShortComplex.exact_iff_mono _ (hz.eq_of_src _ _)).2 ?_)
      hm ?_
    · exact inferInstanceAs (Mono ((K.bottomCoverι n hd q).f j))
    · exact inferInstanceAs (Epi ((K.bottomCoverι n hd q).f j))

end HomologicalComplex

namespace DCAG.Perfect

open IsLocalRing

variable {R : Type u} [CommRing R]

/-- Over a Noetherian ring, a bounded complex with finite cohomology is pseudo-coherent. -/
private theorem isPseudoCoherent_of_bounded [IsNoetherianRing R]
    {N : DerivedCategory (ModuleCat.{u} R)}
    (hN : DerivedCategoryB.derivedCategoryBBounded
      (fun X : ModuleCat.{u} R ↦ Module.Finite R X) N) : PseudoCoherence.IsPseudoCoherent N := by
  obtain ⟨⟨-, ⟨b, hb⟩⟩, hfin⟩ := hN
  exact (PseudoCoherence.pseudoCoherent_iff_boundedAbove_finite_homology N 0 PUnit).2.1.2
    ⟨⟨b, hb⟩, hfin⟩

/-- The canonical truncation of a complex of finite free modules has a finite lowest term and finite
free terms in the other degrees. -/
private theorem finite_free_truncGE (P : CochainComplex (ModuleCat.{u} R) ℤ)
    (hP : ∀ i, PseudoCoherence.IsFiniteFree (P.X i)) (n : ℤ) :
    Module.Finite R ((P.truncGE n).X n) ∧ ∀ i, i ≠ n → Module.Finite R ((P.truncGE n).X i) ∧
      Module.Free R ((P.truncGE n).X i) := by
  refine ⟨?_, fun i hi ↦ ?_⟩
  · have := (hP n).1
    have : Module.Finite R (cokernel (P.d (n - 1) n) : ModuleCat.{u} R) :=
      Module.Finite.of_surjective (cokernel.π (P.d (n - 1) n)).hom
        ((ModuleCat.epi_iff_surjective _).1 inferInstance)
    exact Module.Finite.equiv (CochainComplex.truncGEXIsoCokernel P n).toLinearEquiv.symm
  · obtain hi | hi := hi.lt_or_gt
    · have := ModuleCat.isZero_iff_subsingleton.mp
        (CochainComplex.isZero_of_isStrictlyGE (P.truncGE n) n i hi)
      exact ⟨inferInstance, inferInstance⟩
    · have h := hP i
      let e := (CochainComplex.truncGEXIso P n i hi).toLinearEquiv
      have := h.1
      have := h.2
      exact ⟨Module.Finite.equiv e.symm, Module.Free.of_equiv e.symm⟩

/-- Let `K` be a bounded complex in degrees at least `n` over a local ring, with `Kⁿ` finite and the
other terms finite free.  Then `K` is the quotient of a bounded complex `A` of finite free modules
in degrees at least `n` by a submodule of `𝔫 Aⁿ` placed in degree `n`. -/
private theorem exists_shortExact_range_le_maximalIdeal_smul [IsLocalRing R]
    (K : CochainComplex (ModuleCat.{u} R) ℤ) (n b : ℤ) [K.IsStrictlyGE n] [K.IsStrictlyLE b]
    (hKn : Module.Finite R (K.X n))
    (hK : ∀ i, i ≠ n → Module.Finite R (K.X i) ∧ Module.Free R (K.X i)) :
    ∃ (M : ModuleCat.{u} R) (A : CochainComplex (ModuleCat.{u} R) ℤ) (c : M ⟶ A.X n)
      (hc : ∀ j, (ComplexShape.up ℤ).Rel n j → c ≫ A.d n j = 0) (π : A ⟶ K)
      (h : mkHomFromSingle c hc ≫ π = 0),
      (ShortComplex.mk (mkHomFromSingle c hc) π h).ShortExact ∧
      A.IsStrictlyGE n ∧ A.IsStrictlyLE (max b n) ∧
      (∀ i, Module.Finite R (A.X i) ∧ Module.Free R (A.X i)) ∧
      Function.Injective c ∧ LinearMap.range c.hom ≤ maximalIdeal R • ⊤ := by
  obtain ⟨k, p, hp, hker⟩ := Module.exists_surjective_ker_le_maximalIdeal_smul_top R (K.X n)
  have hd (i : ℤ) (hi : (ComplexShape.up ℤ).Rel i n) : K.d i n = 0 :=
    (K.isZero_of_isStrictlyGE n i (by simp at hi; lia)).eq_of_src _ _
  let q : ModuleCat.of R (Fin k → R) ⟶ K.X n := ModuleCat.ofHom p
  have : Epi q := (ModuleCat.epi_iff_surjective q).2 hp
  let i : ModuleCat.of R (LinearMap.ker p) ⟶ ModuleCat.of R (Fin k → R) :=
    ModuleCat.ofHom (LinearMap.ker p).subtype
  have : Mono i := (ModuleCat.mono_iff_injective i).2 Subtype.val_injective
  have hi : i ≫ q = 0 := ModuleCat.hom_ext (LinearMap.ext fun x ↦ x.2)
  obtain ⟨h, hS⟩ := shortExact_bottomCover K n hd q i hi
    ((ShortComplex.moduleCat_exact_iff _).2 fun x hx ↦ ⟨⟨x, hx⟩, rfl⟩)
  let e := (K.bottomCoverXIsoSelf n hd q).toLinearEquiv
  let e' (j : ℤ) (hj : j ≠ n) := K.bottomCoverXIsoOfNe n hd q j hj
  refine ⟨_, K.bottomCover n hd q, _, _, _, h, hS,
    (CochainComplex.isStrictlyGE_iff _ _).2 fun j hj ↦
      (K.isZero_of_isStrictlyGE n j hj).of_iso (e' j hj.ne),
    (CochainComplex.isStrictlyLE_iff _ _).2 fun j hj ↦
      (K.isZero_of_isStrictlyLE b j (by lia)).of_iso (e' j (by lia)), fun j ↦ ?_,
    e.symm.injective.comp Subtype.val_injective, ?_⟩
  · obtain rfl | hj := eq_or_ne j n
    · exact ⟨Module.Finite.equiv e.symm, Module.Free.of_equiv e.symm⟩
    · have := (hK j hj).1
      have := (hK j hj).2
      exact ⟨Module.Finite.equiv (e' j hj).toLinearEquiv.symm,
        Module.Free.of_equiv (e' j hj).toLinearEquiv.symm⟩
  · rintro _ ⟨x, rfl⟩
    exact Submodule.smul_mono le_rfl le_top ((Submodule.map_smul'' _ _ e.symm.toLinearMap).le
      (Submodule.mem_map_of_mem (hker x.2)))

/-- Let `R` be a Noetherian local ring with maximal ideal `𝔫` and let `N ∈ D^{≥ n}(R)` be bounded
with finite cohomology.  Then there are a bounded complex `A` of finite free modules in degrees at
least `n`, a module `M` with an injection `c : M ⟶ Aⁿ` whose image lies in `𝔫 Aⁿ` and is killed by
the differential, and a distinguished triangle `M[-n] ⟶ A ⟶ N ⟶ M[-n+1]` whose first morphism is
`c`. -/
theorem exists_triangle_range_le_maximalIdeal_smul [IsNoetherianRing R] [IsLocalRing R]
    {N : DerivedCategory (ModuleCat.{u} R)}
    (hN : DerivedCategoryB.derivedCategoryBBounded
      (fun X : ModuleCat.{u} R ↦ Module.Finite R X) N) (n : ℤ) (hNn : N.IsGE n) :
    ∃ (M : ModuleCat.{u} R) (A : CochainComplex (ModuleCat.{u} R) ℤ) (c : M ⟶ A.X n)
      (hc : ∀ j, (ComplexShape.up ℤ).Rel n j → c ≫ A.d n j = 0)
      (a : DerivedCategory.Q.obj A ⟶ N)
      (b : N ⟶ (DerivedCategory.Q.obj ((single _ (ComplexShape.up ℤ) n).obj M))⟦(1 : ℤ)⟧),
      A.IsStrictlyGE n ∧ (∃ b, A.IsStrictlyLE b) ∧
      (∀ i, Module.Finite R (A.X i) ∧ Module.Free R (A.X i)) ∧
      Function.Injective c ∧ LinearMap.range c.hom ≤ maximalIdeal R • ⊤ ∧
      Triangle.mk (DerivedCategory.Q.map (mkHomFromSingle c hc)) a b ∈ distTriang _ := by
  obtain ⟨P, hP, ⟨e⟩⟩ := isPseudoCoherent_of_bounded hN
  obtain ⟨b, hb⟩ := hP.upperBound
  have hPn : P.IsGE n := by
    have : (DerivedCategory.Q.obj P).IsGE n := DerivedCategory.TStructure.t.isGE_of_iso e.symm n
    exact (DerivedCategory.isGE_Q_obj_iff P n).1 this
  have := truncGE_isStrictlyLE.{u, u} P n b hb
  have hK := finite_free_truncGE P hP.finiteFree n
  obtain ⟨M, A, c, hc, π, h, hS, h₁, h₂, h₃, h₄, h₅⟩ :=
    exists_shortExact_range_le_maximalIdeal_smul (P.truncGE n) n b hK.1 hK.2
  let e' : DerivedCategory.Q.obj (P.truncGE n) ≅ N :=
    (asIso (DerivedCategory.Q.map (P.πTruncGE n))).symm ≪≫ e
  refine ⟨M, A, c, hc, DerivedCategory.Q.map π ≫ e'.hom,
    e'.inv ≫ DerivedCategory.triangleOfSESδ hS, h₁, ⟨_, h₂⟩, h₃, h₄, h₅,
    isomorphic_distinguished _ (DerivedCategory.triangleOfSES_distinguished hS) _
      (Triangle.isoMk _ _ (Iso.refl _) (Iso.refl _) e'.symm
        ((Category.comp_id _).trans (Category.id_comp _).symm) ?_
        ((congrArg (_ ≫ ·) ((shiftFunctor _ (1 : ℤ)).map_id _)).trans (Category.comp_id _)))⟩
  exact ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) e'.hom_inv_id).trans
    (Category.comp_id _))).trans (Category.id_comp _).symm

end DCAG.Perfect
