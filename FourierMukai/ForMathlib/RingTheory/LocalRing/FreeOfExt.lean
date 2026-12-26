/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
import FourierMukai.ForMathlib.RingTheory.LocalRing.MinimalResolution
import Mathlib.Algebra.Category.ModuleCat.Ext.HasExt
import Mathlib.Algebra.Category.ModuleCat.Kernels
import Mathlib.Algebra.Homology.DerivedCategory.Ext.EnoughProjectives
import Mathlib.Algebra.Homology.DerivedCategory.Ext.ExactSequences
import Mathlib.RingTheory.LocalRing.ResidueField.Ideal
import Mathlib.RingTheory.Spectrum.Prime.FreeLocus

/-!
# Freeness of a module and its first extension group with the residue field

A finitely presented module $M$ over a local ring $(R, \mathfrak m, k)$ is free if
$\operatorname{Ext}^1_R(M, k) = 0$.  A finitely presented module $M$ over a ring $R$ is free at the
prime $\mathfrak p$ if $\operatorname{Ext}^1_R(M, \kappa(\mathfrak p)) = 0$.

## Main results

* `ModuleCat.subsingleton_ext_one_iff_of_surjective`: for a surjection $F \to M$ from a projective
  module, with kernel $N$, $\operatorname{Ext}^1(M, W) = 0$ if and only if every linear map
  $N \to W$ extends to $F$.
* `Module.free_of_subsingleton_ext_residueField`: the local case.
* `Module.subsingleton_ext_localizedModule_residueField`: the vanishing of
  $\operatorname{Ext}^1(M, \kappa(\mathfrak p))$ passes to the localization at $\mathfrak p$.
* `Module.mem_freeLocus_of_subsingleton_ext_residueField`: freeness at a prime.

## References

* [AJS23] L. Alonso Tarrío, A. Jeremías López, F. Sancho de Salas, *Relative perfect complexes*,
  Lemma 2.2.

## Tags

free module, extension group, residue field, local ring
-/

universe u

open CategoryTheory IsLocalRing TensorProduct

namespace ModuleCat

variable {R : Type u} [CommRing R] {F M : Type u} [AddCommGroup F] [Module R F] [AddCommGroup M]
  [Module R M] (W : Type u) [AddCommGroup W] [Module R W]

/-- Let $F \to M$ be a surjective linear map with $F$ projective, and let $N$ be its kernel.  Then
$\operatorname{Ext}^1(M, W) = 0$ if and only if every linear map $N \to W$ extends to $F$. -/
theorem subsingleton_ext_one_iff_of_surjective [Module.Projective R F] {q : F →ₗ[R] M}
    (hq : Function.Surjective q) :
    Subsingleton (Abelian.Ext (of R M) (of R W) 1) ↔
      ∀ f : LinearMap.ker q →ₗ[R] W, ∃ g : F →ₗ[R] W, g ∘ₗ (LinearMap.ker q).subtype = f := by
  have hS := LinearMap.shortExact_shortComplexKer hq
  have : Projective q.shortComplexKer.X₂ := (of R F).projective_of_categoryTheory_projective
  refine ⟨fun h f ↦ ?_, fun h ↦ subsingleton_of_forall_eq 0 fun x ↦ ?_⟩
  · obtain ⟨g, hg⟩ := Abelian.Ext.contravariant_sequence_exact₁ hS (of R W)
      (Abelian.Ext.mk₀ (ofHom f)) (add_zero 1) (Subsingleton.elim _ _)
    obtain ⟨g, rfl⟩ := (Abelian.Ext.mk₀_bijective _ _).2 g
    rw [Abelian.Ext.mk₀_comp_mk₀] at hg
    exact ⟨g.hom, congrArg Hom.hom ((Abelian.Ext.mk₀_bijective _ _).1 hg)⟩
  · obtain ⟨f, rfl⟩ := Abelian.Ext.contravariant_sequence_exact₃ hS (of R W) x
      (Abelian.Ext.eq_zero_of_projective _) (add_zero 1)
    obtain ⟨f, rfl⟩ := (Abelian.Ext.mk₀_bijective _ _).2 f
    obtain ⟨g, hg⟩ := h f.hom
    have hf : f = q.shortComplexKer.f ≫ ofHom g := hom_ext hg.symm
    rw [hf, ← Abelian.Ext.mk₀_comp_mk₀, hS.extClass_comp_assoc]

end ModuleCat

namespace Module

variable {R : Type u} [CommRing R] (M : Type u) [AddCommGroup M] [Module R M]

/-- **[AJS23, Lemma 2.2], (iii) ⇒ (i)**: a finitely presented module $M$ over a local ring with
residue field $k$ is free if $\operatorname{Ext}^1(M, k) = 0$. -/
theorem free_of_subsingleton_ext_residueField [IsLocalRing R] [Module.FinitePresentation R M]
    (h : Subsingleton (Abelian.Ext (ModuleCat.of R M) (ModuleCat.of R (ResidueField R)) 1)) :
    Module.Free R M := by
  obtain ⟨m, u, hu, hker⟩ := exists_surjective_ker_le_maximalIdeal_smul_top R M
  have hN : (LinearMap.ker u).FG := Module.FinitePresentation.fg_ker u hu
  have := Module.Finite.iff_fg.2 hN
  -- every linear map from the kernel to the residue field is zero
  have h0 (f : LinearMap.ker u →ₗ[R] ResidueField R) : f = 0 := by
    obtain ⟨g, rfl⟩ := (ModuleCat.subsingleton_ext_one_iff_of_surjective _ hu).1 h f
    ext x
    refine Submodule.smul_induction_on (p := fun y ↦ g y = 0) (hker x.2)
      (fun r hr y _ ↦ ?_) fun y z hy hz ↦ ?_
    · rw [map_smul, Algebra.smul_def, ResidueField.algebraMap_eq, (residue_eq_zero_iff r).2 hr,
        zero_mul]
    · rw [map_add, hy, hz, add_zero]
  -- so the kernel is zero, by Nakayama's lemma
  have hsub : Subsingleton (ResidueField R ⊗[R] LinearMap.ker u) :=
    subsingleton_of_forall_eq 0 fun x ↦
      (Module.forall_dual_apply_eq_zero_iff (ResidueField R) x).1 fun φ ↦ by
      have hφ : φ = 0 := by
        refine TensorProduct.AlgebraTensorModule.curry_injective (LinearMap.ext_ring ?_)
        ext y
        exact LinearMap.congr_fun
          (h0 ((φ.restrictScalars R) ∘ₗ TensorProduct.mk R (ResidueField R) _ 1)) y
      rw [hφ, LinearMap.zero_apply]
  have := IsLocalRing.subsingleton_tensorProduct.1 hsub
  have hbot : LinearMap.ker u = ⊥ := Submodule.subsingleton_iff_eq_bot.1 this
  exact Module.Free.of_equiv (LinearEquiv.ofBijective u ⟨LinearMap.ker_eq_bot.1 hbot, hu⟩)

/-- Let $M$ be a finite module over a ring $R$ and $\mathfrak p$ a prime.  If
$\operatorname{Ext}^1_R(M, \kappa(\mathfrak p)) = 0$, then
$\operatorname{Ext}^1_{R_{\mathfrak p}}(M_{\mathfrak p}, \kappa(\mathfrak p)) = 0$. -/
theorem subsingleton_ext_localizedModule_residueField [Module.Finite R M] (p : Ideal R) [p.IsPrime]
    (h : Subsingleton (Abelian.Ext (ModuleCat.of R M) (ModuleCat.of R p.ResidueField) 1)) :
    Subsingleton (Abelian.Ext
      (ModuleCat.of (Localization.AtPrime p) (LocalizedModule p.primeCompl M))
      (ModuleCat.of (Localization.AtPrime p) p.ResidueField) 1) := by
  obtain ⟨m, q, hq⟩ := Module.Finite.exists_fin' R M
  let S := p.primeCompl
  let mk := LocalizedModule.mkLinearMap S (Fin m → R)
  let q' : LocalizedModule S (Fin m → R) →ₗ[Localization S] LocalizedModule S M :=
    LocalizedModule.map S q
  have hq' : Function.Surjective q' := LocalizedModule.map_surjective S q hq
  have : Module.Free (Localization S) (LocalizedModule S (Fin m → R)) :=
    Module.free_of_isLocalizedModule S mk
  have hunit (s : S) : IsUnit (algebraMap R p.ResidueField s) :=
    isUnit_iff_ne_zero.2 (Ideal.algebraMap_residueField_eq_zero.not.2 s.2)
  refine (ModuleCat.subsingleton_ext_one_iff_of_surjective _ hq').2 fun f ↦ ?_
  let ι : LinearMap.ker q →ₗ[R] LinearMap.ker q' :=
    LinearMap.codRestrict ((LinearMap.ker q').restrictScalars R) (mk ∘ₗ (LinearMap.ker q).subtype)
      fun x ↦ by
        change q' (LocalizedModule.mk _ 1) = 0
        rw [LocalizedModule.map_mk, Submodule.subtype_apply, LinearMap.mem_ker.1 x.2,
          LocalizedModule.zero_mk]
  obtain ⟨g, hg⟩ := (ModuleCat.subsingleton_ext_one_iff_of_surjective _ hq).1 h
    ((f.restrictScalars R) ∘ₗ ι)
  have hu (s : S) : IsUnit (algebraMap R (Module.End R p.ResidueField) s) :=
    (Module.End.isUnit_iff _).2 (by
      convert (hunit s).unit.mulLeft_bijective using 1
      ext y
      exact Algebra.smul_def (s : R) y)
  let g' := (IsLocalizedModule.lift S mk g hu).extendScalarsOfIsLocalization S (Localization S)
  refine ⟨g', LinearMap.ext fun ⟨x, hx⟩ ↦ ?_⟩
  induction x using LocalizedModule.induction_on with | h y s =>
  -- a multiple of `y` lies in the kernel of `q`
  have hy : LocalizedModule.mk (q y) s = 0 := (LocalizedModule.map_mk S q y s).symm.trans hx
  obtain ⟨c, hc⟩ := LocalizedModule.mk_eq.1 (hy.trans (LocalizedModule.zero_mk (1 : S)).symm)
  have hcy : c • y ∈ LinearMap.ker q := by
    rw [LinearMap.mem_ker, Submonoid.smul_def, map_smul, ← Submonoid.smul_def]
    simpa using hc
  have hxy : ((c * s : S) : R) • LocalizedModule.mk y s = mk (c • y) := by
    rw [LocalizedModule.smul'_mk, ← Submonoid.smul_def, mul_comm, mul_smul,
      LocalizedModule.mk_cancel, LocalizedModule.mkLinearMap_apply]
  refine ((Module.End.isUnit_iff _).1 (hu (c * s))).1 ?_
  calc ((c * s : S) : R) • g' (LocalizedModule.mk y s)
    _ = g' (mk (c • y)) := ((g'.restrictScalars R).map_smul _ _).symm.trans (congrArg g' hxy)
    _ = g (c • y) := IsLocalizedModule.lift_apply S mk g hu (c • y)
    _ = f (ι ⟨c • y, hcy⟩) := LinearMap.congr_fun hg ⟨c • y, hcy⟩
    _ = ((c * s : S) : R) • f ⟨LocalizedModule.mk y s, hx⟩ :=
      (congrArg f (Subtype.ext hxy.symm)).trans ((f.restrictScalars R).map_smul _ _)

/-- A finitely presented module $M$ over a ring $R$ is free at the prime $\mathfrak p$ if
$\operatorname{Ext}^1_R(M, \kappa(\mathfrak p)) = 0$. -/
theorem mem_freeLocus_of_subsingleton_ext_residueField [Module.FinitePresentation R M]
    (p : PrimeSpectrum R)
    (h : Subsingleton (Abelian.Ext (ModuleCat.of R M) (ModuleCat.of R p.asIdeal.ResidueField) 1)) :
    p ∈ freeLocus R M :=
  have := subsingleton_ext_localizedModule_residueField M p.asIdeal h
  free_of_subsingleton_ext_residueField _ this

end Module
