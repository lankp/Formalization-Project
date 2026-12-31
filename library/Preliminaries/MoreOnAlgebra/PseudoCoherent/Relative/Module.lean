/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Homology/PseudoCoherent/Relative/Module.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Preliminaries.MoreOnAlgebra.FinitePresentation.Transport
public import Preliminaries.MoreOnAlgebra.FinitePresentationRel.Basic
public import Preliminaries.MoreOnAlgebra.PseudoCoherent.Module
public import Preliminaries.MoreOnAlgebra.PseudoCoherent.Relative.Defs

/-!
# Relative pseudo-coherence of modules

## Main results

* `PseudoCoherence.moduleRelativelyPseudoCoherent_iff_finiteness_and_resolutions`: let `A` be an
  `R`-algebra of finite type and `M` an `A`-module. Relative to `R`, `M` is `0`-pseudo-coherent if
  and only if it is finite, `(-1)`-pseudo-coherent if and only if it is finitely presented relative
  to `R`, and `(-d)`-pseudo-coherent, or pseudo-coherent, if and only if it has a resolution by
  finite free modules of length `d`, or an infinite one, over every polynomial ring over `R` that
  maps onto `A`.

## References

* [Stacks Project, Tag 0675](https://stacks.math.columbia.edu/tag/0675)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open DCAG.PseudoCoherence

namespace PseudoCoherence

universe u

attribute [local instance] HasDerivedCategory.standard

private theorem pseudoCoherentFrom_of_iso {S : Type u} [Ring S]
    {K K' : DerivedCategory (ModuleCat.{u} S)} {m : ℤ}
    (hK : IsPseudoCoherentFrom K m) (e : K ≅ K') :
    IsPseudoCoherentFrom K' m := by
  obtain ⟨E, hE, α, hiso, hepi⟩ := hK
  refine ⟨E, hE, α ≫ e.hom, ?_, ?_⟩
  · intro i hi
    rw [Functor.map_comp]
    have := hiso i hi
    exact IsIso.comp_isIso
  · rw [Functor.map_comp]
    have : Epi ((DerivedCategory.homologyFunctor (ModuleCat.{u} S) m).map e.hom) :=
      IsIso.epi_of_iso _
    exact epi_comp _ _

private theorem restricted_single_pseudoCoherentFrom_iff
    {S : Type u} {A : Type u} [CommRing S] [CommRing A]
    (M : Type u) [AddCommGroup M] [Module A M]
    (f : S →+* A) (m : ℤ) :
    IsPseudoCoherentFrom
        ((ModuleCat.restrictScalars.{u} f).mapDerivedCategory.obj
          ((DerivedCategory.singleFunctor (ModuleCat.{u} A) 0).obj
            (ModuleCat.of A M))) m ↔
      @IsModulePseudoCoherentFrom S _ _ M _ (Module.compHom M f) m := by
  let : Module S M := Module.compHom M f
  let e := ((ModuleCat.restrictScalars.{u} f).mapDerivedCategorySingleFunctor 0).app
    (ModuleCat.of A M)
  exact ⟨fun h ↦ pseudoCoherentFrom_of_iso h e, fun h ↦ pseudoCoherentFrom_of_iso h e.symm⟩

private theorem finite_compHom_iff_of_surjective
    {S : Type u} {A : Type u} [CommRing S] [CommRing A]
    (M : Type u) [AddCommGroup M] [Module A M]
    (f : S →+* A) (hf : Function.Surjective f) :
    @Module.Finite S M _ _ (Module.compHom M f) ↔ Module.Finite A M := by
  let : Algebra S A := f.toAlgebra
  let : Module S M := Module.compHom M f
  let : IsScalarTower S A M := ⟨fun s a m ↦ by
    change (f s * a) • m = f s • a • m
    rw [mul_smul]⟩
  refine ⟨fun _ ↦ Module.Finite.of_restrictScalars_finite S A M, fun _ ↦ ?_⟩
  have : Module.Finite S A := Module.Finite.of_surjective (Algebra.linearMap S A) hf
  exact Module.Finite.trans A M

/-- Let `M` be viewed as a module over `S` along a ring map `f : S →+* A`. It is pseudo-coherent in
degree `0` if and only if it is finite, in degree `-1` if and only if it is finitely presented, in
degree `-d` if and only if it has a resolution by finite free modules of length `d`, and in all
degrees if and only if it has an infinite one ([Stacks, Tag 064T]). -/
private theorem compHom_isModulePseudoCoherentFrom_iff {S : Type u} {A : Type u} [CommRing S]
    [CommRing A]
    (M : Type u) [AddCommGroup M] [Module A M] (f : S →+* A) :
    letI : Module S M := Module.compHom M f
    (IsModulePseudoCoherentFrom (R := S) M 0 ↔ Module.Finite S M) ∧
    (IsModulePseudoCoherentFrom (R := S) M (-1) ↔ Module.FinitePresentation S M) ∧
    (∀ d : ℕ, IsModulePseudoCoherentFrom (R := S) M (-(d : ℤ)) ↔
      HasFiniteFreeResolutionOfLength (R := S) M d) ∧
    (IsModulePseudoCoherent (R := S) M ↔ Nonempty (FiniteFreeModuleResolution S M)) :=
  @modulePseudoCoherent_iff_finiteness_and_resolutions_of_small S _ _ _ M _ (Module.compHom M f)

/-- Relative pseudo-coherence of a module in degree `0` is finite generation. -/
private theorem moduleRelativelyPseudoCoherentFrom_zero_iff
    {R : Type u} {A : Type u} [CommRing R] [CommRing A] [Algebra R A]
    [Algebra.FiniteType R A] (M : Type u) [AddCommGroup M] [Module A M] :
    IsModuleRelativelyPseudoCoherentFrom (R := R) (A := A) M 0 ↔ Module.Finite A M := by
  simp only [IsModuleRelativelyPseudoCoherentFrom, IsRelativelyPseudoCoherentFrom]
  refine ⟨fun h ↦ ?_, fun h n α hα ↦ ?_⟩
  · obtain ⟨n, α, hα⟩ :=
      (Algebra.FiniteType.iff_quotient_mvPolynomial'' (R := R) (S := A)).mp inferInstance
    have h064T := compHom_isModulePseudoCoherentFrom_iff M α.toRingHom
    have hh := h n α hα
    rw [restricted_single_pseudoCoherentFrom_iff M α.toRingHom 0, h064T.1] at hh
    exact (finite_compHom_iff_of_surjective M α.toRingHom hα).mp hh
  · have h064T := compHom_isModulePseudoCoherentFrom_iff M α.toRingHom
    rw [restricted_single_pseudoCoherentFrom_iff M α.toRingHom 0, h064T.1]
    exact (finite_compHom_iff_of_surjective M α.toRingHom hα).mpr h

/-- Relative pseudo-coherence of a module in degree `-1` is relative finite presentation. -/
private theorem moduleRelativelyPseudoCoherentFrom_neg_one_iff
    {R : Type u} {A : Type u} [CommRing R] [CommRing A] [Algebra R A]
    [Algebra.FiniteType R A] (M : Type u) [AddCommGroup M] [Module A M] :
    IsModuleRelativelyPseudoCoherentFrom (R := R) (A := A) M (-1) ↔
      Module.FinitePresentationRel R A M := by
  simp only [IsModuleRelativelyPseudoCoherentFrom, IsRelativelyPseudoCoherentFrom]
  refine ⟨fun h ↦ ?_, fun h n α hα ↦ ?_⟩
  · refine Module.FinitePresentationRel.finitePresentationRel_of_allPresentations fun n α hα ↦ ?_
    have h064T := compHom_isModulePseudoCoherentFrom_iff M α.toRingHom
    rw [← h064T.2.1, ← restricted_single_pseudoCoherentFrom_iff M α.toRingHom (-1)]
    exact h n α hα
  · have h064T := compHom_isModulePseudoCoherentFrom_iff M α.toRingHom
    rw [restricted_single_pseudoCoherentFrom_iff M α.toRingHom (-1), h064T.2.1]
    exact Module.FinitePresentationRel.allPresentations_of_allFPCovers
      (Module.FinitePresentationRel.allFPCovers_of_finitePresentationRel h) n α hα

/-- Relative pseudo-coherence of a module in degree `-d` is the existence, over every
polynomial presentation, of a finite free resolution through degree `d`. -/
private theorem moduleRelativelyPseudoCoherentFrom_neg_nat_iff
    {R : Type u} {A : Type u} [CommRing R] [CommRing A] [Algebra R A]
    [Algebra.FiniteType R A] (M : Type u) [AddCommGroup M] [Module A M] (d : ℕ) :
    IsModuleRelativelyPseudoCoherentFrom (R := R) (A := A) M (-(d : ℤ)) ↔
      ∀ (n : ℕ) (α : MvPolynomial (Fin n) R →ₐ[R] A), Function.Surjective α →
        @HasFiniteFreeResolutionOfLength _ _ M _ (Module.compHom M α.toRingHom) d := by
  simp only [IsModuleRelativelyPseudoCoherentFrom, IsRelativelyPseudoCoherentFrom]
  refine forall_congr' fun n ↦ forall_congr' fun α ↦ forall_congr' fun _ ↦ ?_
  have h064T := compHom_isModulePseudoCoherentFrom_iff M α.toRingHom
  rw [restricted_single_pseudoCoherentFrom_iff M α.toRingHom (-(d : ℤ)), h064T.2.2.1 d]

/-- Relative pseudo-coherence of a module is the existence, over every polynomial
presentation, of an infinite finite free resolution. -/
private theorem moduleRelativelyPseudoCoherent_iff_resolutions
    {R : Type u} {A : Type u} [CommRing R] [CommRing A] [Algebra R A]
    [Algebra.FiniteType R A] (M : Type u) [AddCommGroup M] [Module A M] :
    IsModuleRelativelyPseudoCoherent (R := R) (A := A) M ↔
      ∀ (n : ℕ) (α : MvPolynomial (Fin n) R →ₐ[R] A), Function.Surjective α →
        Nonempty (@FiniteFreeModuleResolution _ _ M _ (Module.compHom M α.toRingHom)) := by
  simp only [IsModuleRelativelyPseudoCoherent, IsRelativelyPseudoCoherent]
  refine ⟨fun h n α hα ↦ ?_, fun h m n α hα ↦ ?_⟩
  · have h064T := compHom_isModulePseudoCoherentFrom_iff M α.toRingHom
    rw [← h064T.2.2.2]
    exact (pseudoCoherent_iff_all _).mpr fun m ↦
      (restricted_single_pseudoCoherentFrom_iff M α.toRingHom m).mp (h m n α hα)
  · have h064T := compHom_isModulePseudoCoherentFrom_iff M α.toRingHom
    rw [restricted_single_pseudoCoherentFrom_iff M α.toRingHom m]
    exact (pseudoCoherent_iff_all _).mp (h064T.2.2.2.mpr (h n α hα)) m

/-- Stacks 0675. For a module over a finite-type `R`-algebra, relative
pseudo-coherence in degrees `0`, `-1`, and `-d` is equivalent respectively to finite
generation, relative finite presentation, and the existence over every polynomial presentation
of a finite free resolution through degree `d`. Relative pseudo-coherence is equivalent to the
existence over every polynomial presentation of an infinite finite free resolution. -/
@[stacks 0675]
theorem moduleRelativelyPseudoCoherent_iff_finiteness_and_resolutions
    {R : Type u} {A : Type u} [CommRing R] [CommRing A] [Algebra R A]
    [Algebra.FiniteType R A] (M : Type u) [AddCommGroup M] [Module A M] :
    (IsModuleRelativelyPseudoCoherentFrom (R := R) (A := A) M 0 ↔
      Module.Finite A M) ∧
    (IsModuleRelativelyPseudoCoherentFrom (R := R) (A := A) M (-1) ↔
      Module.FinitePresentationRel R A M) ∧
    (∀ d : ℕ, IsModuleRelativelyPseudoCoherentFrom (R := R) (A := A)
      M (-(d : ℤ)) ↔
      ∀ (n : ℕ) (α : MvPolynomial (Fin n) R →ₐ[R] A), Function.Surjective α →
        @HasFiniteFreeResolutionOfLength _ _ M _
          (Module.compHom M α.toRingHom) d) ∧
    (IsModuleRelativelyPseudoCoherent (R := R) (A := A) M ↔
      ∀ (n : ℕ) (α : MvPolynomial (Fin n) R →ₐ[R] A), Function.Surjective α →
        Nonempty (@FiniteFreeModuleResolution _ _ M _
          (Module.compHom M α.toRingHom))) :=
  ⟨moduleRelativelyPseudoCoherentFrom_zero_iff M,
    moduleRelativelyPseudoCoherentFrom_neg_one_iff M,
    moduleRelativelyPseudoCoherentFrom_neg_nat_iff M,
    moduleRelativelyPseudoCoherent_iff_resolutions M⟩

end PseudoCoherence
