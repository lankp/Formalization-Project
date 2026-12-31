/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/AmpleNonvanishing/TwistOrthogonalVanishing.lean
Changed: reduced to the declarations that this library needs, and revised to its conventions.
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.AmpleNonvanishing.AmpleAffineDiagonal
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.DerivedStalk.StalkwiseIsomorphism
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.QuasiCoherentDerivedPullback
public import Preliminaries.DerivedCategories.DerivedCategory.SingleMapNonzero
public import Preliminaries.MoreOnAlgebra.Duality.CompactGeneration
public import SchemeTheory.PropertiesOfSchemes.ColimitClose.Basic

/-!
# An object of `D_QCoh` orthogonal to enough modules is zero

Let `X` be a quasi-compact and quasi-separated scheme with an ample invertible module, and let `𝒯`
be a class of `𝒪_X`-modules such that every quasi-coherent `𝒪_X`-module of finite type is a quotient
of a finite direct sum of members of `𝒯`. An object `K` of `D_QCoh(𝒪_X)` with only the zero morphism
from `M[-p]`, for `M` in `𝒯` and every `p`, is zero. This is a step in the proof that
`𝒪 ⊕ 𝒪(-1) ⊕ ⋯ ⊕ 𝒪(-n)` generates `D_QCoh` of `P^n_A` ([Stacks, Tag 0A9V]).

## Main results

* `DCAG.AmpleNonvanishing.isZero_of_hom_single_eq_zero`: an object of `D_QCoh(𝒪_X)` orthogonal to
  the shifts of the members of `𝒯` is zero.

## References

* [Stacks Project, Tag 0A9V](https://stacks.math.columbia.edu/tag/0A9V)
-/

@[expose] public noncomputable section

attribute [local instance] AlgebraicGeometry.Scheme.Modules.hasDerivedCategory

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open DCAG.Ample
open DCAG.AlgebraicGeometry.SpanSubsheafSections
  (isColimitFiniteTypeQuasicoherentSubobjectCocone)

universe u

namespace DCAG.AmpleNonvanishing

/-- An object is zero exactly when its zero endomorphism is invertible. -/
theorem isZero_iff_isIso_zero {C : Type*} [Category C] [Limits.HasZeroMorphisms C] (Z : C) :
    IsZero Z ↔ IsIso (0 : Z ⟶ Z) :=
  ⟨fun h ↦ (isIsoZeroSelfEquiv Z).symm ((IsZero.iff_id_eq_zero Z).1 h),
    fun h ↦ (IsZero.iff_id_eq_zero Z).2 (isIsoZeroSelfEquiv Z h)⟩

/-- A morphism flanked by isomorphisms is zero as soon as the composite is. Stated so that
neither flank has to be known to be a monomorphism or an epimorphism, which instance search does
not supply for the component of an isomorphism. -/
theorem eq_zero_of_iso_comp_comp_iso {C : Type*} [Category C] [Limits.HasZeroMorphisms C]
    {W X Y Z : C} (e : W ≅ X) {g : X ⟶ Y} (e' : Y ≅ Z) (h : e.hom ≫ g ≫ e'.hom = 0) : g = 0 := by
  have hg : g = e.inv ≫ (e.hom ≫ g ≫ e'.hom) ≫ e'.inv := by simp
  rw [hg, h, zero_comp, comp_zero]

/-- **A morphism of `D(𝒪_X)` out of an object of `D_QCoh(𝒪_X)` into a shift of another one is
zero as soon as every morphism of `D_QCoh(𝒪_X)` into that shift is.** The inclusion of
`D_QCoh(𝒪_X)` is fully faithful and commutes with the shift, so the two groups of morphisms
agree. -/
theorem hom_obj_eq_zero_of_hom_eq_zero {X : Scheme.{u}}
    (E K : DCAG.Duality.quasiCoherentDerivedCategory X)
    (h : ∀ (p : ℤ)
      (g : E ⟶ (shiftFunctor (DCAG.Duality.quasiCoherentDerivedCategory X) p).obj K), g = 0)
    (p : ℤ) (f : E.obj ⟶ (shiftFunctor (DerivedCategory X.Modules) p).obj K.obj) : f = 0 := by
  have e := ((DerivedCategoryB.derivedCategoryB (A := X.Modules)
    (SheafOfModules.isQuasicoherent X.ringCatSheaf)).ι.commShiftIso p).app K
  have hg := congrArg (fun t => t.hom) (h p (ObjectProperty.homMk (f ≫ e.inv)))
  simp only [ObjectProperty.homMk_hom, ObjectProperty.zero_hom] at hg
  simpa using hg =≫ e.hom

/-- Let `𝒯` be a class of `𝒪_X`-modules such that every quasi-coherent `𝒪_X`-module of finite type
is a quotient of a finite direct sum of members of `𝒯`, and let `H` be a complex of quasi-coherent
modules. If every morphism `M[-p] ⟶ H` in `D(𝒪_X)` is zero, for `M` in `𝒯`, then `H^p(H) = 0`. -/
theorem isZero_homology_of_hom_single_eq_zero (X : Scheme.{u}) [CompactSpace X]
    [QuasiSeparatedSpace X] (𝒯 : X.Modules → Prop)
    (hgen : ∀ F : X.Modules, F.IsQuasicoherent → SheafOfModules.IsFiniteType.{u, u, u} F →
      ∃ (r : ℕ) (M : Fin r → X.Modules), (∀ j, 𝒯 (M j)) ∧ ∃ φ : (∐ M) ⟶ F, Epi φ)
    (H : CochainComplex X.Modules ℤ) (hH : ∀ i : ℤ, (H.X i).IsQuasicoherent) (p : ℤ)
    (hkill : ∀ M : X.Modules, 𝒯 M →
      ∀ f : (DerivedCategory.singleFunctor X.Modules p).obj M ⟶ DerivedCategory.Q.obj H, f = 0) :
    IsZero (H.homology p) := by
  have : (H.cycles p).IsQuasicoherent :=
    (SheafOfModules.isQuasicoherent X.ringCatSheaf).prop_of_isLimit_kernelFork
      (H.cyclesIsKernel p (p + 1) (by simp)) (hH p) (hH (p + 1))
  have hπ : H.homologyπ p = 0 := by
    refine (isColimitFiniteTypeQuasicoherentSubobjectCocone
      (H.cycles p)).hom_ext fun Gsub ↦ ?_
    obtain ⟨r, M, h𝒯, φ, hφ⟩ := hgen (Gsub.obj : X.Modules) Gsub.property.1 Gsub.property.2
    have hterm (j : Fin r) : (Sigma.ι M j ≫ φ ≫ Gsub.obj.arrow) ≫ H.homologyπ p = 0 := by
      by_contra hg
      refine HomologicalComplex.derivedMap_mkHomFromSingle_ne_zero H p
        (Sigma.ι M j ≫ φ ≫ Gsub.obj.arrow) hg ?_
      exact (cancel_epi ((DerivedCategory.singleFunctorIsoCompQ X.Modules p).app (M j)).hom).1
        ((hkill (M j) (h𝒯 j) _).trans comp_zero.symm)
    have hker : Gsub.obj.arrow ≫ H.homologyπ p = 0 := by
      refine (cancel_epi φ).1 (Sigma.hom_ext _ _ fun j ↦ ?_)
      simpa only [Category.assoc, comp_zero] using hterm j
    exact hker.trans comp_zero.symm
  refine (IsZero.iff_id_eq_zero _).mpr ((cancel_epi (H.homologyπ p)).mp ?_)
  simp [hπ]

/-- Let `X` be a quasi-compact and quasi-separated scheme with an ample invertible module `L`, and
let `𝒯` be a class of `𝒪_X`-modules such that every quasi-coherent `𝒪_X`-module of finite type is a
quotient of a finite direct sum of members of `𝒯`. If every morphism `M[-p] ⟶ K` is zero, for `M` in
`𝒯` and every `p`, then `K` is zero. -/
theorem isZero_of_hom_single_eq_zero (X : Scheme.{u}) [CompactSpace X] [QuasiSeparatedSpace X]
    (L : X.Modules) [IsInvertibleModule X L] (hL : IsAmple X L)
    (𝒯 : X.Modules → Prop)
    (hgen : ∀ F : X.Modules, F.IsQuasicoherent → SheafOfModules.IsFiniteType.{u, u, u} F →
      ∃ (r : ℕ) (M : Fin r → X.Modules), (∀ j, 𝒯 (M j)) ∧ ∃ φ : (∐ M) ⟶ F, Epi φ)
    (K : DCAG.Duality.quasiCoherentDerivedCategory X)
    (hkill : ∀ M : X.Modules, 𝒯 M → ∀ (p : ℤ)
      (f : (DerivedCategory.singleFunctor X.Modules p).obj M ⟶ K.obj), f = 0) :
    IsZero K := by
  classical
  obtain ⟨G, ⟨eK⟩⟩ := exists_quasicoherentComplex_iso_of_isAmple X L hL K
  set H : CochainComplex X.Modules ℤ :=
    ((SheafOfModules.isQuasicoherent X.ringCatSheaf).ι.mapHomologicalComplex
      (ComplexShape.up ℤ)).obj G
  have hH : ∀ i : ℤ, (H.X i).IsQuasicoherent := fun i ↦ (G.X i).property
  have hz (p : ℤ) : IsZero (H.homology p) :=
    isZero_homology_of_hom_single_eq_zero X 𝒯 hgen H hH p fun M hM f ↦
      (cancel_mono eK.inv).1 ((hkill M hM p _).trans zero_comp.symm)
  have hzero : IsZero K.obj := by
    refine (isZero_iff_isIso_zero K.obj).mpr ?_
    rw [DerivedCategory.isIso_iff]
    intro p
    rw [Functor.map_zero, ← isZero_iff_isIso_zero]
    exact (hz p).of_iso
      (((DerivedCategory.homologyFunctorFactors X.Modules p).app H).symm ≪≫
        (DerivedCategory.homologyFunctor X.Modules p).mapIso eK.symm).symm
  refine (IsZero.iff_id_eq_zero K).mpr ?_
  refine (ObjectProperty.ι _).map_injective ?_
  exact (IsZero.iff_id_eq_zero K.obj).mp hzero

end DCAG.AmpleNonvanishing
