/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/QcohShortExact/MayerVietorisInjective.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Order.Floor.Extended
public import Mathlib.Algebra.Order.Interval.Basic
public import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
public import Mathlib.Analysis.SpecialFunctions.Bernstein
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Combinatorics.Enumerative.DyckWord
public import Mathlib.Combinatorics.SimpleGraph.Triangle.Removal
public import Mathlib.Data.NNRat.Floor
public import Mathlib.Data.Nat.Choose.Multinomial
public import Mathlib.Geometry.Euclidean.Altitude
public import Mathlib.NumberTheory.Chebyshev
public import Mathlib.NumberTheory.Height.NumberField
public import Mathlib.NumberTheory.Height.Projectivization
public import Mathlib.NumberTheory.LucasLehmer
public import Mathlib.NumberTheory.SelbergSieve
public import Mathlib.RingTheory.Radical.NatInt
public import Mathlib.Tactic.Echelon.Zsqrtd
public import Mathlib.Tactic.NormNum.Irrational
public import Mathlib.Tactic.NormNum.IsCoprime
public import Mathlib.Tactic.NormNum.IsSquare
public import Mathlib.Tactic.NormNum.LegendreSymbol
public import Mathlib.Tactic.NormNum.ModEq
public import Mathlib.Tactic.NormNum.NatFib
public import Mathlib.Tactic.NormNum.NatLog
public import Mathlib.Tactic.NormNum.NatSqrt
public import Mathlib.Tactic.NormNum.Ordinal
public import Mathlib.Tactic.NormNum.Parity
public import Mathlib.Tactic.NormNum.Prime
public import Mathlib.Tactic.NormNum.RealSqrt
public import Preliminaries.SheavesOnSpaces.OpenImmersion.Restriction
public import Preliminaries.CohomologyOfSheaves.CechAcyclicity.InjectiveSheavesRestrictOnto
public import SchemeTheory.Schemes.RelativeMayerVietoris.Basic

/-!
# The Mayer-Vietoris sequence of a flasque module

For a module `F` on a scheme `X` and an open `W` let `Φ_W = j_* j^* F` for the inclusion `j` of `W`.
If the restrictions of `F` are surjective, then `0 ⟶ Φ_{U ∪ V} ⟶ Φ_U ⊕ Φ_V ⟶ Φ_{U ∩ V} ⟶ 0` is
exact.

## Main results

* `shortExact_mv`: this statement.
* `shortExact_mv_of_injective`: the case of an injective module.

## References

* [Stacks Project](https://stacks.math.columbia.edu), Tags 01EA, 01EC
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open AlgebraicGeometry
open DCAG.AlgebraicGeometry.RelativeMayerVietoris

universe u

namespace DCAG.AlgebraicGeometry.MayerVietorisInjective

variable {X : Scheme.{u}}

/-- A homomorphism of modules that is surjective on the sections over every open is an epimorphism.
-/
theorem epi_of_surjective_app {M N : X.Modules} (φ : M ⟶ N)
    (h : ∀ T : X.Opens, Function.Surjective (φ.app T)) : Epi φ := by
  refine ⟨fun {P} ψ₁ ψ₂ hψ ↦ Scheme.Modules.hom_ext _ _ fun T ↦ ?_⟩
  have hT : φ.app T ≫ ψ₁.app T = φ.app T ≫ ψ₂.app T := by
    rw [← Scheme.Modules.Hom.comp_app, ← Scheme.Modules.Hom.comp_app, hψ]
  have : Epi (φ.app T) := (AddCommGrpCat.epi_iff_surjective _).2 (h T)
  exact (cancel_epi (φ.app T)).1 hT

/-- The restrictions of an injective module are surjective. -/
theorem surjective_res_of_injective (I : X.Modules)
    (hI : Injective (C := SheafOfModules.{u} X.ringCatSheaf) I) {P Q : X.Opens} (h : Q ≤ P) :
    Function.Surjective (res I h) :=
  let := hI
  DCAG.Cohomology.InjectiveRestriction.injective_restriction_surjective X.ringCatSheaf I h

/-- If the restrictions of `F` are surjective, then `Φ_U ⊕ Φ_V ⟶ Φ_{U ∩ V}` is an epimorphism. -/
theorem epi_mvDiff (F : X.Modules)
    (hF : ∀ {P Q : X.Opens} (h : Q ≤ P), Function.Surjective (res F h)) (U V : X.Opens) :
    Epi (mvDiff F U V) := by
  refine epi_of_surjective_app _ fun T z ↦ ?_
  obtain ⟨x, hx⟩ := hF (image_preimage_mono (inf_le_left (b := V)) T) z
  exact ⟨(mvInl F U V).app T x, (mvDiff_app_inl F U V T x).trans hx⟩

/-- The homomorphism `Φ_{U ∪ V} ⟶ Φ_U ⊕ Φ_V` is a monomorphism. -/
theorem mono_mvRes (F : X.Modules) (U V : X.Opens) : Mono (mvRes F U V) := by
  rw [← mayerVietorisIso_hom_comp_ι F U V]
  infer_instance

/-- If the restrictions of `F` are surjective, then `0 ⟶ Φ_{U ∪ V} ⟶ Φ_U ⊕ Φ_V ⟶ Φ_{U ∩ V} ⟶ 0` is
exact. -/
theorem shortExact_mv (F : X.Modules)
    (hF : ∀ {P Q : X.Opens} (h : Q ≤ P), Function.Surjective (res F h)) (U V : X.Opens) :
    (ShortComplex.mk (mvRes F U V) (mvDiff F U V) (mvRes_comp_mvDiff F U V)).ShortExact := by
  have e : ShortComplex.mk (mvRes F U V) (mvDiff F U V) (mvRes_comp_mvDiff F U V) ≅
      ShortComplex.mk (kernel.ι (mvDiff F U V)) (mvDiff F U V) (kernel.condition _) :=
    ShortComplex.isoMk (mayerVietorisIso F U V) (Iso.refl _) (Iso.refl _)
      (by rw [Iso.refl_hom, Category.comp_id]; exact mayerVietorisIso_hom_comp_ι F U V)
      (by rw [Iso.refl_hom, Iso.refl_hom, Category.comp_id, Category.id_comp])
  exact { exact := ShortComplex.exact_of_iso e.symm (ShortComplex.exact_kernel _)
          mono_f := mono_mvRes F U V
          epi_g := epi_mvDiff F hF U V }

/-- For an injective module the sequence `0 ⟶ Φ_{U ∪ V} ⟶ Φ_U ⊕ Φ_V ⟶ Φ_{U ∩ V} ⟶ 0` is exact. -/
theorem shortExact_mv_of_injective (I : X.Modules)
    (hI : Injective (C := SheafOfModules.{u} X.ringCatSheaf) I) (U V : X.Opens) :
    (ShortComplex.mk (mvRes I U V) (mvDiff I U V) (mvRes_comp_mvDiff I U V)).ShortExact :=
  shortExact_mv I (fun h ↦ surjective_res_of_injective I hI h) U V

end DCAG.AlgebraicGeometry.MayerVietorisInjective
