/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Mathlib.AlgebraicGeometry.Scheme
public import Preliminaries.CommutativeAlgebra.AffineBlowup.ModelComparison
public import Preliminaries.MoreOnAlgebra.AffineBlowup.RegularLocalRing
public import SchemeTheory.Divisors.AffineChart
public import SchemeTheory.Schemes.SpecToStalk
import Preliminaries.CommutativeAlgebra.Blowup.SecondCentreFactorization
import SchemeTheory.Divisors.AffineBlowupCharts
import SchemeTheory.Divisors.ChartSectionRing
import SchemeTheory.Divisors.DivisorFlatPullback.Basic
import SchemeTheory.Divisors.FibreDimensionBound
import SchemeTheory.Divisors.FittingIdeals.Basic
import SchemeTheory.Divisors.Transform.StandardChart
import SchemeTheory.LimitsOfSchemes.KerDetected.RingColimit

/-!
# The local rings on the exceptional divisor of the blowup of a regular local ring

Let `R` be a regular local ring with regular system of parameters $x_0, \dots, x_n$, and `y` a point
of the blowup of the closed point which lies over it.  One of the parameters, $x_j$, divides the
others in the local ring at `y`, and $x_j$ and the quotients $x_i/x_j$ which vanish at `y` are a
part of a regular system of parameters.

## Main results

* `DCAG.Blowup.exists_isPartOfRegularSystemOfParameters_stalk`.

## References

* [Stacks Project](https://stacks.math.columbia.edu), Tag 0BIQ.

## Tags

blowup, regular local ring, regular system of parameters
-/

public section

open AlgebraicGeometry CategoryTheory IsLocalRing TopologicalSpace
open AlgebraicGeometry.Scheme.Hom

universe u

namespace DCAG.Blowup

variable {R : Type u} [CommRing R]

/-- For an open immersion $g \colon \operatorname{Spec} A \to X$, the local ring of `X` at the image
of `w` is the localization of `A` at `w`, compatibly with morphisms of `X` to affine schemes. -/
private theorem exists_isLocalization_stalk {A R : Type u} [CommRing A] [CommRing R]
    {X : Scheme.{u}} (g : Spec (CommRingCat.of A) ⟶ X) [IsOpenImmersion g] (w : PrimeSpectrum A)
    (h : X ⟶ Spec (CommRingCat.of R)) (φ : R →+* A) (hφ : g ≫ h = Spec.map (CommRingCat.ofHom φ)) :
    ∃ α : A →+* X.presheaf.stalk (g w), (letI := α.toAlgebra
      IsLocalization.AtPrime (X.presheaf.stalk (g w)) w.asIdeal) ∧
        α.comp φ = (specToStalk h (g w)).hom := by
  have h₂ (w : Spec (CommRingCat.of A)) : specToStalk h (g w) ≫ g.stalkMap w =
      CommRingCat.ofHom φ ≫ StructureSheaf.toStalk A w :=
    (specToStalk_comp g h w).symm.trans ((congrArg (fun q ↦ specToStalk q w)
      (hφ.trans (Category.id_comp _).symm)).trans ((specToStalk_comp_specMap (𝟙 _) _ w).trans
        (congrArg (CommRingCat.ofHom φ ≫ ·) (specToStalk_id w))))
  have h₃ (w : Spec (CommRingCat.of A)) : IsIso (g.stalkMap w) := inferInstance
  have := h₃ w
  let e := (asIso (g.stalkMap w)).commRingCatIsoToRingEquiv
  refine ⟨e.symm.toRingHom.comp (StructureSheaf.toStalk A w).hom, ?_, ?_⟩
  · let := (e.symm.toRingHom.comp (StructureSheaf.toStalk A w).hom).toAlgebra
    exact IsLocalization.isLocalization_of_algEquiv
      (S := (Spec.structureSheaf A).presheaf.stalk w) w.asIdeal.primeCompl
      (AlgEquiv.ofRingEquiv (f := e.symm) fun a ↦ rfl)
  · ext a
    exact e.symm_apply_eq.2 (ConcreteCategory.congr_hom (h₂ w) a).symm

/-- The assertion for the chart of the generator $f_0 = a$, in terms of rings. -/
private theorem exists_isPartOfRegularSystemOfParameters_of_isLocalization {r : ℕ}
    {f : Fin (r + 1) → R} [IsNoetherianRing R] (hf : Koszul.IsH1Regular f) {I : Ideal R}
    (hI : Ideal.span (Set.range f) = I) {a : R} (ha : f 0 = a) [IsRegularRing (R ⧸ I)]
    (q : Ideal (affineBlowup I a)) [q.IsPrime] (hq : algebraMap R _ a ∈ q) {S : Type u}
    [CommRing S] [IsLocalRing S] (α : affineBlowup I a →+* S)
    (hα : letI := α.toAlgebra; IsLocalization.AtPrime S q) {ψ : R →+* S}
    (hψ : α.comp (algebraMap R _) = ψ) :
    ∃ t : Fin r → S, (∀ i, ψ (f i.succ) = ψ a * t i) ∧
      ∀ {k : ℕ} (σ : Fin k → Fin r), Function.Injective σ → ∀ z : Fin (k + 1) → maximalIdeal S,
        (z 0).1 = ψ a → (∀ i, (z i.succ).1 = t (σ i)) →
          IsPartOfRegularSystemOfParameters z := by
  subst hI ha hψ
  let := α.toAlgebra
  have : IsLocalization.AtPrime S q := hα
  choose t ht using exists_algebraMap_mul_eq_affineBlowup f hf
  refine ⟨fun i ↦ α (t i), fun i ↦ ?_, fun σ hσ z hz₀ hz ↦ ?_⟩
  · rw [RingHom.comp_apply, RingHom.comp_apply, ← map_mul, ht]
  · refine (isRegularLocalRing_and_isPartOfRegularSystemOfParameters_affineBlowup f hf q hq
      hσ (t := t ∘ σ) (fun i ↦ ht _) (fun i ↦ ?_) S z hz₀ hz).2
    have h := (z i.succ).2
    rw [hz] at h
    exact (IsLocalization.AtPrime.to_map_mem_maximal_iff S q _).1 h

/-- Let `R` be a regular local ring with regular system of parameters $x_0, \dots, x_n$, and `y` a
point of the blowup of the closed point which lies over it. Then one of the parameters, $x_j$,
divides the others in the local ring at `y`, say $x_i = x_j t_i$, and $x_j$ together with distinct
$t_i$, $i \neq j$, in the maximal ideal is a part of a regular system of parameters. -/
theorem exists_isPartOfRegularSystemOfParameters_stalk [IsRegularLocalRing R] {n : ℕ}
    (hR : ringKrullDim R = n + 1) {x : Fin (n + 1) → R}
    (hx : Ideal.span (Set.range x) = maximalIdeal R) {y : blowUpSpec (maximalIdeal R)}
    (hy : toSpec (maximalIdeal R) y = closedPoint R) :
    ∃ (e : Equiv.Perm (Fin (n + 1))) (t : Fin n → (blowUpSpec (maximalIdeal R)).presheaf.stalk y),
      (∀ i, specToStalk (toSpec (maximalIdeal R)) y (x (e i.succ)) =
        specToStalk (toSpec (maximalIdeal R)) y (x (e 0)) * t i) ∧
      ∀ {k : ℕ} (σ : Fin k → Fin n), Function.Injective σ →
        ∀ z : Fin (k + 1) → maximalIdeal ((blowUpSpec (maximalIdeal R)).presheaf.stalk y),
          (z 0).1 = specToStalk (toSpec (maximalIdeal R)) y (x (e 0)) →
            (∀ i, (z i.succ).1 = t (σ i)) → IsPartOfRegularSystemOfParameters z := by
  have hm (i) : x i ∈ maximalIdeal R := hx ▸ Ideal.subset_span ⟨i, rfl⟩
  obtain ⟨j, w, rfl⟩ := Opens.mem_iSup.1
    ((iSup_opensRange_specAffineBlowupι_range x hm hx).ge (Set.mem_univ y))
  have hf : Ideal.span (Set.range (x ∘ Equiv.swap 0 j)) = maximalIdeal R := by
    rw [(Equiv.swap 0 j).surjective.range_comp, hx]
  have : IsRegularRing (R ⧸ maximalIdeal R) := by
    let := Ideal.Quotient.field (maximalIdeal R)
    infer_instance
  obtain ⟨α, hα, hψ⟩ := exists_isLocalization_stalk
    (specAffineBlowupι (maximalIdeal R) (x j) (hm j)) w (toSpec _) (algebraMap R _)
    (specAffineBlowupι_comp_toSpec _ (hm j))
  have hq : algebraMap R (affineBlowup (maximalIdeal R) (x j)) (x j) ∈ w.asIdeal := by
    have h := congrArg PrimeSpectrum.asIdeal ((congrArg (fun q ↦ q w)
      (specAffineBlowupι_comp_toSpec _ (hm j))).symm.trans hy)
    exact h.ge (hm j)
  have := PrimeSpectrum.isPrime w
  obtain ⟨t, ht, h⟩ := exists_isPartOfRegularSystemOfParameters_of_isLocalization
    (isH1Regular_of_span_range_eq_maximalIdeal (n := n + 1) (by exact_mod_cast hR) hf) hf
    (a := x j) (by simp) w.asIdeal hq α hα hψ
  refine ⟨Equiv.swap 0 j, t, ?_, ?_⟩
  · simp only [Equiv.swap_apply_left]
    exact ht
  · simp only [Equiv.swap_apply_left]
    exact h

end DCAG.Blowup
