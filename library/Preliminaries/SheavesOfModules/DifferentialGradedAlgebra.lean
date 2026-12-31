/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Koszul/Sheaf/DifferentialGradedAlgebra.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.SheavesOfModules.SheafifiedDifferential

/-!
# Uniqueness of the Koszul differential

## Main definitions

* `SheafOfModules.IsKoszulDerivation`: a family of morphisms of degree `-1` of the exterior algebra
  that satisfies the graded Leibniz rule.

## Main results

* `SheafOfModules.koszulD_eq_on_exteriorUnit`: a derivation that extends `φ` is the Koszul
  differential on the exterior products of sections.
* `SheafOfModules.koszulD_unique`: the Koszul differential of `φ` is the only derivation of the
  exterior algebra that extends `φ`.

## References

* [Stacks Project, Tag 062K](https://stacks.math.columbia.edu/tag/062K)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Sheaf Opposite PresheafOfModules DCAG DCAG.GradedAlgebra

open scoped ExteriorAlgebra

universe v u w

namespace SheafOfModules

variable {C : Type u} [Category.{v} C] (J : GrothendieckTopology C)
  [J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
  {Osharp : Sheaf J CommRingCat.{w}}
  [J.WEqualsLocallyBijective AddCommGrpCat.{w}] [HasWeakSheafify J AddCommGrpCat.{w}]
  (F : SheafOfModules.{w} (toRingCat J Osharp))
  (φ : PresheafOfModules.ExteriorFunctional.{v, u, w, w} F.val)

/-! ### Uniqueness of the differential -/

variable
  (D : ∀ p q : ℤ, q + 1 = p →
    ((sheafifiedExteriorAlgebra J F).piece p ⟶ (sheafifiedExteriorAlgebra J F).piece q))

/-- A family of morphisms of degree `-1` of the exterior algebra that satisfies the graded Leibniz
rule. -/
abbrev IsKoszulDerivation
    (D : ∀ p q : ℤ, q + 1 = p →
      ((sheafifiedExteriorAlgebra J F).piece p ⟶ (sheafifiedExteriorAlgebra J F).piece q)) :
    Prop :=
  ∀ {p q p' q' n : ℤ} (hp : p' + 1 = p) (hq : q' + 1 = q) (hn : n + 1 = p + q)
    (hA : p' + q = n) (hB : p + q' = n) (U : Cᵒᵖ)
    (x : ((sheafifiedExteriorAlgebra J F).piece p).val.obj U)
    (y : ((sheafifiedExteriorAlgebra J F).piece q).val.obj U),
    (D (p + q) n hn).val.app U (((sheafifiedExteriorAlgebra J F).mul p q).app U x y) =
      gradedCast (fun t ↦ ((sheafifiedExteriorAlgebra J F).piece t).val.obj U) hA
          (((sheafifiedExteriorAlgebra J F).mul p' q).app U ((D p p' hp).val.app U x) y) +
        (Int.negOnePow p : ℤ) •
          gradedCast (fun t ↦ ((sheafifiedExteriorAlgebra J F).piece t).val.obj U) hB
            (((sheafifiedExteriorAlgebra J F).mul p q').app U x ((D q q' hq).val.app U y))

variable
  (D : ∀ p q : ℤ, q + 1 = p →
    ((sheafifiedExteriorAlgebra J F).piece p ⟶ (sheafifiedExteriorAlgebra J F).piece q))

/-- The exterior algebra is zero in negative degrees. -/
private theorem eq_of_neg_sheafifiedExteriorAlgebra {q : ℤ} (hq : q < 0) (U : Cᵒᵖ)
    (a b : ((sheafifiedExteriorAlgebra J F).piece q).val.obj U) : a = b :=
  (exteriorPiece_eq_zero_of_neg_sheafifiedExteriorAlgebra J F q hq U a).trans
    (exteriorPiece_eq_zero_of_neg_sheafifiedExteriorAlgebra J F q hq U b).symm

/-- The morphism to the sheafification is multiplicative on products of a generator and an element.
-/
private theorem exteriorUnit_gen_mul (U : Cᵒᵖ) (e : F.val.obj U) (i : ℕ)
    (x : (exteriorAlgebraPiece ((i : ℕ) : ℤ) F.val).obj U) :
    exteriorUnit J F (1 + ((i : ℕ) : ℤ)) U
        (((exteriorAlgebraGradedAlgebra F.val).mul 1 ((i : ℕ) : ℤ)).app U
          (PresheafOfModules.Hom.app (exteriorAlgebraGen F.val) U e) x) =
      ((sheafifiedExteriorAlgebra J F).mul 1 ((i : ℕ) : ℤ)).app U
        (exteriorUnit J F 1 U (PresheafOfModules.Hom.app (exteriorAlgebraGen F.val) U e))
        (exteriorUnit J F ((i : ℕ) : ℤ) U x) :=
  ((exteriorAlgebraGradedAlgebra F.val).sheafify_mul_unit
    (𝟙 (toRingCat J Osharp).obj) 1 ((i : ℕ) : ℤ) U
    (PresheafOfModules.Hom.app (exteriorAlgebraGen F.val) U e) x).symm

/-- A derivation that extends `φ` and is the Koszul differential on `x` is that on `e ∧ x`. -/
private theorem koszulD_eq_gen_mul
    (hgen : ∀ (U : Cᵒᵖ) (e : F.val.obj U),
      (D 1 0 (by norm_num)).val.app U
          (exteriorUnit J F 1 U (PresheafOfModules.Hom.app (exteriorAlgebraGen F.val) U e)) =
        (koszulD J F φ (show (0 : ℤ) + 1 = 1 by norm_num)).val.app U
          (exteriorUnit J F 1 U (PresheafOfModules.Hom.app (exteriorAlgebraGen F.val) U e)))
    (hleib : IsKoszulDerivation J F D) (U : Cᵒᵖ) (e : F.val.obj U) (i : ℕ) {q : ℤ}
    (hq : q + 1 = 1 + (i : ℤ)) (x : (exteriorAlgebraPiece ((i : ℕ) : ℤ) F.val).obj U)
    (ih : (D i (i - 1) (sub_add_cancel _ _)).val.app U (exteriorUnit J F i U x) =
      (koszulD J F φ (sub_add_cancel (i : ℤ) 1)).val.app U (exteriorUnit J F i U x)) :
    (D (1 + i) q hq).val.app U (exteriorUnit J F (1 + ((i : ℕ) : ℤ)) U
        (((exteriorAlgebraGradedAlgebra F.val).mul 1 ((i : ℕ) : ℤ)).app U
          (PresheafOfModules.Hom.app (exteriorAlgebraGen F.val) U e) x)) =
      (koszulD J F φ hq).val.app U (exteriorUnit J F (1 + ((i : ℕ) : ℤ)) U
        (((exteriorAlgebraGradedAlgebra F.val).mul 1 ((i : ℕ) : ℤ)).app U
          (PresheafOfModules.Hom.app (exteriorAlgebraGen F.val) U e) x)) := by
  have hqi : ((i : ℕ) : ℤ) - 1 + 1 = ((i : ℕ) : ℤ) := sub_add_cancel _ _
  have hA : (0 : ℤ) + ((i : ℕ) : ℤ) = q := by lia
  have hB : (1 : ℤ) + (((i : ℕ) : ℤ) - 1) = q := by lia
  refine (congrArg _ (exteriorUnit_gen_mul J F U e i x)).trans ?_
  refine Eq.trans ?_ (congrArg _ (exteriorUnit_gen_mul J F U e i x)).symm
  refine (hleib (zero_add 1) hqi hq hA hB U _ _).trans ?_
  refine Eq.trans ?_ (koszulD_mul J F φ (zero_add 1) hqi hq hA hB U _ _).symm
  rw [hgen U e, ih]

/-- A derivation that extends `φ` is the Koszul differential on the exterior products of sections.
-/
theorem koszulD_eq_on_exteriorUnit
    (hgen : ∀ (U : Cᵒᵖ) (e : F.val.obj U),
      (D 1 0 (by norm_num)).val.app U
          (exteriorUnit J F 1 U (PresheafOfModules.Hom.app (exteriorAlgebraGen F.val) U e)) =
        (koszulD J F φ (show (0 : ℤ) + 1 = 1 by norm_num)).val.app U
          (exteriorUnit J F 1 U (PresheafOfModules.Hom.app (exteriorAlgebraGen F.val) U e)))
    (hleib : IsKoszulDerivation J F D) (U : Cᵒᵖ) (m : ℕ)
    {z : ExteriorAlgebra ((Osharp.obj ⋙ forget₂ CommRingCat.{w} RingCat.{w}).obj U)
      (F.val.obj U)}
    (hz : z ∈ ⋀[((Osharp.obj ⋙ forget₂ CommRingCat.{w} RingCat.{w}).obj U)]^m (F.val.obj U)) :
    ∀ (pp qq : ℤ), pp = (m : ℤ) → ∀ (hh : qq + 1 = pp)
      (s : (exteriorAlgebraPiece pp F.val).obj U),
      exteriorAlgebraPieceVal pp F.val U s = z →
      (D pp qq hh).val.app U (exteriorUnit J F pp U s) =
        (koszulD J F φ hh).val.app U (exteriorUnit J F pp U s) := by
  induction hz using Submodule.pow_induction_on_left' with
  | algebraMap r =>
    intro pp qq hpp hh s _
    exact eq_of_neg_sheafifiedExteriorAlgebra J F (by lia) U _ _
  | add x y i hx hy ihx ihy =>
    intro pp qq hpp hh s hs
    subst hpp
    have hsplit : s = (⟨x, hx⟩ : (exteriorAlgebraPiece ((i : ℕ) : ℤ) F.val).obj U) + ⟨y, hy⟩ :=
      exteriorAlgebraPieceVal_injective _ F.val U hs
    subst hsplit
    refine (congrArg _ (exteriorUnit_add (i : ℤ) U ⟨x, hx⟩ ⟨y, hy⟩)).trans ?_
    refine Eq.trans ?_ (congrArg _ (exteriorUnit_add (i : ℤ) U ⟨x, hx⟩ ⟨y, hy⟩)).symm
    rw [map_add, map_add,
      ihx ((i : ℕ) : ℤ) qq rfl hh ⟨x, hx⟩ rfl, ihy ((i : ℕ) : ℤ) qq rfl hh ⟨y, hy⟩ rfl]
  | mem_mul mm hmm i x hx ih =>
    intro pp qq hpp hh s hs
    obtain ⟨e, rfl⟩ := hmm
    obtain rfl : pp = 1 + (i : ℤ) := by lia
    have hsplit : s = ((exteriorAlgebraGradedAlgebra F.val).mul 1 ((i : ℕ) : ℤ)).app U
        (PresheafOfModules.Hom.app (exteriorAlgebraGen F.val) U e) ⟨x, hx⟩ :=
      exteriorAlgebraPieceVal_injective _ F.val U (by
        rw [hs, exteriorAlgebraGradedAlgebra_mul,
          exteriorAlgebraPieceVal_mul F.val 1 ((i : ℕ) : ℤ) U
            (PresheafOfModules.Hom.app (exteriorAlgebraGen F.val) U e) ⟨x, hx⟩,
          exteriorAlgebraPieceVal_gen F.val U e])
    subst hsplit
    exact koszulD_eq_gen_mul J F φ D hgen hleib U e i hh ⟨x, hx⟩
      (ih ((i : ℕ) : ℤ) (((i : ℕ) : ℤ) - 1) rfl _ ⟨x, hx⟩ rfl)


/-- The Koszul differential of `φ` is the only derivation of the exterior algebra that extends `φ`.
-/
theorem koszulD_unique
    (hgen : ∀ (U : Cᵒᵖ) (e : F.val.obj U),
      (sheafifiedExteriorPieceZeroIso J F).hom.val.app U
          ((D 1 0 (by norm_num)).val.app U ((sheafifiedExteriorGenerator J F).val.app U e)) =
        φ.dual U e)
    (hleib : IsKoszulDerivation J F D) {p q : ℤ} (h : q + 1 = p) :
    D p q h = koszulD J F φ h := by
  have hgen' : ∀ (U : Cᵒᵖ) (e : F.val.obj U),
      (D 1 0 (by norm_num)).val.app U
          (exteriorUnit J F 1 U (PresheafOfModules.Hom.app (exteriorAlgebraGen F.val) U e)) =
        (koszulD J F φ (show (0 : ℤ) + 1 = 1 by norm_num)).val.app U
          (exteriorUnit J F 1 U (PresheafOfModules.Hom.app (exteriorAlgebraGen F.val) U e)) := by
    intro U e
    have hinj : ∀ a b : ((sheafifiedExteriorAlgebra J F).piece 0).val.obj U,
        (sheafifiedExteriorPieceZeroIso J F).hom.val.app U a =
          (sheafifiedExteriorPieceZeroIso J F).hom.val.app U b → a = b := by
      intro a b hab
      rw [← SheafOfModules.iso_inv_hom_app_apply (sheafifiedExteriorPieceZeroIso J F) U a,
        ← SheafOfModules.iso_inv_hom_app_apply (sheafifiedExteriorPieceZeroIso J F) U b, hab]
    refine hinj _ _ ?_
    rw [← sheafifiedExteriorGenerator_apply, hgen U e]
    exact (koszulD_exteriorGenerator J F φ U e).symm
  rcases lt_or_ge p 0 with hp | hp
  · refine SheafOfModules.hom_ext (PresheafOfModules.hom_ext fun U ↦
      ModuleCat.hom_ext (LinearMap.ext fun s ↦ ?_))
    exact eq_of_neg_sheafifiedExteriorAlgebra J F (by lia) U _ _
  · obtain ⟨k, rfl⟩ : ∃ k : ℕ, p = (k : ℤ) := ⟨p.toNat, (Int.toNat_of_nonneg hp).symm⟩
    refine sheafification_hom_ext_apply (𝟙 (toRingCat J Osharp).obj) fun U s ↦ ?_
    exact koszulD_eq_on_exteriorUnit J F φ D hgen' hleib U k
      (s : ↥(ExteriorAlgebra.intPiece _ _ ((k : ℕ) : ℤ))).2 ((k : ℕ) : ℤ) q rfl h s rfl

end SheafOfModules

end
