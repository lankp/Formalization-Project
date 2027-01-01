/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/TwistedCohomologyLocalization/MayerVietorisStep.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.CohomologyOfSheaves.MayerVietorisHgroup.Classes
public import SchemeTheory.CohomologyOfSchemes.CompactOpenInduction.Basic
public import SchemeTheory.CohomologyOfSchemes.MayerVietorisHgroup.RestrictCover
public import SchemeTheory.MorphismsOfSchemes.QuasiSeparated.LocalizedRestriction
public import SchemeTheory.PropertiesOfSchemes.TwistedCohomologyLocalization.DegreeZeroNumerators

/-!
# Cohomology on the open where a section does not vanish

Let `X` be a quasi-separated scheme, `s` a section of an invertible module `L` and `F` a
quasi-coherent module.  For every compact open `U` a class in `Hᵖ(U, F ⊗ Lⁿ)` that restricts to zero
on `U ∩ X_s` is killed by a power of `s`, and for every class `y` in `Hᵖ(U ∩ X_s, F)` some `sⁿ y` is
the restriction of a class over `U`.

The proof is by induction on the compact opens.  For an affine open the statement is on sections in
degree zero, and both groups are zero in positive degrees.  For `W = U ∪ V` it follows from the
Mayer-Vietoris sequences of `W` and of `W ∩ X_s`.

## Main definitions

* `mulPow`: the multiplication `Hᵖ(A, F) ⟶ Hᵖ(A, F ⊗ Lⁿ)` by `sⁿ`.
* `actPow`: the multiplication `Hᵖ(A, F ⊗ Lⁿ) ⟶ Hᵖ(A, F ⊗ Lᵏ⁺ⁿ)` by `sᵏ`.
* `RestrictNumerators`: the two properties in all degrees.

## Main results

* `restrictNumerators_sup`: the step from `U`, `V` and `U ∩ V` to `U ∪ V`.
* `restrictNumerators_of_isCompact`: the statement for compact opens.

## References

* [Stacks Project](https://stacks.math.columbia.edu), Tags 01PW, 08DR, 09MR
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite TopologicalSpace
open DCAG.Cohomology DCAG.SheafOfModules
open DCAG.Cohomology.TwistedGradedModule
open DCAG.Cohomology.AmbientMayerVietoris
open scoped DirectSum

universe u

namespace DCAG.Cohomology.TwistedLocalizationMap

attribute [local instance] DCAG.SheafOfModules.sectionDegreeVAdd

attribute [local implicit_reducible] _root_.SheafOfModules.forget
  PresheafOfModules.restrictScalars TensorSheafification.structureSheaf

variable (X : Scheme.{u})
  (L : SheafOfModules.{u} (structureSheafRing X.toRingedSpace))
  [IsInvertible X.presheaf
    (structureSheafRing X.toRingedSpace).property L]

attribute [local instance] DCAG.SheafOfModules.tensorRightEquiv

variable (s : L.sections) (F : X.Modules)

/-! ### Multiplication by a power of `s` -/

/-- The multiplication `F ⟶ F ⊗ Lⁿ` by `sⁿ`. -/
def twistHom (n : ℕ) : F ⟶ twist X L F (n : ℤ) :=
  sectionPowerAction (sectionSiteRing X) (sectionSiteSheaf X) L F (n : ℤ)
    (sectionPowerHom (sectionSiteRing X) (sectionSiteSheaf X) L s n)

/-- The multiplication `Hᵖ(A, F) ⟶ Hᵖ(A, F ⊗ Lⁿ)` by `sⁿ`. -/
def mulPow (p : ℕ) (A : X.Opens) (n : ℕ) (y : (Hgroup X.ringCatSheaf A p F : Type u)) :
    gradedPiece X L F p A (n : ℤ) :=
  (Hfunctor X.ringCatSheaf A p).map (twistHom X L s F n) y

/-- The multiplication `Hᵖ(A, F ⊗ Lⁿ) ⟶ Hᵖ(A, F ⊗ Lᵏ⁺ⁿ)` by `sᵏ`. -/
def actPow (p : ℕ) (A : X.Opens) (k n : ℕ) (ξ : gradedPiece X L F p A (n : ℤ)) :
    gradedPiece X L F p A ((k + n : ℕ) : ℤ) :=
  act X L F p A (k : ℤ) (n : ℤ) (DCAG.Cohomology.PowerSection.powerSectionValue X L s k) ξ

/-- For an open in `X_s` the multiplication by `sⁿ` is an isomorphism on cohomology. -/
theorem isIso_mulPow (p : ℕ) (A : X.Opens) (hA : A ≤ nonvanishingOpen L s) (n : ℕ) :
    IsIso ((Hfunctor X.ringCatSheaf A p).map (twistHom X L s F n)) :=
  DCAG.Cohomology.Untwisting.isIso_hfunctor_map_sectionPowerAction X L s F n A hA p

/-- For an open in `X_s` every class with coefficients in `F ⊗ Lⁿ` is `sⁿ y` for a class `y` with
coefficients in `F`. -/
theorem exists_mulPow_eq (p : ℕ) (A : X.Opens) (hA : A ≤ nonvanishingOpen L s) (n : ℕ)
    (ξ : gradedPiece X L F p A (n : ℤ)) :
    ∃ y : (Hgroup X.ringCatSheaf A p F : Type u), mulPow X L s F p A n y = ξ := by
  have := isIso_mulPow X L s F p A hA n
  exact (ConcreteCategory.bijective_of_isIso ((Hfunctor X.ringCatSheaf A p).map _)).2 ξ

/-! ### Powers of `s` -/

/-- The class `sᵏ ξ` is the product with `sᵏ` in the graded module. -/
theorem of_actPow (p : ℕ) (A : X.Opens) (k n : ℕ) (ξ : gradedPiece X L F p A (n : ℤ)) :
    (DirectSum.of _ ((k + n : ℕ) : ℤ) (actPow X L s F p A k n ξ) :
        twistedCohomologyModule X L F p A) =
      homogeneousSection X L s ^ k • (DirectSum.of _ (n : ℤ) ξ) :=
  (smul_pow_of X L s F p A k n ξ).symm

/-- A homogeneous element of the graded module is zero if and only if the class is zero. -/
theorem of_eq_zero_iff (p : ℕ) (A : X.Opens) (j : ℤ) (ξ : gradedPiece X L F p A j) :
    (DirectSum.of _ j ξ : twistedCohomologyModule X L F p A) = 0 ↔ ξ = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h, map_zero]⟩
  have h' := congrArg (fun z : twistedCohomologyModule X L F p A ↦ z j) h
  simpa [DirectSum.of_eq_same] using h'

/-- The class `sᵏ ξ` is zero if and only if the product with `sᵏ` in the graded module is zero. -/
theorem actPow_eq_zero_iff (p : ℕ) (A : X.Opens) (k n : ℕ)
    (ξ : gradedPiece X L F p A (n : ℤ)) :
    actPow X L s F p A k n ξ = 0 ↔
      homogeneousSection X L s ^ k •
        (DirectSum.of _ (n : ℤ) ξ : twistedCohomologyModule X L F p A) = 0 := by
  rw [← of_actPow, of_eq_zero_iff]

/-- If `sᵏ ξ = 0` and `k ≤ K`, then `sᴷ ξ = 0`. -/
theorem actPow_eq_zero_of_le (p : ℕ) (A : X.Opens) {k K : ℕ} (n : ℕ)
    (hk : k ≤ K) (ξ : gradedPiece X L F p A (n : ℤ))
    (h : actPow X L s F p A k n ξ = 0) : actPow X L s F p A K n ξ = 0 := by
  rw [actPow_eq_zero_iff] at h ⊢
  obtain ⟨k', rfl⟩ : ∃ k', K = k' + k := ⟨K - k, by lia⟩
  rw [pow_add, mul_smul, h, smul_zero]

/-! ### Restriction and the connecting homomorphism -/

/-- The multiplication by `sᵏ` is compatible with differences. -/
theorem actPow_sub (p : ℕ) (A : X.Opens) (k n : ℕ) (ξ η : gradedPiece X L F p A (n : ℤ)) :
    actPow X L s F p A k n (ξ - η) =
      actPow X L s F p A k n ξ - actPow X L s F p A k n η := by
  dsimp only [actPow, act]
  exact map_sub _ ξ η

/-- The multiplication by `sᵏ` maps zero to zero. -/
theorem actPow_zero (p : ℕ) (A : X.Opens) (k n : ℕ) :
    actPow X L s F p A k n 0 = 0 := by
  dsimp only [actPow, act]
  exact map_zero _

/-- The multiplication by `sᵏ` commutes with restriction. -/
theorem hrestrict_actPow (p : ℕ) {A B : X.Opens} (h : A ≤ B) (k n : ℕ)
    (ξ : gradedPiece X L F p B (n : ℤ)) :
    Hrestrict X.ringCatSheaf h p (twist X L F ((k + n : ℕ) : ℤ))
        (actPow X L s F p B k n ξ) =
      actPow X L s F p A k n (Hrestrict X.ringCatSheaf h p (twist X L F (n : ℤ)) ξ) :=
  hrestrict_map X.ringCatSheaf h p
    (TwistAction.actionOf (sectionSiteRing X) (sectionSiteSheaf X) L F (k : ℤ) (n : ℤ)
      (DCAG.Cohomology.PowerSection.powerSectionValue X L s k)) ξ

/-- The multiplication by `sⁿ` commutes with restriction. -/
theorem hrestrict_mulPow (p : ℕ) {A B : X.Opens} (h : A ≤ B) (n : ℕ)
    (y : (Hgroup X.ringCatSheaf B p F : Type u)) :
    Hrestrict X.ringCatSheaf h p (twist X L F (n : ℤ)) (mulPow X L s F p B n y) =
      mulPow X L s F p A n (Hrestrict X.ringCatSheaf h p F y) :=
  hrestrict_map X.ringCatSheaf h p (twistHom X L s F n) y

/-- The multiplication by `sⁿ` followed by that by `sᵏ` is the multiplication by `sᵏ⁺ⁿ`. -/
theorem actPow_mulPow (p : ℕ) (A : X.Opens) (k n : ℕ)
    (y : (Hgroup X.ringCatSheaf A p F : Type u)) :
    actPow X L s F p A k n (mulPow X L s F p A n y) = mulPow X L s F p A (k + n) y := by
  have h : (Hfunctor X.ringCatSheaf A p).map (twistHom X L s F n) ≫
      (Hfunctor X.ringCatSheaf A p).map
        (TwistAction.actionOf (sectionSiteRing X) (sectionSiteSheaf X) L F (k : ℤ) (n : ℤ)
          (DCAG.Cohomology.PowerSection.powerSectionValue X L s k)) =
      (Hfunctor X.ringCatSheaf A p).map (twistHom X L s F (k + n)) :=
    ((Hfunctor X.ringCatSheaf A p).map_comp _ _).symm.trans
      (congrArg (Hfunctor X.ringCatSheaf A p).map
        (sectionPowerAction_comp_actionOf_powerSectionValue X L s F k n))
  have h' := congrArg (fun m : Hgroup X.ringCatSheaf A p F ⟶
    Hgroup X.ringCatSheaf A p (twist X L F ((k + n : ℕ) : ℤ)) ↦ m y) h
  dsimp only [actPow, act, mulPow]
  simpa [AddCommGrpCat.comp_apply] using h'

/-- The connecting homomorphism of the Mayer-Vietoris sequence commutes with the multiplication by
`sᵏ`. -/
theorem ambientDelta_actPow (W U V : X.Opens) (hU : U ≤ W) (hV : V ≤ W) (hUV : U ⊔ V = W)
    (q k n : ℕ) (θ : gradedPiece X L F q (U ⊓ V) (n : ℤ)) :
    (ambientDelta X.ringCatSheaf W U V hU hV hUV q).app (twist X L F ((k + n : ℕ) : ℤ))
        (actPow X L s F q (U ⊓ V) k n θ) =
      actPow X L s F (q + 1) W k n
        ((ambientDelta X.ringCatSheaf W U V hU hV hUV q).app (twist X L F (n : ℤ)) θ) :=
  ambientDelta_map X.ringCatSheaf U V (twist X L F (n : ℤ)) W hU hV hUV q
    (TwistAction.actionOf (sectionSiteRing X) (sectionSiteSheaf X) L F (k : ℤ) (n : ℤ)
      (DCAG.Cohomology.PowerSection.powerSectionValue X L s k)) θ

/-- If `sʲ (sᴹ (sᴷ ξ)) = 0`, then `sʲ⁺ᴹ⁺ᴷ ξ = 0`. -/
theorem actPow_eq_zero_of_actPow_actPow (p : ℕ) (A : X.Opens) (j M K n : ℕ)
    (ξ : gradedPiece X L F p A (n : ℤ))
    (h : actPow X L s F p A j (M + (K + n))
      (actPow X L s F p A M (K + n) (actPow X L s F p A K n ξ)) = 0) :
    actPow X L s F p A (j + M + K) n ξ = 0 := by
  rw [actPow_eq_zero_iff] at h ⊢
  rw [of_actPow, of_actPow] at h
  rw [pow_add, pow_add, mul_smul, mul_smul]
  exact h

/-! ### Lifts to higher twists -/

/-- If `sⁿ y` is the restriction of a class over `A` and `n ≤ N`, then so is `sᴺ y`. -/
theorem exists_restrict_eq_mulPow_of_le (p : ℕ) (A : X.Opens) {n N : ℕ} (hn : n ≤ N)
    (y : (Hgroup X.ringCatSheaf (A ⊓ nonvanishingOpen L s) p F : Type u))
    (ξ : gradedPiece X L F p A (n : ℤ))
    (hξ : Hrestrict X.ringCatSheaf (inf_le_left : A ⊓ nonvanishingOpen L s ≤ A) p
      (twist X L F (n : ℤ)) ξ = mulPow X L s F p (A ⊓ nonvanishingOpen L s) n y) :
    ∃ ζ : gradedPiece X L F p A (N : ℤ),
      Hrestrict X.ringCatSheaf (inf_le_left : A ⊓ nonvanishingOpen L s ≤ A) p
        (twist X L F (N : ℤ)) ζ = mulPow X L s F p (A ⊓ nonvanishingOpen L s) N y := by
  obtain ⟨k, rfl⟩ : ∃ k, N = k + n := ⟨N - n, by lia⟩
  exact ⟨actPow X L s F p A k n ξ, by rw [hrestrict_actPow, hξ, actPow_mulPow]⟩

/-- If `ξ` restricts to `sᴺ c` on `A ∩ X_s`, then it restricts to `sᴺ c` on every smaller open. -/
theorem hrestrict_of_restrict_eq_mulPow (p : ℕ) (N : ℕ) (A B : X.Opens) (hBA : B ≤ A)
    (hBcut : B ≤ A ⊓ nonvanishingOpen L s)
    (c : (Hgroup X.ringCatSheaf (A ⊓ nonvanishingOpen L s) p F : Type u))
    (ξ : gradedPiece X L F p A (N : ℤ))
    (hξ : Hrestrict X.ringCatSheaf (inf_le_left : A ⊓ nonvanishingOpen L s ≤ A) p
      (twist X L F (N : ℤ)) ξ = mulPow X L s F p (A ⊓ nonvanishingOpen L s) N c) :
    Hrestrict X.ringCatSheaf hBA p (twist X L F (N : ℤ)) ξ =
      mulPow X L s F p B N (Hrestrict X.ringCatSheaf hBcut p F c) := by
  rw [← hrestrict_comp_apply X.ringCatSheaf
    (inf_le_left : A ⊓ nonvanishingOpen L s ≤ A) hBcut hBA p (twist X L F (N : ℤ)) ξ,
    hξ, hrestrict_mulPow]

/-! ### The intersection with `X_s` -/

/-- The intersection of `A ∩ C` and `B ∩ C` is `(A ∩ B) ∩ C`. -/
theorem inf_cut_inf_cut (A B C : X.Opens) : (A ⊓ C) ⊓ (B ⊓ C) = (A ⊓ B) ⊓ C := by
  rw [inf_inf_inf_comm, inf_idem]

/-- The restriction from `(A ∩ B) ∩ X_s` to `(A ∩ X_s) ∩ (B ∩ X_s)` as an isomorphism on cohomology.
-/
def intersectionIso (G : X.Modules) (q : ℕ) (A B : X.Opens) :
    Hgroup X.ringCatSheaf ((A ⊓ B) ⊓ nonvanishingOpen L s) q G ≅
      Hgroup X.ringCatSheaf ((A ⊓ nonvanishingOpen L s) ⊓ (B ⊓ nonvanishingOpen L s)) q G :=
  @asIso _ _ _ _
    (Hrestrict X.ringCatSheaf (le_of_eq (inf_cut_inf_cut X A B (nonvanishingOpen L s))) q G)
    (isIso_hrestrict_of_eq X.ringCatSheaf _ (inf_cut_inf_cut X A B (nonvanishingOpen L s)) q G)

/-- A class over `(A ∩ B) ∩ X_s` is zero if its restriction to `(A ∩ X_s) ∩ (B ∩ X_s)` is zero. -/
theorem eq_zero_of_restrict_inf_cut_eq_zero (G : X.Modules) (q : ℕ) (A B : X.Opens)
    (x : (Hgroup X.ringCatSheaf ((A ⊓ B) ⊓ nonvanishingOpen L s) q G : Type u))
    (hx : Hrestrict X.ringCatSheaf
      (le_of_eq (inf_cut_inf_cut X A B (nonvanishingOpen L s))) q G x = 0) : x = 0 := by
  refine (ConcreteCategory.bijective_of_isIso (intersectionIso X L s G q A B).hom).1 ?_
  rw [map_zero]
  exact hx

/-- Every class over `(A ∩ X_s) ∩ (B ∩ X_s)` is a restriction from `(A ∩ B) ∩ X_s`. -/
theorem exists_restrict_inf_cut_eq (G : X.Modules) (q : ℕ) (A B : X.Opens)
    (x : (Hgroup X.ringCatSheaf ((A ⊓ nonvanishingOpen L s) ⊓ (B ⊓ nonvanishingOpen L s)) q G :
      Type u)) :
    ∃ x₀ : (Hgroup X.ringCatSheaf ((A ⊓ B) ⊓ nonvanishingOpen L s) q G : Type u),
      Hrestrict X.ringCatSheaf
        (le_of_eq (inf_cut_inf_cut X A B (nonvanishingOpen L s))) q G x₀ = x :=
  (ConcreteCategory.bijective_of_isIso (intersectionIso X L s G q A B).hom).2 x

/-! ### The Mayer-Vietoris sequence -/

section Step

variable (W U V : X.Opens) (hU : U ≤ W) (hV : V ≤ W) (hUV : U ⊔ V = W)

include hUV in
/-- The opens `U ∩ X_s` and `V ∩ X_s` cover `W ∩ X_s`. -/
theorem sup_cut_eq : (U ⊓ nonvanishingOpen L s) ⊔ (V ⊓ nonvanishingOpen L s) =
    W ⊓ nonvanishingOpen L s := by rw [← inf_sup_right, hUV]

/-- The intersection of `U ∩ X_s` and `V ∩ X_s` is contained in `U ∩ V`. -/
theorem cutInter_le_inf :
    (U ⊓ nonvanishingOpen L s) ⊓ (V ⊓ nonvanishingOpen L s) ≤ U ⊓ V :=
  (le_of_eq (inf_cut_inf_cut X U V (nonvanishingOpen L s))).trans inf_le_left

/-- A class over `U ∩ V` that is zero on `(U ∩ X_s) ∩ (V ∩ X_s)` is zero on `(U ∩ V) ∩ X_s`. -/
theorem restrict_cut_eq_zero (G : X.Modules) (q : ℕ)
    (ρ : (Hgroup X.ringCatSheaf (U ⊓ V) q G : Type u))
    (hρ : Hrestrict X.ringCatSheaf (cutInter_le_inf X L s U V) q G ρ = 0) :
    Hrestrict X.ringCatSheaf
      (inf_le_left : (U ⊓ V) ⊓ nonvanishingOpen L s ≤ U ⊓ V) q G ρ = 0 := by
  refine eq_zero_of_restrict_inf_cut_eq_zero X L s G q U V _ ?_
  rw [hrestrict_comp_apply X.ringCatSheaf
    (inf_le_left : (U ⊓ V) ⊓ nonvanishingOpen L s ≤ U ⊓ V)
    (le_of_eq (inf_cut_inf_cut X U V (nonvanishingOpen L s)))
    (cutInter_le_inf X L s U V) q G ρ]
  exact hρ

/-- The connecting homomorphisms for `W` and for `W ∩ X_s` are compatible with restriction. -/
private theorem ambientDelta_cut_restrict (G : X.Modules) (r : ℕ)
    (κ : (Hgroup X.ringCatSheaf (U ⊓ V) r G : Type u)) :
    (ambientDelta X.ringCatSheaf (W ⊓ nonvanishingOpen L s) (U ⊓ nonvanishingOpen L s)
        (V ⊓ nonvanishingOpen L s) (inf_le_inf_right (nonvanishingOpen L s) hU)
        (inf_le_inf_right (nonvanishingOpen L s) hV)
        (sup_cut_eq X L s W U V hUV) r).app G
      (Hrestrict X.ringCatSheaf (cutInter_le_inf X L s U V) r G κ) =
    Hrestrict X.ringCatSheaf (inf_le_left : W ⊓ nonvanishingOpen L s ≤ W) (r + 1) G
      ((ambientDelta X.ringCatSheaf W U V hU hV hUV r).app G κ) :=
  ambientDelta_restrict_apply X.ringCatSheaf W U V (W ⊓ nonvanishingOpen L s)
    (U ⊓ nonvanishingOpen L s) (V ⊓ nonvanishingOpen L s) hU hV
    (inf_le_inf_right (nonvanishingOpen L s) hU)
    (inf_le_inf_right (nonvanishingOpen L s) hV) hUV (sup_cut_eq X L s W U V hUV)
    (inf_le_left : W ⊓ nonvanishingOpen L s ≤ W) inf_le_left inf_le_left
    (cutInter_le_inf X L s U V) r G κ

/-- Let `ξ` be a class over `W` that is zero on `W ∩ X_s`.  Some `sᴷ ξ` is zero on `U` and on `V`.
-/
theorem exists_actPow_restrict_eq_zero (p : ℕ)
    (hkU : RestrictKernelTorsion X L s F p U) (hkV : RestrictKernelTorsion X L s F p V)
    (n : ℕ) (ξ : gradedPiece X L F p W (n : ℤ))
    (hξ : Hrestrict X.ringCatSheaf (inf_le_left : W ⊓ nonvanishingOpen L s ≤ W) p
      (twist X L F (n : ℤ)) ξ = 0) :
    ∃ K : ℕ,
      Hrestrict X.ringCatSheaf hU p (twist X L F ((K + n : ℕ) : ℤ))
          (actPow X L s F p W K n ξ) = 0 ∧
        Hrestrict X.ringCatSheaf hV p (twist X L F ((K + n : ℕ) : ℤ))
          (actPow X L s F p W K n ξ) = 0 := by
  have hdie : ∀ (A : X.Opens) (hA : A ≤ W),
      Hrestrict X.ringCatSheaf (inf_le_left : A ⊓ nonvanishingOpen L s ≤ A) p
        (twist X L F (n : ℤ))
        (Hrestrict X.ringCatSheaf hA p (twist X L F (n : ℤ)) ξ) = 0 := fun A hA ↦
    (hrestrict_comp_apply X.ringCatSheaf hA (inf_le_left : A ⊓ nonvanishingOpen L s ≤ A)
        ((inf_le_inf_right (nonvanishingOpen L s) hA).trans
          (inf_le_left : W ⊓ nonvanishingOpen L s ≤ W)) p (twist X L F (n : ℤ)) ξ).trans
      (hrestrict_eq_zero_of_restrict_eq_zero X.ringCatSheaf
        (inf_le_left : W ⊓ nonvanishingOpen L s ≤ W)
        (inf_le_inf_right (nonvanishingOpen L s) hA) _ p (twist X L F (n : ℤ)) hξ)
  obtain ⟨k₁, hk₁⟩ := hkU n (Hrestrict X.ringCatSheaf hU p (twist X L F (n : ℤ)) ξ) (hdie U hU)
  obtain ⟨k₂, hk₂⟩ := hkV n (Hrestrict X.ringCatSheaf hV p (twist X L F (n : ℤ)) ξ) (hdie V hV)
  refine ⟨max k₁ k₂, ?_, ?_⟩
  · rw [hrestrict_actPow]
    exact actPow_eq_zero_of_le X L s F p U n (le_max_left k₁ k₂) _ hk₁
  · rw [hrestrict_actPow]
    exact actPow_eq_zero_of_le X L s F p V n (le_max_right k₁ k₂) _ hk₂

/-- Let `α` over `U` and `β` over `V` restrict to `sᴺ a` and `sᴺ b` on `U ∩ X_s` and `V ∩ X_s`.  On
the intersection of these opens `α - β` is `sᴺ a - sᴺ b`. -/
theorem hrestrict_cutInter_sub_lift (q N : ℕ)
    (a : (Hgroup X.ringCatSheaf (U ⊓ nonvanishingOpen L s) q F : Type u))
    (b : (Hgroup X.ringCatSheaf (V ⊓ nonvanishingOpen L s) q F : Type u))
    (α : gradedPiece X L F q U (N : ℤ)) (β : gradedPiece X L F q V (N : ℤ))
    (hα : Hrestrict X.ringCatSheaf (inf_le_left : U ⊓ nonvanishingOpen L s ≤ U) q
      (twist X L F (N : ℤ)) α = mulPow X L s F q (U ⊓ nonvanishingOpen L s) N a)
    (hβ : Hrestrict X.ringCatSheaf (inf_le_left : V ⊓ nonvanishingOpen L s ≤ V) q
      (twist X L F (N : ℤ)) β = mulPow X L s F q (V ⊓ nonvanishingOpen L s) N b) :
    Hrestrict X.ringCatSheaf (cutInter_le_inf X L s U V) q (twist X L F (N : ℤ))
        (Hrestrict X.ringCatSheaf (inf_le_left : U ⊓ V ≤ U) q (twist X L F (N : ℤ)) α -
          Hrestrict X.ringCatSheaf (inf_le_right : U ⊓ V ≤ V) q (twist X L F (N : ℤ)) β) =
      mulPow X L s F q ((U ⊓ nonvanishingOpen L s) ⊓ (V ⊓ nonvanishingOpen L s)) N
          (Hrestrict X.ringCatSheaf (inf_le_left : (U ⊓ nonvanishingOpen L s) ⊓
            (V ⊓ nonvanishingOpen L s) ≤ U ⊓ nonvanishingOpen L s) q F a) -
        mulPow X L s F q ((U ⊓ nonvanishingOpen L s) ⊓ (V ⊓ nonvanishingOpen L s)) N
          (Hrestrict X.ringCatSheaf (inf_le_right : (U ⊓ nonvanishingOpen L s) ⊓
            (V ⊓ nonvanishingOpen L s) ≤ V ⊓ nonvanishingOpen L s) q F b) := by
  rw [map_sub,
    hrestrict_comp_apply X.ringCatSheaf (inf_le_left : U ⊓ V ≤ U)
      (cutInter_le_inf X L s U V) ((cutInter_le_inf X L s U V).trans inf_le_left) q _ α,
    hrestrict_comp_apply X.ringCatSheaf (inf_le_right : U ⊓ V ≤ V)
      (cutInter_le_inf X L s U V) ((cutInter_le_inf X L s U V).trans inf_le_right) q _ β,
    hrestrict_of_restrict_eq_mulPow X L s F q N U
      ((U ⊓ nonvanishingOpen L s) ⊓ (V ⊓ nonvanishingOpen L s))
      ((cutInter_le_inf X L s U V).trans inf_le_left) inf_le_left a α hα,
    hrestrict_of_restrict_eq_mulPow X L s F q N V
      ((U ⊓ nonvanishingOpen L s) ⊓ (V ⊓ nonvanishingOpen L s))
      ((cutInter_le_inf X L s U V).trans inf_le_right) inf_le_right b β hβ]

/-- If `θ` is `sᵐ a - sᵐ b` on `(U ∩ X_s) ∩ (V ∩ X_s)`, then `sᴹ θ` is `sᴹ⁺ᵐ a - sᴹ⁺ᵐ b` there. -/
theorem hrestrict_cutInter_actPow (q M m : ℕ)
    (θ : gradedPiece X L F q (U ⊓ V) (m : ℤ))
    (a : (Hgroup X.ringCatSheaf (U ⊓ nonvanishingOpen L s) q F : Type u))
    (b : (Hgroup X.ringCatSheaf (V ⊓ nonvanishingOpen L s) q F : Type u))
    (hab : Hrestrict X.ringCatSheaf (inf_le_left : (U ⊓ nonvanishingOpen L s) ⊓
            (V ⊓ nonvanishingOpen L s) ≤ U ⊓ nonvanishingOpen L s) q (twist X L F (m : ℤ))
          (mulPow X L s F q (U ⊓ nonvanishingOpen L s) m a) -
        Hrestrict X.ringCatSheaf (inf_le_right : (U ⊓ nonvanishingOpen L s) ⊓
            (V ⊓ nonvanishingOpen L s) ≤ V ⊓ nonvanishingOpen L s) q (twist X L F (m : ℤ))
          (mulPow X L s F q (V ⊓ nonvanishingOpen L s) m b) =
      Hrestrict X.ringCatSheaf (cutInter_le_inf X L s U V) q (twist X L F (m : ℤ)) θ) :
    Hrestrict X.ringCatSheaf (cutInter_le_inf X L s U V) q (twist X L F ((M + m : ℕ) : ℤ))
        (actPow X L s F q (U ⊓ V) M m θ) =
      mulPow X L s F q ((U ⊓ nonvanishingOpen L s) ⊓ (V ⊓ nonvanishingOpen L s)) (M + m)
          (Hrestrict X.ringCatSheaf (inf_le_left : (U ⊓ nonvanishingOpen L s) ⊓
            (V ⊓ nonvanishingOpen L s) ≤ U ⊓ nonvanishingOpen L s) q F a) -
        mulPow X L s F q ((U ⊓ nonvanishingOpen L s) ⊓ (V ⊓ nonvanishingOpen L s)) (M + m)
          (Hrestrict X.ringCatSheaf (inf_le_right : (U ⊓ nonvanishingOpen L s) ⊓
            (V ⊓ nonvanishingOpen L s) ≤ V ⊓ nonvanishingOpen L s) q F b) := by
  rw [hrestrict_actPow, ← hab, actPow_sub, hrestrict_mulPow, hrestrict_mulPow,
    actPow_mulPow, actPow_mulPow]

/-- Let `α` and `β` restrict to `sᴹ⁺ᵐ a` and `sᴹ⁺ᵐ b`, and let `θ` be `sᵐ a - sᵐ b` on
`(U ∩ X_s) ∩ (V ∩ X_s)`.  Then `α - β - sᴹ θ` is zero there. -/
theorem restrict_cutInter_correction_eq_zero (q M m : ℕ)
    (θ : gradedPiece X L F q (U ⊓ V) (m : ℤ))
    (a : (Hgroup X.ringCatSheaf (U ⊓ nonvanishingOpen L s) q F : Type u))
    (b : (Hgroup X.ringCatSheaf (V ⊓ nonvanishingOpen L s) q F : Type u))
    (α : gradedPiece X L F q U ((M + m : ℕ) : ℤ))
    (β : gradedPiece X L F q V ((M + m : ℕ) : ℤ))
    (hα : Hrestrict X.ringCatSheaf (inf_le_left : U ⊓ nonvanishingOpen L s ≤ U) q
      (twist X L F ((M + m : ℕ) : ℤ)) α =
        mulPow X L s F q (U ⊓ nonvanishingOpen L s) (M + m) a)
    (hβ : Hrestrict X.ringCatSheaf (inf_le_left : V ⊓ nonvanishingOpen L s ≤ V) q
      (twist X L F ((M + m : ℕ) : ℤ)) β =
        mulPow X L s F q (V ⊓ nonvanishingOpen L s) (M + m) b)
    (hab : Hrestrict X.ringCatSheaf (inf_le_left : (U ⊓ nonvanishingOpen L s) ⊓
            (V ⊓ nonvanishingOpen L s) ≤ U ⊓ nonvanishingOpen L s) q (twist X L F (m : ℤ))
          (mulPow X L s F q (U ⊓ nonvanishingOpen L s) m a) -
        Hrestrict X.ringCatSheaf (inf_le_right : (U ⊓ nonvanishingOpen L s) ⊓
            (V ⊓ nonvanishingOpen L s) ≤ V ⊓ nonvanishingOpen L s) q (twist X L F (m : ℤ))
          (mulPow X L s F q (V ⊓ nonvanishingOpen L s) m b) =
      Hrestrict X.ringCatSheaf (cutInter_le_inf X L s U V) q (twist X L F (m : ℤ)) θ) :
    Hrestrict X.ringCatSheaf (cutInter_le_inf X L s U V) q
        (twist X L F ((M + m : ℕ) : ℤ))
        (Hrestrict X.ringCatSheaf (inf_le_left : U ⊓ V ≤ U) q
              (twist X L F ((M + m : ℕ) : ℤ)) α -
            Hrestrict X.ringCatSheaf (inf_le_right : U ⊓ V ≤ V) q
              (twist X L F ((M + m : ℕ) : ℤ)) β -
          actPow X L s F q (U ⊓ V) M m θ) = 0 := by
  rw [map_sub, hrestrict_cutInter_sub_lift X L s F U V q (M + m) a b α β hα hβ,
    hrestrict_cutInter_actPow X L s F U V q M m θ a b hab]
  exact sub_self _

include hU hV hUV in
/-- If `sʲ (α - β) = sʲ sᴹ θ` over `U ∩ V` for classes `α` over `U` and `β` over `V`, then
`sʲ sᴹ δθ = 0` for the connecting homomorphism `δ`. -/
theorem actPow_ambientDelta_eq_zero (q j M m : ℕ)
    (θ : gradedPiece X L F q (U ⊓ V) (m : ℤ))
    (α : gradedPiece X L F q U ((M + m : ℕ) : ℤ))
    (β : gradedPiece X L F q V ((M + m : ℕ) : ℤ))
    (hsplit : actPow X L s F q (U ⊓ V) j (M + m)
        (Hrestrict X.ringCatSheaf (inf_le_left : U ⊓ V ≤ U) q
              (twist X L F ((M + m : ℕ) : ℤ)) α -
            Hrestrict X.ringCatSheaf (inf_le_right : U ⊓ V ≤ V) q
              (twist X L F ((M + m : ℕ) : ℤ)) β) =
      actPow X L s F q (U ⊓ V) j (M + m) (actPow X L s F q (U ⊓ V) M m θ)) :
    actPow X L s F (q + 1) W j (M + m)
        (actPow X L s F (q + 1) W M m
          ((ambientDelta X.ringCatSheaf W U V hU hV hUV q).app
            (twist X L F (m : ℤ)) θ)) = 0 := by
  rw [← ambientDelta_actPow X L s F W U V hU hV hUV q M m θ,
    ← ambientDelta_actPow X L s F W U V hU hV hUV q j (M + m)
      (actPow X L s F q (U ⊓ V) M m θ),
    ← hsplit, ambientDelta_actPow X L s F W U V hU hV hUV q j (M + m) _,
    ambientDelta_restrict_sub X.ringCatSheaf U V (twist X L F ((M + m : ℕ) : ℤ)) W hU hV hUV
      q α β, actPow_zero]

include hU hV hUV in
/-- The first property for `W = U ∪ V` in degree zero. -/
theorem restrictKernelTorsion_sup_zero
    (hkU : RestrictKernelTorsion X L s F 0 U) (hkV : RestrictKernelTorsion X L s F 0 V) :
    RestrictKernelTorsion X L s F 0 W := by
  intro n ξ hξ
  replace hξ : Hrestrict X.ringCatSheaf (inf_le_left : W ⊓ nonvanishingOpen L s ≤ W) 0
    (twist X L F (n : ℤ)) ξ = 0 := hξ
  obtain ⟨K, h1, h2⟩ := exists_actPow_restrict_eq_zero X L s F W U V hU hV 0 hkU hkV n ξ hξ
  exact ⟨K, eq_zero_of_restrict_eq_zero X.ringCatSheaf U V
    (twist X L F ((K + n : ℕ) : ℤ)) W hU hV hUV (actPow X L s F 0 W K n ξ) h1 h2⟩

include hU hV hUV in
/-- Let `δ` be zero at the restriction of `θ` to `(U ∩ X_s) ∩ (V ∩ X_s)`.  Then there are `M` and
classes `α` over `U` and `β` over `V` such that `α - β - sᴹ θ` is zero there. -/
theorem exists_restrict_cutInter_sub_eq_zero (q m : ℕ)
    (hsU : RestrictPowerSurjective X L s F q U) (hsV : RestrictPowerSurjective X L s F q V)
    (θ : gradedPiece X L F q (U ⊓ V) (m : ℤ))
    (hδ : (ambientDelta X.ringCatSheaf (W ⊓ nonvanishingOpen L s)
        (U ⊓ nonvanishingOpen L s) (V ⊓ nonvanishingOpen L s)
        (inf_le_inf_right (nonvanishingOpen L s) hU)
        (inf_le_inf_right (nonvanishingOpen L s) hV)
        (sup_cut_eq X L s W U V hUV) q).app (twist X L F (m : ℤ))
      (Hrestrict X.ringCatSheaf (cutInter_le_inf X L s U V) q (twist X L F (m : ℤ)) θ) = 0) :
    ∃ (M : ℕ) (α : gradedPiece X L F q U ((M + m : ℕ) : ℤ))
      (β : gradedPiece X L F q V ((M + m : ℕ) : ℤ)),
      Hrestrict X.ringCatSheaf (cutInter_le_inf X L s U V) q (twist X L F ((M + m : ℕ) : ℤ))
        (Hrestrict X.ringCatSheaf (inf_le_left : U ⊓ V ≤ U) q
              (twist X L F ((M + m : ℕ) : ℤ)) α -
            Hrestrict X.ringCatSheaf (inf_le_right : U ⊓ V ≤ V) q
              (twist X L F ((M + m : ℕ) : ℤ)) β -
          actPow X L s F q (U ⊓ V) M m θ) = 0 := by
  obtain ⟨a, b, hab⟩ := exists_restrict_sub_eq_of_ambientDelta_eq_zero X.ringCatSheaf
    (U ⊓ nonvanishingOpen L s) (V ⊓ nonvanishingOpen L s) (twist X L F (m : ℤ))
    (W ⊓ nonvanishingOpen L s) (inf_le_inf_right (nonvanishingOpen L s) hU)
    (inf_le_inf_right (nonvanishingOpen L s) hV) (sup_cut_eq X L s W U V hUV) q _ hδ
  obtain ⟨a, rfl⟩ := exists_mulPow_eq X L s F q (U ⊓ nonvanishingOpen L s) inf_le_right m a
  obtain ⟨b, rfl⟩ := exists_mulPow_eq X L s F q (V ⊓ nonvanishingOpen L s) inf_le_right m b
  obtain ⟨n₁, α₀, hα₀⟩ := hsU a
  obtain ⟨n₂, β₀, hβ₀⟩ := hsV b
  obtain ⟨α, hα⟩ := exists_restrict_eq_mulPow_of_le X L s F q U
    ((le_max_left n₁ n₂).trans (Nat.le_add_right _ m)) a α₀ hα₀
  obtain ⟨β, hβ⟩ := exists_restrict_eq_mulPow_of_le X L s F q V
    ((le_max_right n₁ n₂).trans (Nat.le_add_right _ m)) b β₀ hβ₀
  exact ⟨max n₁ n₂, α, β, restrict_cutInter_correction_eq_zero X L s F U V q (max n₁ n₂) m θ a b
    α β hα hβ hab⟩

include hU hV hUV in
/-- The first property for `W = U ∪ V` in positive degrees.  Some `sᴷ ξ` is `δθ` for a class `θ`
over `U ∩ V`.  On `X_s` the class `θ` is a difference of classes over `U ∩ X_s` and `V ∩ X_s`.
Multiples of these lift to `U` and `V`, and `δ` is zero on the difference of the lifts. -/
theorem restrictKernelTorsion_sup_succ (q : ℕ)
    (hkU : RestrictKernelTorsion X L s F (q + 1) U)
    (hkV : RestrictKernelTorsion X L s F (q + 1) V)
    (hkI : RestrictKernelTorsion X L s F q (U ⊓ V))
    (hsU : RestrictPowerSurjective X L s F q U)
    (hsV : RestrictPowerSurjective X L s F q V) :
    RestrictKernelTorsion X L s F (q + 1) W := by
  intro n ξ hξ
  replace hξ : Hrestrict X.ringCatSheaf (inf_le_left : W ⊓ nonvanishingOpen L s ≤ W) (q + 1)
    (twist X L F (n : ℤ)) ξ = 0 := hξ
  obtain ⟨K, h1, h2⟩ :=
    exists_actPow_restrict_eq_zero X L s F W U V hU hV (q + 1) hkU hkV n ξ hξ
  obtain ⟨θ, hθ⟩ := exists_ambientDelta_eq X.ringCatSheaf U V
    (twist X L F ((K + n : ℕ) : ℤ)) W hU hV hUV q (actPow X L s F (q + 1) W K n ξ) h1 h2
  have hδ0 : (ambientDelta X.ringCatSheaf (W ⊓ nonvanishingOpen L s)
        (U ⊓ nonvanishingOpen L s) (V ⊓ nonvanishingOpen L s)
        (inf_le_inf_right (nonvanishingOpen L s) hU)
        (inf_le_inf_right (nonvanishingOpen L s) hV)
        (sup_cut_eq X L s W U V hUV) q).app (twist X L F ((K + n : ℕ) : ℤ))
      (Hrestrict X.ringCatSheaf (cutInter_le_inf X L s U V) q
        (twist X L F ((K + n : ℕ) : ℤ)) θ) = 0 := by
    rw [ambientDelta_cut_restrict X L s W U V hU hV hUV (twist X L F ((K + n : ℕ) : ℤ)) q θ,
      hθ, hrestrict_actPow, hξ, actPow_zero]
  obtain ⟨M, α, β, hαβ⟩ :=
    exists_restrict_cutInter_sub_eq_zero X L s F W U V hU hV hUV q (K + n) hsU hsV θ hδ0
  obtain ⟨j, hj⟩ := hkI (M + (K + n)) _
    (restrict_cut_eq_zero X L s U V (twist X L F ((M + (K + n) : ℕ) : ℤ)) q _ hαβ)
  replace hj := (actPow_sub ..).symm.trans hj
  refine ⟨j + M + K, actPow_eq_zero_of_actPow_actPow X L s F (q + 1) W j M K n ξ ?_⟩
  rw [← hθ]
  exact actPow_ambientDelta_eq_zero X L s F W U V hU hV hUV q j M (K + n) θ α β
    (sub_eq_zero.mp hj)

include hU hV hUV in
/-- The first property for `W = U ∪ V`, if both properties hold for `U` and `V` and the first one
holds for `U ∩ V`. -/
theorem restrictKernelTorsion_sup
    (hkU : ∀ q, RestrictKernelTorsion X L s F q U)
    (hkV : ∀ q, RestrictKernelTorsion X L s F q V)
    (hkI : ∀ q, RestrictKernelTorsion X L s F q (U ⊓ V))
    (hsU : ∀ q, RestrictPowerSurjective X L s F q U)
    (hsV : ∀ q, RestrictPowerSurjective X L s F q V)
    (p : ℕ) : RestrictKernelTorsion X L s F p W := by
  cases p with
  | zero => exact restrictKernelTorsion_sup_zero X L s F W U V hU hV hUV (hkU 0) (hkV 0)
  | succ q =>
    exact restrictKernelTorsion_sup_succ X L s F W U V hU hV hUV q (hkU (q + 1))
      (hkV (q + 1)) (hkI q) (hsU q) (hsV q)

include hU hV in
/-- Two lifts of multiples `sᴺ y` of one class over `W ∩ X_s` agree on `(U ∩ X_s) ∩ (V ∩ X_s)`. -/
theorem restrict_cutInter_sub_eq_zero (q N : ℕ)
    (y : (Hgroup X.ringCatSheaf (W ⊓ nonvanishingOpen L s) q F : Type u))
    (α : gradedPiece X L F q U (N : ℤ)) (β : gradedPiece X L F q V (N : ℤ))
    (hα : Hrestrict X.ringCatSheaf (inf_le_left : U ⊓ nonvanishingOpen L s ≤ U) q
      (twist X L F (N : ℤ)) α = mulPow X L s F q (U ⊓ nonvanishingOpen L s) N
        (Hrestrict X.ringCatSheaf (inf_le_inf_right (nonvanishingOpen L s) hU) q F y))
    (hβ : Hrestrict X.ringCatSheaf (inf_le_left : V ⊓ nonvanishingOpen L s ≤ V) q
      (twist X L F (N : ℤ)) β = mulPow X L s F q (V ⊓ nonvanishingOpen L s) N
        (Hrestrict X.ringCatSheaf (inf_le_inf_right (nonvanishingOpen L s) hV) q F y)) :
    Hrestrict X.ringCatSheaf (cutInter_le_inf X L s U V) q (twist X L F (N : ℤ))
        (Hrestrict X.ringCatSheaf (inf_le_left : U ⊓ V ≤ U) q (twist X L F (N : ℤ)) α -
          Hrestrict X.ringCatSheaf (inf_le_right : U ⊓ V ≤ V) q
            (twist X L F (N : ℤ)) β) = 0 := by
  rw [hrestrict_cutInter_sub_lift X L s F U V q N
      (Hrestrict X.ringCatSheaf (inf_le_inf_right (nonvanishingOpen L s) hU) q F y)
      (Hrestrict X.ringCatSheaf (inf_le_inf_right (nonvanishingOpen L s) hV) q F y) α β hα hβ,
    hrestrict_comp_apply X.ringCatSheaf (inf_le_inf_right (nonvanishingOpen L s) hU)
      (inf_le_left : (U ⊓ nonvanishingOpen L s) ⊓ (V ⊓ nonvanishingOpen L s) ≤
        U ⊓ nonvanishingOpen L s)
      ((inf_le_left : (U ⊓ nonvanishingOpen L s) ⊓ (V ⊓ nonvanishingOpen L s) ≤
        U ⊓ nonvanishingOpen L s).trans (inf_le_inf_right (nonvanishingOpen L s) hU)) q F y,
    hrestrict_comp_apply X.ringCatSheaf (inf_le_inf_right (nonvanishingOpen L s) hV)
      (inf_le_right : (U ⊓ nonvanishingOpen L s) ⊓ (V ⊓ nonvanishingOpen L s) ≤
        V ⊓ nonvanishingOpen L s)
      ((inf_le_right : (U ⊓ nonvanishingOpen L s) ⊓ (V ⊓ nonvanishingOpen L s) ≤
        V ⊓ nonvanishingOpen L s).trans (inf_le_inf_right (nonvanishingOpen L s) hV)) q F y]
  exact sub_self _

/-- Let `α` over `A` restrict to `sᴹ y` on `A ∩ X_s`, and let `ζ` over `W` restrict to `sᵐ α`.  Then
`ζ - sᵐ⁺ᴹ y` is zero on `A ∩ X_s`. -/
theorem restrict_cut_glued_eq (q m M : ℕ) (A : X.Opens) (hA : A ≤ W)
    (y : (Hgroup X.ringCatSheaf (W ⊓ nonvanishingOpen L s) q F : Type u))
    (α : gradedPiece X L F q A (M : ℤ))
    (hα : Hrestrict X.ringCatSheaf (inf_le_left : A ⊓ nonvanishingOpen L s ≤ A) q
      (twist X L F (M : ℤ)) α = mulPow X L s F q (A ⊓ nonvanishingOpen L s) M
        (Hrestrict X.ringCatSheaf (inf_le_inf_right (nonvanishingOpen L s) hA) q F y))
    (ζ : gradedPiece X L F q W ((m + M : ℕ) : ℤ))
    (hζ : Hrestrict X.ringCatSheaf hA q (twist X L F ((m + M : ℕ) : ℤ)) ζ =
      actPow X L s F q A m M α) :
    Hrestrict X.ringCatSheaf (inf_le_inf_right (nonvanishingOpen L s) hA) q
        (twist X L F ((m + M : ℕ) : ℤ))
        (Hrestrict X.ringCatSheaf (inf_le_left : W ⊓ nonvanishingOpen L s ≤ W) q
            (twist X L F ((m + M : ℕ) : ℤ)) ζ -
          mulPow X L s F q (W ⊓ nonvanishingOpen L s) (m + M) y) = 0 := by
  rw [map_sub, hrestrict_comp_apply X.ringCatSheaf
      (inf_le_left : W ⊓ nonvanishingOpen L s ≤ W)
      (inf_le_inf_right (nonvanishingOpen L s) hA)
      ((inf_le_inf_right (nonvanishingOpen L s) hA).trans
        (inf_le_left : W ⊓ nonvanishingOpen L s ≤ W)) q _ ζ,
    ← hrestrict_comp_apply X.ringCatSheaf hA
      (inf_le_left : A ⊓ nonvanishingOpen L s ≤ A)
      ((inf_le_inf_right (nonvanishingOpen L s) hA).trans
        (inf_le_left : W ⊓ nonvanishingOpen L s ≤ W)) q _ ζ,
    hζ, hrestrict_actPow, hα, actPow_mulPow, hrestrict_mulPow]
  exact sub_self _

include hUV in
/-- For a class `y` over `W ∩ X_s` there is a class `ζ` over `W` such that `ζ - sᴰ y` is zero on
`U ∩ X_s` and on `V ∩ X_s`. -/
theorem exists_restrict_sub_mulPow_eq_zero (p : ℕ)
    (hsU : RestrictPowerSurjective X L s F p U)
    (hsV : RestrictPowerSurjective X L s F p V)
    (hkI : RestrictKernelTorsion X L s F p (U ⊓ V))
    (y : (Hgroup X.ringCatSheaf (W ⊓ nonvanishingOpen L s) p F : Type u)) :
    ∃ (D : ℕ) (ζ : gradedPiece X L F p W (D : ℤ)),
      Hrestrict X.ringCatSheaf (inf_le_inf_right (nonvanishingOpen L s) hU) p
          (twist X L F (D : ℤ))
          (Hrestrict X.ringCatSheaf (inf_le_left : W ⊓ nonvanishingOpen L s ≤ W) p
              (twist X L F (D : ℤ)) ζ -
            mulPow X L s F p (W ⊓ nonvanishingOpen L s) D y) = 0 ∧
        Hrestrict X.ringCatSheaf (inf_le_inf_right (nonvanishingOpen L s) hV) p
          (twist X L F (D : ℤ))
          (Hrestrict X.ringCatSheaf (inf_le_left : W ⊓ nonvanishingOpen L s ≤ W) p
              (twist X L F (D : ℤ)) ζ -
            mulPow X L s F p (W ⊓ nonvanishingOpen L s) D y) = 0 := by
  obtain ⟨n₁, ξ₁, hξ₁⟩ := hsU (Hrestrict X.ringCatSheaf
    (inf_le_inf_right (nonvanishingOpen L s) hU) p F y)
  obtain ⟨n₂, ξ₂, hξ₂⟩ := hsV (Hrestrict X.ringCatSheaf
    (inf_le_inf_right (nonvanishingOpen L s) hV) p F y)
  obtain ⟨α, hα⟩ := exists_restrict_eq_mulPow_of_le X L s F p U (le_max_left n₁ n₂)
    (Hrestrict X.ringCatSheaf (inf_le_inf_right (nonvanishingOpen L s) hU) p F y) ξ₁ hξ₁
  obtain ⟨β, hβ⟩ := exists_restrict_eq_mulPow_of_le X L s F p V (le_max_right n₁ n₂)
    (Hrestrict X.ringCatSheaf (inf_le_inf_right (nonvanishingOpen L s) hV) p F y) ξ₂ hξ₂
  obtain ⟨m, hm⟩ := hkI (max n₁ n₂)
    (Hrestrict X.ringCatSheaf (inf_le_left : U ⊓ V ≤ U) p
        (twist X L F ((max n₁ n₂ : ℕ) : ℤ)) α -
      Hrestrict X.ringCatSheaf (inf_le_right : U ⊓ V ≤ V) p
        (twist X L F ((max n₁ n₂ : ℕ) : ℤ)) β)
    (restrict_cut_eq_zero X L s U V (twist X L F ((max n₁ n₂ : ℕ) : ℤ)) p _
      (restrict_cutInter_sub_eq_zero X L s F W U V hU hV p (max n₁ n₂) y α β hα hβ))
  replace hm : actPow X L s F p (U ⊓ V) m (max n₁ n₂)
      (Hrestrict X.ringCatSheaf (inf_le_left : U ⊓ V ≤ U) p
          (twist X L F ((max n₁ n₂ : ℕ) : ℤ)) α -
        Hrestrict X.ringCatSheaf (inf_le_right : U ⊓ V ≤ V) p
          (twist X L F ((max n₁ n₂ : ℕ) : ℤ)) β) = 0 := hm
  rw [actPow_sub, ← hrestrict_actPow, ← hrestrict_actPow] at hm
  obtain ⟨ζ, hζU, hζV⟩ := exists_restrict_eq_of_restrict_inf_eq X.ringCatSheaf U V
    (twist X L F ((m + max n₁ n₂ : ℕ) : ℤ)) W hU hV hUV p
    (actPow X L s F p U m (max n₁ n₂) α) (actPow X L s F p V m (max n₁ n₂) β)
    (sub_eq_zero.mp hm)
  exact ⟨m + max n₁ n₂, ζ,
    restrict_cut_glued_eq X L s F W p m (max n₁ n₂) U hU y α hα ζ hζU,
    restrict_cut_glued_eq X L s F W p m (max n₁ n₂) V hV y β hβ ζ hζV⟩

include hU hV hUV in
/-- Let `z = δθ` for a class `θ` over `(U ∩ X_s) ∩ (V ∩ X_s)`, and let `κ` over `U ∩ V` restrict to
`sᴺ θ`.  Then `δκ` restricts to `sᴺ z` on `W ∩ X_s`. -/
theorem hrestrict_ambientDelta_eq_actPow (r D n₃ : ℕ)
    (z : gradedPiece X L F (r + 1) (W ⊓ nonvanishingOpen L s) (D : ℤ))
    (θ : gradedPiece X L F r
      ((U ⊓ nonvanishingOpen L s) ⊓ (V ⊓ nonvanishingOpen L s)) (D : ℤ))
    (hθ : (ambientDelta X.ringCatSheaf (W ⊓ nonvanishingOpen L s)
        (U ⊓ nonvanishingOpen L s) (V ⊓ nonvanishingOpen L s)
        (inf_le_inf_right (nonvanishingOpen L s) hU)
        (inf_le_inf_right (nonvanishingOpen L s) hV)
        (sup_cut_eq X L s W U V hUV) r).app (twist X L F (D : ℤ)) θ = z)
    (θ₁ : (Hgroup X.ringCatSheaf ((U ⊓ V) ⊓ nonvanishingOpen L s) r F : Type u))
    (hθ₁ : Hrestrict X.ringCatSheaf
        (le_of_eq (inf_cut_inf_cut X U V (nonvanishingOpen L s))) r (twist X L F (D : ℤ))
        (mulPow X L s F r ((U ⊓ V) ⊓ nonvanishingOpen L s) D θ₁) = θ)
    (κ : gradedPiece X L F r (U ⊓ V) ((n₃ + D : ℕ) : ℤ))
    (hκ : Hrestrict X.ringCatSheaf
        (inf_le_left : (U ⊓ V) ⊓ nonvanishingOpen L s ≤ U ⊓ V) r
        (twist X L F ((n₃ + D : ℕ) : ℤ)) κ =
      mulPow X L s F r ((U ⊓ V) ⊓ nonvanishingOpen L s) (n₃ + D) θ₁) :
    Hrestrict X.ringCatSheaf (inf_le_left : W ⊓ nonvanishingOpen L s ≤ W) (r + 1)
        (twist X L F ((n₃ + D : ℕ) : ℤ))
        ((ambientDelta X.ringCatSheaf W U V hU hV hUV r).app
          (twist X L F ((n₃ + D : ℕ) : ℤ)) κ) =
      actPow X L s F (r + 1) (W ⊓ nonvanishingOpen L s) n₃ D z := by
  have hinner : Hrestrict X.ringCatSheaf (cutInter_le_inf X L s U V) r
        (twist X L F ((n₃ + D : ℕ) : ℤ)) κ =
      actPow X L s F r ((U ⊓ nonvanishingOpen L s) ⊓ (V ⊓ nonvanishingOpen L s)) n₃ D θ := by
    rw [← hrestrict_comp_apply X.ringCatSheaf
        (inf_le_left : (U ⊓ V) ⊓ nonvanishingOpen L s ≤ U ⊓ V)
        (le_of_eq (inf_cut_inf_cut X U V (nonvanishingOpen L s)))
        (cutInter_le_inf X L s U V) r (twist X L F ((n₃ + D : ℕ) : ℤ)) κ,
      hκ, hrestrict_mulPow, ← hθ₁, hrestrict_mulPow, actPow_mulPow]
  rw [← ambientDelta_cut_restrict X L s W U V hU hV hUV (twist X L F ((n₃ + D : ℕ) : ℤ)) r κ,
    ← hθ, ← ambientDelta_actPow X L s F (W ⊓ nonvanishingOpen L s)
      (U ⊓ nonvanishingOpen L s) (V ⊓ nonvanishingOpen L s)
      (inf_le_inf_right (nonvanishingOpen L s) hU)
      (inf_le_inf_right (nonvanishingOpen L s) hV) (sup_cut_eq X L s W U V hUV) r n₃ D θ,
    hinner]

include hU hV hUV in
/-- The second property for `W = U ∪ V` in degree zero. -/
theorem restrictPowerSurjective_sup_zero
    (hsU : RestrictPowerSurjective X L s F 0 U)
    (hsV : RestrictPowerSurjective X L s F 0 V)
    (hkI : RestrictKernelTorsion X L s F 0 (U ⊓ V)) :
    RestrictPowerSurjective X L s F 0 W := by
  intro y
  obtain ⟨D, ζ, h1, h2⟩ :=
    exists_restrict_sub_mulPow_eq_zero X L s F W U V hU hV hUV 0 hsU hsV hkI y
  exact ⟨D, ζ, sub_eq_zero.mp (eq_zero_of_restrict_eq_zero X.ringCatSheaf
    (U ⊓ nonvanishingOpen L s) (V ⊓ nonvanishingOpen L s) (twist X L F (D : ℤ))
    (W ⊓ nonvanishingOpen L s) (inf_le_inf_right (nonvanishingOpen L s) hU)
    (inf_le_inf_right (nonvanishingOpen L s) hV) (sup_cut_eq X L s W U V hUV) _ h1 h2)⟩

include hU hV hUV in
/-- The second property for `W = U ∪ V` in positive degrees.  There is a class `ζ` over `W` such
that `ζ - sᴰ y` is `δθ` on `W ∩ X_s`.  A multiple of `θ` lifts to a class `κ` over `U ∩ V`, and a
multiple of `ζ` minus `δκ` restricts to a multiple of `y`. -/
theorem restrictPowerSurjective_sup_succ (r : ℕ)
    (hsU : RestrictPowerSurjective X L s F (r + 1) U)
    (hsV : RestrictPowerSurjective X L s F (r + 1) V)
    (hkI : RestrictKernelTorsion X L s F (r + 1) (U ⊓ V))
    (hsI : RestrictPowerSurjective X L s F r (U ⊓ V)) :
    RestrictPowerSurjective X L s F (r + 1) W := by
  intro y
  obtain ⟨D, ζ, h1, h2⟩ :=
    exists_restrict_sub_mulPow_eq_zero X L s F W U V hU hV hUV (r + 1) hsU hsV hkI y
  obtain ⟨θ, hθ⟩ := exists_ambientDelta_eq X.ringCatSheaf (U ⊓ nonvanishingOpen L s)
    (V ⊓ nonvanishingOpen L s) (twist X L F (D : ℤ)) (W ⊓ nonvanishingOpen L s)
    (inf_le_inf_right (nonvanishingOpen L s) hU)
    (inf_le_inf_right (nonvanishingOpen L s) hV) (sup_cut_eq X L s W U V hUV) r _ h1 h2
  obtain ⟨θ₀, hθ₀⟩ := exists_restrict_inf_cut_eq X L s (twist X L F (D : ℤ)) r U V θ
  obtain ⟨θ₁, hθ₁'⟩ := exists_mulPow_eq X L s F r ((U ⊓ V) ⊓ nonvanishingOpen L s)
    inf_le_right D θ₀
  have hθ₁ : Hrestrict X.ringCatSheaf
      (le_of_eq (inf_cut_inf_cut X U V (nonvanishingOpen L s))) r (twist X L F (D : ℤ))
      (mulPow X L s F r ((U ⊓ V) ⊓ nonvanishingOpen L s) D θ₁) = θ := by
    rw [hθ₁']; exact hθ₀
  obtain ⟨n₃, κ₀, hκ₀⟩ := hsI θ₁
  obtain ⟨κ, hκ⟩ := exists_restrict_eq_mulPow_of_le X L s F r (U ⊓ V)
    (Nat.le_add_right n₃ D) θ₁ κ₀ hκ₀
  have hdel := hrestrict_ambientDelta_eq_actPow X L s F W U V hU hV hUV r D n₃ _ θ hθ θ₁ hθ₁
    κ hκ
  have hfinal : Hrestrict X.ringCatSheaf (inf_le_left : W ⊓ nonvanishingOpen L s ≤ W) (r + 1)
        (twist X L F ((n₃ + D : ℕ) : ℤ))
        (actPow X L s F (r + 1) W n₃ D ζ -
          (ambientDelta X.ringCatSheaf W U V hU hV hUV r).app
            (twist X L F ((n₃ + D : ℕ) : ℤ)) κ) =
      mulPow X L s F (r + 1) (W ⊓ nonvanishingOpen L s) (n₃ + D) y := by
    rw [map_sub, hdel, hrestrict_actPow, actPow_sub, actPow_mulPow]
    exact sub_sub_cancel _ _
  exact ⟨n₃ + D, _, hfinal⟩

include hU hV hUV in
/-- The second property for `W = U ∪ V`, if both properties hold for `U ∩ V` and the second one
holds for `U` and `V`. -/
theorem restrictPowerSurjective_sup
    (hsU : ∀ q, RestrictPowerSurjective X L s F q U)
    (hsV : ∀ q, RestrictPowerSurjective X L s F q V)
    (hkI : ∀ q, RestrictKernelTorsion X L s F q (U ⊓ V))
    (hsI : ∀ q, RestrictPowerSurjective X L s F q (U ⊓ V))
    (p : ℕ) : RestrictPowerSurjective X L s F p W := by
  cases p with
  | zero =>
    exact restrictPowerSurjective_sup_zero X L s F W U V hU hV hUV (hsU 0) (hsV 0) (hkI 0)
  | succ r =>
    exact restrictPowerSurjective_sup_succ X L s F W U V hU hV hUV r (hsU (r + 1))
      (hsV (r + 1)) (hkI (r + 1)) (hsI r)

end Step

/-! ### Compact opens -/

section Induction

/-- The two properties of the restriction from `A` to `A ∩ X_s`, in all degrees. -/
def RestrictNumerators (A : X.Opens) : Prop :=
  ∀ q, RestrictKernelTorsion X L s F q A ∧ RestrictPowerSurjective X L s F q A

/-- If the two properties hold for `U`, `V` and `U ∩ V`, then they hold for `U ∪ V`. -/
theorem restrictNumerators_sup (U V : X.Opens)
    (hPU : RestrictNumerators X L s F U) (hPV : RestrictNumerators X L s F V)
    (hPI : RestrictNumerators X L s F (U ⊓ V)) : RestrictNumerators X L s F (U ⊔ V) := fun q ↦
  ⟨restrictKernelTorsion_sup X L s F (U ⊔ V) U V le_sup_left le_sup_right rfl
      (fun q ↦ (hPU q).1) (fun q ↦ (hPV q).1) (fun q ↦ (hPI q).1)
      (fun q ↦ (hPU q).2) (fun q ↦ (hPV q).2) q,
    restrictPowerSurjective_sup X L s F (U ⊔ V) U V le_sup_left le_sup_right rfl
      (fun q ↦ (hPU q).2) (fun q ↦ (hPV q).2) (fun q ↦ (hPI q).1) (fun q ↦ (hPI q).2) q⟩

variable [F.IsQuasicoherent]

/-- The two properties hold for affine opens in positive degrees. -/
theorem restrictNumerators_of_isAffineOpen_of_pos (A : X.Opens) (hA : IsAffineOpen A) (q : ℕ)
    (hq : 0 < q) :
    RestrictKernelTorsion X L s F q A ∧ RestrictPowerSurjective X L s F q A :=
  ⟨restrictKernelTorsion_of_isAffineOpen X L s F q A hA hq,
    restrictPowerSurjective_of_isAffineOpen X L s F q A hA hq⟩

/-- The group `H⁰` over the empty open is zero. -/
theorem subsingleton_hgroup_zero_of_le_bot (G : X.Modules) {V : X.Opens} (hV : V ≤ ⊥) :
    Subsingleton (Hgroup X.ringCatSheaf V 0 G : Type u) := by
  refine ⟨fun a b ↦ ?_⟩
  have h1 : toSection X G V a = 0 :=
    DCAG.AlgebraicGeometry.QcqsLocalizedRestriction.eq_zero_of_le_bot G hV _
  have h2 : toSection X G V b = 0 :=
    DCAG.AlgebraicGeometry.QcqsLocalizedRestriction.eq_zero_of_le_bot G hV _
  exact (bijective_toSection X G V).1 (h1.trans h2.symm)

/-- The two properties hold for the empty open. -/
theorem restrictNumerators_bot : RestrictNumerators X L s F ⊥ := by
  intro q
  cases q with
  | zero =>
    refine ⟨?_, ?_⟩
    · intro n ξ _
      have : Subsingleton (gradedPiece X L F 0 ⊥ (n : ℤ)) :=
        subsingleton_hgroup_zero_of_le_bot X (twist X L F (n : ℤ)) le_rfl
      refine ⟨0, ?_⟩
      rw [Subsingleton.elim ξ 0]
      exact map_zero _
    · intro y
      have : Subsingleton
          (Hgroup X.ringCatSheaf (nonvanishingPart X L s ⊥) 0 F : Type u) :=
        subsingleton_hgroup_zero_of_le_bot X F inf_le_left
      refine ⟨0, 0, ?_⟩
      rw [Subsingleton.elim y 0, map_zero, map_zero]
  | succ r =>
    exact restrictNumerators_of_isAffineOpen_of_pos X L s F ⊥ (isAffineOpen_bot X) (r + 1)
      (Nat.succ_pos r)

/-- The two properties hold for affine opens. -/
theorem restrictNumerators_of_isAffineOpen (A : X.Opens) (hA : IsAffineOpen A) :
    RestrictNumerators X L s F A := by
  refine DCAG.AlgebraicGeometry.CompactOpenInduction.of_isAffineOpen_of_locally
    (T := fun U ↦ Nonempty (GeneratorSections X.toRingedSpace L U))
    (P := RestrictNumerators X L s F)
    (fun U V hUV hV ↦ ⟨generatorRestrict L hUV hV.some⟩)
    (restrictNumerators_bot X L s F)
    (fun U hU hTU q ↦ ?_)
    (fun U V _ _ hPU hPV hPI ↦ restrictNumerators_sup X L s F U V hPU hPV hPI)
    A hA ?_
  · cases q with
    | zero =>
      exact ⟨restrictKernelTorsion_zero_of_isCompact X L s F U hU.isCompact,
        restrictPowerSurjective_zero_of_generator X L s F hTU.some hU le_rfl⟩
    | succ r =>
      exact restrictNumerators_of_isAffineOpen_of_pos X L s F U hU (r + 1) (Nat.succ_pos r)
  · intro x hx
    obtain ⟨W₀, hxW₀, g₀, hg₀⟩ := exists_bijective_smul_of_isInvertible L x
    obtain ⟨f, hfW₀, hxf⟩ := hA.exists_basicOpen_le (V := W₀) ⟨x, hxW₀⟩ hx
    exact ⟨f, hxf, ⟨generatorRestrict L hfW₀
      (⟨g₀, hg₀⟩ : GeneratorSections X.toRingedSpace L W₀)⟩⟩

/-- The two properties hold for the compact opens of a quasi-separated scheme. -/
@[stacks 09MR "the kernel and the image of the restriction"]
theorem restrictNumerators_of_isCompact [QuasiSeparatedSpace X]
    (S : X.Opens) (hS : IsCompact (S : Set X)) : RestrictNumerators X L s F S :=
  DCAG.AlgebraicGeometry.CompactOpenInduction.of_isCompact
    (P := RestrictNumerators X L s F)
    (fun A hA ↦ restrictNumerators_of_isAffineOpen X L s F A hA)
    (fun A B _ _ hPA hPB hPI ↦ restrictNumerators_sup X L s F A B hPA hPB hPI) S hS

end Induction

end DCAG.Cohomology.TwistedLocalizationMap
