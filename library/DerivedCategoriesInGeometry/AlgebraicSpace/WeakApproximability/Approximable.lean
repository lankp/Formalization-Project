/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Affine.SupportedComparison
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.DerivedCategory.Basic
public import DerivedCategoriesInGeometry.AlgebraicSpace.WeakApproximability.Basic
public import Preliminaries.Tags.Attribute
public import TriangulatedCategories.WeakApproximability.Characterizations

/-!
# Preparations for Corollary 1.2 of [LP26] over algebraic spaces

Corollary 1.2 (`cor:weak_approx_spaces`) is proved in
`library/DerivedCategoriesInGeometry/AlgebraicSpace/WeakApproximability/StandardWA.lean`.  This file
has what its affine
base case needs.

## Main definitions

* `toDqcSupported`: `D_{qc,T}(X)` is equivalent to the full subcategory `DqcSupported X T` of
  `D(𝒪_X)`, by a triangulated functor.

## Main results

* `WeakApproximability.isCompactAb_of_max`, `WeakApproximability.envelope_le`: in a locally
  `w`-small triangulated category with `Type w`-indexed direct sums, compactness for direct sums
  indexed by a larger universe implies it for `Type w`-indexed ones, and the envelope for the
  larger universe is contained in the one for `Type w` (only `w`-many summands of an existing direct
  sum are nonzero, `WeakApproximability.small_nonzero`).  They take the affine base case, stated
  with direct sums indexed by the Hom universe `Type (u + 1)` of `D(𝒪_X)`, to the coproduct universe
  `u` of Definition 5.3 and Proposition 5.8.
* `exists_fg_eq_zeroLocusPoints`: the closed subsets of `|Spec R|` with quasi-compact complement
  are the `V(I)` with `I` finitely generated.
* `exists_bigFppfSite_isAffine_nonempty_terminalObj`: some big fppf site contains `Spec ℤ`
  (`AlgebraicGeometry.BigFppfSite.exists_contains`), the witness of the non-vacuity statements.

## References

* [LP26] P. Lank, B. Pauwels, *Gluing weak approximability along recollements*.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open AlgebraicGeometry AlgebraicGeometry.Space

namespace DCAG.WeakApproximability

universe w v v' u

section UniverseDescent

section

variable {C : Type u} [Category.{v} C] [Preadditive C]

/-- In a locally `w`-small preadditive category, the members of a family with a direct sum
that are not zero form a `w`-small set. -/
theorem small_nonzero [LocallySmall.{w} C] {J : Type v'} (f : J → C) [HasCoproduct f] :
    Small.{w} {j : J // ¬ IsZero (f j)} := by
  classical
  refine small_of_injective
    (f := fun j : {j : J // ¬ IsZero (f j)} ↦ Sigma.π f j.1 ≫ Sigma.ι f j.1) ?_
  rintro ⟨j, hj⟩ ⟨k, hk⟩ h
  by_contra hne
  have hjk : j ≠ k := fun e ↦ hne (Subtype.ext e)
  have h2 := congrArg (Sigma.ι f j ≫ ·) h
  have hself : Sigma.ι f j ≫ Sigma.π f j = 𝟙 _ := by simp
  simp only [reassoc_of% hself, Sigma.ι_π_of_ne_assoc _ hjk, zero_comp] at h2
  apply hj
  rw [IsZero.iff_id_eq_zero, ← hself, h2, zero_comp]

/-- A direct sum indexed by any type is the direct sum of its nonzero members. -/
noncomputable def sigmaNonzeroIso {J : Type v'} (f : J → C) [HasCoproduct f]
    [HasCoproduct (fun j : {j : J // ¬ IsZero (f j)} ↦ f j.1)] :
    (∐ fun j : {j : J // ¬ IsZero (f j)} ↦ f j.1) ≅ ∐ f := by
  classical
  exact
  { hom := Sigma.desc fun j ↦ Sigma.ι f j.1
    inv := Sigma.desc fun j ↦ if h : IsZero (f j) then 0 else
      Sigma.ι (fun j : {j : J // ¬ IsZero (f j)} ↦ f j.1) ⟨j, h⟩
    hom_inv_id := by
      ext ⟨j, hj⟩
      simp [hj]
    inv_hom_id := by
      ext j
      by_cases hj : IsZero (f j)
      · simp only [Sigma.ι_comp_desc_assoc, hj, dite_true, zero_comp, Category.comp_id]
        exact (hj.eq_of_src _ _)
      · simp [hj] }

/-- **Closure under all existing direct sums.**  In a locally `w`-small preadditive category
with `Type w`-indexed direct sums, an isomorphism-closed property closed under
`Type w`-indexed direct sums is closed under every existing direct sum, whatever its index
universe: only `w`-many members are nonzero (`small_nonzero`). -/
theorem isClosedUnderColimitsOfShape_discrete [LocallySmall.{w} C] [HasCoproducts.{w} C]
    (Q : ObjectProperty C) [Q.IsClosedUnderIsomorphisms]
    [∀ J : Type w, Q.IsClosedUnderColimitsOfShape (Discrete J)] (J : Type v') :
    Q.IsClosedUnderColimitsOfShape (Discrete J) where
  colimitsOfShape_le := by
    rintro X ⟨h⟩
    let f : J → C := fun j ↦ h.diag.obj ⟨j⟩
    have : HasColimit h.diag := ⟨⟨⟨_, h.isColimit⟩⟩⟩
    have : HasCoproduct f := hasColimit_of_iso (Discrete.natIsoFunctor (F := h.diag)).symm
    let e : X ≅ ∐ f := h.isColimit.coconePointUniqueUpToIso (colimit.isColimit h.diag) ≪≫
      HasColimit.isoOfNatIso (Discrete.natIsoFunctor (F := h.diag))
    refine Q.prop_of_iso e.symm ?_
    let J' := {j : J // ¬ IsZero (f j)}
    have := small_nonzero.{w} f
    let eq : Discrete (Shrink.{w} J') ≌ Discrete J' := Discrete.equivalence (equivShrink J').symm
    have : HasColimitsOfShape (Discrete J') C := hasColimitsOfShape_of_equivalence eq
    have : Q.IsClosedUnderColimitsOfShape (Discrete J') :=
      ObjectProperty.IsClosedUnderColimitsOfShape.of_equivalence eq
    refine Q.prop_of_iso (sigmaNonzeroIso f) ?_
    exact Q.prop_colimit _ fun j ↦ h.prop_diag_obj _

/-- **Compactness descends to a smaller coproduct universe**: an object compact against
`Type (max w v')`-indexed direct sums is compact against `Type w`-indexed ones (reindex a
`Type w`-indexed family along `ULift`). -/
theorem isCompactAb_of_max {K : C} (hK : IsCompactAb.{max w v'} K) :
    IsCompactAb.{w} K := by
  classical
  constructor
  intro I _ E _
  let E' : ULift.{v'} I → C := fun i ↦ E i.down
  let c' : Cofan E' := Cofan.mk (∐ E) fun i ↦ Sigma.ι E i.down
  have hc' : IsColimit c' := Cofan.IsColimit.mk c' (fun s ↦ Sigma.desc fun i ↦ s.inj ⟨i⟩)
    (fun s ⟨i⟩ ↦ Sigma.ι_comp_desc (fun i ↦ s.inj ⟨i⟩) i)
    (fun s m hm ↦ Sigma.hom_ext (f := E) m _ fun i ↦ by
      rw [Sigma.ι_comp_desc]
      exact hm ⟨i⟩)
  have hb := bijective_sumMap_of_isColimit hK hc'
  let α : (DirectSum I fun i ↦ (K ⟶ E i)) ≃+ (DirectSum (ULift.{v'} I) fun i ↦ (K ⟶ E' i)) :=
    DirectSum.equivCongrLeft Equiv.ulift.symm
  refine bijective_of_comm (sumMap K c') _ α (AddEquiv.refl _)
    (fun x ↦ ?_) hb
  induction x using DirectSum.induction_on with
  | zero => simp only [map_zero]
  | of i g =>
    have hα : α (DirectSum.of (fun i ↦ (K ⟶ E i)) i g) =
        DirectSum.of (fun i ↦ (K ⟶ E' i)) ⟨i⟩ g :=
      DirectSum.equivCongrLeft_of (β := fun i ↦ (K ⟶ E i)) Equiv.ulift.symm ⟨i⟩ g
    simp [hα, c', sumMap]
  | add x y hx hy =>
    simp only [map_add] at hx hy ⊢
    rw [hx, hy]

end

section

variable {C : Type u} [Category.{v} C] [HasZeroObject C] [HasShift C ℤ]
  [Preadditive C] [∀ (n : ℤ), (shiftFunctor C n).Additive] [Pretriangulated C]

/-- **The coproduct closure descends**: in a locally `w`-small category with `Type w`-indexed
direct sums, `Coprod.{v'} P ≤ Coprod.{w} P` for every index universe `v'`. -/
theorem coprod_le [LocallySmall.{w} C] [HasCoproducts.{w} C] (P : ObjectProperty C) :
    Coprod.{v'} P ≤ Coprod.{w} P := by
  have : ∀ J : Type v', (Coprod.{w} P).IsClosedUnderColimitsOfShape (Discrete J) :=
    fun J ↦ isClosedUnderColimitsOfShape_discrete.{w} _ J
  exact Coprod.le Coprod.le_coprod

/-- The envelopes descend likewise. -/
theorem envelope_le [LocallySmall.{w} C] [HasCoproducts.{w} C] (H : C) (a b : ℤ) :
    envelope.{v'} H a b ≤ envelope.{w} H a b := by
  rw [envelope_eq_retractClosure, envelope_eq_retractClosure]
  exact ObjectProperty.monotone_retractClosure (coprod_le.{w} _)

end

end UniverseDescent

attribute [local instance] HasDerivedCategory.standard
  AlgebraicGeometry.Space.smallEtaleRingedSite_hasSheafify
  AlgebraicGeometry.Space.smallEtaleRingedSite_wEqualsLocallyBijective

attribute [local instance] pointTopology

open DCAG.AlgebraicSpace

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

/-! ### The affine base case -/

section Affine

/-- `D_{qc,T}(X)` is equivalent to the full subcategory of `D(𝒪_X)` on
`AlgebraicSpace.DqcSupported X T` (the same objects, `dqcSupported_iff_exists`), by a triangulated
functor. -/
def toDqcSupported (X : AlgebraicSpaces B S hS) (T : Set (points B S hS X.1)) :
    DqcZ X T ⥤ (DqcSupported X T).FullSubcategory :=
  (DqcSupported X T).lift (ιZ X T) fun E ↦ dqcSupported_iff.2 ⟨E.obj.property, E.property⟩

/-- The functor `toDqcSupported` keeps the complex of an object. -/
theorem toDqcSupported_obj_obj (X : AlgebraicSpaces B S hS) (T : Set (points B S hS X.1))
    (E : DqcZ X T) : ((toDqcSupported X T).obj E).obj = E.obj.obj :=
  rfl

/-- On morphisms the functor `toDqcSupported` is the inclusion in `D(𝒪_X)`. -/
theorem toDqcSupported_map_hom (X : AlgebraicSpaces B S hS) (T : Set (points B S hS X.1))
    {E F : DqcZ X T} (φ : E ⟶ F) : ((toDqcSupported X T).map φ).hom = (ιZ X T).map φ :=
  rfl

section

variable (X : AlgebraicSpaces B S hS)
    (T : Set (points B S hS X.1))

/-- `toDqcSupported` commutes with shifts (Mathlib's `ObjectProperty.commShiftLift`). -/
instance : (toDqcSupported X T).CommShift ℤ := ObjectProperty.commShiftLift _ _ _

/-- `toDqcSupported` is triangulated (Mathlib's `ObjectProperty.isTriangulated_lift`). -/
instance : (toDqcSupported X T).IsTriangulated := ObjectProperty.isTriangulated_lift _ _ _

/-- `toDqcSupported` is additive, because `ιZ` is. -/
instance : (toDqcSupported X T).Additive := ⟨by
  intros
  ext
  exact (ιZ X T).map_add⟩

/-- `toDqcSupported` is an equivalence: fully faithful (as `ιZ` is) and essentially surjective
(same objects). -/
instance : (toDqcSupported X T).IsEquivalence := by
  have : (toDqcSupported X T).Full := ObjectProperty.instFullFullSubcategoryLift _ _ _
  have : (toDqcSupported X T).Faithful := ObjectProperty.instFaithfulFullSubcategoryLift _ _ _
  have : (toDqcSupported X T).EssSurj :=
    ⟨fun E ↦ have hE := dqcSupported_iff.1 E.property
      ⟨⟨⟨E.obj, hE.1⟩, hE.2⟩, ⟨Iso.refl _⟩⟩⟩
  exact { }

end

end Affine

section AffineBase

open DCAG.AlgebraicSpace.Affine in
/-- **Closed subsets of `|Spec R|` with quasi-compact complement are the `V(I)`, `I` finitely
generated** (Mathlib's `PrimeSpectrum.isCompact_isOpen_iff_ideal`, along the homeomorphism
`|h_U| ≃ₜ X_U ≃ₜ Spec R`, AxiomMath's `schemePointsHomeomorph`, Stacks 03BX). -/
theorem exists_fg_eq_zeroLocusPoints (U : BigFppfOver B S hS)
    [IsAffine ((BigFppfOver.toScheme B S hS).obj U)] (T : Set (points B S hS (yoneda.obj U)))
    (hT : IsClosed T) (hTc : _root_.IsCompact Tᶜ) :
    ∃ I : Ideal Γ((BigFppfOver.toScheme B S hS).obj U, ⊤), I.FG ∧ T = zeroLocusPoints U I := by
  let h := (schemePointsHomeomorph B S hS U).trans
    (Scheme.homeoOfIso ((BigFppfOver.toScheme B S hS).obj U).isoSpec)
  obtain ⟨I, hI, e⟩ := PrimeSpectrum.isCompact_isOpen_iff_ideal.1
    ⟨hTc.image h.continuous, h.isOpenMap _ hT.isOpen_compl⟩
  refine ⟨I, hI, ?_⟩
  ext p
  have hp : p ∈ Tᶜ ↔ h p ∈ (PrimeSpectrum.zeroLocus (I : Set _))ᶜ := by
    rw [e]
    exact ⟨fun hp ↦ ⟨p, hp, rfl⟩, fun ⟨q, hq, hqp⟩ ↦ h.injective hqp ▸ hq⟩
  simp only [Set.mem_compl_iff] at hp
  rw [mem_zeroLocusPoints_iff]
  exact not_iff_not.1 hp

end AffineBase

/-! ### Non-vacuity -/

section NonVacuity

/-- **A site with a non-empty affine object**: some big fppf site contains `Spec ℤ`
(`AlgebraicGeometry.BigFppfSite.exists_contains`), and over it the object `Spec ℤ`
(`baseObject`) has affine, non-empty underlying scheme. -/
theorem exists_bigFppfSite_isAffine_nonempty_terminalObj :
    ∃ (B : BigFppfSite.{0}) (hS : B.Contains (Spec (.of ℤ))),
      IsAffine ((BigFppfOver.toScheme B _ hS).obj (baseObject B _ hS)) ∧
      Nonempty ((BigFppfOver.toScheme B _ hS).obj (baseObject B _ hS)) := by
  obtain ⟨B, hS⟩ := AlgebraicGeometry.BigFppfSite.exists_contains (Spec (.of ℤ))
  exact ⟨B, hS, inferInstance, inferInstanceAs (Nonempty (Spec (.of ℤ)))⟩

end NonVacuity

end DCAG.WeakApproximability
