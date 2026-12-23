/-
Copyright (c) 2026 Formalization of Lank--Pauwels.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import FourierMukai.WeakApproximability.AlgebraicSpace.Basic
import FourierMukai.AlgebraicSpace.Affine.WeakApprox
import FourierMukai.Tags.Attribute

/-!
# Preparations for Corollary 1.2 of [LP26] over algebraic spaces

Corollary 1.2 (`cor:weak_approx_spaces`) is proved in
`FourierMukai/WeakApproximability/AlgebraicSpace/StandardWA.lean`.  This file has what its affine
base case needs.

## Main definitions

* `toDqcSupported`: `D_{qc,T}(X)` is equivalent to the full subcategory `DqcSupported X T` of
  `D(𝒪_X)`, by a triangulated functor.

## Main results

* `UniverseDescent.satisfiesPaperWA_of_max`: in a locally `w`-small triangulated category with
  `Type w`-indexed direct sums, weak approximability for direct sums indexed by a larger universe
  implies it for `Type w`-indexed ones (only `w`-many summands of an existing direct sum are
  nonzero, `UniverseDescent.small_nonzero`).  Its parts take the affine base case, stated with
  direct sums indexed by the Hom universe `Type (u + 1)` of `D(𝒪_X)`, to the coproduct universe `u`
  of Definition 5.3 and Proposition 5.8.
* `exists_fg_eq_zeroLocusPoints`: the closed subsets of `|Spec R|` with quasi-compact complement
  are the `V(I)` with `I` finitely generated.
* `isOpenImmersion_of_isIso'`: an isomorphism of algebraic spaces is an open immersion
  (AxiomMath's `isOpenImmersion_of_isIso`, outside the import list, reproduced).
* `exists_site_intObject_isAffine_nonempty`: some big fppf site contains `Spec ℤ`
  (`AlgebraicGeometry.BigFppfSite.exists_contains`), the witness of the non-vacuity statements.

## References

* [LP26] P. Lank, B. Pauwels, *Gluing weak approximability along recollements*.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open AlgebraicGeometry AlgebraicGeometry.Space RelativeWeakApprox

namespace RelativeFM.Spaces.LP26

universe w v v' u

namespace UniverseDescent

section

variable {C : Type u} [Category.{v} C] [Preadditive C]

/-- In a locally `w`-small preadditive category, the members of a family with a direct sum
that are not zero form a `w`-small set. -/
theorem small_nonzero [LocallySmall.{w} C] {J : Type v'} (f : J → C) [HasCoproduct f] :
    Small.{w} {j : J // ¬ IsZero (f j)} := by
  classical
  refine small_of_injective
    (f := fun j : {j : J // ¬ IsZero (f j)} => Sigma.π f j.1 ≫ Sigma.ι f j.1) ?_
  rintro ⟨j, hj⟩ ⟨k, hk⟩ h
  by_contra hne
  have hjk : j ≠ k := fun e => hne (Subtype.ext e)
  have h2 := congrArg (Sigma.ι f j ≫ ·) h
  have hself : Sigma.ι f j ≫ Sigma.π f j = 𝟙 _ := by simp
  simp only [reassoc_of% hself, Sigma.ι_π_of_ne_assoc _ hjk, zero_comp] at h2
  apply hj
  rw [IsZero.iff_id_eq_zero, ← hself, h2, zero_comp]

/-- A direct sum indexed by any type is the direct sum of its nonzero members. -/
noncomputable def sigmaNonzeroIso {J : Type v'} (f : J → C) [HasCoproduct f]
    [HasCoproduct (fun j : {j : J // ¬ IsZero (f j)} => f j.1)] :
    (∐ fun j : {j : J // ¬ IsZero (f j)} => f j.1) ≅ ∐ f := by
  classical
  exact
  { hom := Sigma.desc fun j => Sigma.ι f j.1
    inv := Sigma.desc fun j => if h : IsZero (f j) then 0 else
      Sigma.ι (fun j : {j : J // ¬ IsZero (f j)} => f j.1) ⟨j, h⟩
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
    let f : J → C := fun j => h.diag.obj ⟨j⟩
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
    exact Q.prop_colimit _ fun j => h.prop_diag_obj _

/-- **Compactness descends to a smaller coproduct universe**: an object compact against
`Type (max w v')`-indexed direct sums is compact against `Type w`-indexed ones (reindex a
`Type w`-indexed family along `ULift`). -/
theorem isCompactAb_of_max {K : C} (hK : SumUniverse.IsCompactAb.{max w v'} K) :
    SumUniverse.IsCompactAb.{w} K := by
  classical
  constructor
  intro I _ E _
  let E' : ULift.{v'} I → C := fun i => E i.down
  let c' : Cofan E' := Cofan.mk (∐ E) fun i => Sigma.ι E i.down
  have hc' : IsColimit c' := Cofan.IsColimit.mk c' (fun s => Sigma.desc fun i => s.inj ⟨i⟩)
    (fun s ⟨i⟩ => Sigma.ι_comp_desc (fun i => s.inj ⟨i⟩) i)
    (fun s m hm => Sigma.hom_ext (f := E) m _ fun i => by
      rw [Sigma.ι_comp_desc]
      exact hm ⟨i⟩)
  have hb := SumUniverse.bijective_sumMap_of_isColimit hK hc'
  let φ : (DirectSum I fun i => (K ⟶ E i)) →+ (DirectSum (ULift.{v'} I) fun i => (K ⟶ E' i)) :=
    DirectSum.toAddMonoid fun i => DirectSum.of (fun i : ULift.{v'} I => (K ⟶ E' i)) ⟨i⟩
  let ψ : (DirectSum (ULift.{v'} I) fun i => (K ⟶ E' i)) →+ (DirectSum I fun i => (K ⟶ E i)) :=
    DirectSum.toAddMonoid fun i => DirectSum.of (fun i : I => (K ⟶ E i)) i.down
  have hψφ : ψ.comp φ = AddMonoidHom.id _ := by
    apply DirectSum.addHom_ext
    intro i y
    simp [φ, ψ]
  have hφψ : φ.comp ψ = AddMonoidHom.id _ := by
    apply DirectSum.addHom_ext
    intro i y
    simp [φ, ψ]
  let α : (DirectSum I fun i => (K ⟶ E i)) ≃+ (DirectSum (ULift.{v'} I) fun i => (K ⟶ E' i)) :=
    AddMonoidHom.toAddEquiv φ ψ hψφ hφψ
  refine SumUniverse.bijective_of_comm (SumUniverse.sumMap K c') _ α (AddEquiv.refl _)
    (fun x => ?_) hb
  induction x using DirectSum.induction_on with
  | zero => simp only [map_zero]
  | of i g =>
    simp [α, φ, c', SumUniverse.sumMap]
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
    SumUniverse.Coprod.{v'} P ≤ SumUniverse.Coprod.{w} P := by
  have : ∀ J : Type v', (SumUniverse.Coprod.{w} P).IsClosedUnderColimitsOfShape (Discrete J) :=
    fun J => isClosedUnderColimitsOfShape_discrete.{w} _ J
  exact SumUniverse.Coprod.le SumUniverse.Coprod.le_coprod

/-- The envelopes descend likewise. -/
theorem envelope_le [LocallySmall.{w} C] [HasCoproducts.{w} C] (H : C) (a b : ℤ) :
    SumUniverse.envelope.{v'} H a b ≤ SumUniverse.envelope.{w} H a b :=
  ObjectProperty.monotone_retractClosure (coprod_le.{w} _)

/-- **Weak approximability descends to a smaller coproduct universe**: in a locally `w`-small
category with `Type w`-indexed direct sums, weak approximability for `Type (max w v')`-indexed
direct sums (LP26 Definition 2.1) implies it for `Type w`-indexed ones, with the same
generator, `t`-structure and bound. -/
theorem satisfiesPaperWA_of_max [LocallySmall.{w} C] [HasCoproducts.{w} C]
    (h : SumUniverse.SatisfiesPaperWA.{max w v'} C) : SumUniverse.SatisfiesPaperWA.{w} C := by
  obtain ⟨W⟩ := h
  exact ⟨{
    G := W.G
    t := W.t
    A := W.A
    A_pos := W.A_pos
    G_compact := isCompactAb_of_max W.G_compact
    G_paperGenerates := W.G_paperGenerates
    G_mem_le := W.G_mem_le
    hom_vanishing := W.hom_vanishing
    exists_triangle := fun F hF => by
      obtain ⟨E, D, f, g, k, hT, hE, hD⟩ := W.exists_triangle F hF
      exact ⟨E, D, f, g, k, hT, envelope_le.{w} _ _ _ _ hE, hD⟩ }⟩

end

end UniverseDescent

attribute [-instance] Stacks.Cohomology.SiteModules.moduleSheavesAbelian
  Stacks.Cohomology.SiteModules.moduleSheavesGrothendieck

attribute [local instance] HasDerivedCategory.standard
  AlgebraicGeometry.Space.smallEtaleRingedSite_hasSheafify
  AlgebraicGeometry.Space.smallEtaleRingedSite_wEqualsLocallyBijective

attribute [local instance] pointTopology

open Supported

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

/-! ### The affine base case -/

section Affine

/-- The inclusion `D_{qc,T}(X) ⥤ D(𝒪_X)`, with target spelled `D B S hS X` (the repository's
spelling, `FourierMukai/AlgebraicSpace/Categories.lean`, of AxiomMath's `DerivedCategory (Modules
…)`). -/
abbrev ιZD (X : AlgebraicSpaces B S hS) (T : Set (points B S hS X.1)) :
    DqcZ X T ⥤ D B S hS X :=
  ιZ X T

/-- `D_{qc,T}(X)` is equivalent to the full subcategory of `D(𝒪_X)` on `Spaces.DqcSupported X T`
(the same objects, `dqcSupported_iff_exists`), by a triangulated functor. -/
def toDqcSupported (X : AlgebraicSpaces B S hS) (T : Set (points B S hS X.1)) :
    DqcZ X T ⥤ (DqcSupported X T).FullSubcategory :=
  (DqcSupported X T).lift (ιZD X T) fun E => ⟨E.obj.property, E.property⟩

section

variable (X : AlgebraicSpaces B S hS) [(QcohDerived B S hS X).IsTriangulated]
    (T : Set (points B S hS X.1))
    [ObjectProperty.IsTriangulated (CohomologySupportedOn B S hS X.1 X.2 T)]
    [(DqcSupported X T).IsTriangulated]

/-- `ιZD` commutes with shifts (that of the composite of the two inclusions). -/
instance : (ιZD X T).CommShift ℤ :=
  (inferInstance : ((quasicoherentDerivedSupportedOn X T).ι ⋙ (QcohDerived B S hS X).ι).CommShift ℤ)

/-- `ιZD` is triangulated (the composite of the two inclusions is). -/
instance : (ιZD X T).IsTriangulated :=
  (inferInstance : ((quasicoherentDerivedSupportedOn X T).ι ⋙
    (QcohDerived B S hS X).ι).IsTriangulated)

/-- `toDqcSupported` commutes with shifts (Mathlib's `ObjectProperty.commShiftLift`). -/
instance : (toDqcSupported X T).CommShift ℤ := ObjectProperty.commShiftLift _ _ _

/-- `toDqcSupported` is triangulated (Mathlib's `ObjectProperty.isTriangulated_lift`). -/
instance : (toDqcSupported X T).IsTriangulated := ObjectProperty.isTriangulated_lift _ _ _

/-- `toDqcSupported` is an equivalence: fully faithful (as `ιZ` is) and essentially surjective
(same objects). -/
instance : (toDqcSupported X T).IsEquivalence := by
  have : (ιZD X T).Full := (inferInstance : (ιZ X T).Full)
  have : (ιZD X T).Faithful := (inferInstance : (ιZ X T).Faithful)
  have : (toDqcSupported X T).Full := ObjectProperty.instFullFullSubcategoryLift _ _ _
  have : (toDqcSupported X T).Faithful := ObjectProperty.instFaithfulFullSubcategoryLift _ _ _
  have : (toDqcSupported X T).EssSurj :=
    ⟨fun E => ⟨⟨⟨E.obj, E.property.1⟩, E.property.2⟩, ⟨Iso.refl _⟩⟩⟩
  exact { }

end

end Affine

section AffineBase

open _root_.RelativeFM.Spaces.Affine in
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
    exact ⟨fun hp => ⟨p, hp, rfl⟩, fun ⟨q, hq, hqp⟩ => h.injective hqp ▸ hq⟩
  simp only [Set.mem_compl_iff] at hp
  exact not_iff_not.1 hp

end AffineBase

/-! ### Isomorphisms are open immersions -/

section Iso

/-- **An isomorphism of algebraic spaces is an open immersion.**  AxiomMath's two-line proof of
`AlgebraicGeometry.Space.isOpenImmersion_of_isIso` (`Spaces/QuasiSeparatedCriteria.lean`, outside
the import list), reproduced. -/
theorem isOpenImmersion_of_isIso' {F G : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (f : F ⟶ G)
    [IsIso f] : IsOpenImmersion B S hS f := by
  refine MorphismProperty.relative.of_exists (fun a g ↦ ⟨a, g ≫ inv f, 𝟙 a, ?_, ?_⟩)
  · exact IsPullback.of_vert_isIso ⟨by simp⟩
  · change AlgebraicGeometry.IsOpenImmersion ((BigFppfOver.toScheme B S hS).map (𝟙 a))
    rw [CategoryTheory.Functor.map_id]
    infer_instance

end Iso

/-! ### Non-vacuity -/

section NonVacuity

/-- **A site with a non-empty affine object**: some big fppf site contains `Spec ℤ`
(`AlgebraicGeometry.BigFppfSite.exists_contains`), and over it the object `Spec ℤ`
(`Affine.intObject`) has affine, non-empty underlying scheme. -/
theorem exists_site_intObject_isAffine_nonempty :
    ∃ (B : BigFppfSite.{0}) (hS : B.Contains (Spec (.of ℤ))),
      IsAffine ((BigFppfOver.toScheme B _ hS).obj (Affine.intObject B hS)) ∧
      Nonempty ((BigFppfOver.toScheme B _ hS).obj (Affine.intObject B hS)) := by
  obtain ⟨B, hS⟩ := AlgebraicGeometry.BigFppfSite.exists_contains (Spec (.of ℤ))
  exact ⟨B, hS, inferInstance, inferInstanceAs (Nonempty (Spec (.of ℤ)))⟩

end NonVacuity

end RelativeFM.Spaces.LP26
