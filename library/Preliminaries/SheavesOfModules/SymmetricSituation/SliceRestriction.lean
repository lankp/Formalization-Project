/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/SymmetricSituation/SliceRestriction.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Quasicoherent
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.TensorExteriorSymmetricConstruction

/-!
# Restriction of symmetric powers to an object of the site

## Main definitions

* `DCAG.SliceAlgebra.sheafificationRestrictionIso`: restriction along a continuous and cocontinuous
  functor commutes with sheafification of modules.
* `DCAG.SliceAlgebra.symmetricPieceOverIso`: the symmetric powers of a sheaf of modules commute with
  restriction to `Y`.

## Main results

* `DCAG.SliceAlgebra.isQuasicoherent_piece_of_presentations`: the symmetric powers of `F` are
  quasi-coherent if those of its restrictions to a covering have presentations.

## References

* [Stacks Project, Tag 01CI](https://stacks.math.columbia.edu/tag/01CI)
* [Stacks Project, Tag 01CK](https://stacks.math.columbia.edu/tag/01CK)
-/

@[expose] public section

open CategoryTheory Category Opposite PresheafOfModules CategoryTheory.Sheaf

universe v v₁ v₂ u₁ u₂ t w a

namespace DCAG.SliceAlgebra

/-! ### Restriction and sheafification -/

section Sheafification

variable {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]
  (J : GrothendieckTopology C) (K : GrothendieckTopology D) (H : C ⥤ D)
  [H.IsContinuous J K] [H.IsCocontinuous J K]
  {R₀ : Dᵒᵖ ⥤ RingCat.{t}} (R : Sheaf K RingCat.{t})

/-- The restriction of a sheaf of rings along a functor of sites. -/
abbrev restrictedRing : Sheaf J RingCat.{t} :=
  (H.sheafPushforwardContinuous RingCat.{t} J K).obj R

variable {R} (α : R₀ ⟶ R.obj)

/-- The restriction of a morphism from a presheaf of rings to a sheaf of rings. -/
abbrev restrictedRingMap : (H.op ⋙ R₀) ⟶ (restrictedRing J K H R).obj :=
  Functor.whiskerLeft H.op α

variable [Presheaf.IsLocallyInjective K α] [Presheaf.IsLocallySurjective K α]

omit [H.IsContinuous J K] [Presheaf.IsLocallySurjective K α] in
/-- The restriction of a locally injective morphism of presheaves of rings along a cocontinuous
functor of sites is locally injective. -/
instance isLocallyInjective_restrictedRingMap :
    Presheaf.IsLocallyInjective J (restrictedRingMap J K H α) :=
  Presheaf.isLocallyInjective_whisker J K H α

omit [H.IsContinuous J K] [Presheaf.IsLocallyInjective K α] in
/-- The restriction of a locally surjective morphism of presheaves of rings along a cocontinuous
functor of sites is locally surjective. -/
instance isLocallySurjective_restrictedRingMap :
    Presheaf.IsLocallySurjective J (restrictedRingMap J K H α) :=
  Presheaf.isLocallySurjective_whisker J K H α

variable [K.WEqualsLocallyBijective AddCommGrpCat.{v}] [HasWeakSheafify K AddCommGrpCat.{v}]
  [J.WEqualsLocallyBijective AddCommGrpCat.{v}] [HasWeakSheafify J AddCommGrpCat.{v}]

/-- The morphism from the sheafification of the restriction of `Q` to the restriction of its
sheafification. -/
noncomputable def sheafificationRestrictionComparison (Q : PresheafOfModules.{v} R₀) :
    (PresheafOfModules.sheafification (restrictedRingMap J K H α)).obj
        ((PresheafOfModules.pushforward₀ H R₀).obj Q) ⟶
      (SheafOfModules.pushforward (𝟙 (restrictedRing J K H R))).obj
        ((PresheafOfModules.sheafification α).obj Q) :=
  (PresheafOfModules.sheafificationHomEquiv (restrictedRingMap J K H α)).symm
    ((PresheafOfModules.pushforward₀ H R₀).map
      ((PresheafOfModules.sheafificationAdjunction α).unit.app Q))

omit [J.WEqualsLocallyBijective AddCommGrpCat.{v}] in
/-- The morphism from the sheafification of `P` that a local isomorphism `P ⟶ F` gives is an
isomorphism. -/
private theorem isIso_homEquiv_symm_of_W {P : Cᵒᵖ ⥤ AddCommGrpCat.{v}}
    {F : Sheaf J AddCommGrpCat.{v}} (f : P ⟶ (sheafToPresheaf J AddCommGrpCat.{v}).obj F)
    (h : J.W f) :
    IsIso (((sheafificationAdjunction J AddCommGrpCat.{v}).homEquiv P F).symm f) := by
  refine (J.W_sheafToPresheaf_map_iff_isIso _).mp ?_
  have hfac : CategoryTheory.toSheafify J P ≫ (sheafToPresheaf J AddCommGrpCat.{v}).map
      (((CategoryTheory.sheafificationAdjunction J AddCommGrpCat.{v}).homEquiv P F).symm f) = f :=
    CategoryTheory.toSheafify_sheafifyLift J _ _
  rw [← hfac] at h
  exact J.W.of_precomp (W' := J.W) _ _ (J.W_toSheafify _) h

/-- The morphism `sheafificationRestrictionComparison` is an isomorphism for a continuous and
cocontinuous functor. -/
instance isIso_sheafificationRestrictionComparison (Q : PresheafOfModules.{v} R₀) :
    IsIso (sheafificationRestrictionComparison J K H α Q) := by
  have : Presheaf.IsLocallyInjective K (CategoryTheory.toSheafify K Q.presheaf) :=
    (K.W_toSheafify Q.presheaf).isLocallyInjective
  have : Presheaf.IsLocallySurjective K (CategoryTheory.toSheafify K Q.presheaf) :=
    (K.W_toSheafify Q.presheaf).isLocallySurjective
  have : Presheaf.IsLocallyInjective J
      (Functor.whiskerLeft H.op (CategoryTheory.toSheafify K Q.presheaf)) :=
    Presheaf.isLocallyInjective_whisker J K H _
  have : Presheaf.IsLocallySurjective J
      (Functor.whiskerLeft H.op (CategoryTheory.toSheafify K Q.presheaf)) :=
    Presheaf.isLocallySurjective_whisker J K H _
  have hiso : IsIso ((SheafOfModules.toSheaf (restrictedRing J K H R)).map
      (sheafificationRestrictionComparison J K H α Q)) := by
    have e : (SheafOfModules.toSheaf (restrictedRing J K H R)).map
        (sheafificationRestrictionComparison J K H α Q) =
        ((CategoryTheory.sheafificationAdjunction J AddCommGrpCat.{v}).homEquiv
            ((PresheafOfModules.pushforward₀ H R₀).obj Q).presheaf
            ((SheafOfModules.toSheaf (restrictedRing J K H R)).obj
              ((SheafOfModules.pushforward (𝟙 (restrictedRing J K H R))).obj
                ((PresheafOfModules.sheafification α).obj Q)))).symm
          (Functor.whiskerLeft H.op (CategoryTheory.toSheafify K Q.presheaf)) :=
      PresheafOfModules.toSheaf_map_sheafificationHomEquiv_symm _ _
    rw [e]
    exact isIso_homEquiv_symm_of_W J _ ((J.W_iff_isLocallyBijective
      (Functor.whiskerLeft H.op (CategoryTheory.toSheafify K Q.presheaf))).mpr
        ⟨inferInstance, inferInstance⟩)
  exact isIso_of_reflects_iso _ (SheafOfModules.toSheaf (restrictedRing J K H R))

/-- Restriction along a continuous and cocontinuous functor commutes with sheafification of modules.
-/
noncomputable def sheafificationRestrictionIso (Q : PresheafOfModules.{v} R₀) :
    (PresheafOfModules.sheafification (restrictedRingMap J K H α)).obj
        ((PresheafOfModules.pushforward₀ H R₀).obj Q) ≅
      (SheafOfModules.pushforward (𝟙 (restrictedRing J K H R))).obj
        ((PresheafOfModules.sheafification α).obj Q) :=
  asIso (sheafificationRestrictionComparison J K H α Q)

end Sheafification

/-! ### The sectionwise powers commute with restriction on the nose -/

section Sectionwise

variable {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D] (H : C ⥤ D)
  (O : Dᵒᵖ ⥤ CommRingCat.{w})
  (P : PresheafOfModules.{max w a} (O ⋙ forget₂ _ RingCat.{w}))

/-- The presheaf of symmetric powers commutes with restriction along a functor. -/
theorem pushforward₀_symmetricAlgebraPiece (n : ℤ) :
    symPowInt (O := H.op ⋙ O) n
        ((PresheafOfModules.pushforward₀ H (O ⋙ forget₂ _ RingCat.{w})).obj P) =
      (PresheafOfModules.pushforward₀ H (O ⋙ forget₂ _ RingCat.{w})).obj
        (symPowInt (O := O) n P) := rfl

end Sectionwise

/-! ### Tag 01CI for a restriction to a slice site -/

section Slice

open _root_.SheafOfModules

variable {C : Type u₁} [Category.{v₁} C] (J : GrothendieckTopology C)
  [J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
  {Osharp : Sheaf J CommRingCat.{w}}
  [J.WEqualsLocallyBijective AddCommGrpCat.{w}] [HasWeakSheafify J AddCommGrpCat.{w}]
  (F : SheafOfModules.{w} (toRingCat J Osharp)) (Y : C)
  [(J.over Y).HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
  [(J.over Y).WEqualsLocallyBijective AddCommGrpCat.{w}]
  [HasWeakSheafify (J.over Y) AddCommGrpCat.{w}]

/-- The symmetric powers of a sheaf of modules commute with restriction to `Y`. -/
noncomputable def symmetricPieceOverIso (n : ℤ) :
    (sheafifiedSymmetricAlgebra (J.over Y) (Osharp := Osharp.over Y) (F.over Y)).piece n ≅
      ((sheafifiedSymmetricAlgebra J F).piece n).over Y :=
  eqToIso (congrArg (PresheafOfModules.sheafification
      (restrictedRingMap (J.over Y) J (Over.forget Y) (𝟙 (toRingCat J Osharp).obj))).obj
      (pushforward₀_symmetricAlgebraPiece (Over.forget Y) Osharp.obj F.val n)) ≪≫
    sheafificationRestrictionIso (J.over Y) J (Over.forget Y)
      (𝟙 (toRingCat J Osharp).obj) (symPowInt n F.val)

/-- The symmetric powers of `F` are quasi-coherent if those of its restrictions to a covering have
presentations. -/
theorem isQuasicoherent_piece_of_presentations
    [∀ Z : C, (J.over Z).HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
    [∀ Z : C, HasSheafify (J.over Z) AddCommGrpCat.{w}]
    [∀ Z : C, (J.over Z).WEqualsLocallyBijective AddCommGrpCat.{w}]
    {I : Type w} {X : I → C} (hX : J.CoversTop X) (n : ℤ)
    (pres : ∀ i, ((sheafifiedSymmetricAlgebra (J.over (X i))
      (Osharp := Osharp.over (X i)) (F.over (X i))).piece n).Presentation) :
    ((sheafifiedSymmetricAlgebra J F).piece n).IsQuasicoherent := by
  refine SheafOfModules.QuasicoherentData.isQuasicoherent
    { I := I, X := X, coversTop := hX, presentation := fun i ↦ ?_ }
  have e := symmetricPieceOverIso J F (X i) n
  exact @SheafOfModules.Presentation.ofIsIso _ _ _ _ _ _ _ _ e.hom e.isIso_hom (pres i)

end Slice

end DCAG.SliceAlgebra

end
