/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Duality/OpenImmersion/DerivedRestrictCounit.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.OpenImmersion.DerivedRestrictAdjunction

/-!
# `Rj_*` is fully faithful along an open immersion

The counit of a derived adjunction is invertible if the left adjoint is exact and the underived
counit is invertible. For an open immersion `j` this is `j^* Rj_* = 𝟭`.

## Main results

* `CategoryTheory.Adjunction.isIso_derivedε`: the counit of a derived adjunction is invertible if
  the comparison of the left derived functor and the underived counit are.
* `DCAG.SmallDerivedCategory.isIso_derivedAdjunction_counit`: the statement for derived categories.
* `DCAG.Duality.OpenImmersion.isIso_derivedRestrictPushforwardAdjunction_counit`: the counit of
  `j^* ⊣ Rj_*` is invertible.

## References

* [Stacks Project, Tag 08DF](https://stacks.math.columbia.edu/tag/08DF)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Functor CategoryTheory.Limits

universe w u

namespace CategoryTheory.Adjunction

variable {C₁ C₂ D₁ D₂ : Type*} [Category* C₁] [Category* C₂] [Category* D₁] [Category* D₂]
  {G : C₁ ⥤ C₂} {F : C₂ ⥤ C₁} (adj : G ⊣ F)
  {L₁ : C₁ ⥤ D₁} {L₂ : C₂ ⥤ D₂} (W₂ : MorphismProperty C₂) [L₂.IsLocalization W₂]
  {G' : D₁ ⥤ D₂} {F' : D₂ ⥤ D₁}
  (α : L₁ ⋙ G' ⟶ G ⋙ L₂) (β : F ⋙ L₁ ⟶ L₂ ⋙ F')
  [(F' ⋙ G').IsRightDerivedFunctor
    (whiskerRight β G' ≫ (Functor.associator _ _ _).hom) W₂]

/-- The transformation `(F ⋙ L₁) ⋙ G' ⟶ L₂ ⋙ 𝟭 D₂` that `CategoryTheory.Adjunction.derivedε`
descends along `L₂`. -/
private def derivedεSrc : (F ⋙ L₁) ⋙ G' ⟶ L₂ ⋙ 𝟭 D₂ :=
  (Functor.associator _ _ _).hom ≫ whiskerLeft F α ≫ (Functor.associator _ _ _).inv ≫
    whiskerRight adj.counit _ ≫ L₂.leftUnitor.hom ≫ L₂.rightUnitor.inv

private lemma derivedε_eq_rightDerivedDesc :
    adj.derivedε W₂ α β = (F' ⋙ G').rightDerivedDesc
      (whiskerRight β G' ≫ (Functor.associator _ _ _).hom) W₂ (𝟭 D₂) (derivedεSrc adj α) :=
  rfl

private lemma derivedεSrc_app (X : C₂) :
    (derivedεSrc adj α).app X = α.app (F.obj X) ≫ L₂.map (adj.counit.app X) := by
  simp [derivedεSrc]

/-- The counit of a derived adjunction is invertible if the comparison `α` of the left derived
functor and the underived counit are. -/
lemma isIso_derivedε [IsIso α] [IsIso adj.counit] : IsIso (adj.derivedε W₂ α β) := by
  have happ : ∀ X : C₂, IsIso ((derivedεSrc adj α).app X) := fun X ↦ by
    have : IsIso (α.app (F.obj X)) := NatIso.isIso_app_of_isIso α _
    have : IsIso (adj.counit.app X) := NatIso.isIso_app_of_isIso adj.counit X
    rw [derivedεSrc_app]
    infer_instance
  have : IsIso (derivedεSrc adj α) := NatIso.isIso_of_isIso_app _
  rw [derivedε_eq_rightDerivedDesc,
    ← Functor.isRightDerivedFunctor_iff_isIso_rightDerivedDesc]
  exact Functor.isRightDerivedFunctor_of_inverts W₂ (𝟭 D₂) (asIso (derivedεSrc adj α)).symm

end CategoryTheory.Adjunction

namespace DCAG.SmallDerivedCategory

variable {C₁ : Type*} [Category* C₁] [Abelian C₁] {C₂ : Type*} [Category* C₂] [Abelian C₂]
  {F : C₁ ⥤ C₂} {G : C₂ ⥤ C₁} [F.Additive] [G.Additive]

/-- The counit of an adjunction on homological complexes is invertible if the counit of the
adjunction is. -/
private lemma isIso_mapHomologicalComplex_counit (adj : F ⊣ G) [IsIso adj.counit]
    {ι : Type*} (c : ComplexShape ι) :
    IsIso (adj.mapHomologicalComplex c).counit :=
  (NatIso.mapHomologicalComplex (asIso adj.counit) c).isIso_hom

/-- The counit of an adjunction on homotopy categories is invertible if the counit of the adjunction
is. -/
lemma isIso_homotopyAdjunction_counit (adj : F ⊣ G) [IsIso adj.counit] :
    IsIso (homotopyAdjunction adj).counit := by
  have := isIso_mapHomologicalComplex_counit adj (ComplexShape.up ℤ)
  have happ : ∀ Z : HomotopyCategory C₂ (ComplexShape.up ℤ),
      IsIso ((homotopyAdjunction adj).counit.app Z) := fun Z ↦ by
    change IsIso ((homotopyAdjunction adj).counit.app
      ((HomotopyCategory.quotient C₂ (ComplexShape.up ℤ)).obj Z.as))
    simp only [homotopyAdjunction, Adjunction.localization_counit_app]
    infer_instance
  exact NatIso.isIso_of_isIso_app _

section

variable [HasDerivedCategory C₁] [HasDerivedCategory C₂] (adj : F ⊣ G)
  [PreservesFiniteLimits F] [PreservesFiniteColimits F]
  {LF : DerivedCategory C₁ ⥤ DerivedCategory C₂} (e : LF ≅ F.mapDerivedCategory)
  {RG : DerivedCategory C₂ ⥤ DerivedCategory C₁}
  (β : G.mapHomotopyCategory (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh ⟶
    DerivedCategory.Qh ⋙ RG)
  (hC₂ : ∀ K : CochainComplex C₂ ℤ, ∃ (I : CochainComplex C₂ ℤ) (f : K ⟶ I),
    I.IsKInjective ∧ QuasiIso f)
  [RG.IsRightDerivedFunctor β (HomotopyCategory.quasiIso C₂ (ComplexShape.up ℤ))]

include hC₂ in
/-- The counit of `DCAG.SmallDerivedCategory.derivedAdjunction` is invertible if the underived
counit is. -/
theorem isIso_derivedAdjunction_counit [IsIso adj.counit] :
    IsIso (derivedAdjunction adj e β hC₂).counit := by
  have := isRightDerivedFunctor_comp_leftDerived (LF := LF) β hC₂
  have : IsIso (homotopyAdjunction adj).counit := isIso_homotopyAdjunction_counit adj
  have hcounit : (derivedAdjunction adj e β hC₂).counit =
      (homotopyAdjunction adj).derivedε
        (HomotopyCategory.quasiIso C₂ (ComplexShape.up ℤ)) (leftDerivedFactorsQh e).hom β := by
    dsimp only [derivedAdjunction]
    rw [Adjunction.derived_counit]
  rw [hcounit]
  exact Adjunction.isIso_derivedε _ _ _ _

end

end DCAG.SmallDerivedCategory

namespace DCAG.Duality.OpenImmersion

variable {X Y : Scheme.{u}} (j : X ⟶ Y) [IsOpenImmersion j]
  [HasDerivedCategory.{w} X.Modules] [HasDerivedCategory.{w} Y.Modules]

/-- The counit of `j^* ⊣ Rj_*` is invertible: `Rj_*` is fully faithful along an open immersion. -/
instance isIso_derivedRestrictPushforwardAdjunction_counit :
    IsIso (derivedRestrictPushforwardAdjunction j).counit :=
  DCAG.SmallDerivedCategory.isIso_derivedAdjunction_counit
    (Scheme.Modules.restrictAdjunction j) (Iso.refl _) _
    (AlgebraicGeometry.Scheme.Modules.exists_quasiIso_isKInjective X)

end DCAG.Duality.OpenImmersion

end
