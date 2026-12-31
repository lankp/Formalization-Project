/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Adjunction/MatesChangeOfCategories.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.CategoryTheory.Adjunction.Mates
public import Mathlib.CategoryTheory.Functor.ReflectsIso.Basic

/-!
# Mates and a change of the four categories

Consider two squares of categories with adjunctions `L₁ ⊣ R₁`, `L₂ ⊣ R₂` and `L₁' ⊣ R₁'`,
`L₂' ⊣ R₂'`, joined by functors `ΦC`, `ΦD`, `ΦE`, `ΦF` at the four corners, with 2-cells on the four
side faces of this cube. If the 2-cells `β` and `β'` of the right adjoints correspond, so do their
mates. Hence, if the side faces are invertible and `ΦF` reflects isomorphisms, the mate of `β` is
invertible if that of `β'` is. -/

@[expose] public section

open CategoryTheory CategoryTheory.Functor CategoryTheory.TwoSquare

universe v₁ v₂ v₃ v₄ v₅ v₆ v₇ v₈ u₁ u₂ u₃ u₄ u₅ u₆ u₇ u₈

namespace DCAG.CategoryTheory

section Pasting

variable {C₁ C₂ C₃ C₄ C₅ C₆ : Type*} [Category* C₁] [Category* C₂] [Category* C₃]
  [Category* C₄] [Category* C₅] [Category* C₆]

/-- A horizontal pasting of two invertible 2-squares is invertible. -/
private theorem isIso_hComp_natTrans {T : C₁ ⥤ C₂} {L : C₁ ⥤ C₃} {R : C₂ ⥤ C₄} {B : C₃ ⥤ C₄}
    {T' : C₂ ⥤ C₅} {R' : C₅ ⥤ C₆} {B' : C₄ ⥤ C₆}
    (w : TwoSquare T L R B) (w' : TwoSquare T' R R' B')
    [IsIso w] [IsIso w'] : IsIso (w ≫ₕ w') := by
  rw [NatTrans.isIso_iff_isIso_app]
  intro c
  rw [TwoSquare.hComp_app]
  infer_instance

/-- Whiskering an invertible 2-square by invertible transformations of its top and bottom gives
an invertible 2-square. -/
private theorem isIso_whiskerTop_whiskerBottom_natTrans {T T' : C₁ ⥤ C₂} {L : C₁ ⥤ C₃}
    {R : C₂ ⥤ C₄} {B B' : C₃ ⥤ C₄} (w : TwoSquare T' L R B) (φ : T ⟶ T') (ψ : B ⟶ B')
    [IsIso w] [IsIso φ] [IsIso ψ] :
    IsIso ((w.whiskerTop φ).whiskerBottom ψ) := by
  change IsIso ((Functor.whiskerRight φ R ≫ w) ≫ Functor.whiskerLeft L ψ)
  infer_instance

end Pasting

section Whisker

variable {C : Type u₁} {D : Type u₂} {E : Type u₃} {F : Type u₄}
  [Category.{v₁} C] [Category.{v₂} D] [Category.{v₃} E] [Category.{v₄} F]
  {L₁ : C ⥤ D} {R₁ : D ⥤ C} {L₂ : E ⥤ F} {R₂ : F ⥤ E}

/-- Taking mates commutes with whiskering the two vertical functors of a 2-square. -/
private theorem mateEquiv_whiskerTop_whiskerBottom (adj₁ : L₁ ⊣ R₁) (adj₂ : L₂ ⊣ R₂)
    {G G' : C ⥤ E} {H H' : D ⥤ F} (α : TwoSquare G L₁ L₂ H) (φ : G' ⟶ G) (ψ : H ⟶ H') :
    mateEquiv adj₁ adj₂ ((α.whiskerTop φ).whiskerBottom ψ) =
      ((mateEquiv adj₁ adj₂ α).whiskerRight φ).whiskerLeft ψ := by
  refine NatTrans.ext (funext fun d ↦ ?_)
  simp [TwoSquare.whiskerTop, TwoSquare.whiskerBottom, TwoSquare.whiskerLeft,
    TwoSquare.whiskerRight, mateEquiv]

end Whisker

section Cube

variable {C : Type u₁} {D : Type u₂} {E : Type u₃} {F : Type u₄}
  {C' : Type u₅} {D' : Type u₆} {E' : Type u₇} {F' : Type u₈}
  [Category.{v₁} C] [Category.{v₂} D] [Category.{v₃} E] [Category.{v₄} F]
  [Category.{v₅} C'] [Category.{v₆} D'] [Category.{v₇} E'] [Category.{v₈} F']
  {L₁ : C ⥤ D} {R₁ : D ⥤ C} {L₂ : E ⥤ F} {R₂ : F ⥤ E}
  {L₁' : C' ⥤ D'} {R₁' : D' ⥤ C'} {L₂' : E' ⥤ F'} {R₂' : F' ⥤ E'}
  {G : C ⥤ E} {H : D ⥤ F} {G' : C' ⥤ E'} {H' : D' ⥤ F'}
  {ΦC : C ⥤ C'} {ΦD : D ⥤ D'} {ΦE : E ⥤ E'} {ΦF : F ⥤ F'}
  (adj₁ : L₁ ⊣ R₁) (adj₂ : L₂ ⊣ R₂) (adj₁' : L₁' ⊣ R₁') (adj₂' : L₂' ⊣ R₂')
  (τ₁ : TwoSquare ΦC L₁ L₁' ΦD) (τ₂ : TwoSquare ΦE L₂ L₂' ΦF)
  (σG : G ⋙ ΦE ⟶ ΦC ⋙ G') (σH : ΦD ⋙ H' ⟶ H ⋙ ΦF)
  (β : TwoSquare R₁ H G R₂) (β' : TwoSquare R₁' H' G' R₂')

/-- Consider two squares of adjunctions joined by functors `ΦC`, `ΦD`, `ΦE`, `ΦF` at the four
corners, with comparisons `τ₁`, `τ₂` of the horizontal left adjoints and `σG`, `σH` of the vertical
functors. If the 2-cells `β` and `β'` between the composites of right adjoints paste to the same
2-cell `R₁ ⋙ G ⋙ ΦE ⟶ H ⋙ ΦF ⋙ R₂'`, then their mates paste to the same 2-cell
`G ⋙ ΦE ⋙ L₂' ⟶ L₁ ⋙ H ⋙ ΦF`. -/
public theorem mateEquiv_symm_hComp_eq
    (h : ((mateEquiv adj₁ adj₁' τ₁ ≫ᵥ β').whiskerRight σG).whiskerLeft σH =
      β ≫ᵥ mateEquiv adj₂ adj₂' τ₂) :
    (mateEquiv adj₁ adj₂).symm β ≫ₕ τ₂ =
      ((τ₁ ≫ₕ (mateEquiv adj₁' adj₂').symm β').whiskerTop σG).whiskerBottom σH := by
  refine (mateEquiv adj₁ adj₂').injective ?_
  rw [mateEquiv_vcomp adj₁ adj₂ adj₂', Equiv.apply_symm_apply,
    mateEquiv_whiskerTop_whiskerBottom, mateEquiv_vcomp adj₁ adj₁' adj₂',
    Equiv.apply_symm_apply, h]

/-- In the situation of `DCAG.CategoryTheory.mateEquiv_symm_hComp_eq`, if the four comparisons are
invertible, `ΦF` reflects isomorphisms and the mate of `β'` is invertible, then the mate of `β` is
invertible. -/
public theorem isIso_mateEquiv_symm_of_reflectsIsomorphisms [ΦF.ReflectsIsomorphisms]
    [IsIso τ₁] [IsIso τ₂] [IsIso σG] [IsIso σH]
    [IsIso ((mateEquiv adj₁' adj₂').symm β')]
    (h : ((mateEquiv adj₁ adj₁' τ₁ ≫ᵥ β').whiskerRight σG).whiskerLeft σH =
      β ≫ᵥ mateEquiv adj₂ adj₂' τ₂) :
    IsIso ((mateEquiv adj₁ adj₂).symm β) := by
  have : IsIso (τ₁ ≫ₕ (mateEquiv adj₁' adj₂').symm β') :=
    isIso_hComp_natTrans _ _
  have hr := isIso_whiskerTop_whiskerBottom_natTrans
    (τ₁ ≫ₕ (mateEquiv adj₁' adj₂').symm β') σG σH
  rw [← mateEquiv_symm_hComp_eq adj₁ adj₂ adj₁' adj₂' τ₁ τ₂ σG σH β β' h] at hr
  rw [NatTrans.isIso_iff_isIso_app]
  intro c
  have hcomp : IsIso (((mateEquiv adj₁ adj₂).symm β ≫ₕ τ₂).app c) := inferInstance
  rw [TwoSquare.hComp_app] at hcomp
  have : IsIso (ΦF.map (((mateEquiv adj₁ adj₂).symm β).app c)) :=
    IsIso.of_isIso_comp_left (τ₂.app (G.obj c)) _
  exact isIso_of_reflects_iso _ ΦF

end Cube

end DCAG.CategoryTheory

end
