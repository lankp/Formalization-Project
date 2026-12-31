/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/ChowLemma/CoproductQuasiCompactMorphism.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library.
-/
module

public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.CoproductPullback
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.CoproductFiniteType
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.CoproductQuasiCompact
public import Preliminaries.SitesAndSheaves.FiniteLimits

/-!
# Morphisms of finite type from finite coproducts of algebraic spaces

## Main results

* `AlgebraicGeometry.Space.nonempty_isColimit_cofanPullbackInj`: coproducts of algebraic spaces are
  compatible with base change.
* `AlgebraicGeometry.Space.isQuasiCompact_of_isColimit_cofan`: a morphism from a finite coproduct is
  quasi-compact if its restrictions to the summands are.
* `AlgebraicGeometry.Space.isFiniteType_of_isColimit_cofan`: the same for morphisms of finite type.

## References

* [Stacks Project, Tag 03HE](https://stacks.math.columbia.edu/tag/03HE)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe v u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- The morphism `Z ×_Y F i ⟶ Z ×_Y P` given by the summand `F i ⟶ P`. -/
def cofanPullbackInj {I : Type*} {F : I → Sheaf (BigFppfOver.topology B S hS) (Type u)}
    {P : Sheaf (BigFppfOver.topology B S hS) (Type u)} (ι : ∀ i, F i ⟶ P)
    {Y Z : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (g : Z ⟶ Y) (f : P.obj ⟶ Y) (i : I) :
    pullback g ((ι i).hom ≫ f) ⟶ pullback g f :=
  pullback.map _ _ _ _ (𝟙 Z) (ι i).hom (𝟙 Y) (by simp) (by simp)

/-- The base change of a coproduct of algebraic spaces is the coproduct of the base changes of the
summands. -/
theorem nonempty_isColimit_cofanPullbackInj {I : Type v} [Small.{u} I]
    {F : I → Sheaf (BigFppfOver.topology B S hS) (Type u)}
    {P : Sheaf (BigFppfOver.topology B S hS) (Type u)}
    (ι : ∀ i, F i ⟶ P) (hP : IsColimit (Cofan.mk P ι))
    {Y Z : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (g : Z ⟶ Y) (f : P.obj ⟶ Y)
    (h : IsAlgebraicSpace B S hS (pullback g f))
    (h' : ∀ i, IsAlgebraicSpace B S hS (pullback g ((ι i).hom ≫ f))) :
    Nonempty (IsColimit (Cofan.mk
      (⟨pullback g f, h.isSheaf⟩ : Sheaf (BigFppfOver.topology B S hS) (Type u))
      fun i ↦ (⟨cofanPullbackInj B S hS ι g f i⟩ :
        (⟨pullback g ((ι i).hom ≫ f), (h' i).isSheaf⟩ : Sheaf _ _) ⟶ _))) :=
  Sheaf.nonempty_isColimit_cofanMk_of_isPullback _ ι hP
    (⟨pullback.snd g f⟩ : (⟨pullback g f, h.isSheaf⟩ : Sheaf _ _) ⟶ P) _
    (fun i ↦ ⟨pullback.snd g ((ι i).hom ≫ f)⟩) fun i ↦ Sheaf.isPullback_of_isPullback_hom <|
      .of_right (by simpa [cofanPullbackInj] using IsPullback.of_hasPullback g ((ι i).hom ≫ f))
        (by simp [cofanPullbackInj]) (IsPullback.of_hasPullback g f)

/-- A morphism from a finite coproduct of algebraic spaces to an algebraic space is quasi-compact if
its restrictions to the summands are. -/
theorem isQuasiCompact_of_isColimit_cofan {I : Type v} [Finite I] [Small.{u} I]
    {F : I → Sheaf (BigFppfOver.topology B S hS) (Type u)}
    {P : Sheaf (BigFppfOver.topology B S hS) (Type u)}
    (ι : ∀ i, F i ⟶ P) (hP : IsColimit (Cofan.mk P ι))
    (hF : ∀ i, IsAlgebraicSpace B S hS (F i).obj)
    {Y : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (hY : IsAlgebraicSpace B S hS Y) (f : P.obj ⟶ Y)
    (hf : ∀ i, IsQuasiCompact B S hS ((ι i).hom ≫ f)) :
    IsQuasiCompact B S hS f := by
  intro Z hZ hZqc g
  have hPalg : IsAlgebraicSpace B S hS P.obj :=
    isAlgebraicSpace_finiteCoproduct B S hS (fun i ↦ (F i).obj) hF P ι hP
  have h := isAlgebraicSpace_pullback B S hS g f hZ hPalg hY
  have h' (i) := isAlgebraicSpace_pullback B S hS g ((ι i).hom ≫ f) hZ (hF i) hY
  exact isQuasiCompactSpace_finiteCoproduct B S hS _ h' (fun i ↦ hf i Z hZ hZqc g) _ _
    (nonempty_isColimit_cofanPullbackInj B S hS ι hP g f h h').some

/-- A morphism from a finite coproduct of algebraic spaces to an algebraic space is of finite type
if its restrictions to the summands are. -/
theorem isFiniteType_of_isColimit_cofan {I : Type v} [Finite I] [Small.{u} I]
    {F : I → Sheaf (BigFppfOver.topology B S hS) (Type u)}
    {P : Sheaf (BigFppfOver.topology B S hS) (Type u)}
    (ι : ∀ i, F i ⟶ P) (hP : IsColimit (Cofan.mk P ι))
    (hF : ∀ i, IsAlgebraicSpace B S hS (F i).obj)
    {Y : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (hY : IsAlgebraicSpace B S hS Y) (f : P.obj ⟶ Y)
    (hf : ∀ i, IsFiniteType B S hS ((ι i).hom ≫ f)) :
    IsFiniteType B S hS f :=
  ⟨isLocallyOfFiniteType_of_isColimit_cofan B S hS ι hP hF
      (isAlgebraicSpace_finiteCoproduct B S hS (fun i ↦ (F i).obj) hF P ι hP) hY f
      fun i ↦ (hf i).1,
    isQuasiCompact_of_isColimit_cofan B S hS ι hP hF hY f fun i ↦ (hf i).2⟩

end AlgebraicGeometry.Space

end
