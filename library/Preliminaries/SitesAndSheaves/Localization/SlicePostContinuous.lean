/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/Localization/SlicePostContinuous.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Preliminaries.SitesAndSheaves.Localization.SheavesOverRepresentable

/-!
# Continuous functors of slice sites

Let `u : C ⥤ D` be a continuous functor of sites and `V` an object of `C`. The functor
`Over.post u : C/V ⥤ D/u(V)` is continuous.

## Main results

* `CategoryTheory.Functor.isContinuous_overPost`: this statement.

## References

* [Stacks Project, Tag 00Y1](https://stacks.math.columbia.edu/tag/00Y1)
* [Stacks Project, Tag 03CF](https://stacks.math.columbia.edu/tag/03CF)
-/

@[expose] public section

open Opposite

universe v v₁ v₂ u₁ u₂

namespace CategoryTheory

namespace OverShriek

variable {C : Type v} [SmallCategory C] {D : Type v} [SmallCategory D]

/-- The morphism from `h_V` to the restriction of `A` along `u` that `ρ : h_{u(V)} ⟶ A` induces: it
sends `a : X ⟶ V` to the image of `u(a)` under `ρ`. -/
def postSection (u : C ⥤ D) (V : C) {A : Dᵒᵖ ⥤ Type v} (ρ : yoneda.obj (u.obj V) ⟶ A) :
    yoneda.obj V ⟶ u.op ⋙ A where
  app X := ↾fun a ↦ ρ.app (op (u.obj X.unop)) (u.map a)
  naturality X Y g := by
    ext a
    simpa [u.map_comp] using NatTrans.naturality_apply ρ (u.map g.unop).op (u.map a)

/-- The restriction along `C/V ⥤ D/u(V)` of the fibre of `φ : F ⟶ A` over `ρ` is the fibre of the
restriction of `φ`. -/
theorem fiber_overPost (u : C ⥤ D) (V : C) {A : Dᵒᵖ ⥤ Type v}
    (ρ : yoneda.obj (u.obj V) ⟶ A) {F : Dᵒᵖ ⥤ Type v} (φ : F ⟶ A) :
    (Over.post (X := V) u).op ⋙ fiber ρ φ =
      fiber (postSection u V ρ) (Functor.whiskerLeft u.op φ) := rfl

variable (J : GrothendieckTopology C) (K : GrothendieckTopology D)

/-- Let `φ : F ⟶ A` be a morphism of sheaves on `D` and `ρ` a section of `A` over `u(V)`. The
restriction of the fibre of `φ` over `ρ` to `C/V` is a sheaf. -/
theorem isSheaf_fiber_overPost (u : C ⥤ D) [u.IsContinuous J K] (V : C)
    {A : Dᵒᵖ ⥤ Type v} (hA : Presheaf.IsSheaf K A) (ρ : yoneda.obj (u.obj V) ⟶ A)
    {F : Dᵒᵖ ⥤ Type v} (hF : Presheaf.IsSheaf K F) (φ : F ⟶ A) :
    Presieve.IsSheaf (J.over V) ((Over.post (X := V) u).op ⋙ fiber ρ φ) := by
  have h : ∀ {B : Dᵒᵖ ⥤ Type v}, Presheaf.IsSheaf K B →
      Presheaf.IsSheaf (J.over V) ((Over.forget V).op ⋙ u.op ⋙ B) := fun hB ↦
    (Over.forget V).op_comp_isSheaf (J.over V) J ⟨_, u.op_comp_isSheaf J K ⟨_, hB⟩⟩
  rw [fiber_overPost]
  exact isSheaf_fiber _ _ ((isSheaf_iff_isSheaf_of_type _ _).1 (h hF))
    ((isSheaf_iff_isSheaf_of_type _ _).1 (h hA)).isSeparated

end OverShriek

namespace Functor

/-- The functor `C/V ⥤ D/u(V)` induced by a continuous functor `u` of small sites is continuous. -/
private theorem isContinuous_overPost_small {C D : Type v} [SmallCategory C] [SmallCategory D]
    (J : GrothendieckTopology C) (K : GrothendieckTopology D) (u : C ⥤ D) [u.IsContinuous J K]
    (V : C) : (Over.post (X := V) u).IsContinuous (J.over V) (K.over (u.obj V)) where
  op_comp_isSheaf_of_types G := by
    have e : G.obj ≅ OverShriek.fiber (toSheafify K (yoneda.obj (u.obj V)))
        (sheafifyMap K (OverShriek.presheafToYoneda G.obj)) :=
      (sheafToPresheaf _ _).mapIso (asIso ((OverShriek.sheafUnit K (U := u.obj V)).app G))
    exact Presieve.isSheaf_iso (J.over V)
      (isoWhiskerLeft (Over.post (X := V) u).op e).symm
      (OverShriek.isSheaf_fiber_overPost J K u V
        ((presheafToSheaf K (Type v)).obj (yoneda.obj (u.obj V))).property _
        ((presheafToSheaf K (Type v)).obj (OverShriek.presheaf G.obj)).property _)

/-- If `F : C ⥤ D` is a continuous functor of sites and `X` an object of `C`, then the functor
`Over.post F : C/X ⥤ D/F(X)` is continuous. -/
@[stacks 03CF "(a), continuity"]
theorem isContinuous_overPost
    {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]
    (J : GrothendieckTopology C) (K : GrothendieckTopology D)
    (F : C ⥤ D) [F.IsContinuous J K] (X : C) :
    (Over.post (X := X) F).IsContinuous (J.over X) (K.over (F.obj X)) := by
  let eC := (AsSmall.equiv : C ≌ AsSmall.{max u₁ v₁ u₂ v₂} C)
  let eD := (AsSmall.equiv : D ≌ AsSmall.{max u₁ v₁ u₂ v₂} D)
  let J' := eC.inverse.inducedTopology J
  let K' := eD.inverse.inducedTopology K
  let F' := eC.inverse ⋙ F ⋙ eD.functor
  have : (F ⋙ eD.functor).IsContinuous J K' :=
    Functor.isContinuous_comp _ _ _ K _
  have : F'.IsContinuous J' K' :=
    Functor.isContinuous_comp _ _ _ J _
  have : (Over.post (X := eC.functor.obj X) F').IsContinuous
      (J'.over (eC.functor.obj X)) (K'.over (F'.obj (eC.functor.obj X))) :=
    isContinuous_overPost_small J' K' F' _
  have : (Over.post (X := X) eC.functor).IsContinuous
      (J.over X) (J'.over (eC.functor.obj X)) :=
    Functor.isContinuous_of_coverPreserving (compatiblePreservingOfFlat _ _)
      ((CoverPreserving.of_isContinuous eC.functor J J').overPost X)
  have : (Over.post (X := F'.obj (eC.functor.obj X)) eD.inverse).IsContinuous
      (K'.over (F'.obj (eC.functor.obj X))) (K.over (F.obj X)) :=
    Functor.isContinuous_of_coverPreserving (compatiblePreservingOfFlat _ _)
      ((CoverPreserving.of_isContinuous eD.inverse K' K).overPost _)
  have : (Over.post (X := X) eC.functor ⋙ Over.post F').IsContinuous
      (J.over X) (K'.over (F'.obj (eC.functor.obj X))) :=
    Functor.isContinuous_comp _ _ _ (J'.over (eC.functor.obj X)) _
  exact Functor.isContinuous_comp
    (Over.post (X := X) eC.functor ⋙ Over.post F') (Over.post eD.inverse)
    (J.over X) (K'.over (F'.obj (eC.functor.obj X))) (K.over (F.obj X))

end Functor

end CategoryTheory
