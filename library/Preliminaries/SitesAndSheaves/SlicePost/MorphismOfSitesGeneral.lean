/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/SlicePost/MorphismOfSitesGeneral.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Mathlib.CategoryTheory.Limits.Constructions.Over.Connected
public import Preliminaries.SitesAndSheaves.GlobalSections
public import Preliminaries.SitesAndSheaves.Localization.SlicePostContinuous
public import Preliminaries.SitesAndSheaves.MorphismOfSitesLimits
public import Preliminaries.SitesAndSheaves.SlicePost.Pushforward

/-!
# Morphisms of slice sites

Let `u : C ⥤ D` be a morphism of small sites and `V` an object of `C`. The functor
`Over.post u : C/V ⥤ D/u(V)` is a morphism of sites.

## Main results

* `CategoryTheory.Functor.preservesTerminal_sheafPullback_of_isTerminal`: if a continuous functor
  preserves a final object, then its pullback of sheaves of sets preserves the final sheaf.
* `CategoryTheory.Functor.isMorphismOfSites_overPost_of_isMorphismOfSites`: the functor
  `C/V ⥤ D/u(V)` is a morphism of sites.

## References

* [Stacks Project, Tag 00Y1](https://stacks.math.columbia.edu/tag/00Y1)
* [Stacks Project, Tag 03CF](https://stacks.math.columbia.edu/tag/03CF)
-/

@[expose] public section

open CategoryTheory Opposite Limits

namespace CategoryTheory

universe u

section Terminal

variable {A B : Type u} [SmallCategory A] [SmallCategory B]

/-- If `F` sends the final object `X` to a final object, then the morphism `W ⟶ F(X)` is final
among the morphisms from `W` to values of `F`. -/
def StructuredArrow.isTerminalMk (F : A ⥤ B) {X : A} (hX : IsTerminal X)
    (hFX : IsTerminal (F.obj X)) (W : B) :
    IsTerminal (StructuredArrow.mk (hFX.from W) : StructuredArrow W F) :=
  IsTerminal.ofUniqueHom
    (fun Z ↦ StructuredArrow.homMk (hX.from Z.right) (hFX.hom_ext _ _))
    (fun _ _ ↦ StructuredArrow.hom_ext _ _ (hX.hom_ext _ _))

/-- If `F` sends a final object to a final object, then the categories `CostructuredArrow F.op Y`
are connected. -/
theorem isConnected_costructuredArrow_op_of_isTerminal (F : A ⥤ B) {X : A} (hX : IsTerminal X)
    (hFX : IsTerminal (F.obj X)) (Y : Bᵒᵖ) : IsConnected (CostructuredArrow F.op Y) := by
  have : IsConnected (StructuredArrow Y.unop F) :=
    have : Nonempty (StructuredArrow Y.unop F) := ⟨StructuredArrow.mk (hFX.from Y.unop)⟩
    zigzag_isConnected fun j₁ j₂ ↦
      Zigzag.trans (Zigzag.of_hom ((StructuredArrow.isTerminalMk F hX hFX Y.unop).from j₁))
        (Zigzag.of_inv ((StructuredArrow.isTerminalMk F hX hFX Y.unop).from j₂))
  exact isConnected_of_equivalent (structuredArrowOpEquivalence F Y.unop)

/-- If the categories `CostructuredArrow F.op Y` are connected, then the left Kan extension along
`F` of the final presheaf is final. -/
noncomputable def Functor.isTerminalLanObjConstPUnit (F : A ⥤ B)
    (hc : ∀ Y : Bᵒᵖ, IsConnected (CostructuredArrow F.op Y)) :
    IsTerminal (F.op.lan.obj ((Functor.const Aᵒᵖ).obj (PUnit.{u + 1} : Type u))) := by
  have hobj : ∀ Y : Bᵒᵖ,
      IsTerminal ((F.op.lan.obj ((Functor.const Aᵒᵖ).obj (PUnit.{u + 1} : Type u))).obj Y) := by
    intro Y
    haveI := hc Y
    let G : CostructuredArrow F.op Y ⥤ Type u :=
      CostructuredArrow.proj F.op Y ⋙ (Functor.const Aᵒᵖ).obj (PUnit.{u + 1} : Type u)
    have e₂ : (F.op.lan.obj ((Functor.const Aᵒᵖ).obj (PUnit.{u + 1} : Type u))).obj Y ≅
        colimit G := (lanEvaluationIsoColim (Type u) F.op Y).app _
    exact IsTerminal.ofIso Types.isTerminalPUnit (e₂.trans
      ((colimit.isColimit G).coconePointUniqueUpToIso
        (isColimitConstCocone (CostructuredArrow F.op Y) (PUnit.{u + 1} : Type u)))).symm
  exact IsTerminal.ofUniqueHom
    (fun _ ↦ { app := fun Y ↦ (hobj Y).from _
               naturality := fun _ _ _ ↦ (hobj _).hom_ext _ _ })
    (fun _ _ ↦ NatTrans.ext (funext fun Y ↦ (hobj Y).hom_ext _ _))

/-- If `F` sends a final object to a final object, then the left Kan extension of presheaves of
sets along `F` preserves the final presheaf. -/
theorem Functor.preservesTerminal_lan_of_isTerminal (F : A ⥤ B) {X : A} (hX : IsTerminal X)
    (hFX : IsTerminal (F.obj X)) :
    PreservesLimitsOfShape (Discrete PEmpty.{1})
      (F.op.lan : (Aᵒᵖ ⥤ Type u) ⥤ (Bᵒᵖ ⥤ Type u)) :=
  Functor.preservesLimitsOfShape_pempty_of_isTerminal _ Presheaf.isTerminalConstPUnit
    (Functor.isTerminalLanObjConstPUnit F
      (isConnected_costructuredArrow_op_of_isTerminal F hX hFX))

/-- If a continuous functor `F` sends a final object to a final object, then the pullback of
sheaves of sets along `F` preserves the final sheaf. -/
theorem Functor.preservesTerminal_sheafPullback_of_isTerminal (F : A ⥤ B)
    (J : GrothendieckTopology A) (K : GrothendieckTopology B) [F.IsContinuous J K]
    {X : A} (hX : IsTerminal X) (hFX : IsTerminal (F.obj X)) :
    PreservesLimitsOfShape (Discrete PEmpty.{1}) (F.sheafPullback (Type u) J K) := by
  have h₁ := Functor.preservesTerminal_lan_of_isTerminal (A := A) (B := B) F hX hFX
  have h₂ : PreservesLimitsOfShape (Discrete PEmpty.{1})
      (F.op.lan ⋙ presheafToSheaf K (Type u)) :=
    @comp_preservesLimitsOfShape _ _ _ _ _ _ _ _ _ _ h₁ inferInstance
  have h₃ : PreservesLimitsOfShape (Discrete PEmpty.{1})
      (Functor.sheafPullbackConstruction.sheafPullback F (Type u) J K) :=
    @comp_preservesLimitsOfShape _ _ _ _ _ _ _ _ _ _ inferInstance h₂
  exact preservesLimitsOfShape_of_natIso
    (Functor.sheafPullbackConstruction.sheafPullbackIso F (Type u) J K).symm

end Terminal

namespace OverShriek

universe w w'

variable {D : Type u} [SmallCategory D] (K : GrothendieckTopology D)

/-- The extension `j_!` of sheaves of sets from `D/U` to `D` preserves connected limits. -/
@[sga "4 IV 5.3" "special case"]
theorem preservesLimitsOfShape_sheafPullback_overForget (U : D) (T : Type w) [Category.{w'} T]
    [IsConnected T] :
    PreservesLimitsOfShape T ((Over.forget U).sheafPullback (Type u) (K.over U) K) := by
  have : PreservesLimitsOfShape T
      (sheafFunctorToOver (U := U) K ⋙ Over.forget _) := inferInstance
  exact preservesLimitsOfShape_of_natIso (sheafFunctorToOverForgetIso (U := U) K)

/-- The extension `j_!` of sheaves of sets from `D/U` to `D` reflects connected limits. -/
theorem reflectsLimitsOfShape_sheafPullback_overForget (U : D) (T : Type w) [Category.{w'} T]
    [IsConnected T] :
    ReflectsLimitsOfShape T ((Over.forget U).sheafPullback (Type u) (K.over U) K) := by
  have : ReflectsLimitsOfShape T
      (sheafFunctorToOver (U := U) K ⋙ Over.forget _) := inferInstance
  exact reflectsLimitsOfShape_of_natIso (sheafFunctorToOverForgetIso (U := U) K)

end OverShriek

/-- If `u : C ⥤ D` is a morphism of small sites and `V` an object of `C`, then
`Over.post u : C/V ⥤ D/u(V)` is a morphism of sites. -/
@[stacks 03CF "(a)"]
theorem Functor.isMorphismOfSites_overPost_of_isMorphismOfSites {C : Type u} [SmallCategory C]
    {D : Type u} [SmallCategory D] (J : GrothendieckTopology C) (K : GrothendieckTopology D)
    (u : C ⥤ D) (V : C) (h : u.IsMorphismOfSites J K) :
    (Over.post (X := V) u).IsMorphismOfSites (J.over V) (K.over (u.obj V)) := by
  have := h.isContinuous
  have := h.preservesFiniteLimits
  have := Functor.isContinuous_overPost J K u V
  rw [Functor.isMorphismOfSites_iff_preservesFiniteLimits]
  have hterm : IsTerminal ((Over.post (X := V) u).obj (Over.mk (𝟙 V))) := by
    rw [show (Over.post (X := V) u).obj (Over.mk (𝟙 V)) = Over.mk (𝟙 (u.obj V)) by simp]
    exact Over.mkIdTerminal
  have := Functor.preservesTerminal_sheafPullback_of_isTerminal (Over.post (X := V) u)
    (J.over V) (K.over (u.obj V)) Over.mkIdTerminal hterm
  have := OverShriek.preservesLimitsOfShape_sheafPullback_overForget J V WalkingCospan
  have := OverShriek.reflectsLimitsOfShape_sheafPullback_overForget K (u.obj V) WalkingCospan
  have : PreservesLimitsOfShape WalkingCospan
      ((Over.post (X := V) u).sheafPullback (Type u) (J.over V) (K.over (u.obj V)) ⋙
        (Over.forget (u.obj V)).sheafPullback (Type u) (K.over (u.obj V)) K) :=
    preservesLimitsOfShape_of_natIso (sheafPullbackOverPostIso J K u V (Type u)).symm
  have : PreservesLimitsOfShape WalkingCospan
      ((Over.post (X := V) u).sheafPullback (Type u) (J.over V) (K.over (u.obj V))) :=
    preservesLimitsOfShape_of_reflects_of_preserves _
      ((Over.forget (u.obj V)).sheafPullback (Type u) (K.over (u.obj V)) K)
  exact preservesFiniteLimits_of_preservesTerminal_and_pullbacks _

end CategoryTheory
