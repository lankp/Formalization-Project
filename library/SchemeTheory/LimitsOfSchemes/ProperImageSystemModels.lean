/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Limits/ProperImageSystemModels.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import SchemeTheory.MorphismsOfSchemes.AffineSpaceImmersion.Projective
public import SchemeTheory.LimitsOfSchemes.EventuallyProperOverLimit
public import SchemeTheory.LimitsOfSchemes.ProperModelFromClosedImmersion

/-!
# Proper morphisms of finite presentation over a limit, on the image systems

A proper morphism of finite presentation onto a scheme of finite type over a limit of Noetherian
schemes is the base change of one over some stage of an image system. So the stages of a morphism
are proper at late stages if it is a closed immersion followed by a proper morphism of finite
presentation (compare [Stacks, Tag 0CNV]).

## Main results

* `AlgebraicGeometry.LimitNoetherianSituation.exists_isProper_imageSystem_model`: the model.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite

namespace AlgebraicGeometry

universe v u

/-! ### A proper model over a stage -/

attribute [local instance] IsCofiltered.isConnected in
/-- A proper morphism of finite presentation over a limit of Noetherian schemes affine and
scheme-theoretically dominant over a base, with an index set in any universe, is the base change of
a proper morphism of finite presentation over a stage. -/
private lemma exists_isProper_model_of_affine_dominant_limit
    {I : Type v} [Preorder I] [Nonempty I] [IsDirected I (· ≤ ·)]
    {S : Scheme.{u}} (D : Iᵒᵖ ⥤ Over S) (c : Cone D) (hc : IsLimit c)
    [∀ i, IsNoetherian (D.obj i).left]
    [∀ i, IsAffineHom (D.obj i).hom] [IsAffineHom c.pt.hom]
    [∀ i, QuasiCompact (c.π.app i).left]
    [∀ i, IsSchemeTheoreticallyDominant (c.π.app i).left]
    {X : Scheme.{u}} (f : X ⟶ c.pt.left) [IsProper f]
    (hfp : FinitePresentation f) :
    ∃ (i : Iᵒᵖ) (Z : Over (D.obj i).left), FinitePresentation Z.hom ∧
      IsProper Z.hom ∧ Nonempty (Over.mk f ≅ (Over.pullback (c.π.app i).left).obj Z) := by
  obtain ⟨J, hJ, hne, hd, e, ⟨he⟩⟩ :=
    exists_small_isLimit_whisker_of_isSchemeTheoreticallyDominant D c hc
  let _ := hJ
  let _ := hne
  let _ := hd
  let E := e.monotone.functor.op
  let A := (E ⋙ D) ⋙ Over.forget S
  let c' := (Over.forget S).mapCone (c.whisker E)
  let _ (j : Jᵒᵖ) : IsNoetherian (A.obj j) := inferInstanceAs
    (IsNoetherian (D.obj (E.obj j)).left)
  let _ {j k : Jᵒᵖ} (a : j ⟶ k) : IsAffineHom (A.map a) := by
    change IsAffineHom (D.map (E.map a)).left
    have : IsAffineHom ((D.map (E.map a)).left ≫ (D.obj (E.obj k)).hom) := by
      rw [(D.map (E.map a)).w]
      infer_instance
    exact IsAffineHom.of_comp _ (D.obj (E.obj k)).hom
  have : IsProper (Over.mk f).hom := ‹IsProper f›
  obtain ⟨j, Z, hZ, hprop, hIso⟩ :=
    exists_isProper_finitePresentation_overPullbackObj_of_isLimit A c'
    (isLimitOfPreserves (Over.forget S) he) (Over.mk f) hfp
  exact ⟨E.obj j, Z, hZ, hprop, hIso⟩

attribute [local instance] IsCofiltered.isConnected in
/-- A proper morphism of finite presentation over a limit of Noetherian schemes with affine
transition morphisms and scheme-theoretically dominant projections is the base change of a proper
morphism of finite presentation over a stage. -/
private lemma exists_isProper_model_of_noetherian_limit
    {I : Type v} [Preorder I] [Nonempty I] [IsDirected I (· ≤ ·)]
    (D : Iᵒᵖ ⥤ Scheme.{u}) (c : Cone D) (hc : IsLimit c)
    [∀ i, IsNoetherian (D.obj i)]
    [∀ {i j : Iᵒᵖ} (a : i ⟶ j), IsAffineHom (D.map a)]
    [∀ i, IsSchemeTheoreticallyDominant (c.π.app i)]
    {X : Scheme.{u}} (f : X ⟶ c.pt) [IsProper f]
    (hfp : FinitePresentation f) :
    ∃ (i : Iᵒᵖ) (Z : Over (D.obj i)), FinitePresentation Z.hom ∧
      IsProper Z.hom ∧ Nonempty (Over.mk f ≅ (Over.pullback (c.π.app i)).obj Z) := by
  obtain ⟨i⟩ := ‹Nonempty I›
  let _ : Nonempty (Set.Ici i) := ⟨⟨i, le_rfl⟩⟩
  let _ := DCAG.Order.isDirected_Ici i
  let _ := initial_tailToOver i
  let E := tailToOver i
  let A := E ⋙ Over.post D
  let c' := ((Over.conePost D (op i)).obj c).whisker E
  have hc' : IsLimit c' := (Functor.Initial.isLimitWhiskerEquiv E _).symm
    (Over.isLimitConePost (op i) hc)
  let _ (j : (Set.Ici i)ᵒᵖ) : IsNoetherian (A.obj j).left :=
    inferInstanceAs (IsNoetherian (D.obj (E.obj j).left))
  let _ (j : (Set.Ici i)ᵒᵖ) : IsAffineHom (A.obj j).hom :=
    inferInstanceAs (IsAffineHom (D.map (E.obj j).hom))
  let _ : IsAffineHom c'.pt.hom := EventualLimit.isAffineHom_π_app D c hc (op i)
  let _ (j : (Set.Ici i)ᵒᵖ) : QuasiCompact (c'.π.app j).left := by
    change QuasiCompact (c.π.app (E.obj j).left)
    let _ := EventualLimit.isAffineHom_π_app D c hc (E.obj j).left
    infer_instance
  let _ (j : (Set.Ici i)ᵒᵖ) : IsSchemeTheoreticallyDominant (c'.π.app j).left :=
    inferInstanceAs (IsSchemeTheoreticallyDominant (c.π.app (E.obj j).left))
  let f' : X ⟶ c'.pt.left := f
  let _ : IsProper f' := inferInstanceAs (IsProper f)
  obtain ⟨j, Z, hZ, hprop, hIso⟩ :=
    exists_isProper_model_of_affine_dominant_limit A c' hc' f' hfp
  exact ⟨(E.obj j).left, Z, hZ, hprop, hIso⟩

namespace LimitNoetherianSituation

variable {I : Type v} [Preorder I] [Nonempty I] [IsDirected I (· ≤ ·)]

attribute [local instance] IsCofiltered.isConnected in
/-- A proper morphism of finite presentation to a scheme of finite type over the limit is the base
change of one over some stage of the image system of a good diagram for the target. -/
lemma exists_isProper_imageSystem_model
    (D : LimitNoetherianSituation.{v, u} I)
    {X Y : Scheme.{u}} {pY : Y ⟶ D.limitScheme}
    [QuasiSeparated pY] [LocallyOfFiniteType pY] [QuasiCompact pY]
    (f : X ⟶ Y) [IsProper f] (hfp : FinitePresentation f)
    (G : GoodDiagram D pY) :
    ∃ (j : Over (op G.index)) (Z : Over ((GoodDiagram.imageSystem G).obj j)),
      FinitePresentation Z.hom ∧ IsProper Z.hom ∧
      Nonempty (Over.mk f ≅
        (Over.pullback ((GoodDiagram.imageCone G).π.app j)).obj Z) := by
  let _ : Nonempty (Set.Ici G.index) := ⟨⟨G.index, le_rfl⟩⟩
  let _ := DCAG.Order.isDirected_Ici G.index
  let _ := initial_tailToOver G.index
  let T := tailToOver G.index
  let A := T ⋙ GoodDiagram.imageSystem G
  let c := (GoodDiagram.imageCone G).whisker T
  have hc : IsLimit c := (Functor.Initial.isLimitWhiskerEquiv T _).symm
    (GoodDiagram.isLimitImageCone D pY G)
  let _ (j : (Set.Ici G.index)ᵒᵖ) : IsNoetherian (A.obj j) :=
    inferInstanceAs (IsNoetherian (GoodDiagram.stageMap G (T.obj j)).image)
  let _ {j k : (Set.Ici G.index)ᵒᵖ} (a : j ⟶ k) : IsAffineHom (A.map a) :=
    inferInstanceAs (IsAffineHom (GoodDiagram.imageTransition G (T.map a)))
  let _ (j : (Set.Ici G.index)ᵒᵖ) : IsSchemeTheoreticallyDominant (c.π.app j) := by
    let _ : QuasiCompact (GoodDiagram.stageMap G (T.obj j)) :=
      GoodDiagram.quasiCompact_stageMap G (T.obj j)
    exact ⟨Scheme.Hom.ker_toImage (GoodDiagram.stageMap G (T.obj j))⟩
  let f' : X ⟶ c.pt := f
  let _ : IsProper f' := inferInstanceAs (IsProper f)
  obtain ⟨j, Z, hZ, hprop, hIso⟩ :=
    exists_isProper_model_of_noetherian_limit A c hc f' hfp
  exact ⟨T.obj j, Z, hZ, hprop, hIso⟩

end LimitNoetherianSituation

end AlgebraicGeometry
