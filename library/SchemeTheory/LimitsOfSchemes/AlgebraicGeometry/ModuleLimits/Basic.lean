/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/ModuleLimits/Basic.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.FinitePresentationPullback
public import Preliminaries.SheavesOfModules.SectionsColimit.Basic
public import SchemeTheory.LimitsOfSchemes.Algebra
public import SchemeTheory.PropertiesOfSchemes.TildeFiniteness

/-!
# Descent of finitely presented modules through a limit of affine schemes

A module of finite presentation on the limit of a cofiltered diagram of schemes with affine
transition morphisms, one of whose stages is affine, is the pullback of one on some stage: the
affine case of [Stacks, Tag 01ZR].

## Main results

* `DCAG.AlgebraicGeometry.ModuleLimits.exists_isFinitePresentation_pullback_iso_of_isLimit`: the
  case of affine stages.
*
  `DCAG.AlgebraicGeometry.ModuleLimits.exists_isFinitePresentation_pullback_iso_of_isLimit_of_isAffine_stage`:
  the case of one affine stage.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe v u w

namespace DCAG.AlgebraicGeometry.ModuleLimits

variable {I : Type w} [Category.{v} I] (D : I ⥤ Scheme.{u}) (c : Cone D) (hc : IsLimit c)

/-- The pullback of a sheaf of modules of finite presentation along a morphism of schemes is of
finite presentation (compare [Stacks, Tag 01BQ]). -/
theorem isFinitePresentation_pullback {X Y : Scheme.{u}} (f : X ⟶ Y) (M : Y.Modules)
    [M.IsFinitePresentation] :
    ((Scheme.Modules.pullback f).obj M).IsFinitePresentation :=
  let g : X.toRingedSpace ⟶ Y.toRingedSpace := f.toLRSHom.toShHom
  @DCAG.SheafOfModules.modulePullback_isFinitePresentation _ _ g M ‹M.IsFinitePresentation›

/-- A sheaf of modules of finite presentation on an affine scheme is associated with a finitely
presented module over the ring of global sections. -/
private theorem exists_iso_pullback_tilde {X : Scheme.{u}} [IsAffine X] (F : X.Modules)
    [F.IsFinitePresentation] :
    ∃ M : ModuleCat.{u} Γ(X, ⊤), Module.FinitePresentation Γ(X, ⊤) M ∧
      Nonempty (F ≅ (Scheme.Modules.pullback X.isoSpec.hom).obj ((tilde.functor _).obj M)) := by
  let F' : (Spec Γ(X, ⊤)).Modules := (Scheme.Modules.pullback X.isoSpec.inv).obj F
  have hF' : F'.IsFinitePresentation := isFinitePresentation_pullback _ F
  have hqc : F'.IsQuasicoherent := by
    obtain ⟨σ, -⟩ := SheafOfModules.IsFinitePresentation.exists_quasicoherentData F'
    exact σ.isQuasicoherent
  have : IsIso (Scheme.Modules.fromTildeΓ F') :=
    Scheme.Modules.isIso_fromTildeΓ_of_isQuasicoherent F'
  let e : (tilde.functor Γ(X, ⊤)).obj (moduleSpecΓFunctor.obj F') ≅ F' :=
    @asIso _ _ _ _ (Scheme.Modules.fromTildeΓ F') ‹_›
  refine ⟨moduleSpecΓFunctor.obj F', (tilde_isFinitePresentation_iff _).mp
    ((SheafOfModules.isFinitePresentation (Spec Γ(X, ⊤)).ringCatSheaf).prop_of_iso e.symm hF'),
    ⟨?_ ≪≫ (Scheme.Modules.pullback X.isoSpec.hom).mapIso e.symm⟩⟩
  exact ((Scheme.Modules.pullbackComp X.isoSpec.hom X.isoSpec.inv).app F ≪≫
    (Scheme.Modules.pullbackCongr X.isoSpec.hom_inv_id).app F ≪≫
    (Scheme.Modules.pullbackId X).app F).symm

include hc in
/-- A sheaf of modules of finite presentation on the limit of a cofiltered diagram of affine schemes
is the pullback of one of finite presentation on some stage. -/
theorem exists_isFinitePresentation_pullback_iso_of_isLimit [IsCofiltered I]
    [∀ i, IsAffine (D.obj i)] (F : c.pt.Modules) [F.IsFinitePresentation] :
    ∃ (i : I) (Fᵢ : (D.obj i).Modules),
      Fᵢ.IsFinitePresentation ∧
        Nonempty (F ≅ (Scheme.Modules.pullback (c.π.app i)).obj Fᵢ) := by
  have : IsAffine c.pt := Scheme.isAffine_of_isLimit c hc
  have : ∀ j, IsAffine (D.op.obj j).unop := by dsimp; infer_instance
  have hΓ : IsColimit (Scheme.Γ.mapCocone c.op) := isColimitOfPreserves Scheme.Γ hc.op
  obtain ⟨M, hfp, ⟨eF⟩⟩ := exists_iso_pullback_tilde F
  obtain ⟨j, M₀, hM₀, ⟨eM⟩⟩ :=
    @DCAG.ModuleDescent.exists_extendScalars_iso_of_isColimit _ _ _ _ _ hΓ M hfp
  obtain ⟨i, rfl⟩ : ∃ i : I, j = Opposite.op i := ⟨j.unop, rfl⟩
  have : ((tilde.functor Γ(D.obj i, ⊤)).obj M₀).IsFinitePresentation :=
    (tilde_isFinitePresentation_iff M₀).mpr hM₀
  refine ⟨i, (Scheme.Modules.pullback (D.obj i).isoSpec.hom).obj
    ((tilde.functor Γ(D.obj i, ⊤)).obj M₀), isFinitePresentation_pullback _ _, ⟨?_⟩⟩
  have e1 := (Scheme.Modules.pullbackComp (c.π.app i) (D.obj i).isoSpec.hom).app
    ((tilde.functor Γ(D.obj i, ⊤)).obj M₀)
  have hcomp : c.π.app i ≫ (D.obj i).isoSpec.hom =
      c.pt.isoSpec.hom ≫ Spec.map ((c.π.app i).appTop) :=
    (Scheme.isoSpec_hom_naturality (X := c.pt) (c.π.app i)).symm
  have e2 := (Scheme.Modules.pullbackCongr hcomp).app ((tilde.functor Γ(D.obj i, ⊤)).obj M₀)
  have e3 := (Scheme.Modules.pullbackComp c.pt.isoSpec.hom (Spec.map ((c.π.app i).appTop))).app
    ((tilde.functor Γ(D.obj i, ⊤)).obj M₀)
  have e4 := (DCAG.AlgebraicGeometry.SectionsColimit.tildePullbackIso
    ((c.π.app i).appTop)).app M₀
  exact eF ≪≫ (Scheme.Modules.pullback c.pt.isoSpec.hom).mapIso
      ((tilde.functor Γ(c.pt, ⊤)).mapIso eM.symm ≪≫ e4.symm) ≪≫
    e3 ≪≫ e2.symm ≪≫ e1.symm

include hc in
/-- For a cofiltered system with affine transition morphisms one of whose stages is affine, every
sheaf of modules of finite presentation on the limit is the pullback of one of finite presentation
on some stage. -/
theorem exists_isFinitePresentation_pullback_iso_of_isLimit_of_isAffine_stage [IsCofiltered I]
    [∀ {i j : I} (f : i ⟶ j), IsAffineHom (D.map f)] (i₀ : I) [IsAffine (D.obj i₀)]
    (F : c.pt.Modules) [F.IsFinitePresentation] :
    ∃ (i : I) (Fᵢ : (D.obj i).Modules),
      Fᵢ.IsFinitePresentation ∧
        Nonempty (F ≅ (Scheme.Modules.pullback (c.π.app i)).obj Fᵢ) := by
  have : ∀ j : Over i₀, IsAffine ((Over.forget i₀ ⋙ D).obj j) := fun j ↦
    isAffine_of_isAffineHom (D.map j.hom)
  obtain ⟨j, Fⱼ, hFⱼ, ⟨e⟩⟩ := exists_isFinitePresentation_pullback_iso_of_isLimit
    (D := Over.forget i₀ ⋙ D) (c := c.whisker (Over.forget i₀))
    (hc := (Functor.Initial.isLimitWhiskerEquiv (Over.forget i₀) c).symm hc) (F := F)
  exact ⟨j.left, Fⱼ, hFⱼ, ⟨e⟩⟩

end DCAG.AlgebraicGeometry.ModuleLimits
