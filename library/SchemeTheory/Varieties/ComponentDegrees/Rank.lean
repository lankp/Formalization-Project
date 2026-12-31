/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/ComponentDegrees/Rank.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules; proofs,
docstrings.
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Sheaf.PullbackFree
public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import Preliminaries.SheavesOfModules.LocallyFree
public import Preliminaries.Tags.StacksAttribute
public import Preliminaries.Topology.OpensMapFinal

/-!
# The inverse image of a finite locally free sheaf of modules

Let `f : X ⟶ Y` be a continuous map and `φ` a morphism from a sheaf of rings on `Y` to the direct
image of a sheaf of rings on `X`. The inverse image along `φ` of a sheaf of modules that is finite
locally free of rank `r` is finite locally free of rank `r`.

## Main results

* `DCAG.AlgebraicGeometry.ComponentDegrees.opensOverPost_final`: the inverse image functor on opens
  contained in `U` is final.
* `DCAG.AlgebraicGeometry.ComponentDegrees.exists_pullbackOver`: over an open `U`, the restriction
  of the inverse image of `M` is the image of the restriction of `M` under a functor that preserves
  colimits and the structure sheaf.
* `DCAG.AlgebraicGeometry.ComponentDegrees.rankPullbackData`: the inverse image of a finite locally
  free sheaf of rank `r` is finite locally free of rank `r`.

## References

* [Stacks Project, Tag 0AYW](https://stacks.math.columbia.edu/tag/0AYW)
* [Stacks Project, Tag 01C6](https://stacks.math.columbia.edu/tag/01C6)
-/

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace

namespace DCAG.AlgebraicGeometry.ComponentDegrees

universe u u₁ v

/-- The functor induced by `Opens.map f` from the opens contained in `U` to those contained in
`f⁻¹(U)` is final. -/
theorem opensOverPost_final {X Y : TopCat.{u}} (f : X ⟶ Y) (U : Opens Y) :
    (Over.post (Opens.map f) : Over U ⥤ Over ((Opens.map f).obj U)).Final := by
  refine ⟨fun A ↦ ?_⟩
  let t : StructuredArrow A (Over.post (X := U) (Opens.map f)) :=
    StructuredArrow.mk (Y := Over.mk (𝟙 U)) (Over.homMk A.hom)
  exact isConnected_of_isTerminal _ (IsTerminal.ofUniqueHom (X := t)
    (fun a ↦ StructuredArrow.homMk (Over.mkIdTerminal.from a.right)
      ((Over.mkIdTerminal (X := (Opens.map f).obj U)).hom_ext _ _))
    fun _ _ ↦ StructuredArrow.hom_ext _ _ ((Over.mkIdTerminal (X := U)).hom_ext _ _))

section Transparency

attribute [local implicit_reducible] CategoryTheory.Functor.sheafPushforwardContinuous

attribute [local instance] DCAG.Topology.final_opensMap opensOverPost_final

variable {X Y : TopCat.{u}} (f : X ⟶ Y)

/-- The inverse image functor on opens preserves finite limits. -/
private local instance : PreservesFiniteLimits (Opens.map f) := preservesFiniteLimits_of_flat _

/-- The inverse image functor on opens preserves coverings. -/
private local instance : (Opens.map f).PreservesOneHypercovers.{u}
    (Opens.grothendieckTopology Y) (Opens.grothendieckTopology X) :=
  Functor.PreservesOneHypercovers.of_coverPreserving (coverPreserving_opens_map f)

variable {S : Sheaf (Opens.grothendieckTopology Y) RingCat.{u}}
  {R : Sheaf (Opens.grothendieckTopology X) RingCat.{u}}
  (φ : S ⟶ ((Opens.map f).sheafPushforwardContinuous RingCat _ _).obj R)

/-- The restriction of a morphism of sheaves of rings `S ⟶ f_* R` to the opens contained in `U`. -/
private noncomputable abbrev overHom (U : Opens Y) :
    S.over U ⟶ ((Over.post (Opens.map f)).sheafPushforwardContinuous RingCat
      ((Opens.grothendieckTopology Y).over U)
      ((Opens.grothendieckTopology X).over ((Opens.map f).obj U))).obj
        (R.over ((Opens.map f).obj U)) :=
  ((Over.forget U).sheafPushforwardContinuous RingCat _ _).map φ

/-- The inverse image of the intersection with `U` is the intersection of the inverse images. -/
private noncomputable def starPostIso (U : Opens Y) :
    Over.star U ⋙ Over.post (Opens.map f) ≅ Opens.map f ⋙ Over.star ((Opens.map f).obj U) :=
  NatIso.ofComponents fun V ↦ Over.isoMk (Limits.PreservesLimitPair.iso (Opens.map f) U V)

/-- The direct image of the extension from `f⁻¹(U)` is the extension from `U` of the direct
image. -/
private noncomputable def pushforwardOverIso (U : Opens Y) :
    SheafOfModules.pushforward (SheafOfModules.pushforwardOver (R := R) ((Opens.map f).obj U)) ⋙
        SheafOfModules.pushforward φ ≅
      SheafOfModules.pushforward (overHom f φ U) ⋙
        SheafOfModules.pushforward (SheafOfModules.pushforwardOver (R := S) U) :=
  have : (Over.star U ⋙ Over.post (Opens.map f)).IsContinuous (Opens.grothendieckTopology Y)
      ((Opens.grothendieckTopology X).over ((Opens.map f).obj U)) :=
    Functor.isContinuous_comp _ _ _ ((Opens.grothendieckTopology Y).over U) _
  have : (Opens.map f ⋙ Over.star ((Opens.map f).obj U)).IsContinuous
      (Opens.grothendieckTopology Y)
      ((Opens.grothendieckTopology X).over ((Opens.map f).obj U)) :=
    Functor.isContinuous_comp _ _ _ (Opens.grothendieckTopology X) _
  SheafOfModules.pushforwardComp _ _ ≪≫
    SheafOfModules.pushforwardCongr₂ _ (starPostIso f U) (by
      ext : 2
      funext V
      change φ.hom.app V ≫ R.obj.map prod.snd.op ≫
        R.obj.map (prodComparison (Opens.map f) U V.unop).op =
          S.obj.map prod.snd.op ≫ φ.hom.app _
      rw [← R.obj.map_comp, ← op_comp, prodComparison_snd]
      exact (φ.hom.naturality prod.snd.op).symm) ≪≫
    (SheafOfModules.pushforwardComp _ _).symm

/-- For every open `U` of `Y` there is a functor from modules on `U` to modules on `f⁻¹(U)` that
preserves colimits and the structure sheaf and maps the restriction of `M` to the restriction of the
inverse image of `M`. -/
theorem exists_pullbackOver
    [(SheafOfModules.pushforward φ).IsRightAdjoint] (M : SheafOfModules.{u} S) (U : Opens Y) :
    ∃ (G : SheafOfModules.{u} (S.over U) ⥤
        SheafOfModules.{u} (R.over ((Opens.map f).obj U)))
      (_ : PreservesColimitsOfSize.{u, u} G),
      Nonempty (SheafOfModules.unit (R.over ((Opens.map f).obj U)) ≅
        G.obj (SheafOfModules.unit (S.over U))) ∧
      Nonempty (G.obj (M.over U) ≅
        ((SheafOfModules.pullback φ).obj M).over ((Opens.map f).obj U)) := by
  have : (SheafOfModules.pushforward (overHom f φ U)).IsRightAdjoint :=
    (SheafOfModules.pullbackPushforwardAdjunction (overHom f φ U)).isRightAdjoint
  let e := (conjugateIsoEquiv
    ((SheafOfModules.pullbackPushforwardAdjunction φ).comp
      (SheafOfModules.overPushforwardOverAdj (R := R) ((Opens.map f).obj U)))
    ((SheafOfModules.overPushforwardOverAdj (R := S) U).comp
      (SheafOfModules.pullbackPushforwardAdjunction (overHom f φ U)))).symm
        (pushforwardOverIso f φ U)
  exact ⟨SheafOfModules.pullback (overHom f φ U), inferInstance,
    ⟨(asIso (SheafOfModules.pullbackObjUnitToUnit (overHom f φ U))).symm⟩, ⟨e.app M⟩⟩

end Transparency

/-- The inverse image along `φ` of a sheaf of modules that is finite locally free of rank `r` is
finite locally free of rank `r`. -/
theorem rankPullbackData {X Y : TopCat.{u}} (f : X ⟶ Y)
    {S : Sheaf (Opens.grothendieckTopology Y) RingCat.{u}}
    {R : Sheaf (Opens.grothendieckTopology X) RingCat.{u}}
    (φ : S ⟶ ((Opens.map f).sheafPushforwardContinuous RingCat _ _).obj R)
    [(SheafOfModules.pushforward φ).IsRightAdjoint]
    (M : SheafOfModules.{u} S) (r : ℕ)
    (h : _root_.AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFreeOfRank.{u, u, u} M r) :
    _root_.AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFreeOfRank.{u, u, u}
      ((SheafOfModules.pullback φ).obj M) r := by
  obtain ⟨q, hq, hrank⟩ := h.exists_isFiniteLocallyFreeOfRankData
  choose G hG eUnit eM using fun i ↦ exists_pullbackOver f φ M (q.X i)
  let q' : SheafOfModules.LocalGeneratorsData.{u, u, u, u}
      ((SheafOfModules.pullback φ).obj M) := {
    I := q.I
    X i := (Opens.map f).obj (q.X i)
    coversTop := (Opens.coversTop_iff _ _).2
      (((Opens.coversTop_iff _ _).1 q.coversTop).comap f.hom)
    generators i := ((q.generators i).map (G i) (eUnit i).some).ofEpi (eM i).some.hom }
  have hfree : q'.IsLocallyFreeData.{u, u, u, u} := by
    constructor
    intro i
    have : IsIso (q.generators i).π := hq.isIso i
    have h : IsIso (((q.generators i).map (G i) (eUnit i).some).π ≫ (eM i).some.hom) :=
      inferInstance
    exact Eq.mpr (congrArg IsIso (SheafOfModules.GeneratingSections.ofEpi_π
      ((q.generators i).map (G i) (eUnit i).some) (eM i).some.hom)) h
  exact { exists_isFiniteLocallyFreeOfRankData := ⟨q', hfree, hrank⟩ }

end DCAG.AlgebraicGeometry.ComponentDegrees
