/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Recovery27/PullbackLocallyFree.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Sheaf.PullbackFree
public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Over
public import Preliminaries.SheavesOfModules.LocallyFree

/-!
# Pullback preserves being finite locally free of a fixed rank

For a continuous map of topological spaces and a morphism of sheaves of rings over it,
the pullback of a sheaf of modules that is finite locally free of rank `r` is again
finite locally free of rank `r`.

## Main results

* `AlgebraicGeometry.Grassmannian.exists_pullbackRestrictionData`: over a fixed open of
  the target, the pullback is computed by a colimit-preserving functor between the
  categories of modules on the two slice sites.
* `AlgebraicGeometry.Grassmannian.isFiniteLocallyFreeOfRank_pullback`: pullback preserves
  being finite locally free of a given rank.

## Implementation notes

The local data is produced by restricting the morphism of sheaves of rings to a slice
site and taking the mate of the comparison isomorphism between the two ways of
restricting and pushing forward. The comparison between the product of opens and its
image uses that the inverse-image functor on opens preserves finite limits.

## References

* [Stacks Project, Tag 089S](https://stacks.math.columbia.edu/tag/089S)
-/

@[expose] public noncomputable section

open CategoryTheory Opposite

attribute [local implicit_reducible] CategoryTheory.Functor.sheafPushforwardContinuous

universe u

namespace AlgebraicGeometry.Grassmannian

open Limits TopologicalSpace

/-- The preimage functor on opens preserves 1-hypercovers. -/
private theorem preservesOneHypercovers_opens_map {X Y : TopCat.{u}} (f : X ⟶ Y) :
    (Opens.map f).PreservesOneHypercovers.{u}
      (Opens.grothendieckTopology Y) (Opens.grothendieckTopology X) :=
  have : PreservesFiniteLimits (Opens.map f) := preservesFiniteLimits_of_flat _
  Functor.PreservesOneHypercovers.of_coverPreserving (coverPreserving_opens_map f)

/-- The functor `V ↦ f⁻¹(U ∩ V)` from the opens of `Y` to those of `f⁻¹(U)` is continuous. -/
private theorem isContinuous_star_comp_post {X Y : TopCat.{u}} (f : X ⟶ Y) (U : Opens Y) :
    (Over.star U ⋙ Over.post (Opens.map f)).IsContinuous (Opens.grothendieckTopology Y)
      ((Opens.grothendieckTopology X).over ((Opens.map f).obj U)) :=
  have : PreservesFiniteLimits (Opens.map f) := preservesFiniteLimits_of_flat _
  have : (Opens.map f).PreservesOneHypercovers.{u} _ _ := preservesOneHypercovers_opens_map f
  Functor.isContinuous_comp _ _ _ ((Opens.grothendieckTopology Y).over U) _

/-- The functor `V ↦ f⁻¹(U) ∩ f⁻¹(V)` from the opens of `Y` to those of `f⁻¹(U)` is
continuous. -/
private theorem isContinuous_map_comp_star {X Y : TopCat.{u}} (f : X ⟶ Y) (U : Opens Y) :
    (Opens.map f ⋙ Over.star ((Opens.map f).obj U)).IsContinuous (Opens.grothendieckTopology Y)
      ((Opens.grothendieckTopology X).over ((Opens.map f).obj U)) :=
  Functor.isContinuous_comp _ _ _ (Opens.grothendieckTopology X) _

/-- A morphism `φ : S ⟶ f_*R` commutes with restriction from `V` to `U ∩ V`. -/
private theorem app_comp_map_prodComparison {X Y : TopCat.{u}} (f : X ⟶ Y)
    {S : Sheaf (Opens.grothendieckTopology Y) RingCat.{u}}
    {R : Sheaf (Opens.grothendieckTopology X) RingCat.{u}}
    (φ : S ⟶ ((Opens.map f).sheafPushforwardContinuous RingCat _ _).obj R)
    (U : Opens Y) (V : (Opens Y)ᵒᵖ) :
    φ.hom.app V ≫ R.obj.map prod.snd.op ≫
        R.obj.map (prodComparison (Opens.map f) U V.unop).op =
      S.obj.map prod.snd.op ≫ φ.hom.app _ := by
  rw [← R.obj.map_comp, ← op_comp, prodComparison_snd]
  exact (φ.hom.naturality prod.snd.op).symm

/-- Over a fixed open `U` of the target, the pullback of sheaves of modules along `φ` is
computed by a colimit-preserving functor between the slice sites which matches the unit
objects. -/
public theorem exists_pullbackRestrictionData {X Y : TopCat.{u}} (f : X ⟶ Y)
    {S : Sheaf (Opens.grothendieckTopology Y) RingCat.{u}}
    {R : Sheaf (Opens.grothendieckTopology X) RingCat.{u}}
    (φ : S ⟶ ((Opens.map f).sheafPushforwardContinuous RingCat _ _).obj R)
    (M : SheafOfModules.{u} S) (U : Opens Y) :
    ∃ (G : SheafOfModules.{u} (S.over U) ⥤
        SheafOfModules.{u} (R.over ((Opens.map f).obj U)))
      (_ : PreservesColimitsOfSize.{u, u} G),
      Nonempty (SheafOfModules.unit (R.over ((Opens.map f).obj U)) ≅
        G.obj (SheafOfModules.unit (S.over U))) ∧
      Nonempty (G.obj (M.over U) ≅
        ((SheafOfModules.pullback φ).obj M).over ((Opens.map f).obj U)) := by
  let F := Opens.map f
  have : PreservesFiniteLimits F := preservesFiniteLimits_of_flat F
  have : F.PreservesOneHypercovers.{u} _ _ := preservesOneHypercovers_opens_map f
  let φU : S.over U ⟶
      ((Over.post F).sheafPushforwardContinuous RingCat
        ((Opens.grothendieckTopology Y).over U)
        ((Opens.grothendieckTopology X).over (F.obj U))).obj (R.over (F.obj U)) :=
    ((Over.forget U).sheafPushforwardContinuous RingCat _ _).map φ
  let e : Over.star U ⋙ Over.post F ≅ F ⋙ Over.star (F.obj U) :=
    NatIso.ofComponents (fun V ↦ Over.isoMk (PreservesLimitPair.iso F U V))
  have := isContinuous_star_comp_post f U
  have := isContinuous_map_comp_star f U
  let eR :
      SheafOfModules.pushforward (SheafOfModules.pushforwardOver (R := R) (F.obj U)) ⋙
        SheafOfModules.pushforward φ ≅
      SheafOfModules.pushforward φU ⋙
        SheafOfModules.pushforward (SheafOfModules.pushforwardOver (R := S) U) :=
    SheafOfModules.pushforwardComp _ _ ≪≫
      SheafOfModules.pushforwardCongr₂ _ e (by
        ext : 2
        funext V
        exact app_comp_map_prodComparison f φ U V) ≪≫
      (SheafOfModules.pushforwardComp _ _).symm
  let eL := ((conjugateIsoEquiv
    ((SheafOfModules.pullbackPushforwardAdjunction φ).comp
      (SheafOfModules.overPushforwardOverAdj (R := R) (F.obj U)))
    ((SheafOfModules.overPushforwardOverAdj (R := S) U).comp
      (SheafOfModules.pullbackPushforwardAdjunction φU))).symm eR)
  exact ⟨SheafOfModules.pullback φU, inferInstance,
    ⟨(asIso (SheafOfModules.pullbackObjUnitToUnit φU)).symm⟩, ⟨eL.app M⟩⟩

/-- A locally free local-generator presentation of `M` pulls back to one of the pullback, indexed
by the same cover, whose generating sections have the same index types. -/
private theorem exists_isLocallyFreeData_pullback {X Y : TopCat.{u}} (f : X ⟶ Y)
    {S : Sheaf (Opens.grothendieckTopology Y) RingCat.{u}}
    {R : Sheaf (Opens.grothendieckTopology X) RingCat.{u}}
    (φ : S ⟶ ((Opens.map f).sheafPushforwardContinuous RingCat _ _).obj R)
    (M : SheafOfModules.{u} S) (q : SheafOfModules.LocalGeneratorsData.{u} M)
    (hq : q.IsLocallyFreeData) :
    ∃ (q' : SheafOfModules.LocalGeneratorsData.{u} ((SheafOfModules.pullback φ).obj M))
      (_ : q'.IsLocallyFreeData) (p : q.I → q'.I), Function.Surjective p ∧
      ∀ k, (∀ y, f y ∈ q.X k → y ∈ q'.X (p k)) ∧
        Cardinal.mk (q'.generators (p k)).I = Cardinal.mk (q.generators k).I := by
  choose G hG eUnit eM using fun k ↦ exists_pullbackRestrictionData f φ M (q.X k)
  let q' : SheafOfModules.LocalGeneratorsData.{u}
      ((SheafOfModules.pullback φ).obj M) :=
    { I := q.I
      X k := (Opens.map f).obj (q.X k)
      coversTop := (Opens.coversTop_iff _ _).2
        (((Opens.coversTop_iff _ _).1 q.coversTop).comap f.hom)
      generators k := ((q.generators k).map (G k) (eUnit k).some).ofEpi (eM k).some.hom }
  refine ⟨q', ?_, id, Function.surjective_id, fun k ↦ ⟨fun y hy ↦ hy, rfl⟩⟩
  constructor
  intro k
  have : IsIso (q.generators k).π := hq.isIso k
  have : PreservesColimitsOfSize.{u, u} (G k) := hG k
  have hcomp : IsIso (((q.generators k).map (G k) (eUnit k).some).π ≫ (eM k).some.hom) :=
    inferInstance
  change IsIso (((q.generators k).map (G k) (eUnit k).some).ofEpi (eM k).some.hom).π
  exact Eq.mpr (congrArg IsIso (SheafOfModules.GeneratingSections.ofEpi_π
    ((q.generators k).map (G k) (eUnit k).some) (eM k).some.hom)) hcomp

/-- Pullback of sheaves of modules preserves being finite locally free of rank `r`. -/
public theorem isFiniteLocallyFreeOfRank_pullback {X Y : TopCat.{u}} (f : X ⟶ Y)
    {S : Sheaf (Opens.grothendieckTopology Y) RingCat.{u}}
    {R : Sheaf (Opens.grothendieckTopology X) RingCat.{u}}
    (φ : S ⟶ ((Opens.map f).sheafPushforwardContinuous RingCat _ _).obj R)
    (M : SheafOfModules.{u} S) (r : ℕ)
    (h : SheafOfModules.IsFiniteLocallyFreeOfRank.{u, u, u} M r) :
    SheafOfModules.IsFiniteLocallyFreeOfRank.{u, u, u}
      ((SheafOfModules.pullback φ).obj M) r := by
  obtain ⟨q, hq, hr⟩ := h.exists_isFiniteLocallyFreeOfRankData
  obtain ⟨q', hq', p, hp, h'⟩ := exists_isLocallyFreeData_pullback f φ M q hq
  constructor
  refine ⟨q', hq', fun j ↦ ?_⟩
  obtain ⟨k, rfl⟩ := hp j
  exact ⟨(Cardinal.eq.1 (h' k).2).some.trans (hr k).some⟩

end AlgebraicGeometry.Grassmannian

end
