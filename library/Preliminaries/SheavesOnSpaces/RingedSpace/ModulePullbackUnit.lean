/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Topology/Sheaves/RingedSpace/ModulePullbackUnit.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.SheavesOnSpaces.Functors.Module.PullbackComp
public import Preliminaries.Tags.EgaSgaAttribute

/-!
# The pullback of the structure sheaf

Let `f : X ⟶ Y` be a morphism of ringed spaces.

## Main definitions

* `RingedSpaceModuleAdjunction.modulePullbackUnitIso`: the isomorphism `f^* 𝒪_Y ≅ 𝒪_X`.

## Main results

* `TopologicalSpace.Opens.map_final`: the functor `V ↦ g⁻¹(V)` on open sets is final.
* `RingedSpaceModuleAdjunction.isIso_modulePullbackUnitToUnit`: `f^* 𝒪_Y ⟶ 𝒪_X` is an isomorphism.
* `RingedSpaceModuleAdjunction.unit_app_unit`: the unit `𝒪_Y ⟶ f_* f^* 𝒪_Y` is
  `f^♯ : 𝒪_Y ⟶ f_* 𝒪_X` followed by the inverse of this isomorphism.

## References

* [Stacks Project, Tag 0096](https://stacks.math.columbia.edu/tag/0096)
* [Stacks Project, Tag 01R3](https://stacks.math.columbia.edu/tag/01R3)
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open RingedSpaceModuleAdjunction

universe u

namespace TopologicalSpace.Opens

/-- The functor `V ↦ g⁻¹(V)` on open sets given by a continuous map is final. -/
instance map_final {X Y : TopCat.{u}} (g : X ⟶ Y) : (Opens.map g).Final where
  out U := by
    let t : StructuredArrow U (Opens.map g) := StructuredArrow.mk (Y := ⊤) (homOfLE le_top)
    have h : ∀ A : StructuredArrow U (Opens.map g), A ⟶ t := fun _ ↦
      StructuredArrow.homMk (homOfLE le_top) (Subsingleton.elim _ _)
    have : Nonempty (StructuredArrow U (Opens.map g)) := ⟨t⟩
    exact zigzag_isConnected fun A B ↦ (Zigzag.of_hom (h A)).trans (Zigzag.of_inv (h B))

end TopologicalSpace.Opens

namespace RingedSpaceModuleAdjunction

variable {X Y : RingedSpace.{u, u}} (f : X ⟶ Y)

/-- The morphism `f^* 𝒪_Y ⟶ 𝒪_X` that corresponds to `f^♯` is an isomorphism. -/
@[sga "4 IV 13.4" "special case"]
instance isIso_modulePullbackUnitToUnit : IsIso (modulePullbackUnitToUnit f) :=
  inferInstanceAs (IsIso (SheafOfModules.pullbackObjUnitToUnit (structureSheafHom f)))

/-- The isomorphism `f^* 𝒪_Y ≅ 𝒪_X`. -/
noncomputable def modulePullbackUnitIso :
    (modulePullback f).obj (SheafOfModules.unit (structureSheafRing Y)) ≅
      SheafOfModules.unit (structureSheafRing X) :=
  asIso (modulePullbackUnitToUnit f)

/-- The isomorphism `f^* 𝒪_Y ≅ 𝒪_X` corresponds to `f^♯`. -/
@[simp]
theorem modulePullbackUnitIso_hom :
    (modulePullbackUnitIso f).hom = modulePullbackUnitToUnit f :=
  rfl

/-- The unit `𝒪_Y ⟶ f_* f^* 𝒪_Y` followed by the pushforward of `f^* 𝒪_Y ⟶ 𝒪_X` is `f^♯`. -/
theorem unit_app_unit_comp_modulePushforward_map :
    (modulePullbackPushforwardAdjunction f).unit.app (SheafOfModules.unit (structureSheafRing Y)) ≫
        (modulePushforward f).map (modulePullbackUnitToUnit f) =
      structureSheafModuleHom f :=
  homEquiv_modulePullbackUnitToUnit f

/-- The unit `𝒪_Y ⟶ f_* f^* 𝒪_Y` is `f^♯` followed by the pushforward of the inverse of `f^* 𝒪_Y ≅
𝒪_X`. -/
theorem unit_app_unit :
    (modulePullbackPushforwardAdjunction f).unit.app (SheafOfModules.unit (structureSheafRing Y)) =
      structureSheafModuleHom f ≫
        (modulePushforward f).map (modulePullbackUnitIso f).inv := by
  rw [← unit_app_unit_comp_modulePushforward_map f, Category.assoc, ← Functor.map_comp,
    modulePullbackUnitIso, asIso_inv, IsIso.hom_inv_id, CategoryTheory.Functor.map_id]
  exact (Category.comp_id _).symm

end RingedSpaceModuleAdjunction
