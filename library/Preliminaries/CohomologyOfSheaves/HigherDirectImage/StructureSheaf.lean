/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Perfect/ProperFlatFamily/UniversalDirectImage.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names, docstrings and proofs.
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Sheaf.PullbackFree
public import Mathlib.AlgebraicGeometry.Modules.Presheaf
import Mathlib.AlgebraicGeometry.Modules.Sheaf

/-!
# The direct image of the structure sheaf

For a morphism $f : X \to Y$ of schemes, the map $\mathcal{O}_Y \to f_*\mathcal{O}_X$ is an
isomorphism of sheaves of rings if and only if it is one of sheaves of modules, and this can be
checked on sections.  If $Y$ is a point, the global sections suffice.

## Main results

* `SheafOfModules.isIso_unitToPushforwardObjUnit_iff`: $\mathcal{O} \to f_*\mathcal{O}$ is an
  isomorphism of modules if and only if it is bijective on every object.
* `AlgebraicGeometry.Scheme.Hom.isIso_c_iff_isIso_unitToPushforwardObjUnit`: the maps of rings and
  of modules are isomorphisms together.
* `AlgebraicGeometry.Scheme.Hom.isIso_c_iff_bijective_appTop`: the case of a point.

## References

* [Stacks Project, Tag 0E62](https://stacks.math.columbia.edu/tag/0E62)
-/

public section

open CategoryTheory TopologicalSpace

universe v₁ v₂ u₁ u₂ u

/-- The map $\mathcal{O} \to f_*\mathcal{O}$ of sheaves of modules is an isomorphism if and only if
the map of sheaves of rings is bijective on every object. -/
theorem SheafOfModules.isIso_unitToPushforwardObjUnit_iff
    {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D} {F : C ⥤ D}
    {S : Sheaf J RingCat.{u}} {R : Sheaf K RingCat.{u}} [Functor.IsContinuous F J K]
    (φ : S ⟶ (F.sheafPushforwardContinuous RingCat.{u} J K).obj R) :
    IsIso (SheafOfModules.unitToPushforwardObjUnit φ) ↔
      ∀ X : Cᵒᵖ, Function.Bijective (φ.hom.app X) := by
  rw [← isIso_iff_of_reflects_iso _
    (SheafOfModules.forget.{u} S ⋙ PresheafOfModules.toPresheaf S.obj),
    NatTrans.isIso_iff_isIso_app]
  refine forall_congr' fun X ↦ ?_
  rw [← isIso_iff_of_reflects_iso _ (CategoryTheory.forget AddCommGrpCat.{u}), isIso_iff_bijective]
  exact .rfl

namespace AlgebraicGeometry.Scheme.Hom

variable {X Y : Scheme.{u}}

/-- The map $\mathcal{O}_Y \to f_*\mathcal{O}_X$ is an isomorphism if and only if it is one on every
open subset. -/
theorem isIso_c_iff_isIso_app (f : X ⟶ Y) :
    IsIso f.c ↔ ∀ U : Y.Opens, IsIso (f.app U) := by
  rw [NatTrans.isIso_iff_isIso_app, Opposite.op_surjective.forall]

/-- The map $\mathcal{O}_Y \to f_*\mathcal{O}_X$ is an isomorphism if and only if it is bijective on
every open subset. -/
theorem isIso_c_iff (f : X ⟶ Y) :
    IsIso f.c ↔ ∀ U : Y.Opens, Function.Bijective (f.app U) :=
  (isIso_c_iff_isIso_app f).trans (forall_congr' fun _ ↦ ConcreteCategory.isIso_iff_bijective _)

/-- The map $\mathcal{O}_Y \to f_*\mathcal{O}_X$ is an isomorphism of sheaves of rings if and only
if it is an isomorphism of sheaves of modules. -/
theorem isIso_c_iff_isIso_unitToPushforwardObjUnit (f : X ⟶ Y) :
    IsIso f.c ↔
      IsIso (SheafOfModules.unitToPushforwardObjUnit f.toRingCatSheafHom) :=
  (isIso_c_iff f).trans
    (((SheafOfModules.isIso_unitToPushforwardObjUnit_iff f.toRingCatSheafHom).trans
      Opposite.op_surjective.forall).symm)

/-- If $Y$ has at most one point, then $\mathcal{O}_Y \to f_*\mathcal{O}_X$ is an isomorphism if and
only if it is bijective on global sections. -/
theorem isIso_c_iff_bijective_appTop [Subsingleton (Y : Type u)] (f : X ⟶ Y) :
    IsIso f.c ↔ Function.Bijective f.appTop := by
  rw [isIso_c_iff]
  refine ⟨fun h ↦ h ⊤, fun h U ↦ ?_⟩
  obtain rfl | rfl := U.eq_bot_or_top
  · have : Subsingleton Γ(X, f ⁻¹ᵁ ⊥) := inferInstanceAs (Subsingleton Γ(X, ⊥))
    exact ⟨Function.injective_of_subsingleton _, Function.surjective_to_subsingleton _⟩
  · exact h

end AlgebraicGeometry.Scheme.Hom

end
