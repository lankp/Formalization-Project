/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Chow/ZeroSchemeBaseChange/PullbackSections.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import Mathlib.AlgebraicGeometry.Sites.Fpqc
public import Mathlib.CategoryTheory.Sites.EffectiveEpimorphic
public import Preliminaries.Tags.StacksAttribute
public import SchemeTheory.Descent.EffectiveEpi.QuasicoherentSections

/-!
# The pullback of global sections

## Main results

* `AlgebraicGeometry.pullbackGlobalSections_eq_unit`: the pullback map on global sections is the
  unit of the pullback--pushforward adjunction read at the top open: the transport along
  `f ⁻¹ᵁ ⊤ = ⊤` in its definition is the identity.
* `AlgebraicGeometry.pullbackGlobalSections_injective_pullbackComp`: the comparison map
  `f^* g^* L ≅ (f ≫ g)^* L` is injective on global sections.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite

universe u

namespace AlgebraicGeometry

/-- Restriction along `f ⁻¹ᵁ ⊤ = ⊤` on the sections of a pullback is the identity. -/
private theorem pullbackMapTop_id {X Y : Scheme.{u}} (f : X ⟶ Y) (M : Y.Modules) :
    ((Scheme.Modules.pullback f).obj M).presheaf.map
      (eqToHom (by simp : (⊤ : X.Opens) = f ⁻¹ᵁ (⊤ : Y.Opens))).op =
        𝟙 Γ((Scheme.Modules.pullback f).obj M, ⊤) := by
  simp

/-- The pullback map on global sections is the unit of the pullback--pushforward adjunction read at
the top open: the transport along `f ⁻¹ᵁ ⊤ = ⊤` in its definition is the identity. -/
theorem pullbackGlobalSections_eq_unit {X Y : Scheme.{u}} (f : X ⟶ Y) (F : Y.Modules) :
    pullbackGlobalSections f F =
      ((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app F).app ⊤ :=
  (congrArg (fun ψ ↦ ((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app F).app ⊤ ≫ ψ)
    (pullbackMapTop_id f F)).trans (Category.comp_id _)

/-- The comparison map `f^* g^* L ≅ (f ≫ g)^* L` is injective on global sections. -/
theorem pullbackGlobalSections_injective_pullbackComp {X Y Z : Scheme.{u}} (f : X ⟶ Y)
    (g : Y ⟶ Z) (L : Z.Modules) :
    Function.Injective (fun s : Γ((Scheme.Modules.pullback f).obj
        ((Scheme.Modules.pullback g).obj L), ⊤) ↦
      ((Scheme.Modules.pullbackComp f g).hom.app L).app ⊤ s) := by
  apply Function.LeftInverse.injective (g := fun s ↦
    ((Scheme.Modules.pullbackComp f g).inv.app L).app ⊤ s)
  intro s
  have hidM := congrArg (fun η ↦ η.app L)
    (Iso.hom_inv_id (Scheme.Modules.pullbackComp f g))
  rw [CategoryTheory.NatTrans.comp_app] at hidM
  change (Scheme.Modules.pullbackComp f g).hom.app L ≫
    (Scheme.Modules.pullbackComp f g).inv.app L = 𝟙 _ at hidM
  have h := congrArg (fun φ ↦ Scheme.Modules.Hom.app φ ⊤) hidM
  have h' := congrArg (fun φ ↦ φ s) h
  simpa only [Scheme.Modules.Hom.comp_app, Scheme.Modules.Hom.id_app,
    CategoryTheory.comp_apply, CategoryTheory.id_apply] using h'

end AlgebraicGeometry
