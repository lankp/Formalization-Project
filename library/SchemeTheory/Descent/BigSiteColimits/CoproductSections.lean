/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Stacks/Quasicoherent/BigSiteColimits/CoproductSections.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Submodule
public import SchemeTheory.Descent.BigSiteColimits.AffineDescent

/-!
# Morphisms to a submodule of a sheaf of modules

## Main definitions

* `SheafOfModules.Submodule.lift`: a morphism with values in a submodule as a morphism to the
  submodule.

## References

* [Stacks Project, Tag 03DN](https://stacks.math.columbia.edu/tag/03DN)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite

universe u v r m t

namespace SheafOfModules

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C} {R : Sheaf J RingCat.{r}}

/-- A morphism of sheaves of modules with values in a submodule, as a morphism to the submodule. -/
noncomputable def Submodule.lift {M N : SheafOfModules.{m} R} (A : N.Submodule) (φ : M ⟶ N)
    (hφ : ∀ (X : Cᵒᵖ) (x : M.val.obj X), φ.val.app X x ∈ A.obj X) :
    M ⟶ A.toSheafOfModules where
  val :=
    { app := fun X ↦ ModuleCat.ofHom
        (LinearMap.codRestrict (A.obj X) (φ.val.app X).hom (hφ X))
      naturality := fun {X Y} f ↦ by
        apply ModuleCat.hom_ext
        ext x
        exact Subtype.ext (PresheafOfModules.naturality_apply φ.val f x) }

/-- The composite of `Submodule.lift` with the inclusion is the given morphism. -/
lemma Submodule.lift_ι {M N : SheafOfModules.{m} R} (A : N.Submodule) (φ : M ⟶ N)
    (hφ : ∀ (X : Cᵒᵖ) (x : M.val.obj X), φ.val.app X x ∈ A.obj X) :
    A.lift φ hφ ≫ A.ι = φ := rfl

/-- A submodule whose inclusion has a section contains every section of the sheaf. -/
lemma Submodule.mem_of_retraction {N : SheafOfModules.{m} R} (A : N.Submodule)
    (k : N ⟶ A.toSheafOfModules) (hk : k ≫ A.ι = 𝟙 N) (X : Cᵒᵖ) (n : N.val.obj X) :
    n ∈ A.obj X := by
  obtain ⟨y, hy⟩ : ∃ y : A.obj X, (y : N.val.obj X) = n :=
    ⟨k.val.app X n, CategoryTheory.congr_fun
      (show (k ≫ A.ι).val.app X = (𝟙 N : N ⟶ N).val.app X by rw [hk]) n⟩
  exact hy ▸ y.2

/-- If the lift of a section to a higher universe is a linear combination of restrictions of
sections over the terminal object, then so is the section. -/
lemma down_mem_globalSectionSpan_of_mem_uliftForPresentation {T : C} (hT : IsTerminal T)
    (M : SheafOfModules.{m} R) (W : C)
    {x : (uliftForPresentation.{u, v, r, m, max u v r} M).val.obj (op W)}
    (hx : x ∈ (uliftForPresentation.{u, v, r, m, max u v r} M).globalSectionSpan hT W) :
    x.down ∈ M.globalSectionSpan hT W := by
  induction hx using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨z, rfl⟩ := hy
    exact M.overTerminal_mem_globalSectionSpan hT W z.down
  | zero => exact zero_mem _
  | add y y' _ _ hy hy' => exact add_mem hy hy'
  | smul a y _ hy => exact Submodule.smul_mem _ a hy

end SheafOfModules
