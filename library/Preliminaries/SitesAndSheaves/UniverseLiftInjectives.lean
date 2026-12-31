/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/UniverseLiftInjectives.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Ulift
public import Mathlib.CategoryTheory.Abelian.Injective.Ext
public import Preliminaries.DerivedCategories.DerivedCategory.RightDerivedExactFunctor
public import Preliminaries.MoreOnAlgebra.CompositeCollapse

/-!
# Injective objects under a change of coefficients

## Main results

* `AddCommGrpCat.uliftFunctor_preservesInjectiveObjects`: the universe lift of abelian groups
  preserves injective objects.
* `CategoryTheory.Functor.ext_eq_zero_of_forall_ext_eq_zero`: an exact, fully faithful functor
  that preserves injective objects carries vanishing `Ext` groups to vanishing `Ext` groups.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe w u v

/-- The universe lift of abelian groups preserves injective objects. -/
instance AddCommGrpCat.uliftFunctor_preservesInjectiveObjects :
    AddCommGrpCat.uliftFunctor.{w, u}.PreservesInjectiveObjects where
  injective_obj {M} hM := by
    apply (AddCommGrpCat.injective_as_module_iff _).mp
    have := (AddCommGrpCat.injective_as_module_iff M).mpr hM
    exact (ModuleCat.uliftFunctor.{w, u} ℤ).injective_obj (ModuleCat.of ℤ M)

namespace CategoryTheory

namespace Functor

variable {A : Type*} [Category* A] [Abelian A] {A' : Type*} [Category* A'] [Abelian A']

/-- Let `L` be an exact, fully faithful functor that preserves injective objects. If `Ext^{n+1}(X,
Y) = 0`, then `Ext^{n+1}(L X, L Y) = 0`. -/
theorem ext_eq_zero_of_forall_ext_eq_zero [HasExt.{w} A] [HasExt.{v} A'] [EnoughInjectives A]
    (L : A ⥤ A') [L.Additive] [PreservesFiniteLimits L] [PreservesFiniteColimits L] [L.Full]
    [L.Faithful] [L.PreservesInjectiveObjects] {X Y : A} (n : ℕ)
    (h : ∀ e : Abelian.Ext.{w} X Y (n + 1), e = 0)
    (e : Abelian.Ext.{v} (L.obj X) (L.obj Y) (n + 1)) : e = 0 := by
  let I := injectiveResolution Y
  let I' : InjectiveResolution (L.obj Y) := DCAG.RightDerivedComp.mapOfAcyclic L I
    (fun k hk ↦ L.isZero_rightDerived_of_exact Y k hk)
  obtain ⟨f, hf, rfl⟩ := I'.extMk_surjective e (n + 2) rfl
  obtain ⟨g, rfl⟩ := L.map_surjective (X := X) (Y := I.cocomplex.X (n + 1)) f
  have hg : g ≫ I.cocomplex.d (n + 1) (n + 2) = 0 :=
    L.map_injective (by rwa [L.map_comp, L.map_zero])
  obtain ⟨b, hb⟩ := (I.extMk_eq_zero_iff g (n + 2) rfl hg n rfl).mp (h _)
  rw [I'.extMk_eq_zero_iff _ (n + 2) rfl hf n rfl]
  exact ⟨L.map b, (L.map_comp b _).symm.trans (congrArg L.map hb)⟩

end Functor

end CategoryTheory
