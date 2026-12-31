/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/UniverseLift.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; corrected; reduced to the
declarations that this library needs; names of modules, docstrings. It was changed by Pat Lank in
2026.
-/
module

public import Preliminaries.ModulesOnSites.Topologies.ModuleTypesOnSite
import Preliminaries.ModulesOnSites.Sheaf.FreeSectionsTuples

/-!
# Relations among sections and isomorphisms of presheaves of modules
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite

namespace DCAG.SheafOfModules.CoherentLift

universe u v w

attribute [local implicit_reducible] CategoryTheory.sheafCompose

section Transport

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}

universe w' m m'

/-- Isomorphic presheaves of modules over isomorphic presheaves of rings have isomorphic presheaves
of relations. -/
noncomputable def relationsEquiv
    {R : Cᵒᵖ ⥤ RingCat.{w}} {S : Cᵒᵖ ⥤ RingCat.{w'}}
    {M : PresheafOfModules.{m} R} {N : PresheafOfModules.{m'} S}
    (eR : ∀ V, R.obj V ≃+* S.obj V) (e : ∀ V, M.obj V ≃+ N.obj V)
    (he : ∀ V (a : R.obj V) (x : M.obj V), e V (a • x) = eR V a • e V x)
    (hn : ∀ {V W} (f : V ⟶ W) (x : M.obj V),
      e W (M.restrictₛₗ f x) = N.restrictₛₗ f (e V x))
    {U : C} {n : ℕ} (s : Fin n → N.obj (op U)) (V : (Over U)ᵒᵖ) :
    (PresheafOfModules.relations M (fun i ↦ (e (op U)).symm (s i))).obj V ≃+
      (PresheafOfModules.relations N s).obj V where
  toFun a := ⟨fun i ↦ eR (op V.unop.left) (a.val i), by
    have ha := congrArg (e (op V.unop.left)) a.property
    change e (op V.unop.left)
      (∑ i, a.val i • M.restrictₛₗ V.unop.hom.op ((e (op U)).symm (s i))) =
      e (op V.unop.left) 0 at ha
    change (∑ i, eR (op V.unop.left) (a.val i) •
      N.restrictₛₗ V.unop.hom.op (s i)) = 0
    simpa only [map_sum, he, hn, AddEquiv.apply_symm_apply, map_zero] using ha⟩
  invFun a := ⟨fun i ↦ (eR (op V.unop.left)).symm (a.val i), by
    apply (e (op V.unop.left)).injective
    change e (op V.unop.left)
      (∑ i, (eR (op V.unop.left)).symm (a.val i) •
        M.restrictₛₗ V.unop.hom.op ((e (op U)).symm (s i))) = e (op V.unop.left) 0
    have ha := a.property
    change (∑ i, a.val i • N.restrictₛₗ V.unop.hom.op (s i)) = 0 at ha
    simpa only [map_sum, he, hn, AddEquiv.apply_symm_apply,
      RingEquiv.apply_symm_apply, map_zero] using ha⟩
  left_inv a := Subtype.ext (funext fun _ ↦ (eR (op V.unop.left)).symm_apply_apply _)
  right_inv a := Subtype.ext (funext fun _ ↦ (eR (op V.unop.left)).apply_symm_apply _)
  map_add' a b := Subtype.ext (funext fun _ ↦ map_add (eR (op V.unop.left)) _ _)

/-- Let `M ≅ N` over isomorphic presheaves of rings. If the relations among sections of `M` are of
finite type, then so are those among the corresponding sections of `N`. -/
theorem relations_isFiniteType_of_sectionwiseEquiv
    {R : Cᵒᵖ ⥤ RingCat.{w}} {S : Cᵒᵖ ⥤ RingCat.{w'}}
    {M : PresheafOfModules.{m} R} {N : PresheafOfModules.{m'} S}
    (eR : ∀ V, R.obj V ≃+* S.obj V)
    (hR : ∀ {V W} (f : V ⟶ W) (a : R.obj V), eR W (R.map f a) = S.map f (eR V a))
    (e : ∀ V, M.obj V ≃+ N.obj V)
    (he : ∀ V (a : R.obj V) (x : M.obj V), e V (a • x) = eR V a • e V x)
    (hn : ∀ {V W} (f : V ⟶ W) (x : M.obj V),
      e W (M.restrictₛₗ f x) = N.restrictₛₗ f (e V x))
    {U : C} {n : ℕ} (s : Fin n → N.obj (op U))
    (h : PresheafOfModules.IsFiniteType (J.over U)
      (PresheafOfModules.relations M (fun i ↦ (e (op U)).symm (s i)))) :
    PresheafOfModules.IsFiniteType (J.over U) (PresheafOfModules.relations N s) := by
  apply DCAG.SheafOfModules.isFiniteType_of_sectionwiseEquiv
    (fun V ↦ eR (op V.unop.left)) (relationsEquiv eR e he hn s) _ _ h
  · intro V a x
    apply Subtype.ext
    funext i
    exact map_mul (eR (op V.unop.left)) a (x.val i)
  · intro V W f x
    apply Subtype.ext
    funext i
    exact hR f.unop.left.op (x.val i)

end Transport

end DCAG.SheafOfModules.CoherentLift
