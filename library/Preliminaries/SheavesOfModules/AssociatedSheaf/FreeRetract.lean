/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Topology/Sheaves/Modules/AssociatedSheaf/FreeRetract.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.RingTheory.PicardGroup
public import Preliminaries.ModulesOnSites.Sheaf.FreeSectionsTuples
public import Preliminaries.SheavesOfModules.AssociatedSheaf.FreeMatrix

/-!
# Retracts of finite free modules as associated sheaves

## Main results

* `DCAG.AssociatedSheaf.isIso_unit_free`: the unit of the adjunction `associatedSheafAdjunction` is
  an isomorphism at a finite free module.
* `DCAG.AssociatedSheaf.isIso_counit_of_retract_free`: the counit of the adjunction
  `associatedSheafAdjunction` is an isomorphism at a retract of a finite free sheaf of modules.

## References

* [Stacks Project, Tag 01BH](https://stacks.math.columbia.edu/tag/01BH)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace

namespace DCAG.AssociatedSheaf

universe u

attribute [local instance] hasModuleSheafify moduleSheafifyWEqualsLocallyBijective

variable (X : RingedSpace.{u, u})

variable (I : Type u)

/-- The basis sections of a free sheaf of modules are the images of `1`. -/
lemma freeSection_val_top (i : I) :
    (SheafOfModules.freeSection (R := structureSheafRing X) (I := I) i).val (op ⊤) =
      freeUnitTop X i := by
  change (SheafOfModules.ιFree (R := structureSheafRing X) (I := I) i ≫
      𝟙 (SheafOfModules.free I)).val.app (op ⊤)
      (1 : (structureSheafRing X).obj.obj (op ⊤)) = _
  rw [Category.comp_id]

section Fintype

variable {R : Type u} [CommRing R] (α : R →+* X.presheaf.obj (op ⊤)) [Fintype I] [DecidableEq I]

omit [Fintype I] [DecidableEq I] in
/-- The unit of the adjunction `associatedSheafAdjunction` at a multiple of a basis vector. -/
private theorem unit_free_single (f : I →₀ R) :
    ∀ i : I,
      (associatedSheafAdjunction.{u, u} X α).unit.app ((ModuleCat.free R).obj I)
          (Finsupp.single i (f i)) =
        (freeIsoAssociatedSheaf X α I).hom.val.app (op ⊤)
          (smulTop X (SheafOfModules.free (R := structureSheafRing X) I) (α (f i))
            (freeUnitTop X i)) := by
  intro i
  refine Eq.trans (congrArg (fun x : (ModuleCat.free R).obj I ↦
    (associatedSheafAdjunction.{u, u} X α).unit.app ((ModuleCat.free R).obj I) x)
    (show Finsupp.single i (f i) = (f i) • Finsupp.single i (1 : R) by simp)) ?_
  refine Eq.trans (((associatedSheafAdjunction.{u, u} X α).unit.app
    ((ModuleCat.free R).obj I)).hom.map_smul (f i) (Finsupp.single i (1 : R))) ?_
  refine Eq.trans (smul_globalSections X α
    ((associatedSheafFunctor.{u, u} X α).obj ((ModuleCat.free R).obj I)) (f i) _) ?_
  refine Eq.trans (congrArg (fun y ↦ smulTop X ((associatedSheafFunctor.{u, u} X α).obj
    ((ModuleCat.free R).obj I)) (α (f i)) y)
    (freeIsoAssociatedSheaf_hom_app_top X α I i).symm) ?_
  exact (((freeIsoAssociatedSheaf X α I).hom.val.app (op ⊤)).hom.map_smul _ _).symm

/-- The unit of the adjunction `associatedSheafAdjunction` at a finite free module. -/
lemma unit_free_apply (f : I →₀ R) :
    (associatedSheafAdjunction.{u, u} X α).unit.app ((ModuleCat.free R).obj I) f =
      (freeIsoAssociatedSheaf X α I).hom.val.app (op ⊤)
        ((DCAG.SheafOfModules.freeSectionsIso (R := structureSheafRing X) I (op ⊤)).hom
          (fun i ↦ α (f i))) := by
  have step := unit_free_single X I α f
  refine Eq.trans (congrArg (fun x : (ModuleCat.free R).obj I ↦
    (associatedSheafAdjunction.{u, u} X α).unit.app ((ModuleCat.free R).obj I) x)
    (Finsupp.univ_sum_single f).symm) ?_
  refine Eq.trans (map_sum ((associatedSheafAdjunction.{u, u} X α).unit.app
    ((ModuleCat.free R).obj I)).hom _ _) ?_
  refine Eq.trans (Finset.sum_congr rfl fun i _ ↦ step i) ?_
  refine Eq.trans (map_sum ((freeIsoAssociatedSheaf X α I).hom.val.app (op ⊤)).hom _ _).symm ?_
  refine congrArg (fun y ↦ (freeIsoAssociatedSheaf X α I).hom.val.app (op ⊤) y) ?_
  refine Eq.trans (Finset.sum_congr rfl fun i _ ↦
    congrArg (smulTop X (SheafOfModules.free (R := structureSheafRing X) I) (α (f i)))
      (freeSection_val_top X I i).symm) ?_
  exact (DCAG.SheafOfModules.freeSectionsIso_hom_apply
    (R := structureSheafRing X) I (op ⊤) (fun i ↦ α (f i))).symm

end Fintype

/-- The unit of the adjunction `associatedSheafAdjunction` is an isomorphism at a finite free
module. -/
lemma isIso_unit_free [Finite I] :
    IsIso ((associatedSheafAdjunction.{u, u} X (RingHom.id (X.presheaf.obj (op ⊤)))).unit.app
      ((ModuleCat.free (X.presheaf.obj (op ⊤) : Type u)).obj I)) := by
  classical
  obtain ⟨_⟩ := nonempty_fintype I
  rw [ConcreteCategory.isIso_iff_bijective]
  have hc : Function.Bijective
      ((freeIsoAssociatedSheaf X (RingHom.id (X.presheaf.obj (op ⊤))) I).hom.val.app (op ⊤)) :=
    ConcreteCategory.bijective_of_isIso
      ((SheafOfModules.evaluation (structureSheafRing X) (op ⊤)).map
        (freeIsoAssociatedSheaf X (RingHom.id (X.presheaf.obj (op ⊤))) I).hom)
  have hs : Function.Bijective
      ((DCAG.SheafOfModules.freeSectionsIso (R := structureSheafRing X) I (op ⊤)).hom) :=
    ConcreteCategory.bijective_of_isIso _
  have h := (hc.comp hs).comp
    (Finsupp.equivFunOnFinite (α := I) (M := (X.presheaf.obj (op ⊤) : Type u))).bijective
  have key := unit_free_apply X I (RingHom.id (X.presheaf.obj (op ⊤)))
  refine ⟨fun {a b} hab ↦ h.1 ((key a).symm.trans (hab.trans (key b))), fun y ↦ ?_⟩
  obtain ⟨a, ha⟩ := h.2 y
  exact ⟨a, (key a).trans ha⟩

section Counit

variable {C : Type*} [Category C] {D : Type*} [Category D] {Lf : C ⥤ D} {Gf : D ⥤ C}

/-- The counit of an adjunction is an isomorphism at a retract of an object where it is one. -/
lemma isIso_counit_of_retract (adj : Lf ⊣ Gf) {A B : D} (ρ : Retract A B)
    [IsIso (adj.counit.app B)] : IsIso (adj.counit.app A) := by
  have hnat : ∀ {A' B' : D} (g : A' ⟶ B'),
      Lf.map (Gf.map g) ≫ adj.counit.app B' = adj.counit.app A' ≫ g :=
    fun g ↦ adj.counit.naturality g
  refine ⟨ρ.i ≫ inv (adj.counit.app B) ≫ Lf.map (Gf.map ρ.r), ?_, ?_⟩
  · rw [← Category.assoc, ← hnat ρ.i, Category.assoc, IsIso.hom_inv_id_assoc,
      ← Functor.map_comp, ← Functor.map_comp, ρ.retract, Gf.map_id, Lf.map_id]
    rfl
  · rw [Category.assoc, Category.assoc, hnat ρ.r, IsIso.inv_hom_id_assoc]
    exact ρ.retract

/-- The counit of an adjunction is an isomorphism at an object isomorphic to one where it is one. -/
lemma isIso_counit_of_iso (adj : Lf ⊣ Gf) {A B : D} (e : A ≅ B)
    [IsIso (adj.counit.app B)] : IsIso (adj.counit.app A) :=
  isIso_counit_of_retract adj ⟨e.hom, e.inv, e.hom_inv_id⟩

/-- If the unit of an adjunction `L ⊣ R` is an isomorphism at `A`, then the counit is one at `L A`.
-/
lemma isIso_counit_map (adj : Lf ⊣ Gf) (A : C) [IsIso (adj.unit.app A)] :
    IsIso (adj.counit.app (Lf.obj A)) := by
  have h : Lf.map (adj.unit.app A) ≫ adj.counit.app (Lf.obj A) = 𝟙 (Lf.obj A) :=
    adj.left_triangle_components A
  rw [← IsIso.inv_eq_of_hom_inv_id h]
  infer_instance

end Counit

section Global

variable [Finite I] (F : SheafOfModules.{u} (structureSheafRing X))

/-- The free module on a finite type is finite. -/
instance moduleFinite_free :
    Module.Finite (X.presheaf.obj (op ⊤))
      ((ModuleCat.free (X.presheaf.obj (op ⊤) : Type u)).obj I) :=
  inferInstanceAs (Module.Finite (X.presheaf.obj (op ⊤))
    (I →₀ (X.presheaf.obj (op ⊤) : Type u)))

/-- The counit of the adjunction `associatedSheafAdjunction` is an isomorphism at a retract of a
finite free sheaf of modules. -/
lemma isIso_counit_of_retract_free (ρ : Retract F (SheafOfModules.free I)) :
    IsIso ((associatedSheafAdjunction.{u, u} X
      (RingHom.id (X.presheaf.obj (op ⊤)))).counit.app F) := by
  have := isIso_unit_free X I
  have := isIso_counit_map (associatedSheafAdjunction.{u, u} X
    (RingHom.id (X.presheaf.obj (op ⊤))))
      ((ModuleCat.free (X.presheaf.obj (op ⊤) : Type u)).obj I)
  have : IsIso ((associatedSheafAdjunction.{u, u} X
      (RingHom.id (X.presheaf.obj (op ⊤)))).counit.app
        (SheafOfModules.free (R := structureSheafRing X) I)) :=
    isIso_counit_of_iso (associatedSheafAdjunction.{u, u} X
      (RingHom.id (X.presheaf.obj (op ⊤))))
        (freeIsoAssociatedSheaf X (RingHom.id (X.presheaf.obj (op ⊤))) I)
  exact isIso_counit_of_retract _ ρ

end Global

end DCAG.AssociatedSheaf

end
