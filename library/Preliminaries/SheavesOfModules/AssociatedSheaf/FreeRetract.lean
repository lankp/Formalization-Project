/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Topology/Sheaves/Modules/AssociatedSheaf/FreeRetract.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.Topology.Sheaves.Module
public import Preliminaries.ModulesOnSites.Sheaf.FreeSectionsTuples
public import Preliminaries.SheavesOfModules.AssociatedSheaf.FreeMatrix
public import Preliminaries.SheavesOfModules.FlatFinitePresentation
import Preliminaries.Tags.StacksAttribute

/-!
# A retract of a finite free sheaf of modules is the associated sheaf of a finite projective
module

Let `(X, 𝒪_X)` be a ringed space and let `F` be a sheaf of `𝒪_X`-modules which, on an open `U`,
is a retract of `𝒪_U^{⊕n}`. Stacks 08BL supplies exactly such a `U` around every point of a flat
sheaf of modules of finite presentation. This file identifies `F` on `U` with construction (3) of
Stacks 01BH applied to a finite projective module over `𝒪_X(U)`, namely to `Γ(U, F)` itself.

The argument is the one that makes the adjunction of Stacks 01BH(4) do the work. Write `ℱ_•` for
construction (3) and `Γ` for global sections with scalars restricted along `α`, so that
`ℱ_• ⊣ Γ`. The unit of that adjunction is an isomorphism at a finite free module, because the
free sheaf of modules on a finite index type has tuples for its sections
(`DCAG.SheafOfModules.freeSectionsIso`) and is the associated sheaf of the free module
(`DCAG.AssociatedSheaf.freeIsoAssociatedSheaf`). By the triangle identity the counit is then an
isomorphism at `ℱ_{R^n}`, hence at the free sheaf `𝒪^{⊕n}`, and the counit-isomorphism property
passes to retracts: a retract of an isomorphism in the arrow category is an isomorphism, with the
inverse read off the retraction. The counit at `F` *is* the comparison `ℱ_{Γ(F)} ≅ F`, and
applying `Γ` to the retraction exhibits `Γ(F)` as a direct summand of a finite free module, so it
is finite and projective.

## Main results

* `DCAG.AssociatedSheaf.unit_free_apply` and `DCAG.AssociatedSheaf.isIso_unit_free`: the unit
  of the adjunction of Stacks 01BH(4) at a finite free module, computed on sections and shown to
  be an isomorphism.
* `DCAG.AssociatedSheaf.isIso_counit_of_retract`, `isIso_counit_of_iso`, `isIso_counit_map`: the
  counit of an arbitrary adjunction is an isomorphism at a retract of, or at an object isomorphic
  to, an object where it is one, and it is one at the image of the left adjoint wherever the unit
  is.

## Implementation notes

*Which ambient category.* The statement on an open `U` is given on the restricted ringed space
`U`, not on the slice site over `U`. That is forced rather than chosen: construction (3) is
defined only for a ringed space, since its input is a ring map `R → Γ(X, 𝒪_X)` into the sections
over a terminal object, so `ℱ_M` cannot be written on the slice site at all without being carried
back along an equivalence. The spelling chosen is also the one Stacks 01BK already uses
(`DCAG.AssociatedSheaf.exists_open_associatedSheaf_iso`), so no transport is needed to compare
the two. Mathlib's `TopologicalSpace.Opens.sheafOfModulesEquivOver` is the equivalence between
the two ambient categories; `restrictOverFreeIso` and `restrictOverRetract` carry 08BL's retract
across it, and `exists_associatedSheaf_iso_of_retract_free_over` carries the conclusion back for
consumers phrased on the slice, such as the descent of invertibility along a covering
(`DCAG.InvertibleLocallyFree.InvertibleIsLocal`, which is stated at `M.over (X i)`).

*Which spelling of the structure sheaf.* The free sheaves of modules and the retract supplied by
Stacks 08BL are stated over `structureSheafRing X`, whereas construction (3) and its adjunction are
stated over `structureSheafRing X`. The two agree definitionally, but only at default transparency:
`structureSheafRing` is semireducible, so typeclass inference, which unfolds neither it nor
`sheafCompose`, does not see through it. So wherever a step needs an *instance* rather than a type
ascription — the evaluation of `freeIsoAssociatedSheaf` in `isIso_unit_free`, the counit at the
free sheaf in `isIso_counit_of_retract_free`, the `change` in `freeSection_val_top` — the ring
sheaf is written the way the term being searched for writes it, and the conversion between the two
spellings is left to the ascribed type, where default transparency is available.

*No matrix description is needed.* The argument never names the idempotent of `End (𝒪^{⊕n})`
cutting out `F`: the only input beyond the adjunction is the sections of a finite free sheaf of
modules, and no presentation of `F` is used, so
`DCAG.AssociatedSheaf.exists_associatedSheaf_iso_of_unit_matrix` is not needed.

*No Stacks attribute.* These are steps inside the proof of Stacks 0FJN, not a tagged statement of
their own; the module over which the sheaf is associated is produced, not assumed, so none of
these carries a hypothesis the source does not.

## References

* [Stacks Project, Tag 01BH](https://stacks.math.columbia.edu/tag/01BH)
* [Stacks Project, Tag 01BK](https://stacks.math.columbia.edu/tag/01BK)
* [Stacks Project, Tag 08BL](https://stacks.math.columbia.edu/tag/08BL)
* [Stacks Project, Tag 0FJN](https://stacks.math.columbia.edu/tag/0FJN)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace

namespace DCAG.AssociatedSheaf

universe u

attribute [local instance] hasModuleSheafify moduleSheafifyWEqualsLocallyBijective

variable (X : RingedSpace.{u, u})

variable (I : Type u)

/-- The tautological section of a free sheaf of modules on the whole space is the image of `1`
under the corresponding inclusion. -/
lemma freeSection_val_top (i : I) :
    (SheafOfModules.freeSection (R := structureSheafRing X) (I := I) i).val (op ⊤) =
      freeUnitTop X i := by
  change (SheafOfModules.ιFree (R := structureSheafRing X) (I := I) i ≫
      𝟙 (SheafOfModules.free I)).val.app (op ⊤)
      (1 : (structureSheafRing X).obj.obj (op ⊤)) = _
  rw [Category.comp_id]

section Fintype

variable {R : Type u} [CommRing R] (α : R →+* X.presheaf.obj (op ⊤)) [Fintype I] [DecidableEq I]

/-- The unit of the tensor-sheafification adjunction at a finite free module, read through the
comparison of the free sheaf of modules with the associated sheaf of a free module: a finitely
supported family is sent to the tuple of its values, pushed along `α`. -/
lemma unit_free_apply (f : I →₀ R) :
    (associatedSheafAdjunction.{u, u} X α).unit.app ((ModuleCat.free R).obj I) f =
      (freeIsoAssociatedSheaf X α I).hom.val.app (op ⊤)
        ((DCAG.SheafOfModules.freeSectionsIso (R := structureSheafRing X) I (op ⊤)).hom
          (fun i ↦ α (f i))) := by
  have step : ∀ i : I,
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

/-- **The unit of the tensor-sheafification adjunction is an isomorphism at a finite free
module.** -/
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

/-- **The counit of an adjunction is an isomorphism at every retract of an object where it is
one.** The inverse is read off the retraction. -/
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

/-- The counit of an adjunction is an isomorphism at an object isomorphic to one where it is
one. -/
lemma isIso_counit_of_iso (adj : Lf ⊣ Gf) {A B : D} (e : A ≅ B)
    [IsIso (adj.counit.app B)] : IsIso (adj.counit.app A) :=
  isIso_counit_of_retract adj ⟨e.hom, e.inv, e.hom_inv_id⟩

/-- Where the unit of an adjunction is an isomorphism, so is the counit at the image of the left
adjoint: the two are inverse to each other by the triangle identity. -/
lemma isIso_counit_map (adj : Lf ⊣ Gf) (A : C) [IsIso (adj.unit.app A)] :
    IsIso (adj.counit.app (Lf.obj A)) := by
  have h : Lf.map (adj.unit.app A) ≫ adj.counit.app (Lf.obj A) = 𝟙 (Lf.obj A) :=
    adj.left_triangle_components A
  rw [← IsIso.inv_eq_of_hom_inv_id h]
  infer_instance

end Counit

section Global

variable [Finite I] (F : SheafOfModules.{u} (structureSheafRing X))

/-- The free module on a finite type is a finite module. -/
instance moduleFinite_free :
    Module.Finite (X.presheaf.obj (op ⊤))
      ((ModuleCat.free (X.presheaf.obj (op ⊤) : Type u)).obj I) :=
  inferInstanceAs (Module.Finite (X.presheaf.obj (op ⊤))
    (I →₀ (X.presheaf.obj (op ⊤) : Type u)))

/-- The free module on a type is a projective module. -/
instance moduleProjective_free :
    Module.Projective (X.presheaf.obj (op ⊤))
      ((ModuleCat.free (X.presheaf.obj (op ⊤) : Type u)).obj I) :=
  inferInstanceAs (Module.Projective (X.presheaf.obj (op ⊤))
    (I →₀ (X.presheaf.obj (op ⊤) : Type u)))

/-- The counit of the tensor-sheafification adjunction is an isomorphism at a retract of a finite
free sheaf of modules. -/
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
