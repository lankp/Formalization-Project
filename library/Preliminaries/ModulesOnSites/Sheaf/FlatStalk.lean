/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/FlatStalk.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.Basic.Finite.Sum
public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import Preliminaries.ModulesOnSites.Sheaf.ModuleStalkFunctor

/-!
# Germs of sections of sheaves of modules at a point of a site

Let `Φ` be a point of a ringed site.

## Main definitions

* `DCAG.moduleStalkGerm`, `DCAG.ringStalkGerm`: the germ of a section at a neighbourhood of `Φ`.

## Main results

* `DCAG.moduleStalkGerm_jointly_surjective`: every element of a stalk is a germ.

## References

* [Stacks Project, Tag 05VB](https://stacks.math.columbia.edu/tag/05VB)
* [Stacks Project, Tag 08FC](https://stacks.math.columbia.edu/tag/08FC)
* [Stacks Project, Tag 00HK](https://stacks.math.columbia.edu/tag/00HK)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite

universe w v u

namespace DCAG

/-! ### Common refinements of finite families of neighbourhoods -/

section Neighborhood

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}

/-- A finite family of neighbourhoods `(U i, ξ i)` of a point `Φ` of a site has a common refinement:
a neighbourhood `(V, η)` with morphisms `V ⟶ U i` carrying `η` to `ξ i`. -/
lemma exists_common_neighborhood (Φ : J.Point.{w}) {ι : Type*} [Finite ι] (U : ι → C)
    (ξ : ∀ i, Φ.fiber.obj (U i)) :
    ∃ (V : C) (η : Φ.fiber.obj V) (g : ∀ i, V ⟶ U i), ∀ i, Φ.fiber.map (g i) η = ξ i := by
  classical
  cases nonempty_fintype ι
  obtain ⟨S, hS⟩ := IsCofiltered.inf_objs_exists (C := Φ.fiber.Elements)
    (Finset.univ.image fun i ↦ Φ.fiber.elementsMk (U i) (ξ i))
  have h : ∀ i, Nonempty (S ⟶ Φ.fiber.elementsMk (U i) (ξ i)) := fun i ↦
    hS (Finset.mem_image_of_mem _ (Finset.mem_univ i))
  exact ⟨S.obj, S.val, fun i ↦ (h i).some.hom, fun i ↦ (h i).some.map_val⟩

/-- Two finite families of neighbourhoods of a point of a site have a common refinement. -/
lemma exists_common_neighborhood₂ (Φ : J.Point.{w}) {ι κ : Type*} [Finite ι] [Finite κ]
    (U : ι → C) (U' : κ → C) (ξ : ∀ i, Φ.fiber.obj (U i)) (ξ' : ∀ j, Φ.fiber.obj (U' j)) :
    ∃ (V : C) (η : Φ.fiber.obj V) (g : ∀ i, V ⟶ U i) (g' : ∀ j, V ⟶ U' j),
      (∀ i, Φ.fiber.map (g i) η = ξ i) ∧ ∀ j, Φ.fiber.map (g' j) η = ξ' j := by
  obtain ⟨V, η, g, hg⟩ := exists_common_neighborhood Φ (Sum.elim U U')
    (fun i ↦ match i with | .inl i => ξ i | .inr j => ξ' j)
  obtain ⟨g₁, hg₁⟩ : ∃ g₁ : ∀ i, V ⟶ U i, ∀ i, Φ.fiber.map (g₁ i) η = ξ i :=
    ⟨fun i ↦ g (.inl i), fun i ↦ hg (.inl i)⟩
  obtain ⟨g₂, hg₂⟩ : ∃ g₂ : ∀ j, V ⟶ U' j, ∀ j, Φ.fiber.map (g₂ j) η = ξ' j :=
    ⟨fun j ↦ g (.inr j), fun j ↦ hg (.inr j)⟩
  exact ⟨V, η, g₁, g₂, hg₁, hg₂⟩

end Neighborhood

/-! ### The germ maps into the stalks of a ringed site -/

section Germs

variable {C : Type u} [Category.{v} C] [LocallySmall.{w} C]
  {J : GrothendieckTopology C} [J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
  (Φ : J.Point.{w}) (O : Sheaf J CommRingCat.{w})
  (F : SheafOfModules.{w} (commRingSheafToRingSheaf O))

/-- The germ at a neighbourhood `(U, ξ)` of `Φ` of a section of `F` over `U`, in the stalk of `F` as
a module over the stalk of the structure sheaf. -/
noncomputable def moduleStalkGerm (U : C) (ξ : Φ.fiber.obj U) :
    F.val.obj (op U) →+ moduleStalk Φ O F :=
  toPresheafModuleFiber Φ F.val U ξ

/-- The germ at a neighbourhood `(U, ξ)` of a point `Φ` of a section of the structure sheaf over
`U`, as an element of the stalk of the structure sheaf taken in commutative rings. -/
noncomputable def ringStalkGerm (U : C) (ξ : Φ.fiber.obj U) :
    (commRingSheafToRingSheaf O).obj.obj (op U) →+*
      (Φ.presheafFiber (A := CommRingCat.{w})).obj O.obj :=
  (Φ.toPresheafFiber U ξ O.obj).hom

/-- The comparison from the stalk of the structure sheaf computed in commutative rings to the stalk
of its underlying sheaf of rings. -/
noncomputable def ringStalkComparison :
    (Φ.presheafFiber (A := CommRingCat.{w})).obj O.obj →+*
      (Φ.presheafFiber (A := RingCat.{w})).obj (commRingSheafToRingSheaf O).obj :=
  (commRingSheafFiberIso Φ O).inv.hom

/-- The comparison map takes the germ of a section of the structure sheaf computed in commutative
rings to its germ computed in rings. -/
lemma ringStalkComparison_ringStalkGerm (U : C) (ξ : Φ.fiber.obj U)
    (a : (commRingSheafToRingSheaf O).obj.obj (op U)) :
    ringStalkComparison Φ O (ringStalkGerm Φ O U ξ a)
      = Φ.toPresheafFiber U ξ (commRingSheafToRingSheaf O).obj a := by
  have h := Φ.toPresheafFiber_presheafFiberCompIso_hom_app
      (F := forget₂ CommRingCat.{w} RingCat.{w}) U ξ O.obj
  have h2 : (commRingSheafFiberIso Φ O).hom.hom
      (Φ.toPresheafFiber U ξ (commRingSheafToRingSheaf O).obj a)
      = ringStalkGerm Φ O U ξ a := ConcreteCategory.congr_hom h a
  rw [← congrArg (ringStalkComparison Φ O) h2]
  exact ConcreteCategory.congr_hom (commRingSheafFiberIso Φ O).hom_inv_id _

/-- The germ of `a • m` is the germ of `a` acting on the germ of `m`. -/
lemma moduleStalkGerm_smul (U : C) (ξ : Φ.fiber.obj U)
    (a : (commRingSheafToRingSheaf O).obj.obj (op U)) (m : F.val.obj (op U)) :
    moduleStalkGerm Φ O F U ξ (a • m)
      = ringStalkGerm Φ O U ξ a • moduleStalkGerm Φ O F U ξ m := by
  have key : toPresheafModuleFiber Φ F.val U ξ (a • m)
      = ringStalkComparison Φ O (ringStalkGerm Φ O U ξ a) •
          toPresheafModuleFiber Φ F.val U ξ m := by
    rw [ringStalkComparison_ringStalkGerm]
    exact toPresheafModuleFiber_smul Φ F.val U ξ a m
  exact key

/-- Germs of sections of a sheaf of modules are compatible with restriction along a morphism of
neighbourhoods. -/
lemma moduleStalkGerm_restrict {V U : C} (g : V ⟶ U) (η : Φ.fiber.obj V)
    (m : F.val.obj (op U)) :
    moduleStalkGerm Φ O F V η ((F.val.map g.op).hom m)
      = moduleStalkGerm Φ O F U (Φ.fiber.map g η) m :=
  (toPresheafModuleFiber_w Φ F.val g η m).symm

omit [LocallySmall.{w} C] in
/-- Germs of sections of the structure sheaf are compatible with restriction along a morphism of
neighbourhoods. -/
lemma ringStalkGerm_restrict {V U : C} (g : V ⟶ U) (η : Φ.fiber.obj V)
    (a : (commRingSheafToRingSheaf O).obj.obj (op U)) :
    ringStalkGerm Φ O V η (((commRingSheafToRingSheaf O).obj.map g.op).hom a)
      = ringStalkGerm Φ O U (Φ.fiber.map g η) a :=
  Φ.toPresheafFiber_w_apply g η O.obj a

/-- Every element of the stalk of a sheaf of modules is a germ. -/
lemma moduleStalkGerm_jointly_surjective (m : moduleStalk Φ O F) :
    ∃ (U : C) (ξ : Φ.fiber.obj U) (s : F.val.obj (op U)),
      moduleStalkGerm Φ O F U ξ s = m :=
  toPresheafModuleFiber_jointly_surjective Φ F.val m

/-- Every element of the stalk of the structure sheaf is a germ. -/
lemma ringStalkGerm_jointly_surjective
    (r : (Φ.presheafFiber (A := CommRingCat.{w})).obj O.obj) :
    ∃ (U : C) (ξ : Φ.fiber.obj U) (a : (commRingSheafToRingSheaf O).obj.obj (op U)),
      ringStalkGerm Φ O U ξ a = r :=
  Φ.toPresheafFiber_jointly_surjective (P := O.obj) r

end Germs

end DCAG
