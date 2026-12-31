/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/Point/ModuleStalkOver.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.Tags.StacksAttribute
public import Preliminaries.ModulesOnSites.Sheaf.PushforwardExact
public import Preliminaries.ModulesOnSites.Sheaf.FlatCriterion
public import Preliminaries.Categories.Functor.Bifunctor
public import Mathlib.RingTheory.Flat.CategoryTheory
public import Mathlib.CategoryTheory.Sites.Abelian
public import Mathlib.CategoryTheory.Abelian.ShortExact
public import Mathlib.CategoryTheory.Abelian.Pseudoelements
public import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.SheafOfModules
public import Mathlib.Algebra.Category.ModuleCat.AB
public import Mathlib.CategoryTheory.Comma.LocallySmall
public import Preliminaries.ModulesOnSites.Sheaf.StalkSemilinearComparison
public import Preliminaries.SitesAndSheaves.Point.LocalizedPoint

/-!
# Stalks of sheaves of modules on a localized site

Let `Φ` be a point of a site `C`, `V` an object of `C` and `q` in the fibre of `V`. The stalk at
`Φ` of a sheaf of rings `O` or a sheaf of `O`-modules is the stalk at `Φ.over q` of its
restriction to `C/V`.

## Main definitions

* `DCAG.ringStalkOverEquiv`: the isomorphism of the stalks of `O`.
* `DCAG.moduleStalkOverAddEquiv`: the isomorphism of the stalks of a sheaf of modules, as groups.
* `DCAG.moduleStalkOverIso`, `DCAG.sheafModuleFiberOverIso`: the same as modules, and naturally in
  the sheaf.

## Main results

* `DCAG.moduleStalkOverAddEquiv_smul`: the isomorphism of the stalks of a sheaf of modules is
  semilinear.

## References

* [Stacks Project, Tag 04H2](https://stacks.math.columbia.edu/tag/04H2)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite

universe w v u u' v'

namespace CategoryTheory.GrothendieckTopology.Point

variable {C : Type u} [Category.{v} C] [LocallySmall.{w} C] {J : GrothendieckTopology C}
  (Φ : J.Point.{w}) {V : C} (q : Φ.fiber.obj V)
  (A : Type u') [Category.{v'} A] [HasColimitsOfSize.{w, w} A]

/-- The isomorphism of the fibres at `Φ.over q` and at `Φ` sends the germ of a section to its germ.
-/
@[reassoc]
lemma toPresheafFiber_comp_presheafFiberOverIso_hom_app (P : Cᵒᵖ ⥤ A) (W : Over V)
    (y : (Φ.over q).fiber.obj W) :
    (Φ.over q).toPresheafFiber W y ((Over.forget V).op ⋙ P) ≫
        (presheafFiberOverIso Φ q A).hom.app P =
      Φ.toPresheafFiber W.left y.val P :=
  Functor.Final.ι_colimitIso_hom (overElements Φ q).op
    ((Functor.Elements.π Φ.fiber).op ⋙ P) (op ((Φ.over q).fiber.elementsMk W y))

end CategoryTheory.GrothendieckTopology.Point

namespace DCAG

variable {C : Type u} [Category.{v} C] [LocallySmall.{w} C] {J : GrothendieckTopology C}
  (Φ : J.Point.{w}) {V : C} (q : Φ.fiber.obj V)

section Ring

variable (O : Sheaf J CommRingCat.{w})

/-- The stalk at `Φ` of a sheaf of commutative rings is the stalk at `Φ.over q` of its restriction
to `C/V`. -/
def ringStalkOverEquiv :
    (Φ.presheafFiber (A := CommRingCat.{w})).obj O.obj ≃+*
      ((Φ.over q).presheafFiber (A := CommRingCat.{w})).obj (O.over V).obj :=
  ((GrothendieckTopology.Point.presheafFiberOverIso Φ q CommRingCat.{w}).app
    O.obj).symm.commRingCatIsoToRingEquiv

/-- The isomorphism `ringStalkOverEquiv` sends the germ of a section at `Φ` to its germ at `Φ.over
q`. -/
lemma ringStalkOverEquiv_toPresheafFiber (W : Over V) (y : (Φ.over q).fiber.obj W)
    (s : O.obj.obj (op W.left)) :
    ringStalkOverEquiv Φ q O (Φ.toPresheafFiber W.left y.val O.obj s) =
      (Φ.over q).toPresheafFiber W y (O.over V).obj s := by
  have h := ConcreteCategory.congr_hom
    (GrothendieckTopology.Point.toPresheafFiber_comp_presheafFiberOverIso_hom_app Φ q
      CommRingCat.{w} O.obj W y) s
  change ((GrothendieckTopology.Point.presheafFiberOverIso Φ q CommRingCat.{w}).app
    O.obj).inv _ = _
  rw [← h]
  exact ConcreteCategory.congr_hom
    ((GrothendieckTopology.Point.presheafFiberOverIso Φ q CommRingCat.{w}).app O.obj).hom_inv_id
    _

/-- The inverse of `ringStalkOverEquiv` sends the germ of a section at `Φ.over q` to its germ at
`Φ`. -/
lemma ringStalkOverEquiv_symm_toPresheafFiber (W : Over V) (y : (Φ.over q).fiber.obj W)
    (s : O.obj.obj (op W.left)) :
    (ringStalkOverEquiv Φ q O).symm ((Φ.over q).toPresheafFiber W y (O.over V).obj s) =
      Φ.toPresheafFiber W.left y.val O.obj s := by
  rw [RingEquiv.symm_apply_eq, ringStalkOverEquiv_toPresheafFiber]

end Ring

section Module

variable (O : Sheaf J CommRingCat.{w}) [J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
  [(J.over V).HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]

/-- The stalk at `Φ.over q` of the restriction of a sheaf of modules to `C/V` is its stalk at `Φ`,
as an isomorphism of abelian groups. -/
def moduleStalkOverAddIso (M : SheafOfModules.{w} (commRingSheafToRingSheaf O)) :
    (forget₂ _ AddCommGrpCat.{w}).obj ((ModuleCat.restrictScalars
        (ringStalkOverEquiv Φ q O).toRingHom).obj
      (moduleStalk (Φ.over q) (O.over V)
        ((SheafOfModules.overFunctor (commRingSheafToRingSheaf O) V).obj M))) ≅
      (forget₂ _ AddCommGrpCat.{w}).obj (moduleStalk Φ O M) :=
  (Iso.refl _ : (forget₂ _ AddCommGrpCat.{w}).obj ((ModuleCat.restrictScalars
        (ringStalkOverEquiv Φ q O).toRingHom).obj
      (moduleStalk (Φ.over q) (O.over V)
        ((SheafOfModules.overFunctor (commRingSheafToRingSheaf O) V).obj M))) ≅
    (forget₂ _ AddCommGrpCat.{w}).obj
      (moduleStalk (Φ.over q) (O.over V)
        ((SheafOfModules.overFunctor (commRingSheafToRingSheaf O) V).obj M))) ≪≫
  (Iso.refl _ : (forget₂ _ AddCommGrpCat.{w}).obj
      (moduleStalk (Φ.over q) (O.over V)
        ((SheafOfModules.overFunctor (commRingSheafToRingSheaf O) V).obj M)) ≅
    ((Φ.over q).presheafFiber (A := AddCommGrpCat.{w})).obj
      ((SheafOfModules.overFunctor (commRingSheafToRingSheaf O) V).obj M).val.presheaf) ≪≫
  (Iso.refl _ : ((Φ.over q).presheafFiber (A := AddCommGrpCat.{w})).obj
      ((SheafOfModules.overFunctor (commRingSheafToRingSheaf O) V).obj M).val.presheaf ≅
    ((Φ.over q).presheafFiber (A := AddCommGrpCat.{w})).obj
      ((Over.forget V).op ⋙ M.val.presheaf)) ≪≫
  ((GrothendieckTopology.Point.presheafFiberOverIso Φ q AddCommGrpCat.{w}).app M.val.presheaf :
    ((Φ.over q).presheafFiber (A := AddCommGrpCat.{w})).obj
      ((Over.forget V).op ⋙ M.val.presheaf) ≅
    (Φ.presheafFiber (A := AddCommGrpCat.{w})).obj M.val.presheaf) ≪≫
  (Iso.refl _ : (Φ.presheafFiber (A := AddCommGrpCat.{w})).obj M.val.presheaf ≅
    (forget₂ _ AddCommGrpCat.{w}).obj (moduleStalk Φ O M))

/-- The stalk at `Φ.over q` of the restriction of a sheaf of modules to `C/V` is its stalk at `Φ`,
as an additive equivalence. -/
def moduleStalkOverAddEquiv (M : SheafOfModules.{w} (commRingSheafToRingSheaf O)) :
    moduleStalk (Φ.over q) (O.over V)
        ((SheafOfModules.overFunctor (commRingSheafToRingSheaf O) V).obj M) ≃+
      moduleStalk Φ O M :=
  (moduleStalkOverAddIso Φ q O M).addCommGroupIsoToAddEquiv

/-- The isomorphism `moduleStalkOverAddEquiv` sends the germ of a section at `Φ.over q` to its germ
at `Φ`. -/
lemma moduleStalkOverAddEquiv_moduleStalkGerm
    (M : SheafOfModules.{w} (commRingSheafToRingSheaf O)) (W : Over V)
    (y : (Φ.over q).fiber.obj W) (m : M.val.obj (op W.left)) :
    moduleStalkOverAddEquiv Φ q O M
        (moduleStalkGerm (Φ.over q) (O.over V)
          ((SheafOfModules.overFunctor (commRingSheafToRingSheaf O) V).obj M) W y m) =
      moduleStalkGerm Φ O M W.left y.val m := by
  change ((GrothendieckTopology.Point.presheafFiberOverIso Φ q AddCommGrpCat.{w}).app
      M.val.presheaf).hom
      ((Φ.over q).toPresheafFiber W y ((Over.forget V).op ⋙ M.val.presheaf) m) =
    Φ.toPresheafFiber W.left y.val M.val.presheaf m
  exact ConcreteCategory.congr_hom
    (GrothendieckTopology.Point.toPresheafFiber_comp_presheafFiberOverIso_hom_app Φ q
      AddCommGrpCat.{w} M.val.presheaf W y) m

/-- The isomorphism `moduleStalkOverAddEquiv` is compatible with the products of germs of functions
and sections. -/
lemma moduleStalkOverAddEquiv_toPresheafFiber_smul
    (M : SheafOfModules.{w} (commRingSheafToRingSheaf O)) (W : Over V)
    (y : (Φ.over q).fiber.obj W) (s : (commRingSheafToRingSheaf O).obj.obj (op W.left))
    (m : M.val.obj (op W.left)) :
    moduleStalkOverAddEquiv Φ q O M
        ((Φ.over q).toPresheafFiber W y (O.over V).obj s •
          moduleStalkGerm (Φ.over q) (O.over V)
            ((SheafOfModules.overFunctor (commRingSheafToRingSheaf O) V).obj M) W y m) =
      Φ.toPresheafFiber W.left y.val O.obj s • moduleStalkGerm Φ O M W.left y.val m := by
  have h₁ := moduleStalkGerm_smul (Φ.over q) (O.over V)
    ((SheafOfModules.overFunctor (commRingSheafToRingSheaf O) V).obj M) W y s m
  have h₂ := moduleStalkGerm_smul Φ O M W.left y.val s m
  have h₃ := moduleStalkOverAddEquiv_moduleStalkGerm Φ q O M W y (s • m)
  exact (congrArg (moduleStalkOverAddEquiv Φ q O M) h₁.symm).trans (h₃.trans h₂)

/-- The isomorphism `moduleStalkOverAddEquiv` is semilinear over the isomorphism of the stalks of
`O`. -/
lemma moduleStalkOverAddEquiv_smul (M : SheafOfModules.{w} (commRingSheafToRingSheaf O))
    (r : ((Φ.over q).presheafFiber (A := CommRingCat.{w})).obj (O.over V).obj)
    (n : moduleStalk (Φ.over q) (O.over V)
      ((SheafOfModules.overFunctor (commRingSheafToRingSheaf O) V).obj M)) :
    moduleStalkOverAddEquiv Φ q O M (r • n) =
      (ringStalkOverEquiv Φ q O).symm r • moduleStalkOverAddEquiv Φ q O M n := by
  obtain ⟨W₁, y₁, s, rfl⟩ := (Φ.over q).toPresheafFiber_jointly_surjective
    (P := (O.over V).obj) r
  obtain ⟨W₂, y₂, m, rfl⟩ := toPresheafModuleFiber_jointly_surjective (Φ.over q)
    ((SheafOfModules.overFunctor (commRingSheafToRingSheaf O) V).obj M).val n
  obtain ⟨W, y, g₁, g₂, rfl, rfl⟩ : ∃ (W : Over V) (y : (Φ.over q).fiber.obj W)
      (g₁ : W ⟶ W₁) (g₂ : W ⟶ W₂),
      (Φ.over q).fiber.map g₁ y = y₁ ∧ (Φ.over q).fiber.map g₂ y = y₂ :=
    ⟨_, _, (IsCofiltered.minToLeft ((Φ.over q).fiber.elementsMk W₁ y₁)
        ((Φ.over q).fiber.elementsMk W₂ y₂)).1,
      (IsCofiltered.minToRight ((Φ.over q).fiber.elementsMk W₁ y₁)
        ((Φ.over q).fiber.elementsMk W₂ y₂)).1,
      (IsCofiltered.minToLeft ((Φ.over q).fiber.elementsMk W₁ y₁)
        ((Φ.over q).fiber.elementsMk W₂ y₂)).2,
      (IsCofiltered.minToRight ((Φ.over q).fiber.elementsMk W₁ y₁)
        ((Φ.over q).fiber.elementsMk W₂ y₂)).2⟩
  rw [← GrothendieckTopology.Point.toPresheafFiber_w_apply, toPresheafModuleFiber_w]
  refine (moduleStalkOverAddEquiv_toPresheafFiber_smul Φ q O M W y _ _).trans ?_
  congr 1
  · exact (ringStalkOverEquiv_symm_toPresheafFiber Φ q O W y _).symm
  · exact (moduleStalkOverAddEquiv_moduleStalkGerm Φ q O M W y _).symm

/-- The stalk at `Φ.over q` of the restriction of a sheaf of modules to `C/V`, as a module over the
stalk of `O` at `Φ`, is its stalk at `Φ`. -/
def moduleStalkOverIso (M : SheafOfModules.{w} (commRingSheafToRingSheaf O)) :
    (ModuleCat.restrictScalars (ringStalkOverEquiv Φ q O).toRingHom).obj
        (moduleStalk (Φ.over q) (O.over V)
          ((SheafOfModules.overFunctor (commRingSheafToRingSheaf O) V).obj M)) ≅
      moduleStalk Φ O M :=
  ModuleCat.isoMk (moduleStalkOverAddIso Φ q O M) (fun r ↦ by
    ext n
    have h := moduleStalkOverAddEquiv_smul Φ q O M (ringStalkOverEquiv Φ q O r) n
    rw [RingEquiv.symm_apply_apply] at h
    exact h.symm)

/-- The isomorphism `moduleStalkOverIso` sends the germ of a section at `Φ.over q` to its germ at
`Φ`. -/
lemma moduleStalkOverIso_hom_moduleStalkGerm
    (M : SheafOfModules.{w} (commRingSheafToRingSheaf O)) (W : Over V)
    (y : (Φ.over q).fiber.obj W) (m : M.val.obj (op W.left)) :
    (moduleStalkOverIso Φ q O M).hom
        (moduleStalkGerm (Φ.over q) (O.over V)
          ((SheafOfModules.overFunctor (commRingSheafToRingSheaf O) V).obj M) W y m) =
      moduleStalkGerm Φ O M W.left y.val m :=
  moduleStalkOverAddEquiv_moduleStalkGerm Φ q O M W y m

/-- Restriction of sheaves of modules to `C/V` followed by the stalk at `Φ.over q` is the stalk at
`Φ`, as an isomorphism of functors to modules over the stalk of `O` at `Φ`. -/
def sheafModuleFiberOverIso :
    SheafOfModules.overFunctor (commRingSheafToRingSheaf O) V ⋙
        sheafModuleFiberOfCommRing (Φ.over q) (O.over V) ⋙
          ModuleCat.restrictScalars (ringStalkOverEquiv Φ q O).toRingHom ≅
      sheafModuleFiberOfCommRing Φ O :=
  NatIso.ofComponents (moduleStalkOverIso Φ q O) (fun {M N} f ↦ by
    ext n
    obtain ⟨W, y, m, rfl⟩ := toPresheafModuleFiber_jointly_surjective (Φ.over q)
      ((SheafOfModules.overFunctor (commRingSheafToRingSheaf O) V).obj M).val n
    change (moduleStalkOverIso Φ q O N).hom
        ((sheafModuleFiberOfCommRing (Φ.over q) (O.over V)).map
          ((SheafOfModules.overFunctor (commRingSheafToRingSheaf O) V).map f)
          (moduleStalkGerm (Φ.over q) (O.over V) _ W y m)) =
      (sheafModuleFiberOfCommRing Φ O).map f ((moduleStalkOverIso Φ q O M).hom
        (moduleStalkGerm (Φ.over q) (O.over V) _ W y m))
    have h := moduleStalkGerm_naturality (Φ.over q) (O.over V)
      ((SheafOfModules.overFunctor (commRingSheafToRingSheaf O) V).map f) W y m
    exact (congrArg (moduleStalkOverIso Φ q O N).hom h).trans
      ((moduleStalkOverIso_hom_moduleStalkGerm Φ q O N W y _).trans
        ((moduleStalkGerm_naturality Φ O f W.left y.val m).symm.trans
          (congrArg ((sheafModuleFiberOfCommRing Φ O).map f)
            (moduleStalkOverIso_hom_moduleStalkGerm Φ q O M W y m).symm))))

end Module

end DCAG
