/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Topology/Sheaves/Modules/Colimits.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.CategoryTheory.Sites.Abelian
public import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.SheafOfModules
import Mathlib.Algebra.Category.ModuleCat.FilteredColimits
public import Mathlib.Algebra.Category.ModuleCat.Stalk
public import Mathlib.Topology.Sheaves.Skyscraper
public import Preliminaries.ModulesOnSites.Colimits
import Preliminaries.Tags.StacksAttribute

/-!
# Colimits of sheaves of modules and stalks

## Main definitions

* `AlgebraicGeometry.SheafOfModules.stalkObj`: the stalk of a sheaf of modules, as a module over the
  stalk of the sheaf of rings.
* `AlgebraicGeometry.SheafOfModules.stalkMap`: the homomorphism of stalks of a morphism of sheaves
  of modules.
* `AlgebraicGeometry.SheafOfModules.stalkFunctor`: the stalk of sheaves of modules as a functor.

## Main results

* `AlgebraicGeometry.SheafOfModules.preservesColimitsOfSize_sheafification`: sheafification of
  presheaves of modules commutes with colimits.
* `AlgebraicGeometry.SheafOfModules.germ_hom_smul`: the germ of a product `a • t` is the product of
  the germs.
* `AlgebraicGeometry.SheafOfModules.stalkFunctor_preservesColimits`: Stalks commute with colimits of
  sheaves of modules.
* `AlgebraicGeometry.SheafOfModules.preservesColimit_comp_stalkFunctor_forget`: the set of a stalk
  commutes with colimits over `ℕ`.

## References

* [Stacks Project, Tag 01AH](https://stacks.math.columbia.edu/tag/01AH)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits TopCat TopologicalSpace Opposite

universe w' w v v' u' u

add_to_stacks 01AH "colimits_exist"
  SheafOfModules.instHasColimitsOfSizeOfPresheafOfModulesObjFunctorOppositeRingCatIsSheaf

namespace AlgebraicGeometry.SheafOfModules

section Sheafification

variable {C : Type u'} [Category.{v', u'} C] {J : GrothendieckTopology C}
variable (R : Sheaf J RingCat.{u})
  [HasWeakSheafify J AddCommGrpCat.{v}]
  [J.WEqualsLocallyBijective AddCommGrpCat.{v}]

/-- Sheafification of presheaves of modules commutes with colimits. -/
theorem preservesColimitsOfSize_sheafification :
    PreservesColimitsOfSize.{w', w} (PresheafOfModules.sheafification (𝟙 R.obj)) :=
  (PresheafOfModules.sheafificationAdjunction (𝟙 R.obj)).leftAdjoint_preservesColimits

end Sheafification

section Stalks

variable {X : TopCat.{u}}
  (O : CategoryTheory.Sheaf (Opens.grothendieckTopology X) RingCat.{u}) (x : X)

/-- The stalk of a sheaf of modules, as a module over the stalk of the sheaf of rings. -/
noncomputable def stalkObj (M : _root_.SheafOfModules.{u} O) :
    ModuleCat.{u} (TopCat.Presheaf.stalk (C := RingCat.{u}) (X := X) O.obj x) :=
  ModuleCat.of (TopCat.Presheaf.stalk (C := RingCat.{u}) (X := X) O.obj x)
    (TopCat.Presheaf.stalk (C := AddCommGrpCat.{u}) (X := X) M.val.presheaf x)

/-- The germ of a product `a • t` is the product of the germs. -/
theorem germ_hom_smul (M : PresheafOfModules.{u} O.obj) (U : Opens X) (hx : x ∈ U)
    (r : O.obj.obj (op U)) (m : M.obj (op U)) :
    (TopCat.Presheaf.germ (C := AddCommGrpCat.{u}) (X := X) M.presheaf U x hx).hom (r • m) =
      (TopCat.Presheaf.germ (C := RingCat.{u}) (X := X) O.obj U x hx).hom r •
        (TopCat.Presheaf.germ (C := AddCommGrpCat.{u}) (X := X) M.presheaf U x hx).hom m :=
  PresheafOfModules.germ_ringCat_smul M x U hx r m

/-- An element of the stalk of the ring and one of the stalk of a module are germs over one
neighbourhood. -/
theorem exists_germ_eq_germ_eq {X : TopCat.{u}} {R : TopCat.Presheaf RingCat.{u} X}
    (M : PresheafOfModules.{u} R) (x : X) (r : R.stalk x)
    (s : TopCat.Presheaf.stalk (C := AddCommGrpCat.{u}) M.presheaf x) :
    ∃ (U : Opens X) (hx : x ∈ U) (a : R.obj (op U)) (m : M.obj (op U)),
      R.germ U x hx a = r ∧
        TopCat.Presheaf.germ (C := AddCommGrpCat.{u}) M.presheaf U x hx m = s := by
  obtain ⟨U, hU, a, rfl⟩ := TopCat.Presheaf.exists_germ_eq R r
  obtain ⟨V, hV, m, rfl⟩ := TopCat.Presheaf.exists_germ_eq M.presheaf s
  exact ⟨U ⊓ V, ⟨hU, hV⟩, R.map (homOfLE inf_le_left).op a,
    M.presheaf.map (homOfLE inf_le_right).op m,
    TopCat.Presheaf.germ_res_apply R (homOfLE inf_le_left) x ⟨hU, hV⟩ a,
    TopCat.Presheaf.germ_res_apply M.presheaf (homOfLE inf_le_right) x ⟨hU, hV⟩ m⟩

/-- The homomorphism of stalks of a morphism of presheaves of modules is linear. -/
theorem stalkFunctor_map_smul {X : TopCat.{u}} {R : TopCat.Presheaf RingCat.{u} X}
    {M N : PresheafOfModules.{u} R} (f : M ⟶ N) (x : X) (r : R.stalk x)
    (s : TopCat.Presheaf.stalk (C := AddCommGrpCat.{u}) M.presheaf x) :
    (TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map
        ((PresheafOfModules.toPresheaf R).map f) (r • s) =
      r • (show TopCat.Presheaf.stalk (C := AddCommGrpCat.{u}) N.presheaf x from
        (TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map
          ((PresheafOfModules.toPresheaf R).map f) s) := by
  obtain ⟨U, hxU, a, m, rfl, rfl⟩ := exists_germ_eq_germ_eq M x r s
  have nat (t : M.obj (op U)) := TopCat.Presheaf.stalkFunctor_map_germ_apply U x hxU
    ((PresheafOfModules.toPresheaf R).map f) t
  refine (congrArg _ (PresheafOfModules.germ_ringCat_smul M x U hxU a m).symm).trans
    ((nat _).trans ?_)
  refine (congrArg _ (map_smul (f.app (op U)).hom a m)).trans ?_
  exact (PresheafOfModules.germ_ringCat_smul N x U hxU a _).trans (congrArg _ (nat m).symm)

/-- The homomorphism of stalks of a morphism of sheaves of modules. -/
noncomputable def stalkMap {M N : _root_.SheafOfModules.{u} O} (f : M ⟶ N) :
    stalkObj O x M ⟶ stalkObj O x N :=
  ModuleCat.ofHom
    { toFun := fun s ↦ (ConcreteCategory.hom
        ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map
          ((PresheafOfModules.toPresheaf O.obj).map f.val))) s
      map_add' := by intro a b; exact map_add _ _ _
      map_smul' := stalkFunctor_map_smul f.val x }

/-- The stalk of sheaves of modules as a functor. -/
noncomputable def stalkFunctor :
    CategoryTheory.Functor (_root_.SheafOfModules.{u} O)
      (ModuleCat.{u} (TopCat.Presheaf.stalk (C := RingCat.{u}) (X := X) O.obj x)) where
  obj := stalkObj O x
  map := stalkMap O x
  map_id M := by
    ext s
    exact congrArg (fun q ↦ q.hom s) ((PresheafOfModules.toPresheaf O.obj ⋙
      TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map_id M.val)
  map_comp f g := by
    ext s
    exact congrArg (fun q ↦ q.hom s) ((PresheafOfModules.toPresheaf O.obj ⋙
      TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map_comp f.val g.val)

/-- Stalks commute with colimits of sheaves of modules. -/
@[stacks 01AH "colimits_stalks", instance]
lemma stalkFunctor_preservesColimits : PreservesColimits (stalkFunctor O x) := by
  let G := forget₂ (ModuleCat.{u} (TopCat.Presheaf.stalk
    (C := RingCat.{u}) (X := X) O.obj x)) AddCommGrpCat.{u}
  have h : PreservesColimits (stalkFunctor O x ⋙ G) := by
    change PreservesColimits ((_root_.SheafOfModules.toSheaf O ⋙
      TopCat.Sheaf.forget AddCommGrpCat.{u} X) ⋙
      TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x)
    have hM : PreservesColimits (_root_.SheafOfModules.toSheaf.{u, u, u, u} O) :=
      toSheaf_preservesColimits O
    have hs' : PreservesColimitsOfSize.{u, u, u, u, u + 1, u + 1}
        (TopCat.Sheaf.forget AddCommGrpCat.{u} X ⋙
          TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x) := by infer_instance
    change PreservesColimits (_root_.SheafOfModules.toSheaf O ⋙
      (TopCat.Sheaf.forget AddCommGrpCat.{u} X ⋙
        TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x))
    exact @comp_preservesColimits.{u, u, u, u, u, u + 1, u + 1, u + 1}
      _ _ _ _ _ _ (_root_.SheafOfModules.toSheaf O)
      (TopCat.Sheaf.forget AddCommGrpCat.{u} X ⋙
        TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x) hM hs'
  have hr : ReflectsColimits G := ⟨fun {J} _ ↦ inferInstance⟩
  exact preservesColimits_of_reflects_of_preserves (stalkFunctor O x) G

/-! ### `ℕ`-indexed colimits of stalks -/

section Sequence

variable {D : CategoryTheory.Functor ℕ (_root_.SheafOfModules.{u} O)}

/-- The set of a stalk commutes with colimits over `ℕ`. -/
instance preservesColimit_comp_stalkFunctor_forget :
    PreservesColimit (D ⋙ stalkFunctor O x)
      (forget (ModuleCat.{u} (TopCat.Presheaf.stalk
        (C := RingCat.{u}) (X := X) O.obj x))) := by
  let : PreservesFilteredColimitsOfSize.{0, 0} (forget (ModuleCat.{u}
      (TopCat.Presheaf.stalk (C := RingCat.{u}) (X := X) O.obj x))) :=
    preservesFilteredColimitsOfSize_of_univLE.{u, u, 0, 0} _
  infer_instance

end Sequence

end Stalks

end AlgebraicGeometry.SheafOfModules
