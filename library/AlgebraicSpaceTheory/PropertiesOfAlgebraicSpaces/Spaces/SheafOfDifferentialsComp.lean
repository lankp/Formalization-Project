/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/SheafOfDifferentialsComp.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ModulesAbelian
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleModulePullbackAssoc
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleModulePushforwardCompTransport
public import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# The direct image of modules along a composition, on sheaves of sets

## Main results

* `CategoryTheory.Functor.map_compIsoCongr_hom_app`: the image of `compIsoCongr` under a functor is
  that of the isomorphism before the transport.
* `AlgebraicGeometry.Space.moduleSheafFunctor_map_pushforwardModulesCompAt_hom_app`: on sheaves of
  sets, `pushforwardModulesCompAt` is the isomorphism of iterated direct images.
* `AlgebraicGeometry.Space.moduleSheafFunctor_map_compIsoCongr_hom_app`: on sheaves of sets, the
  isomorphism of `modulePushforwardCompIso_eq_compIsoCongr` is that of iterated direct images.
* `AlgebraicGeometry.Space.structureSharpSet_comp`: the homomorphism of structure sheaves of `f ≫ g`
  is the composition of those of `g` and `f`.
* `AlgebraicGeometry.Space.moduleSheafFunctor_map_modulePushforward_map`: the direct image of a
  morphism of modules is that of the morphism of sheaves of sets.
* `AlgebraicGeometry.Space.modulePullbackCompIso_eq`: the isomorphism `modulePullbackCompIso` is
  that of the two left adjoints of `(f ≫ g)_*`.

## References

* [Stacks Project, Tag 03G8](https://stacks.math.columbia.edu/tag/03G8)
* [Stacks Project, Tag 03LU](https://stacks.math.columbia.edu/tag/03LU)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

namespace CategoryTheory

universe v₀ v₁ v₂ v₃ u₀ u₁ u₂ u₃

namespace Functor

variable {A₀ : Type u₀} {A₁ : Type u₁} {A₂ : Type u₂} {E : Type u₃}
  [Category.{v₀} A₀] [Category.{v₁} A₁] [Category.{v₂} A₂] [Category.{v₃} E]

/-- The image of `compIsoCongr` under a functor is that of the isomorphism before the transport. -/
theorem map_compIsoCongr_hom_app {p p' : A₀ ⥤ A₁} {q q' : A₁ ⥤ A₂} {pq pq' : A₀ ⥤ A₂}
    (hp : p = p') (hq : q = q') (hpq : pq = pq') (P : p ⋙ q ≅ pq) (F : A₂ ⥤ E) (M : A₀)
    {T₁ T₂ : E} {t : T₁ ⟶ T₂} (ht : HEq (F.map (P.hom.app M)) t)
    (u : F.obj ((p' ⋙ q').obj M) ⟶ F.obj (pq'.obj M)) (hu : HEq u t) :
    F.map ((compIsoCongr hp hq hpq P).hom.app M) = u := by
  subst hp hq hpq
  have h1 : F.map ((compIsoCongr (rfl : p = p) (rfl : q = q) (rfl : pq = pq) P).hom.app M) =
      F.map (P.hom.app M) := by simp [compIsoCongr]
  exact h1.trans (eq_of_heq (ht.trans hu.symm))

end Functor

end CategoryTheory

namespace AlgebraicGeometry.Space

universe u

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

section Comp

variable {X Y Z : AlgebraicSpaces B S hS}

/-- On sheaves of sets, `pushforwardModulesCompAt` is the isomorphism of iterated direct images. -/
theorem moduleSheafFunctor_map_pushforwardModulesCompAt_hom_app (f : X ⟶ Y) (g : Y ⟶ Z)
    (F : Modules.{u, u} B S hS X.1 X.2) :
    (Sheaf.moduleSheafFunctor (structureRingSheaf B S hS Z)).map
        ((pushforwardModulesCompAt B S hS f g).hom.app F) =
      (smallToposMorphismTypeUComp B S hS f g).hom.app
        ((Sheaf.moduleSheafFunctor (structureRingSheaf B S hS X)).obj F) :=
  ((congrArg (Sheaf.moduleSheafFunctor (structureRingSheaf B S hS Z)).map
        (show (pushforwardModulesCompAt B S hS f g).hom.app F =
            (RingedToposHom.pushforwardModulesCompIso (smallEtaleRingedToposHom B S hS f)
                (smallEtaleRingedToposHom B S hS g)).inv.app F ≫
              (pushforwardModulesCompTransport B S hS f g).hom.app F from rfl)).trans
      (((Sheaf.moduleSheafFunctor (structureRingSheaf B S hS Z)).map_comp _ _).trans
        (congrArg₂ (fun a b ↦ a ≫ b)
          (moduleSheafFunctor_map_pushforwardModulesCompIso_inv_app B S hS f g F)
          (moduleSheafFunctor_map_pushforwardModulesCompTransport_hom_app B S hS f g F)))).trans
    (Category.id_comp _)

/-- The isomorphism of iterated direct images is the same for the two forms of the sheaf of sets of
the direct image along morphisms of ringed topoi. -/
theorem heq_smallToposMorphismTypeU_comp_hom_app_pushforwardModules (f : X ⟶ Y) (g : Y ⟶ Z)
    (F : Modules.{u, u} B S hS X.1 X.2) :
    HEq (show (Sheaf.moduleSheafFunctor (structureRingSheaf B S hS Z)).obj
            (((smallEtaleRingedToposHom B S hS f).pushforwardModules ⋙
              (smallEtaleRingedToposHom B S hS g).pushforwardModules).obj F) ⟶
          (Sheaf.moduleSheafFunctor (structureRingSheaf B S hS Z)).obj
            ((smallEtaleRingedToposHom B S hS (f ≫ g)).pushforwardModules.obj F) from
        (smallToposMorphismTypeUComp B S hS f g).hom.app
          ((Sheaf.moduleSheafFunctor (structureRingSheaf B S hS X)).obj F))
      (show (smallToposMorphismTypeU B S hS g).pushforward.obj
            ((smallToposMorphismTypeU B S hS f).pushforward.obj
              ((Sheaf.moduleSheafFunctor (structureRingSheaf B S hS X)).obj F)) ⟶
          (smallToposMorphismTypeU B S hS (f ≫ g)).pushforward.obj
            ((Sheaf.moduleSheafFunctor (structureRingSheaf B S hS X)).obj F) from
        (smallToposMorphismTypeUComp B S hS f g).hom.app
          ((Sheaf.moduleSheafFunctor (structureRingSheaf B S hS X)).obj F)) :=
  HEq.refl _

/-- The isomorphism of iterated direct images is the same for the two forms of the sheaf of sets of
the direct image of modules. -/
theorem heq_smallToposMorphismTypeU_comp_hom_app_modulePushforward (f : X ⟶ Y) (g : Y ⟶ Z)
    (F : Modules.{u, u} B S hS X.1 X.2) :
    HEq (show (Sheaf.moduleSheafFunctor (structureRingSheaf B S hS Z)).obj
            ((modulePushforward B S hS f ⋙ modulePushforward B S hS g).obj F) ⟶
          (Sheaf.moduleSheafFunctor (structureRingSheaf B S hS Z)).obj
            ((modulePushforward B S hS (f ≫ g)).obj F) from
        (smallToposMorphismTypeUComp B S hS f g).hom.app
          ((Sheaf.moduleSheafFunctor (structureRingSheaf B S hS X)).obj F))
      (show (smallToposMorphismTypeU B S hS g).pushforward.obj
            ((smallToposMorphismTypeU B S hS f).pushforward.obj
              ((Sheaf.moduleSheafFunctor (structureRingSheaf B S hS X)).obj F)) ⟶
          (smallToposMorphismTypeU B S hS (f ≫ g)).pushforward.obj
            ((Sheaf.moduleSheafFunctor (structureRingSheaf B S hS X)).obj F) from
        (smallToposMorphismTypeUComp B S hS f g).hom.app
          ((Sheaf.moduleSheafFunctor (structureRingSheaf B S hS X)).obj F)) :=
  HEq.refl _

/-- On sheaves of sets, the isomorphism of `modulePushforwardCompIso_eq_compIsoCongr` is that of
iterated direct images. -/
@[stacks 03LU "the composition comparison for direct images is the geometric comparison"]
theorem moduleSheafFunctor_map_compIsoCongr_hom_app (f : X ⟶ Y) (g : Y ⟶ Z)
    (F : Modules.{u, u} B S hS X.1 X.2) :
    (Sheaf.moduleSheafFunctor (structureRingSheaf B S hS Z)).map
        ((CategoryTheory.Functor.compIsoCongr
          (pushforwardModules_eq_modulePushforward B S hS f)
          (pushforwardModules_eq_modulePushforward B S hS g)
          (pushforwardModules_eq_modulePushforward B S hS (f ≫ g))
          (pushforwardModulesCompAt B S hS f g)).hom.app F) =
      (smallToposMorphismTypeUComp B S hS f g).hom.app
        ((Sheaf.moduleSheafFunctor (structureRingSheaf B S hS X)).obj F) :=
  CategoryTheory.Functor.map_compIsoCongr_hom_app
    (pushforwardModules_eq_modulePushforward B S hS f)
    (pushforwardModules_eq_modulePushforward B S hS g)
    (pushforwardModules_eq_modulePushforward B S hS (f ≫ g))
    (pushforwardModulesCompAt B S hS f g)
    (Sheaf.moduleSheafFunctor (structureRingSheaf B S hS Z)) F
    (heq_of_eq (moduleSheafFunctor_map_pushforwardModulesCompAt_hom_app B S hS f g F))
    ((smallToposMorphismTypeUComp B S hS f g).hom.app
      ((Sheaf.moduleSheafFunctor (structureRingSheaf B S hS X)).obj F))
    ((heq_smallToposMorphismTypeU_comp_hom_app_modulePushforward B S hS f g F).trans
      (heq_smallToposMorphismTypeU_comp_hom_app_pushforwardModules B S hS f g F).symm)

/-- The statement of `modulePushforwardCompIso_eq_compIsoCongr` for natural transformations. -/
theorem modulePushforwardCompIso_hom_eq (f : X ⟶ Y) (g : Y ⟶ Z) :
    (modulePushforwardCompIso B S hS f g).hom =
      (CategoryTheory.Functor.compIsoCongr
          (pushforwardModules_eq_modulePushforward B S hS f)
          (pushforwardModules_eq_modulePushforward B S hS g)
          (pushforwardModules_eq_modulePushforward B S hS (f ≫ g))
          (pushforwardModulesCompAt B S hS f g)).hom :=
  congrArg Iso.hom (modulePushforwardCompIso_eq_compIsoCongr B S hS f g)

/-- The statement of `modulePushforwardCompIso_eq_compIsoCongr` for a module. -/
theorem modulePushforwardCompIso_hom_app_eq (f : X ⟶ Y) (g : Y ⟶ Z)
    (F : Modules.{u, u} B S hS X.1 X.2) :
    (modulePushforwardCompIso B S hS f g).hom.app F =
      (CategoryTheory.Functor.compIsoCongr
          (pushforwardModules_eq_modulePushforward B S hS f)
          (pushforwardModules_eq_modulePushforward B S hS g)
          (pushforwardModules_eq_modulePushforward B S hS (f ≫ g))
          (pushforwardModulesCompAt B S hS f g)).hom.app F :=
  CategoryTheory.NatTrans.congr_app (modulePushforwardCompIso_hom_eq B S hS f g) F

/-- The homomorphism of structure sheaves of `f ≫ g` is the composition of those of `g` and `f`. -/
theorem structureSharpSet_comp (f : X ⟶ Y) (g : Y ⟶ Z) :
    structureSharpSet B S hS g ≫
        (smallEtaleDirectImage B S hS g).map (structureSharpSet B S hS f) ≫
        (smallToposMorphismTypeUComp B S hS f g).hom.app (structureSetSheaf B S hS X) =
      structureSharpSet B S hS (f ≫ g) := by
  refine (Iso.cancel_iso_hom_right _ _
    ((smallEtaleDirectImageRanIso B S hS (f ≫ g)).app (structureSetSheaf B S hS X))).mp ?_
  refine Eq.trans ?_ (structureSharpSet_comp_ranIso B S hS (f ≫ g)).symm
  refine Eq.trans (Category.assoc _ _ _) (Eq.trans
    (congrArg (fun m ↦ structureSharpSet B S hS g ≫ m) (Category.assoc _ _ _)) ?_)
  exact (structureSharpSet_comp_formula B S hS f g).trans
    (structureSharpRanSet_comp B S hS f g)

/-- The direct image of a morphism of modules is that of the morphism of sheaves of sets. -/
theorem moduleSheafFunctor_map_modulePushforward_map (f : X ⟶ Y)
    {M N : Modules.{u, u} B S hS X.1 X.2} (m : M ⟶ N) :
    (Sheaf.moduleSheafFunctor (structureRingSheaf B S hS Y)).map
        ((modulePushforward B S hS f).map m) =
      (smallEtaleDirectImage B S hS f).map
        ((Sheaf.moduleSheafFunctor (structureRingSheaf B S hS X)).map m) := rfl

/-- The isomorphism `modulePullbackCompIso` is that of the two left adjoints of `(f ≫ g)_*`. -/
theorem modulePullbackCompIso_eq (f : X ⟶ Y) (g : Y ⟶ Z) :
    modulePullbackCompIso B S hS f g =
      Adjunction.leftAdjointUniq (moduleCompAdjunction B S hS f g)
        (modulePullbackAdjunction B S hS (f ≫ g)) := rfl

/-- The definition of `moduleCompAdjunction`. -/
theorem moduleCompAdjunction_eq (f : X ⟶ Y) (g : Y ⟶ Z) :
    moduleCompAdjunction B S hS f g =
      ((modulePullbackAdjunction B S hS g).comp
        (modulePullbackAdjunction B S hS f)).ofNatIsoRight
          (modulePushforwardCompIso B S hS f g) := rfl

end Comp

end AlgebraicGeometry.Space

end
