/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/SheafOfDifferentialsComp.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleModulePushforwardCompTransport
public import AlgebraicSpaceTheory.MoreOnMorphismsOfSpaces.Spaces.SheafOfDifferentials
public import Mathlib.CategoryTheory.Adjunction.Unique
public import Preliminaries.Categories.CategoryTheory.Adjunction.Mates

/-!
# Functoriality of the comparison map of sheaves of differentials

Let `X'' --g--> X' --f--> X` over `Y'' ⟶ Y' ⟶ Y` be a commutative diagram of algebraic spaces
over a scheme `S`.  Stacks 04CX attaches to each square its comparison map
`c_f : f^*Ω_{X/Y} ⟶ Ω_{X'/Y'}`, characterized by sending `f^*d_{X/Y}(t)` to `d_{X'/Y'}(f♯ t)`
on local sections, and Stacks 05Z7 asserts that these compose: `c_{f∘g} = c_g ∘ g^*c_f`.

The characterization of Stacks 04CX is
`AlgebraicGeometry.Space.IsSheafOfDifferentialsMap`, and its uniqueness clause is
`AlgebraicGeometry.Space.eq_of_isSheafOfDifferentialsMap`.  So Stacks 05Z7 is the assertion
that `c_g ∘ g^*c_f` satisfies that characterization for the outer square, which is exactly the
proof the Stacks project indicates; the equation of the source then follows from uniqueness.
This file carries out that verification, and the one clause of Stacks 03LU that it needs.

## Main results

* `AlgebraicGeometry.Space.moduleSheafFunctor_map_compIsoCongr_hom_app`: the comparison
  `f_* ∘ g_* ≅ (f ≫ g)_*` of direct images of `𝒪`-modules of Stacks 03LU is the geometric
  comparison `AlgebraicGeometry.Space.smallToposMorphismTypeU_comp` of Stacks 03G2, part (3), on
  underlying sheaves of sets.  The comparison appears in the transported form that
  `AlgebraicGeometry.Space.modulePushforwardCompIso_eq_compIsoCongr` identifies it with;
  `AlgebraicGeometry.Space.modulePushforwardCompIso_hom_app_eq` is that identification at a
  single module.
* `AlgebraicGeometry.Space.structureSharpSet_comp`: Stacks 03G8, compatibility with
  composition, at the level of sheaves of sets.

## Implementation notes

The iterated direct image of a module has two spellings of its underlying sheaf of sets,
`Sheaf.moduleSheafFunctor` of `AlgebraicGeometry.Space.modulePushforward` and the iterated
`AlgebraicGeometry.Space.smallEtaleDirectImage`, and identifying them unfolds
`modulePushforward`, `pushforwardModules` and `SheafOfModules.restrictScalars`.  The two halves
of the substitution chain each cross between the spellings once, which is affordable; gluing
them as *sheaves* of sets would cross again inside a statement that already crosses, and the
nested identifications that this forces on the implicit objects of the composites are not.

So the two halves are glued on *sections*:
`AlgebraicGeometry.Space.universalDerivationHom_comp_transpose_comp_half₁_sections` evaluates
the first half at a single local section, where the identification needed is between two types
rather than between two sheaves of types, and
`AlgebraicGeometry.Space.universalDerivationHom_comp_transpose_comp_factored` keeps the rest of
the chain inside the module spelling, where no identification arises at all.  This is possible
because `AlgebraicGeometry.Space.IsSheafOfDifferentialsMap` is itself a statement about
sections, so the conclusion never has to be assembled as an equation of sheaf morphisms.

## References

* [Stacks Project, Tag 05Z7](https://stacks.math.columbia.edu/tag/05Z7)
* [Stacks Project, Tag 04CX](https://stacks.math.columbia.edu/tag/04CX)
* [Stacks Project, Tag 03LU](https://stacks.math.columbia.edu/tag/03LU)
* [Stacks Project, Tag 03G8](https://stacks.math.columbia.edu/tag/03G8)
* [Stacks Project, Tag 03G2](https://stacks.math.columbia.edu/tag/03G2)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

namespace CategoryTheory

universe v₀ v₁ v₂ v₃ u₀ u₁ u₂ u₃

namespace Functor

variable {A₀ : Type u₀} {A₁ : Type u₁} {A₂ : Type u₂} {E : Type u₃}
  [Category.{v₀} A₀] [Category.{v₁} A₁] [Category.{v₂} A₂] [Category.{v₃} E]

/-- A functor applied to a composition comparison transported along equalities of functors:
the transports contribute nothing, so the image is the image of the untransported
comparison. -/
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

/-- The comparison of direct images of modules at the level of the morphisms of ringed topoi is
the geometric comparison of Stacks 03G2, part (3), on underlying sheaves of sets. -/
theorem moduleSheafFunctor_map_pushforwardModulesCompAt_hom_app (f : X ⟶ Y) (g : Y ⟶ Z)
    (F : Modules.{u, u} B S hS X.1 X.2) :
    (Sheaf.moduleSheafFunctor (structureRingSheaf B S hS Z)).map
        ((pushforwardModulesCompAt B S hS f g).hom.app F) =
      (smallToposMorphismTypeU_comp B S hS f g).hom.app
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

/-- The geometric comparison of Stacks 03G2, part (3), read on the iterated direct image of
modules taken through the morphisms of ringed topoi of Stacks 03G8: the underlying sheaf of
sets is the iterated direct image, so this is reflexivity. -/
theorem heq_smallToposMorphismTypeU_comp_hom_app_pushforwardModules (f : X ⟶ Y) (g : Y ⟶ Z)
    (F : Modules.{u, u} B S hS X.1 X.2) :
    HEq (show (Sheaf.moduleSheafFunctor (structureRingSheaf B S hS Z)).obj
            (((smallEtaleRingedToposHom B S hS f).pushforwardModules ⋙
              (smallEtaleRingedToposHom B S hS g).pushforwardModules).obj F) ⟶
          (Sheaf.moduleSheafFunctor (structureRingSheaf B S hS Z)).obj
            ((smallEtaleRingedToposHom B S hS (f ≫ g)).pushforwardModules.obj F) from
        (smallToposMorphismTypeU_comp B S hS f g).hom.app
          ((Sheaf.moduleSheafFunctor (structureRingSheaf B S hS X)).obj F))
      (show (smallToposMorphismTypeU B S hS g).pushforward.obj
            ((smallToposMorphismTypeU B S hS f).pushforward.obj
              ((Sheaf.moduleSheafFunctor (structureRingSheaf B S hS X)).obj F)) ⟶
          (smallToposMorphismTypeU B S hS (f ≫ g)).pushforward.obj
            ((Sheaf.moduleSheafFunctor (structureRingSheaf B S hS X)).obj F) from
        (smallToposMorphismTypeU_comp B S hS f g).hom.app
          ((Sheaf.moduleSheafFunctor (structureRingSheaf B S hS X)).obj F)) :=
  HEq.refl _

/-- The geometric comparison of Stacks 03G2, part (3), read on the iterated direct image of
`𝒪`-modules: the underlying sheaf of sets is the iterated direct image, so this is
reflexivity. -/
theorem heq_smallToposMorphismTypeU_comp_hom_app_modulePushforward (f : X ⟶ Y) (g : Y ⟶ Z)
    (F : Modules.{u, u} B S hS X.1 X.2) :
    HEq (show (Sheaf.moduleSheafFunctor (structureRingSheaf B S hS Z)).obj
            ((modulePushforward B S hS f ⋙ modulePushforward B S hS g).obj F) ⟶
          (Sheaf.moduleSheafFunctor (structureRingSheaf B S hS Z)).obj
            ((modulePushforward B S hS (f ≫ g)).obj F) from
        (smallToposMorphismTypeU_comp B S hS f g).hom.app
          ((Sheaf.moduleSheafFunctor (structureRingSheaf B S hS X)).obj F))
      (show (smallToposMorphismTypeU B S hS g).pushforward.obj
            ((smallToposMorphismTypeU B S hS f).pushforward.obj
              ((Sheaf.moduleSheafFunctor (structureRingSheaf B S hS X)).obj F)) ⟶
          (smallToposMorphismTypeU B S hS (f ≫ g)).pushforward.obj
            ((Sheaf.moduleSheafFunctor (structureRingSheaf B S hS X)).obj F) from
        (smallToposMorphismTypeU_comp B S hS f g).hom.app
          ((Sheaf.moduleSheafFunctor (structureRingSheaf B S hS X)).obj F)) :=
  HEq.refl _

/-- **Stacks 03LU.**  The comparison `f_* ∘ g_* ≅ (f ≫ g)_*` of direct images of `𝒪`-modules is
the geometric comparison `AlgebraicGeometry.Space.smallToposMorphismTypeU_comp` of Stacks 03G2,
part (3), on underlying sheaves of sets.  The comparison appears in the transported form that
`AlgebraicGeometry.Space.modulePushforwardCompIso_eq_compIsoCongr` identifies it with, and
`AlgebraicGeometry.Space.modulePushforwardCompIso_hom_app_eq` is that identification at a
single module. -/
@[stacks 03LU "the composition comparison for direct images is the geometric comparison"]
theorem moduleSheafFunctor_map_compIsoCongr_hom_app (f : X ⟶ Y) (g : Y ⟶ Z)
    (F : Modules.{u, u} B S hS X.1 X.2) :
    (Sheaf.moduleSheafFunctor (structureRingSheaf B S hS Z)).map
        ((CategoryTheory.Functor.compIsoCongr
          (pushforwardModules_eq_modulePushforward B S hS f)
          (pushforwardModules_eq_modulePushforward B S hS g)
          (pushforwardModules_eq_modulePushforward B S hS (f ≫ g))
          (pushforwardModulesCompAt B S hS f g)).hom.app F) =
      (smallToposMorphismTypeU_comp B S hS f g).hom.app
        ((Sheaf.moduleSheafFunctor (structureRingSheaf B S hS X)).obj F) :=
  CategoryTheory.Functor.map_compIsoCongr_hom_app
    (pushforwardModules_eq_modulePushforward B S hS f)
    (pushforwardModules_eq_modulePushforward B S hS g)
    (pushforwardModules_eq_modulePushforward B S hS (f ≫ g))
    (pushforwardModulesCompAt B S hS f g)
    (Sheaf.moduleSheafFunctor (structureRingSheaf B S hS Z)) F
    (heq_of_eq (moduleSheafFunctor_map_pushforwardModulesCompAt_hom_app B S hS f g F))
    ((smallToposMorphismTypeU_comp B S hS f g).hom.app
      ((Sheaf.moduleSheafFunctor (structureRingSheaf B S hS X)).obj F))
    ((heq_smallToposMorphismTypeU_comp_hom_app_modulePushforward B S hS f g F).trans
      (heq_smallToposMorphismTypeU_comp_hom_app_pushforwardModules B S hS f g F).symm)

/-- `AlgebraicGeometry.Space.modulePushforwardCompIso_eq_compIsoCongr` on the underlying
natural transformations. -/
theorem modulePushforwardCompIso_hom_eq (f : X ⟶ Y) (g : Y ⟶ Z) :
    (modulePushforwardCompIso B S hS f g).hom =
      (CategoryTheory.Functor.compIsoCongr
          (pushforwardModules_eq_modulePushforward B S hS f)
          (pushforwardModules_eq_modulePushforward B S hS g)
          (pushforwardModules_eq_modulePushforward B S hS (f ≫ g))
          (pushforwardModulesCompAt B S hS f g)).hom :=
  congrArg Iso.hom (modulePushforwardCompIso_eq_compIsoCongr B S hS f g)

/-- `AlgebraicGeometry.Space.modulePushforwardCompIso_eq_compIsoCongr` at a single module. -/
theorem modulePushforwardCompIso_hom_app_eq (f : X ⟶ Y) (g : Y ⟶ Z)
    (F : Modules.{u, u} B S hS X.1 X.2) :
    (modulePushforwardCompIso B S hS f g).hom.app F =
      (CategoryTheory.Functor.compIsoCongr
          (pushforwardModules_eq_modulePushforward B S hS f)
          (pushforwardModules_eq_modulePushforward B S hS g)
          (pushforwardModules_eq_modulePushforward B S hS (f ≫ g))
          (pushforwardModulesCompAt B S hS f g)).hom.app F :=
  CategoryTheory.NatTrans.congr_app (modulePushforwardCompIso_hom_eq B S hS f g) F

/-- **Stacks 03G8**, compatibility with composition, at the level of sheaves of sets. -/
theorem structureSharpSet_comp (f : X ⟶ Y) (g : Y ⟶ Z) :
    structureSharpSet B S hS g ≫
        (smallEtaleDirectImage B S hS g).map (structureSharpSet B S hS f) ≫
        (smallToposMorphismTypeU_comp B S hS f g).hom.app (structureSetSheaf B S hS X) =
      structureSharpSet B S hS (f ≫ g) := by
  refine (Iso.cancel_iso_hom_right _ _
    ((smallEtaleDirectImageRanIso B S hS (f ≫ g)).app (structureSetSheaf B S hS X))).mp ?_
  refine Eq.trans ?_ (structureSharpSet_comp_ranIso B S hS (f ≫ g)).symm
  refine Eq.trans (Category.assoc _ _ _) (Eq.trans
    (congrArg (fun m ↦ structureSharpSet B S hS g ≫ m) (Category.assoc _ _ _)) ?_)
  exact (structureSharpSet_comp_formula B S hS f g).trans
    (structureSharpRanSet_comp B S hS f g)

/-- The direct image of modules is the direct image of sheaves of sets on the underlying
sheaves. -/
theorem moduleSheafFunctor_map_modulePushforward_map (f : X ⟶ Y)
    {M N : Modules.{u, u} B S hS X.1 X.2} (m : M ⟶ N) :
    (Sheaf.moduleSheafFunctor (structureRingSheaf B S hS Y)).map
        ((modulePushforward B S hS f).map m) =
      (smallEtaleDirectImage B S hS f).map
        ((Sheaf.moduleSheafFunctor (structureRingSheaf B S hS X)).map m) := rfl

/-- `AlgebraicGeometry.Space.modulePullbackCompIso` is the comparison of the two left adjoints
of `(f ≫ g)_*`, stated as an equation. -/
theorem modulePullbackCompIso_eq (f : X ⟶ Y) (g : Y ⟶ Z) :
    modulePullbackCompIso B S hS f g =
      Adjunction.leftAdjointUniq (moduleCompAdjunction B S hS f g)
        (modulePullbackAdjunction B S hS (f ≫ g)) := rfl

/-- `AlgebraicGeometry.Space.moduleCompAdjunction` written out. -/
theorem moduleCompAdjunction_eq (f : X ⟶ Y) (g : Y ⟶ Z) :
    moduleCompAdjunction B S hS f g =
      ((modulePullbackAdjunction B S hS g).comp
        (modulePullbackAdjunction B S hS f)).ofNatIsoRight
          (modulePushforwardCompIso B S hS f g) := rfl

end Comp

end AlgebraicGeometry.Space

end
