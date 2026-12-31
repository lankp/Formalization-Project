/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Limits/ArrowLimitComponents.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names, documentation, imports and
proofs revised to the conventions of this library; the results on functors of arrow categories
added.
-/
module

public import Mathlib.CategoryTheory.Adjunction.Limits
public import Mathlib.CategoryTheory.Limits.Shapes.IsTerminal

/-!
# Limit cones in arrow categories

The source of a limit cone in the category of arrows of a category `T` is a limit cone. If `T` has
an initial object, then so is its target. `T` need not have limits. A fully faithful functor induces
a fully faithful functor of arrow categories.

## Main definitions

* `CategoryTheory.Arrow.identityFunctor`: the identity arrows, as a functor `T ⥤ Arrow T`.
* `CategoryTheory.Arrow.fromInitialFunctor`: the arrows out of an initial object, as a functor
  `T ⥤ Arrow T`.
* `CategoryTheory.Arrow.identityFunctorAdjunction`: the source functor of an arrow category is right
  adjoint to the identity arrows.
* `CategoryTheory.Arrow.fromInitialFunctorAdjunction`: the target functor of an arrow category is
  right adjoint to the arrows out of an initial object.
* `CategoryTheory.Arrow.isLimitLeftOfIsLimit`: the source of a limit cone in an arrow category is a
  limit cone.
* `CategoryTheory.Arrow.isLimitRightOfIsLimit`: if the category has an initial object, the target of
  a limit cone in its arrow category is a limit cone.

## Main results

* `CategoryTheory.Functor.mem_essImage_mapArrow`: an arrow whose source and target are in the
  essential image of a full functor is in the essential image of the functor of arrow categories.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe w w' v u

namespace CategoryTheory.Arrow

variable {T : Type u} [Category.{v} T]

/-- The identity arrows, as a functor `T ⥤ Arrow T`. -/
@[simps]
def identityFunctor : T ⥤ Arrow T where
  obj X := Arrow.mk (𝟙 X)
  map f := Arrow.homMk' f f ((Category.comp_id _).trans (Category.id_comp _).symm)

/-- The source functor of an arrow category is right adjoint to the identity arrows. -/
def identityFunctorAdjunction : (identityFunctor : T ⥤ Arrow T) ⊣ Arrow.leftFunc :=
  Adjunction.mkOfHomEquiv
    { homEquiv := fun X A ↦
        { toFun := fun (φ : identityFunctor.obj X ⟶ A) ↦ φ.left
          invFun := fun (u : X ⟶ A.left) ↦ Arrow.homMk' u (u ≫ A.hom) (Category.id_comp _).symm
          left_inv := fun φ ↦ Arrow.hom_ext _ _ rfl ((φ.w).trans (Category.id_comp _))
          right_inv := fun u ↦ rfl }
      homEquiv_naturality_left_symm := by
        intro X X' Y f g
        exact Arrow.hom_ext _ _ rfl (Category.assoc _ _ _)
      homEquiv_naturality_right := by
        intro X Y Y' f g
        rfl }

/-- The source functor `Arrow T ⥤ T` is a right adjoint. -/
instance : (Arrow.leftFunc : Arrow T ⥤ T).IsRightAdjoint :=
  identityFunctorAdjunction.isRightAdjoint

variable {J : Type w} [Category.{w'} J] {D : J ⥤ Arrow T} {c : Cone D}

/-- The source of a limit cone in an arrow category is a limit cone. -/
def isLimitLeftOfIsLimit (hc : IsLimit c) : IsLimit (Arrow.leftFunc.mapCone c) :=
  have := Adjunction.rightAdjoint_preservesLimits.{w', w} (identityFunctorAdjunction (T := T))
  isLimitOfPreserves Arrow.leftFunc hc

/-- The arrows out of an initial object, as a functor `T ⥤ Arrow T`. -/
@[simps]
def fromInitialFunctor {I : T} (hI : IsInitial I) : T ⥤ Arrow T where
  obj X := Arrow.mk (hI.to X)
  map f := Arrow.homMk' (𝟙 I) f (hI.hom_ext _ _)

/-- The target functor of an arrow category is right adjoint to the arrows out of an initial object.
-/
def fromInitialFunctorAdjunction {I : T} (hI : IsInitial I) :
    fromInitialFunctor hI ⊣ Arrow.rightFunc :=
  Adjunction.mkOfHomEquiv
    { homEquiv := fun X A ↦
        { toFun := fun (φ : (fromInitialFunctor hI).obj X ⟶ A) ↦ φ.right
          invFun := fun (u : X ⟶ A.right) ↦ Arrow.homMk' (hI.to A.left) u (hI.hom_ext _ _)
          left_inv := fun φ ↦ Arrow.hom_ext _ _ (hI.hom_ext _ _) rfl
          right_inv := fun u ↦ rfl }
      homEquiv_naturality_left_symm := by
        intro X X' Y f g
        exact Arrow.hom_ext _ _ (hI.hom_ext _ _) rfl
      homEquiv_naturality_right := by
        intro X Y Y' f g
        rfl }

/-- If the category has an initial object, the target of a limit cone in its arrow category is a
limit cone. -/
def isLimitRightOfIsLimit {I : T} (hI : IsInitial I) (hc : IsLimit c) :
    IsLimit (Arrow.rightFunc.mapCone c) :=
  have := Adjunction.rightAdjoint_preservesLimits.{w', w} (fromInitialFunctorAdjunction hI)
  isLimitOfPreserves Arrow.rightFunc hc

end CategoryTheory.Arrow

namespace CategoryTheory

variable {C : Type*} {E : Type*} [Category* C] [Category* E] (F : C ⥤ E)

/-- A faithful functor induces a faithful functor of arrow categories. -/
instance Functor.faithful_mapArrow [F.Faithful] : F.mapArrow.Faithful where
  map_injective h := Arrow.hom_ext _ _ (F.map_injective (congrArg CommaMorphism.left h))
    (F.map_injective (congrArg CommaMorphism.right h))

/-- A fully faithful functor induces a full functor of arrow categories. -/
instance Functor.full_mapArrow [F.Full] [F.Faithful] : F.mapArrow.Full where
  map_surjective {A B} φ :=
    ⟨Arrow.homMk (F.preimage φ.left) (F.preimage φ.right) (F.map_injective (by simp)),
      Arrow.hom_ext _ _ (F.map_preimage _) (F.map_preimage _)⟩

/-- An arrow whose source and target are in the essential image of a full functor is in the
essential image of the functor of arrow categories. -/
theorem Functor.mem_essImage_mapArrow [F.Full] {A : Arrow E} (hl : F.essImage A.left)
    (hr : F.essImage A.right) : F.mapArrow.essImage A := by
  obtain ⟨X, ⟨e⟩⟩ := hl
  obtain ⟨Y, ⟨e'⟩⟩ := hr
  exact ⟨Arrow.mk (F.preimage (e.hom ≫ A.hom ≫ e'.inv)), ⟨Arrow.isoMk e e' (by simp)⟩⟩

end CategoryTheory

end
