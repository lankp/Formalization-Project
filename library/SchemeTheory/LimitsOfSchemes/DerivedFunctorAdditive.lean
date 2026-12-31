/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/TopDegreeBaseChange/DerivedFunctorAdditive.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Mathlib.Algebra.Homology.ShortComplex.Linear
public import Mathlib.CategoryTheory.Abelian.RightDerived

/-!
# Right derived functors are additive, and linear when the functor is

## Main results

* `CategoryTheory.Functor.additive_rightDerived`: the right derived functors of an additive functor
  are additive.
* `CategoryTheory.Functor.linear_rightDerived`: the right derived functors of an `R`-linear functor
  are `R`-linear.
* `HomologicalComplex.linear_homologyFunctor` and `HomotopyCategory.linear_homologyFunctor`:
  homology is `R`-linear.
-/

@[expose] public section

universe v u

open CategoryTheory

namespace CategoryTheory

variable {C : Type u} [Category.{v} C] [Abelian C] [HasInjectiveResolutions C]
  {D : Type*} [Category* D] [Abelian D]

/-- Taking injective resolutions is additive. -/
instance additive_injectiveResolutions : (injectiveResolutions C).Additive where
  map_add {X Y} f g := by
    have h : (injectiveResolutions C).map f + (injectiveResolutions C).map g =
        (HomotopyCategory.quotient C (ComplexShape.up ℕ)).map
          (InjectiveResolution.desc f (injectiveResolution Y) (injectiveResolution X) +
            InjectiveResolution.desc g (injectiveResolution Y) (injectiveResolution X)) := by
      rw [CategoryTheory.Functor.map_add]; rfl
    rw [h]
    exact HomotopyCategory.eq_of_homotopy _ _ <| InjectiveResolution.descHomotopy (f + g) _ _
      (InjectiveResolution.desc_commutes _ _ _)
      (by rw [Preadditive.comp_add, InjectiveResolution.desc_commutes,
            InjectiveResolution.desc_commutes, CategoryTheory.Functor.map_add,
            Preadditive.add_comp])

/-- The homotopy-category-valued right derived functor of an additive functor is additive. -/
instance Functor.additive_rightDerivedToHomotopyCategory (F : C ⥤ D) [F.Additive] :
    F.rightDerivedToHomotopyCategory.Additive := by
  dsimp [Functor.rightDerivedToHomotopyCategory]
  infer_instance

/-- The right derived functors of an additive functor are additive. -/
instance Functor.additive_rightDerived (F : C ⥤ D) [F.Additive] (n : ℕ) :
    (F.rightDerived n).Additive := by
  dsimp [Functor.rightDerived, Functor.rightDerivedToHomotopyCategory]
  infer_instance

end CategoryTheory

section Linear

variable {R : Type*} [Semiring R]
  {C : Type u} [Category.{v} C] [Abelian C] [CategoryTheory.Linear R C]
  {D : Type*} [Category* D] [Abelian D] [CategoryTheory.Linear R D]

namespace HomologicalComplex

variable {ι : Type*} {c : ComplexShape ι}

/-- The short complex in degree `i` of a homological complex is `R`-linear in the complex. -/
instance linear_shortComplexFunctor (i : ι) :
    Functor.Linear R (HomologicalComplex.shortComplexFunctor C c i) where
  map_smul f r := by ext <;> rfl

/-- Homology of a homological complex is `R`-linear. -/
instance linear_homologyFunctor [CategoryWithHomology C] (i : ι) :
    Functor.Linear R (HomologicalComplex.homologyFunctor C c i) :=
  Functor.linear_of_iso R (HomologicalComplex.homologyFunctorIso C c i).symm

/-- The functor placing an object in a single degree is `R`-linear. -/
instance linear_single (j : ℕ) :
    Functor.Linear R (HomologicalComplex.single C (ComplexShape.up ℕ) j) where
  map_smul f r := by ext; simp [HomologicalComplex.single_map_f_self]

end HomologicalComplex

namespace HomotopyCategory

/-- Homology on the homotopy category is `R`-linear. The quotient functor is full and essentially
surjective and `HomotopyCategory.homologyFunctorFactors` identifies the composite, so linearity
descends along it. -/
instance linear_homologyFunctor {ι : Type*} {c : ComplexShape ι} [CategoryWithHomology C]
    (i : ι) : Functor.Linear R (HomotopyCategory.homologyFunctor C c i) := by
  have := Functor.linear_of_iso R (HomotopyCategory.homologyFunctorFactors C c i).symm
  exact Functor.linear_of_full_essSurj_comp (HomotopyCategory.quotient C c) _

end HomotopyCategory

namespace CategoryTheory

variable [HasInjectiveResolutions C]

/-- Taking injective resolutions is `R`-linear. -/
instance linear_injectiveResolutions : Functor.Linear R (injectiveResolutions C) where
  map_smul {X Y} f r := by
    have h : r • (injectiveResolutions C).map f =
        (HomotopyCategory.quotient C (ComplexShape.up ℕ)).map
          (r • InjectiveResolution.desc f (injectiveResolution Y) (injectiveResolution X)) := by
      rw [CategoryTheory.Functor.map_smul]; rfl
    rw [h]
    exact HomotopyCategory.eq_of_homotopy _ _ <| InjectiveResolution.descHomotopy (r • f) _ _
      (InjectiveResolution.desc_commutes _ _ _)
      (by rw [Linear.comp_smul, InjectiveResolution.desc_commutes,
            CategoryTheory.Functor.map_smul, Linear.smul_comp])

/-- The homotopy-category-valued right derived functor of an `R`-linear functor is `R`-linear. -/
instance Functor.linear_rightDerivedToHomotopyCategory (F : C ⥤ D) [F.Additive]
    [Functor.Linear R F] : Functor.Linear R F.rightDerivedToHomotopyCategory := by
  dsimp [Functor.rightDerivedToHomotopyCategory]
  infer_instance

/-- The right derived functors of an `R`-linear functor are `R`-linear. -/
instance Functor.linear_rightDerived (F : C ⥤ D) [F.Additive] [Functor.Linear R F] (n : ℕ) :
    Functor.Linear R (F.rightDerived n) := by
  dsimp [Functor.rightDerived, Functor.rightDerivedToHomotopyCategory]
  infer_instance

end CategoryTheory

end Linear
