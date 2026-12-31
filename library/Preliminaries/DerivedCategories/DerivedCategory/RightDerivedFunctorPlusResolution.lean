/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Homology/DerivedCategory/RightDerivedFunctorPlusResolution.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Homology.DerivedCategory.Plus
public import Mathlib.Algebra.Homology.DerivedCategory.RightDerivedFunctorPlus
public import Mathlib.Algebra.Homology.HomotopyCategory.SingleFunctors
public import Preliminaries.DerivedCategories.DerivedCategory.HigherDerivedFunctors
public import Preliminaries.DerivedCategories.DerivedCategory.RightDerivedFunctorInjective.AcyclicResolutions
public import Preliminaries.DerivedCategories.DerivedCategory.RightDerivedFunctorInjective.DeltaFunctor
public import Mathlib.CategoryTheory.Functor.Derived.PointwiseRightDerived
public import Mathlib.CategoryTheory.Limits.Final
public import Mathlib.CategoryTheory.Localization.CalculusOfFractions
public import Preliminaries.DerivedCategories.DefinedAt
public import Preliminaries.DerivedCategories.DerivedCategory.RightDerivedFunctorInjective.Exactness
public import Preliminaries.DerivedCategories.DerivedCategory.RightDerivedFunctorInjective.Leray
public import Preliminaries.DerivedCategories.Resolution.Defs.InjectiveResolution
import Preliminaries.Tags.EgaSgaAttribute

/-!
# Right acyclic objects and the right derived functor on the bounded below derived category

Let `T : C ⥤ D` be an additive functor of abelian categories, `C` with enough injectives, and `RT`
its right derived functor on `D⁺(C)`.

## Main results

* `CategoryTheory.Functor.rightAcyclic_of_injective`: an injective object is right acyclic.
* `CategoryTheory.Functor.quasiIso_mapHomologicalComplex_of_rightAcyclic`: `T` preserves the
  quasi-isomorphisms between bounded below complexes of right acyclic objects.

## References

* [Stacks Project, Tag 013K](https://stacks.math.columbia.edu/tag/013K)
* [Stacks Project, Tag 015M](https://stacks.math.columbia.edu/tag/015M)
-/

@[expose] public section

open CategoryTheory Category Limits Opposite

universe v v' v'' w w' w'' u u' u''

namespace HomotopyCategory.Plus

variable {A : Type u} [Category.{v} A] [Abelian A]

/-- A morphism of bounded-below cochain complexes, read in the bounded-below homotopy
category. -/
noncomputable abbrev quotientHomMk {K L : CochainComplex A ℤ}
    (hK : CochainComplex.plus A K) (hL : CochainComplex.plus A L) (g : K ⟶ L) :
    (HomotopyCategory.Plus.quotient A).obj ⟨K, hK⟩ ⟶
      (HomotopyCategory.Plus.quotient A).obj ⟨L, hL⟩ :=
  (HomotopyCategory.Plus.quotient A).map (ObjectProperty.homMk g)

end HomotopyCategory.Plus

namespace CategoryTheory.Functor

variable {A : Type u} {B : Type u'} [Category.{v} A] [Category.{v'} B] [Abelian A] [Abelian B]

variable [HasDerivedCategory.{w} A] [HasDerivedCategory.{w'} B]

variable [EnoughInjectives A]

/-- The unit of `RT` is invertible at the objects where the unit of the total right derived functor
is. -/
lemma isIso_rightDerivedFunctorPlusUnith_app_iff (T : A ⥤ B) [T.Additive]
    [(T.mapHomotopyCategoryPlus ⋙ DerivedCategory.Plus.Qh).HasRightDerivedFunctor
      (HomotopyCategory.Plus.quasiIso A)]
    (X : HomotopyCategory.Plus A) :
    IsIso (T.rightDerivedFunctorPlusUnith.app X) ↔
      IsIso (((T.mapHomotopyCategoryPlus ⋙ DerivedCategory.Plus.Qh).totalRightDerivedUnit
        DerivedCategory.Plus.Qh (HomotopyCategory.Plus.quasiIso A)).app X) :=
  isIso_unit_app_iff_of_isRightDerivedFunctor _ _ _ _ (HomotopyCategory.Plus.quasiIso A) X

/-- An injective object is right acyclic. -/
lemma rightAcyclic_of_injective (T : A ⥤ B) [T.Additive]
    [(T.mapHomotopyCategoryPlus ⋙ DerivedCategory.Plus.Qh).HasRightDerivedFunctor
      (HomotopyCategory.Plus.quasiIso A)]
    (X : A) [Injective X] : T.rightAcyclic X := by
  have (j : ℤ) : Injective (((HomotopyCategory.Plus.singleFunctor A 0).obj X).obj.as.X j) :=
    inferInstanceAs (Injective (((HomologicalComplex.single A (ComplexShape.up ℤ) 0).obj X).X j))
  exact (T.isIso_rightDerivedFunctorPlusUnith_app_iff
    ((HomotopyCategory.Plus.singleFunctor A 0).obj X)).1 inferInstance

/-- An additive functor preserves the quasi-isomorphisms between bounded below complexes of right
acyclic objects. -/
@[sga "4½ Etat_0 4.2.3.2" "(1)"]
lemma quasiIso_mapHomologicalComplex_of_rightAcyclic (T : A ⥤ B) [T.Additive]
    [(T.mapHomotopyCategoryPlus ⋙ DerivedCategory.Plus.Qh).HasRightDerivedFunctor
      (HomotopyCategory.Plus.quasiIso A)]
    {K L : CochainComplex A ℤ} (φ : K ⟶ L) [QuasiIso φ]
    (hK : CochainComplex.plus A K) (hL : CochainComplex.plus A L)
    (hKac : ∀ n, T.rightAcyclic (K.X n)) (hLac : ∀ n, T.rightAcyclic (L.X n)) :
    QuasiIso ((T.mapHomologicalComplex (ComplexShape.up ℤ)).map φ) := by
  let Kq := (HomotopyCategory.Plus.quotient A).obj ⟨K, hK⟩
  let Lq := (HomotopyCategory.Plus.quotient A).obj ⟨L, hL⟩
  let ψq : Kq ⟶ Lq := HomotopyCategory.Plus.quotientHomMk hK hL φ
  have : IsIso (T.rightDerivedFunctorPlusUnith.app Kq) :=
    (T.isIso_rightDerivedFunctorPlusUnith_app_iff Kq).2
      (T.isIso_totalRightDerivedUnit_app_of_rightAcyclic K hK hKac)
  have : IsIso (T.rightDerivedFunctorPlusUnith.app Lq) :=
    (T.isIso_rightDerivedFunctorPlusUnith_app_iff Lq).2
      (T.isIso_totalRightDerivedUnit_app_of_rightAcyclic L hL hLac)
  have hQ : IsIso (DerivedCategory.Plus.Qh.map ψq) :=
    Localization.inverts DerivedCategory.Plus.Qh (HomotopyCategory.Plus.quasiIso A) _
      ((HomotopyCategory.quotient_map_mem_quasiIso_iff _).2 (by
        change QuasiIso φ
        infer_instance))
  have hmap : IsIso ((T.mapHomotopyCategoryPlus ⋙ DerivedCategory.Plus.Qh).map ψq) := by
    have hcomp : IsIso (((T.mapHomotopyCategoryPlus ⋙ DerivedCategory.Plus.Qh).map ψq) ≫
        T.rightDerivedFunctorPlusUnith.app Lq) := by
      rw [T.rightDerivedFunctorPlusUnith.naturality ψq]
      dsimp only [Functor.comp_map]
      infer_instance
    exact IsIso.of_isIso_comp_right _ (T.rightDerivedFunctorPlusUnith.app Lq)
  refine (DerivedCategory.isIso_Q_map_iff_quasiIso B _).1 ?_
  refine (NatIso.isIso_map_iff (DerivedCategory.quotientCompQhIso B) _).1 ?_
  exact (DerivedCategory.Plus.ι (C := B)).map_isIso
    ((T.mapHomotopyCategoryPlus ⋙ DerivedCategory.Plus.Qh).map ψq)

end CategoryTheory.Functor

end
