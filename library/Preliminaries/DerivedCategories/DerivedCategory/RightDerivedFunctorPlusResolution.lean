/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Homology/DerivedCategory/RightDerivedFunctorPlusResolution.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Homology.DerivedCategory.Plus
public import Mathlib.Algebra.Homology.DerivedCategory.RightDerivedFunctorPlus
public import Mathlib.Algebra.Homology.HomotopyCategory.SingleFunctors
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
# Computing a bounded-below right derived functor on an injective resolution

Let `T : C ⥤ D` be an additive functor between abelian categories, with `C` having enough
injectives, so that the bounded-below right derived functor `RT : D⁺(C) ⥤ D⁺(D)` and its unit
exist. For an object `A` of `C` and an injective resolution `I` of the complex `A[0]`, the unit
of `RT` at `I` is invertible, and composing it with the image of the resolution map gives a
canonical isomorphism `RT(A[0]) ≅ Q(T(I))`: the derived functor is computed by applying `T`
termwise to the resolution.

## Main results

* `CategoryTheory.Functor.rightAcyclic_of_injective`: an injective object is right acyclic.
* `CategoryTheory.Functor.quasiIso_mapHomologicalComplex_of_rightAcyclic`: `T` applied
  termwise to a quasi-isomorphism of bounded-below complexes of right acyclic objects is a
  quasi-isomorphism.

## Implementation notes

The bounded-below derived category is a full subcategory of the unbounded one, and the
comparisons of the two localization functors and of the two single functors are obtained by
cancelling that embedding on the right of the corresponding unbounded comparison, which is
where their uniqueness comes from. Boundedness of the complexes involved is recorded as a
membership in `CochainComplex.plus`, so the two helper lemmas
`CochainComplex.plus_singleFunctor_obj` and `CochainComplex.plus_mapHomologicalComplex_obj`
produce the memberships for a complex concentrated in degree zero and for the termwise image
of a bounded-below complex.

The bounded-below homotopy and derived categories are full subcategories, so a morphism
between two of their objects can be spelled through either of two definitionally equal
category instances, and `rw` and `simp` match only one of them. The proofs below therefore
pass through explicitly stated intermediate equalities, which are checked at default
transparency, rather than rewriting with the general functoriality lemmas.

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

/-- The unit `rightDerivedFunctorPlusUnith` and the unit of the total right derived functor are
units of two right derived functors of the same functor, so they are invertible at the same
objects. -/
private lemma isIso_rightDerivedFunctorPlusUnith_app_iff (T : A ⥤ B) [T.Additive]
    [(T.mapHomotopyCategoryPlus ⋙ DerivedCategory.Plus.Qh).HasRightDerivedFunctor
      (HomotopyCategory.Plus.quasiIso A)]
    (X : HomotopyCategory.Plus A) :
    IsIso (T.rightDerivedFunctorPlusUnith.app X) ↔
      IsIso (((T.mapHomotopyCategoryPlus ⋙ DerivedCategory.Plus.Qh).totalRightDerivedUnit
        DerivedCategory.Plus.Qh (HomotopyCategory.Plus.quasiIso A)).app X) := by
  let e := rightDerivedUnique T.rightDerivedFunctorPlus
    ((T.mapHomotopyCategoryPlus ⋙ DerivedCategory.Plus.Qh).totalRightDerived
      DerivedCategory.Plus.Qh (HomotopyCategory.Plus.quasiIso A))
    T.rightDerivedFunctorPlusUnith
    ((T.mapHomotopyCategoryPlus ⋙ DerivedCategory.Plus.Qh).totalRightDerivedUnit
      DerivedCategory.Plus.Qh (HomotopyCategory.Plus.quasiIso A))
    (HomotopyCategory.Plus.quasiIso A)
  have h := rightDerivedNatTrans_app T.rightDerivedFunctorPlus
    ((T.mapHomotopyCategoryPlus ⋙ DerivedCategory.Plus.Qh).totalRightDerived
      DerivedCategory.Plus.Qh (HomotopyCategory.Plus.quasiIso A))
    T.rightDerivedFunctorPlusUnith
    ((T.mapHomotopyCategoryPlus ⋙ DerivedCategory.Plus.Qh).totalRightDerivedUnit
      DerivedCategory.Plus.Qh (HomotopyCategory.Plus.quasiIso A))
    (HomotopyCategory.Plus.quasiIso A) (𝟙 _) X
  rw [NatTrans.id_app, Category.id_comp] at h
  have : IsIso ((rightDerivedNatTrans T.rightDerivedFunctorPlus
    ((T.mapHomotopyCategoryPlus ⋙ DerivedCategory.Plus.Qh).totalRightDerived
      DerivedCategory.Plus.Qh (HomotopyCategory.Plus.quasiIso A))
    T.rightDerivedFunctorPlusUnith
    ((T.mapHomotopyCategoryPlus ⋙ DerivedCategory.Plus.Qh).totalRightDerivedUnit
      DerivedCategory.Plus.Qh (HomotopyCategory.Plus.quasiIso A))
    (HomotopyCategory.Plus.quasiIso A) (𝟙 _)).app (DerivedCategory.Plus.Qh.obj X)) :=
    inferInstanceAs (IsIso (e.hom.app _))
  rw [← h, isIso_comp_right_iff]

/-- **An injective object is right acyclic** for any additive functor whose bounded-below
right derived functor exists: the complex `X[0]` is a complex of injective objects, so the
unit of the right derived functor is invertible on it. -/
lemma rightAcyclic_of_injective (T : A ⥤ B) [T.Additive]
    [(T.mapHomotopyCategoryPlus ⋙ DerivedCategory.Plus.Qh).HasRightDerivedFunctor
      (HomotopyCategory.Plus.quasiIso A)]
    (X : A) [Injective X] : T.rightAcyclic X := by
  have hinj (j : ℤ) : Injective
      (((HomotopyCategory.Plus.singleFunctor A 0).obj X).obj.as.X j) := by
    rcases eq_or_ne j 0 with rfl | hj
    · exact Injective.of_iso
        (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 X).symm inferInstance
    · exact (HomologicalComplex.isZero_single_obj_X (ComplexShape.up ℤ) 0 X j hj).injective
  exact (T.isIso_rightDerivedFunctorPlusUnith_app_iff
    ((HomotopyCategory.Plus.singleFunctor A 0).obj X)).1 inferInstance

/-- **A quasi-isomorphism of bounded-below complexes of right acyclic objects stays a
quasi-isomorphism after applying an additive functor termwise.** Both ends are computed by the
right derived functor, on which the map is invertible. -/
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
