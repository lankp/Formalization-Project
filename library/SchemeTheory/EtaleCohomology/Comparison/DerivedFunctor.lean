/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/EtaleCohomology/Comparison/DerivedFunctor.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings.
-/
module

public import Mathlib.Algebra.Homology.DerivedCategory.ExactFunctor
public import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence

/-!
# Homology and exact functors

## Main definitions

* `DCAG.DerivedFunctor.complexHomologyIso`: an exact functor commutes with the homology of
  complexes.
* `DCAG.DerivedFunctor.derivedHomologyIso`: it commutes with homology on the derived category. -/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace DCAG.DerivedFunctor

/-- An additive functor that preserves homology commutes with the homology of complexes. -/
def complexHomologyIso
    {A D : Type*} [Category A] [Category D] [Abelian A] [Abelian D]
    (E : A ⥤ D) [E.Additive] [E.PreservesHomology]
    {ι : Type*} (c : ComplexShape ι) (i : ι) :
    E.mapHomologicalComplex c ⋙ HomologicalComplex.homologyFunctor D c i ≅
      HomologicalComplex.homologyFunctor A c i ⋙ E :=
  Functor.isoWhiskerLeft _ (HomologicalComplex.homologyFunctorIso D c i) ≪≫
    (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight (Iso.refl (E.mapHomologicalComplex c ⋙
      HomologicalComplex.shortComplexFunctor D c i)) (ShortComplex.homologyFunctor D) ≪≫
    Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft (HomologicalComplex.shortComplexFunctor A c i)
      (ShortComplex.homologyFunctorIso E) ≪≫
    (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight (HomologicalComplex.homologyFunctorIso A c i).symm E

/-- An exact functor commutes with the homology of objects of the derived category. -/
def derivedHomologyIso
    {A D : Type*} [Category A] [Category D] [Abelian A] [Abelian D]
    [HasDerivedCategory A] [HasDerivedCategory D]
    (E : A ⥤ D) [E.Additive] [PreservesFiniteLimits E] [PreservesFiniteColimits E]
    (i : ℤ) :
    E.mapDerivedCategory ⋙ DerivedCategory.homologyFunctor D i ≅
      DerivedCategory.homologyFunctor A i ⋙ E := by
  letI : Localization.Lifting DerivedCategory.Q (HomologicalComplex.quasiIso A (.up ℤ))
      (E.mapHomologicalComplex (.up ℤ) ⋙ HomologicalComplex.homologyFunctor D (.up ℤ) i)
      (E.mapDerivedCategory ⋙ DerivedCategory.homologyFunctor D i) :=
    ⟨(Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight E.mapDerivedCategoryFactors _ ≪≫
      Functor.associator _ _ _ ≪≫
      Functor.isoWhiskerLeft _ (DerivedCategory.homologyFunctorFactors D i)⟩
  letI : Localization.Lifting DerivedCategory.Q (HomologicalComplex.quasiIso A (.up ℤ))
      (HomologicalComplex.homologyFunctor A (.up ℤ) i ⋙ E)
      (DerivedCategory.homologyFunctor A i ⋙ E) :=
    ⟨(Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight (DerivedCategory.homologyFunctorFactors A i) E⟩
  exact Localization.liftNatIso DerivedCategory.Q
    (HomologicalComplex.quasiIso A (.up ℤ)) _ _ _ _ (complexHomologyIso E (.up ℤ) i)

end DCAG.DerivedFunctor
