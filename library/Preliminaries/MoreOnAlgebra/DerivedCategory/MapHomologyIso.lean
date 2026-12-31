/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Homology/DerivedCategory/MapHomologyIso.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names, proofs, docstrings.
-/
module

public import Mathlib.Algebra.Homology.DerivedCategory.ExactFunctor
public import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence

/-!
# Exact functors and cohomology

An exact functor between abelian categories commutes with the cohomology of complexes and with that
of objects of the derived category.  If it is faithful, it reflects the vanishing of cohomology.

## Main definitions

* `DCAG.DerivedCategoryHomology.mapHomologicalComplexHomologyIso`: the isomorphism for complexes.
* `DCAG.DerivedCategoryHomology.mapDerivedCategoryHomologyIso`: the isomorphism for the derived
  categories.

## Main results

* `DCAG.DerivedCategoryHomology.isZero_homology_mapDerivedCategory_iff`: the statement on vanishing.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

namespace DCAG.DerivedCategoryHomology

/-- An exact functor commutes with the homology of complexes. -/
noncomputable def mapHomologicalComplexHomologyIso
    {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]
    (F : C ⥤ D) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    {ι : Type*} (c : ComplexShape ι) (i : ι) :
    F.mapHomologicalComplex c ⋙ HomologicalComplex.homologyFunctor D c i ≅
      HomologicalComplex.homologyFunctor C c i ⋙ F :=
  NatIso.ofComponents (fun K ↦ (K.sc i).mapHomologyIso F)
    (fun φ ↦ ShortComplex.mapHomologyIso_hom_naturality
      ((HomologicalComplex.shortComplexFunctor C c i).map φ) F)

/-- The functor on derived categories given by an exact functor commutes with cohomology. -/
noncomputable def mapDerivedCategoryHomologyIso
    {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]
    [HasDerivedCategory C] [HasDerivedCategory D]
    (F : C ⥤ D) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    (i : ℤ) :
    F.mapDerivedCategory ⋙ DerivedCategory.homologyFunctor D i ≅
      DerivedCategory.homologyFunctor C i ⋙ F := by
  let Q := DerivedCategory.Q (C := C)
  let H := DerivedCategory.homologyFunctor D i
  let e : Q ⋙ (F.mapDerivedCategory ⋙ H) ≅
      Q ⋙ (DerivedCategory.homologyFunctor C i ⋙ F) :=
    (Functor.associator Q F.mapDerivedCategory H).symm ≪≫
      Functor.isoWhiskerRight F.mapDerivedCategoryFactors H ≪≫
      Functor.associator _ _ _ ≪≫
      Functor.isoWhiskerLeft (F.mapHomologicalComplex (ComplexShape.up ℤ))
        (DerivedCategory.homologyFunctorFactors D i) ≪≫
      mapHomologicalComplexHomologyIso F (ComplexShape.up ℤ) i ≪≫
      Functor.isoWhiskerRight (DerivedCategory.homologyFunctorFactors C i).symm F ≪≫
      Functor.associator _ _ _
  exact Localization.liftNatIso Q
    (HomologicalComplex.quasiIso C (ComplexShape.up ℤ)) _ _ _ _ e

/-- Let `F` be a faithful exact functor. The cohomology of the image of `X` vanishes in a degree if
and only if that of `X` does. -/
theorem isZero_homology_mapDerivedCategory_iff
    {C : Type*} {D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]
    [HasDerivedCategory C] [HasDerivedCategory D]
    (F : C ⥤ D) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    [F.Faithful] (X : DerivedCategory C) (degree : ℤ) :
    IsZero ((DerivedCategory.homologyFunctor D degree).obj (F.mapDerivedCategory.obj X)) ↔
      IsZero ((DerivedCategory.homologyFunctor C degree).obj X) := by
  refine ((mapDerivedCategoryHomologyIso F degree).app X).isZero_iff.trans
    ⟨fun h ↦ (IsZero.iff_id_eq_zero _).mpr (F.map_injective ?_), F.map_isZero⟩
  rw [F.map_id, F.map_zero]
  exact h.eq_zero_of_src (𝟙 _)

end DCAG.DerivedCategoryHomology
