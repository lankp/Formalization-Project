/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Homology/DerivedCategory/MapHomologyIso.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Homology.DerivedCategory.ExactFunctor
public import Mathlib.Algebra.Homology.ShortComplex.ExactFunctor
public import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence

/-!
# An exact functor commutes with derived homology

For an exact functor `F` between abelian categories with derived categories, applying `F` on
derived categories and then taking `n`-th cohomology agrees with taking cohomology first. The
complex-level comparison is `CategoryTheory.Functor.mapHomologicalComplexHomologyIso`, lifted
through the localization `DerivedCategory.Q`.

That comparison is built by `CategoryTheory.Localization.liftNatIso` and therefore has **no
component formula**: its naturality is all a calculation can use. The three theorems below are
that naturality in the three readings a calculation meets — solved for the functor applied to a
cohomology map (`map_homologyFunctor_map`), solved for the cohomology of the functor's image
(`homologyFunctor_map_mapDerivedCategory_map`), and applied to a transformation into a model with
a commuting square whose vertical edges are the functor on derived categories
(`homologyFunctor_map_comp_eq_of_square`). None has any hypothesis beyond exactness.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

namespace DCAG.DerivedCategoryHomology

/-- An exact functor commutes with the homology of complexes, degreewise: this is
`ShortComplex.mapHomologyIso` read as a natural isomorphism of homology functors. -/
noncomputable def mapHomologicalComplexHomologyIso
    {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]
    (F : C ⥤ D) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    {ι : Type*} (c : ComplexShape ι) (i : ι) :
    F.mapHomologicalComplex c ⋙ HomologicalComplex.homologyFunctor D c i ≅
      HomologicalComplex.homologyFunctor C c i ⋙ F :=
  NatIso.ofComponents (fun K => (K.sc i).mapHomologyIso F)
    (fun φ => ShortComplex.mapHomologyIso_hom_naturality
      ((HomologicalComplex.shortComplexFunctor C c i).map φ) F)

/-- An exact functor read on derived categories commutes with cohomology, degree by degree. -/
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

end DCAG.DerivedCategoryHomology
