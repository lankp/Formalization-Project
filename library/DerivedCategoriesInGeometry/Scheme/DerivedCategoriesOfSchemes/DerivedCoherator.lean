/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/DerivedQCoh/DerivedCoherator.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names, docstrings, proofs.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.CoheratorQuasiInverse

/-!
# The derived coherator of a scheme

Let `X` be a scheme.  The inclusion `QCoh(𝒪_X) ⥤ Mod(𝒪_X)` has a right adjoint `Q_X`, the coherator
([Stacks, Tag 077P]).  Since `Mod(𝒪_X)` is a Grothendieck abelian category, `Q_X` has a total right
derived functor `RQ_X : D(𝒪_X) ⥤ D(QCoh(𝒪_X))`.

## Main definitions

* `DCAG.DerivedQCoh.derivedCoheratorOfScheme`: the functor `RQ_X`.
* `DCAG.DerivedQCoh.derivedCoheratorOfSchemeUnit`: its unit `Q_X ⋙ Q ⟶ Q ⋙ RQ_X` on cochain
  complexes.

## Main results

* `DCAG.DerivedQCoh.derivedCoheratorOfScheme_isRightDerivedFunctor`: `RQ_X` with its unit is a total
  right derived functor of `Q_X`.

## References

* [Stacks Project, Tag 077P](https://stacks.math.columbia.edu/tag/077P)
-/

-- The locally small model of `D(R)` for sheaves of modules on a small site, which is not a global
-- instance.
attribute [local instance] SheafOfModules.hasDerivedCategory

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open DCAG.Injectives.KInjectiveResolution (hasRightDerivedFunctor_mapHomologicalComplex_comp_Q)

universe w u

namespace DCAG.DerivedQCoh

section General

variable (X : Scheme.{u}) [HasDerivedCategory.{w} (SheafOfModules.{u} X.ringCatSheaf)]
  [HasDerivedCategory.{w} (SheafOfModules.isQuasicoherent X.ringCatSheaf).FullSubcategory]

/-- **The derived coherator of a scheme**: the total right derived functor
`RQ_X : D(𝒪_X) ⥤ D(QCoh(𝒪_X))` of the coherator `Q_X`, the right adjoint of the inclusion
`QCoh(𝒪_X) ⥤ Mod(𝒪_X)`. -/
def derivedCoheratorOfScheme :
    DerivedCategory (SheafOfModules.{u} X.ringCatSheaf) ⥤
      DerivedCategory (SheafOfModules.isQuasicoherent X.ringCatSheaf).FullSubcategory :=
  haveI := hasRightDerivedFunctor_mapHomologicalComplex_comp_Q (modulesCoherator X)
  ((modulesCoherator X).mapHomologicalComplex (ComplexShape.up ℤ) ⋙
    DerivedCategory.Q).totalRightDerived DerivedCategory.Q
      (HomologicalComplex.quasiIso (SheafOfModules.{u} X.ringCatSheaf) (ComplexShape.up ℤ))

/-- The unit `Q_X ⋙ Q ⟶ Q ⋙ RQ_X` of the derived coherator, on cochain complexes. -/
def derivedCoheratorOfSchemeUnit :
    (modulesCoherator X).mapHomologicalComplex (ComplexShape.up ℤ) ⋙
        DerivedCategory.Q
          (C := (SheafOfModules.isQuasicoherent X.ringCatSheaf).FullSubcategory) ⟶
      DerivedCategory.Q (C := SheafOfModules.{u} X.ringCatSheaf) ⋙ derivedCoheratorOfScheme X :=
  haveI := hasRightDerivedFunctor_mapHomologicalComplex_comp_Q (modulesCoherator X)
  ((modulesCoherator X).mapHomologicalComplex (ComplexShape.up ℤ) ⋙
    DerivedCategory.Q).totalRightDerivedUnit DerivedCategory.Q
      (HomologicalComplex.quasiIso (SheafOfModules.{u} X.ringCatSheaf) (ComplexShape.up ℤ))

/-- `RQ_X` is a total right derived functor of the coherator of `X`. -/
instance derivedCoheratorOfScheme_isRightDerivedFunctor :
    (derivedCoheratorOfScheme X).IsRightDerivedFunctor (derivedCoheratorOfSchemeUnit X)
      (HomologicalComplex.quasiIso (SheafOfModules.{u} X.ringCatSheaf) (ComplexShape.up ℤ)) :=
  haveI := hasRightDerivedFunctor_mapHomologicalComplex_comp_Q (modulesCoherator X)
  inferInstanceAs ((((modulesCoherator X).mapHomologicalComplex (ComplexShape.up ℤ) ⋙
      DerivedCategory.Q).totalRightDerived DerivedCategory.Q
      (HomologicalComplex.quasiIso (SheafOfModules.{u} X.ringCatSheaf)
        (ComplexShape.up ℤ))).IsRightDerivedFunctor
    (((modulesCoherator X).mapHomologicalComplex (ComplexShape.up ℤ) ⋙
      DerivedCategory.Q).totalRightDerivedUnit DerivedCategory.Q
      (HomologicalComplex.quasiIso (SheafOfModules.{u} X.ringCatSheaf)
        (ComplexShape.up ℤ)))
    (HomologicalComplex.quasiIso (SheafOfModules.{u} X.ringCatSheaf) (ComplexShape.up ℤ)))

end General

end DCAG.DerivedQCoh

end
