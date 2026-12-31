/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/Dualizing/DifferentialGradedResolutionForget.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.MoreOnAlgebra.Tor.DerivedChangeOfRings
public import Preliminaries.MoreOnAlgebra.Tor.DerivedChangeOfRingsAdjunction
public import DerivedCategoriesInGeometry.Scheme.DualizingComplexes.DifferentialGradedResolutionCompact
public import Preliminaries.DifferentialGradedAlgebra.Module.BimoduleTensorRegularRight
public import Preliminaries.Tags.StacksAttribute

/-!
# The forgetful functor as a derived tensor product

Let `(E, d)` be a differential graded algebra over a commutative ring `R`. The forgetful functor
`D(E, d) ⥤ D(R)` is the derived tensor product with `E`, as a differential graded `(E, R)`-bimodule.

## Main definitions

* `Dualizing.derivedRestrictBaseForgetIso`: restriction of scalars along `R → E` is the forgetful
  functor
* `Dualizing.derivedTensorResolvingBimoduleForgetIso`: the derived tensor product with `E` is the
  forgetful functor

## References

* [Stacks Project, Tag 0BYX](https://stacks.math.columbia.edu/tag/0BYX)
* [Stacks Project, Tag 0BZE](https://stacks.math.columbia.edu/tag/0BZE)
-/

@[expose] public noncomputable section

open CategoryTheory DifferentialGraded DifferentialGradedModule

universe u

attribute [local instance 10000] HasDerivedCategory.standard

namespace DifferentialGradedModule

variable {R : Type u} [CommRing R]

/-- For a differential graded module over `R` in degree zero the complex of its homogeneous
components is the underlying complex, naturally in the module. -/
def degreeZeroComponentForgetNatIso :
    degreeZeroComponentFunctor R R ≅
      forgetToCochainComplex (DifferentialGradedAlgebra.degreeZero R R) :=
  NatIso.ofComponents degreeZeroComponentForgetIso (by
    intro M N f
    apply HomologicalComplex.hom_ext
    intro n
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    rfl)

end DifferentialGradedModule

namespace Dualizing

variable {R : Type u} [CommRing R]

/-- Restriction of scalars along `R → E` followed by taking homogeneous components is the
underlying complex of `R`-modules. -/
def degreeZeroForgetBaseIso (E : DifferentialGradedAlgebra.{u, u} R) :
    restrictScalarsFunctor (baseHom E) ⋙
        degreeZeroComponentFunctor R R ⋙ DerivedCategory.Q ≅
      forgetToCochainComplex E ⋙ DerivedCategory.Q :=
  Functor.isoWhiskerLeft (restrictScalarsFunctor (baseHom E))
    (Functor.isoWhiskerRight degreeZeroComponentForgetNatIso DerivedCategory.Q)

/-- Restriction of scalars along `R → E`, on the homotopy category, is the forgetful functor. -/
def homotopyRestrictBaseForgetIso (E : DifferentialGradedAlgebra.{u, u} R) :
    restrictScalarsHomotopyFunctor (baseHom E) ⋙
        ((quasiIsomorphisms (baseAlgebra R)).Q ⋙
          (degreeZeroDerivedEquivalence (R := R) (A := R)).functor) ≅
      forgetHomotopyToDerivedCategory E :=
  CategoryTheory.Quotient.natIsoLift _
    ((Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight (restrictScalarsHomotopyFunctorIso (baseHom E)) _ ≪≫
      Functor.associator _ _ _ ≪≫
      Functor.isoWhiskerLeft (restrictScalarsFunctor (baseHom E))
        ((Functor.associator _ _ _).symm ≪≫
          degreeZeroDerivedComponentIso (R := R) (A := R)) ≪≫
      degreeZeroForgetBaseIso E ≪≫
      (forgetHomotopyToDerivedCategoryIso E).symm)

/-- Restriction of scalars along `R → E` is the forgetful functor `D(E, d) ⥤ D(R)`. -/
def derivedRestrictBaseForgetIso (E : DifferentialGradedAlgebra.{u, u} R) :
    derivedRestriction (baseHom E) ⋙
        (degreeZeroDerivedEquivalence (R := R) (A := R)).functor ≅ derivedForget E :=
  Localization.liftNatIso (quasiIsomorphisms E).Q (quasiIsomorphisms E)
    ((quasiIsomorphisms E).Q ⋙ (derivedRestriction (baseHom E) ⋙
      (degreeZeroDerivedEquivalence (R := R) (A := R)).functor))
    ((quasiIsomorphisms E).Q ⋙ derivedForget E)
    (derivedRestriction (baseHom E) ⋙
      (degreeZeroDerivedEquivalence (R := R) (A := R)).functor) (derivedForget E)
    ((Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight (derivedRestrictionFactorization (baseHom E))
        (degreeZeroDerivedEquivalence (R := R) (A := R)).functor ≪≫
      Functor.associator _ _ _ ≪≫
      homotopyRestrictBaseForgetIso E ≪≫
      (derivedForgetFactorization E).symm)

/-- The derived tensor product with the `(E, R)`-bimodule `E` is the forgetful functor
`D(E, d) ⥤ D(R)`. -/
@[stacks 0BYX "forgetting the action is derived tensoring with the regular (E, R)-bimodule"]
def derivedTensorResolvingBimoduleForgetIso (E : DifferentialGradedAlgebra.{u, u} R) :
    Bimodule.derivedTensorFunctor (resolvingBimodule E) ⋙
        (degreeZeroDerivedEquivalence (R := R) (A := R)).functor ≅ derivedForget E :=
  Functor.isoWhiskerRight (Bimodule.derivedTensorRegularRightIso (baseHom E))
      (degreeZeroDerivedEquivalence (R := R) (A := R)).functor ≪≫
    derivedRestrictBaseForgetIso E

end Dualizing

end
