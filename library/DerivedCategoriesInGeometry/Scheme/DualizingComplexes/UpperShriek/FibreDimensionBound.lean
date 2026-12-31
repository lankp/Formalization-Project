/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/Dualizing/UpperShriek/FibreDimensionBound.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names, docstrings, proofs.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DualizingComplexes.DerivedHomDuality.Duality
public import Preliminaries.CommutativeAlgebra.ChangeOfRings.ExtendScalarsRingIso
public import Preliminaries.CommutativeAlgebra.CohenMacaulay.OpenLocus
public import Preliminaries.CommutativeAlgebra.CompleteIntersection.AtPrime.Criterion
public import Preliminaries.CommutativeAlgebra.EssentialFiniteness.Defs
public import Preliminaries.CommutativeAlgebra.Flat.Nilpotent
public import Preliminaries.MoreOnAlgebra.Dualizing.LocalizedExt
public import Preliminaries.MoreOnAlgebra.Dualizing.TrivialDualityRing.Ext
public import Preliminaries.MoreOnAlgebra.Dualizing.UpperShriek.Defs
public import Preliminaries.MoreOnAlgebra.HomComplex.RHom.BaseChangeIsomorphism
public import Preliminaries.MoreOnAlgebra.HomComplex.RHom.BaseChangeMap
public import Preliminaries.MoreOnAlgebra.HomComplex.RHom.HomComplexChangeOfRings
public import Preliminaries.MoreOnAlgebra.HomComplex.RHom.ModelRestrictScalars
public import Preliminaries.MoreOnAlgebra.HomComplex.RHom.ScalarTransport
public import Preliminaries.MoreOnAlgebra.Tor.BaseChangeTensorIso
public import Preliminaries.Topology.Dimension.CatenaryOfDimensionFunction

/-!
# The base ring over the polynomial algebra of a presentation

Let `R → A` be a homomorphism of finite type and `P` the polynomial algebra of a polynomial
presentation.  Then `R ⊗_R^L P = P` in degree zero, so that the relative dualizing complex `f^!(R)`
is `RHom_P(A, P)[n]`.

## Main definitions

* `Dualizing.PolynomialPresentation.derivedExtensionUnitIso`: the isomorphism `R ⊗_R^L P ≅ P`.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian

attribute [local instance] HasDerivedCategory.standard

universe u

namespace Dualizing

/-- **`R ⊗_R^L P = P` in degree zero** for the polynomial algebra `P` of a presentation. -/
noncomputable def PolynomialPresentation.derivedExtensionUnitIso
    {R A : Type u} [CommRing R] [CommRing A] {f : R →+* A} (p : PolynomialPresentation f) :
    (p.derivedExtension.{u, 0}).obj
        ((DerivedCategory.singleFunctor (ModuleCat.{u} R) 0).obj (ModuleCat.of R R)) ≅
      (DerivedCategory.singleFunctor (ModuleCat.{u} p.Poly) 0).obj
        (ModuleCat.of p.Poly p.Poly) := by
  let F := ModuleCat.extendScalars.{u, u, u} (MvPolynomial.C : R →+* p.Poly)
  letI : Limits.PreservesFiniteLimits F :=
    ModuleCat.extendScalars_preservesFiniteLimits_of_flat'.{u, 0} _ p.flat_C
  change F.mapDerivedCategory.obj _ ≅ _
  exact (F.mapDerivedCategorySingleFunctor 0).app (ModuleCat.of R R) ≪≫
    (DerivedCategory.singleFunctor (ModuleCat.{u} p.Poly) 0).mapIso
      (RingHom.extendScalarsRingIso (MvPolynomial.C : R →+* p.Poly))

end Dualizing

end
