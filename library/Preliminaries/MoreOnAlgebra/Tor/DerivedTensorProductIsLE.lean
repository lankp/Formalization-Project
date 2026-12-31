/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Homology/Tor/DerivedTensorProductIsLE.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.MoreOnAlgebra.TorAmplitude.Defs
public import Preliminaries.CohomologyOnSites.DerivedTensor.LeftKFlatResolutions
public import Preliminaries.ModulesOnSites.Sheaf.Abelian
public import Preliminaries.CohomologyOnSites.DerivedTensor.ResolutionBySumsOfExtensionsByZero
public import Preliminaries.DerivedCategories.Tor.DerivedTensorBoundedAbove
public import Preliminaries.MoreOnAlgebra.Tor.DerivedTensor
public import Preliminaries.MoreOnAlgebra.TorAmplitude.Triangle

/-!
# Bounds above of a derived tensor product

The derived tensor product of an object of `D^{≤ a}(R)` and one of `D^{≤ b}(R)` lies in `D^{≤ a +
b}(R)`. No factor is assumed to be bounded below.

## References

* [Stacks Project, Tag 0BYI](https://stacks.math.columbia.edu/tag/0BYI)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits
open DCAG.TorAmplitudeTriangle (DerivedCat)

namespace CochainComplex.DerivedTensor

attribute [local instance] HasDerivedCategory.standard

universe u

variable {R : Type u} [CommRing R]

/-- For a derived tensor product on `D(R)`, the tensor product of an object of `D^{≤ a}(R)` and one
of `D^{≤ b}(R)` lies in `D^{≤ a + b}(R)`. -/
theorem isLE_tensor (T : DerivedTensorProduct R) (K L : DerivedCat R) (a b : ℤ)
    [K.IsLE a] [L.IsLE b] : ((T.tensor.obj K).obj L).IsLE (a + b) :=
  isLE_of_kFlatComparison.{u, u} ((T.tensor.obj K).obj L) K L a b
    fun P Q eP eQ hP hQ ↦ ⟨(T.tensor.mapIso eP).app L ≪≫
      (T.tensor.obj (DerivedCategory.Q.obj P)).mapIso eQ ≪≫ T.comparison P Q hP hQ⟩

/-- The statement `isLE_tensor` for the canonical derived tensor product. -/
theorem isLE_canonicalDerivedTensorProduct (K L : DerivedCat R) (a b : ℤ)
    [K.IsLE a] [L.IsLE b] :
    (((canonicalDerivedTensorProduct R).tensor.obj K).obj L).IsLE (a + b) :=
  isLE_tensor (canonicalDerivedTensorProduct R) K L a b

end CochainComplex.DerivedTensor
