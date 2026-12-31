/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/ResolutionsAndBounds/FibreTensorStalkInstance.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.GorensteinSchemes.GlobalInvertible
public import Preliminaries.DerivedCategories.Duality.DerivedAmplitude.UpperBounds
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.Intersection.TorFormula.CoherentTorSheaves
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfVarieties.FourierMukaiPushforwardTriangulated
public import Preliminaries.MoreOnAlgebra.Tor.DerivedTensor
public import Preliminaries.CohomologyOfSheaves.DerivedPullback.ExtensionByZeroBaseChange
public import Preliminaries.MoreOnAlgebra.KFlat.ScalarEquivalenceDerivedTensor
public import Preliminaries.MoreOnAlgebra.Tor.CanonicalTensorDerivedBifunctor
public import Preliminaries.DerivedCategories.Resolution.NatIntBridge
public import Preliminaries.MoreOnAlgebra.TorAmplitude.CanonicalCertificate
public import Preliminaries.CohomologyOfSheaves.DerivedPushforward.ProjectionFormulaClosedEmbeddingUnconditional
import Preliminaries.Tags.StacksAttribute

/-!
# The stalk of a derived tensor product on a scheme

For objects `E` and `F` of `D(𝒪_W)` on a scheme `W` and a point `z` of `W`,

`(E ⊗^𝐋_{𝒪_W} F)_z ≅ E_z ⊗^𝐋_{𝒪_{W,z}} F_z`,

the derived form of the formula for the stalk of a tensor product of sheaves of modules
([Stacks, Tag 01CB]).

## Main definitions

* `AlgebraicGeometry.localRingDerivedTensor`: the derived tensor product over the local ring.
* `AlgebraicGeometry.derivedStalkTensorIso`: the isomorphism.

## Implementation notes

The isomorphism is known over the `RingCat`-valued stalk of the structure sheaf. Three statements
carry it to the local ring:

* `AlgebraicGeometry.derivedStalkFunctorIsoRestrictScalars` factors the derived stalk functor over
  the local ring as the derived stalk functor over the `RingCat`-valued stalk followed by
  restriction of scalars along `AlgebraicGeometry.ringCatStalkRingEquiv`;
* `CochainComplex.KFlatBifunctor.restrictScalarsDerivedTensorObjIso` carries the derived tensor
  product across restriction of scalars along a ring isomorphism;
* `CochainComplex.DerivedTensor.derivedBifunctorCanonicalTensorIso` identifies the derived tensor
  product over a ring that is computed by K-flat resolutions, in which the previous item is stated,
  with the canonical one.

## References

* [Stacks Project, Tag 01CB](https://stacks.math.columbia.edu/tag/01CB)
* [Stacks Project, Tag 0BYI](https://stacks.math.columbia.edu/tag/0BYI)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry

attribute [local instance 10000] HasDerivedCategory.standard

/-- The canonical derived tensor product ([Stacks, Tag 0BYI]) on the derived category of modules
over the local ring of a scheme at a point. -/
abbrev localRingDerivedTensor (W : Scheme.{u}) (z : ↥W) :
    CochainComplex.DerivedTensor.DerivedTensorProduct (W.presheaf.stalk z) :=
  CochainComplex.DerivedTensor.canonicalDerivedTensorProduct _

/-- **The stalk of a derived tensor product**: the derived stalk at `z` of `E ⊗^𝐋_{𝒪_W} F` is
`E_z ⊗^𝐋_{𝒪_{W,z}} F_z`, for arbitrary objects of `D(𝒪_W)` ([Stacks, Tag 01CB], for the derived
tensor product).

This is `DCAG.SheafOfModules.DerivedTensorStalk.derivedStalkTensorIso` transported
from the `RingCat`-valued stalk of the sheaf of rings to the local ring along
`AlgebraicGeometry.ringCatStalkRingEquiv`. -/
def derivedStalkTensorIso (W : Scheme.{u}) (z : ↥W)
    (E F : DerivedCategory W.Modules) :
    (derivedStalkFunctor z).obj
        (((DCAG.DerivedTensor.RingedSite.canonicalDerivedTensorProduct W.sheaf).tensor.obj
          E).obj F) ≅
      ((localRingDerivedTensor W z).tensor.obj ((derivedStalkFunctor z).obj E)).obj
        ((derivedStalkFunctor z).obj F) :=
  let _stalkCommRing := DCAG.StalkTensor.commRingStalkRingSheaf W.sheaf z
  let sp := AlgebraicGeometry.derivedStalkFunctorIsoRestrictScalars z
  let e := AlgebraicGeometry.ringCatStalkRingEquiv z
  sp.app _ ≪≫
    (ModuleCat.restrictScalars e.symm.toRingHom).mapDerivedCategory.mapIso
      ((DCAG.SheafOfModules.DerivedTensorStalk.derivedStalkTensorIso
          W.sheaf z E F).symm ≪≫
        (((CochainComplex.DerivedTensor.derivedBifunctorCanonicalTensorIso _).app _).app _).symm) ≪≫
    CochainComplex.KFlatBifunctor.restrictScalarsDerivedTensorObjIso e.symm _ _ ≪≫
    ((CochainComplex.DerivedTensor.derivedBifunctorCanonicalTensorIso _).app _).app _ ≪≫
    ((localRingDerivedTensor W z).tensor.mapIso (sp.app E).symm).app _ ≪≫
    ((localRingDerivedTensor W z).tensor.obj _).mapIso (sp.app F).symm

end AlgebraicGeometry

end
