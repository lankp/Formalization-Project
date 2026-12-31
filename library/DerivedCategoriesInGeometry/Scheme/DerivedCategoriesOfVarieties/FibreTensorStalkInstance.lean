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
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfVarieties.PerfectFibreBands
public import Preliminaries.MoreOnAlgebra.Tor.DerivedTensor
public import Preliminaries.CohomologyOfSheaves.DerivedPullback.ExtensionByZeroBaseChange
public import Preliminaries.MoreOnAlgebra.KFlat.ScalarEquivalenceDerivedTensor
public import Preliminaries.MoreOnAlgebra.Tor.CanonicalTensorDerivedBifunctor
public import Preliminaries.DerivedCategories.Resolution.NatIntBridge
public import Preliminaries.MoreOnAlgebra.TorAmplitude.CanonicalCertificate
public import Preliminaries.CohomologyOfSheaves.DerivedPushforward.ProjectionFormulaClosedEmbeddingUnconditional
import Preliminaries.Tags.StacksAttribute

/-!
# The derived form of Tag 01CB on a fibre product of schemes

`AlgebraicGeometry.FibreTensorComparisons f g` bundles the comparisons for the derived tensor
product on `D(𝒪_{X ×_S Y})` that the reflection step of [Stacks, Tag 0FZ9] consumes, and
`StacksFrontier/AlgebraicGeometry/ResolutionsAndBounds/FibreTensorInstance.lean` builds all of it
except the field `stalk`, the derived form of [Stacks, Tag 01CB]:

`(E ⊗^𝐋_{𝒪_{X ×_S Y}} F)_z ≅ E_z ⊗^𝐋_{𝒪_{X ×_S Y, z}} F_z`.

This file supplies that field, so that the bundle is **unconditional** for a fibre product of
schemes.

## Implementation notes

*Why there is anything to do.* The derived comparison with the stalk functor is in the library
twice, and neither copy is at the spelling the bundle asks for.
`DCAG.SheafOfModules.DerivedTensorStalk.derivedTensorStalkIsoGeneral` is the right statement —
both tensor factors arbitrary, the ringed-site derived tensor product of [Stacks, Tag 06YU]
upstairs and the canonical derived tensor product of [Stacks, Tag 0BYI] downstairs — but it is
stated over the `RingCat`-valued stalk
`TopCat.Presheaf.stalk (C := RingCat) (DCAG.SheafOfModules.Tensor.ringSheaf R).obj z` of the
sheaf of rings, whereas `AlgebraicGeometry.FibreTensorComparisons.ringTensor` is a derived tensor
product over the local ring `𝒪_{X ×_S Y, z}`, which is the `CommRingCat`-valued stalk. The two
differ by `AlgebraicGeometry.ringCatStalkRingEquiv`.

Three statements cross that ring isomorphism:

* `AlgebraicGeometry.derivedStalkSpellingFunctorIsoAnyModel` factors the derived stalk functor
  over the local ring as the derived stalk functor over the `RingCat`-valued stalk followed by
  restriction of scalars along `ringCatStalkRingEquiv`;
* `CochainComplex.KFlatBifunctor.restrictScalarsDerivedTensorObjIso` carries the derived tensor
  product across restriction of scalars along a ring isomorphism;
* `CochainComplex.DerivedTensor.derivedBifunctorCanonicalTensorIso` identifies the K-flat descent
  of [Stacks, Tag 06YU] over a ring, which the previous item is phrased in, with the canonical
  derived tensor product of [Stacks, Tag 0BYI], which the bundle is phrased in.

*The braiding.*  `AlgebraicGeometry.fourierMukaiTensor f g E` is `- ⊗^𝐋 E`, so
`(fourierMukaiTensor f g E).obj F` is `F ⊗^𝐋 E` with `F` in the first slot, while the bundle's
field asks for `E_z ⊗^𝐋 F_z` with `E` first.  One commutativity isomorphism is therefore needed,
and it is taken downstairs, over the stalk ring, where
`CochainComplex.DerivedTensor.derivedTensorProductCommIso` provides it for the canonical derived
tensor product.

*No naturality is claimed.*  The field is a family of isomorphisms quantified over the point and
over both arguments, with no coherence condition, which is exactly what the chain below produces;
every link is in fact natural, but that is not recorded.

## References

* [Stacks Project, Tag 01CB](https://stacks.math.columbia.edu/tag/01CB)
* [Stacks Project, Tag 06YU](https://stacks.math.columbia.edu/tag/06YU)
* [Stacks Project, Tag 0BYI](https://stacks.math.columbia.edu/tag/0BYI)
* [Stacks Project, Tag 0FZ9](https://stacks.math.columbia.edu/tag/0FZ9)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry

attribute [local instance 10000] HasDerivedCategory.standard

/-- The canonical derived tensor product of [Stacks, Tag 0BYI] on the derived category of
modules over the local ring of a scheme at a point. -/
abbrev localRingDerivedTensor (W : Scheme.{u}) (z : ↥W) :
    CochainComplex.DerivedTensor.DerivedTensorProduct (W.presheaf.stalk z) :=
  CochainComplex.DerivedTensor.canonicalDerivedTensorProduct _

/-- **The derived form of [Stacks, Tag 01CB] over the local ring of a scheme**: the derived
stalk at `z` of `E ⊗^𝐋_{𝒪_W} F` is `E_z ⊗^𝐋_{𝒪_{W,z}} F_z`, for arbitrary objects of
`D(𝒪_W)`.

This is `DCAG.SheafOfModules.DerivedTensorStalk.derivedTensorStalkIsoGeneral` transported
from the `RingCat`-valued stalk of the sheaf of rings to the local ring along
`AlgebraicGeometry.ringCatStalkRingEquiv`. -/
def derivedStalkTensorIso (W : Scheme.{u}) (z : ↥W)
    (E F : DerivedCategory W.Modules) :
    (derivedStalkFunctor z).obj
        (((DCAG.DerivedTensor.RingedSite.canonicalDerivedTensorProduct W.sheaf).tensor.obj
          E).obj F) ≅
      ((localRingDerivedTensor W z).tensor.obj ((derivedStalkFunctor z).obj E)).obj
        ((derivedStalkFunctor z).obj F) :=
  let _stalkCommRing := DCAG.StalkTensor.commRing_stalk_ringSheaf W.sheaf z
  let sp := AlgebraicGeometry.derivedStalkSpellingFunctorIsoAnyModel z
  let e := AlgebraicGeometry.ringCatStalkRingEquiv z
  sp.app _ ≪≫
    (ModuleCat.restrictScalars e.symm.toRingHom).mapDerivedCategory.mapIso
      ((DCAG.SheafOfModules.DerivedTensorStalk.derivedTensorStalkIsoGeneral
          W.sheaf z E F).symm ≪≫
        (((CochainComplex.DerivedTensor.derivedBifunctorCanonicalTensorIso _).app _).app _).symm) ≪≫
    CochainComplex.KFlatBifunctor.restrictScalarsDerivedTensorObjIso e.symm _ _ ≪≫
    ((CochainComplex.DerivedTensor.derivedBifunctorCanonicalTensorIso _).app _).app _ ≪≫
    ((localRingDerivedTensor W z).tensor.mapIso (sp.app E).symm).app _ ≪≫
    ((localRingDerivedTensor W z).tensor.obj _).mapIso (sp.app F).symm

end AlgebraicGeometry

end
