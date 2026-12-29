/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Intersection/TorFormula/TorSheafStalk.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.CategoryTheory.Monoidal.Tor
public import Preliminaries.Tags.StacksAttribute
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.Intersection.TorFormula.CoherentTorSheaves
public import Preliminaries.SheavesOfModules.ReflexiveHull.LocalKernelPresentation
public import Preliminaries.CohomologyOnSites.TorsorsAndColimits.KFlatResolution
public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRingsExact
public import Mathlib.Algebra.Homology.BifunctorFlip
public import Mathlib.Algebra.Homology.Embedding.ExtendHomology
public import Mathlib.CategoryTheory.Abelian.Projective.Extend
public import Mathlib.LinearAlgebra.TensorProduct.Tower
public import Preliminaries.DerivedCategories.Embedding.ExtendMap
public import Preliminaries.MoreOnAlgebra.Homology.SpectralSequence.Tor
public import Preliminaries.MoreOnAlgebra.ExtendScalars.Flat
public import Preliminaries.MoreOnAlgebra.KFlat.Flat
public import Preliminaries.MoreOnAlgebra.KFlat.ProjectiveResolution
public import Preliminaries.MoreOnAlgebra.TensorComplex.SingleTensor
public import Preliminaries.MoreOnAlgebra.Tor.DerivedTensorLargeUniverse
public import Preliminaries.CohomologyOfSheaves.KFlat.StalkCriterion

/-!
# The stalk of a Tor sheaf is the Tor module of the stalks

Let `X` be a scheme and let `ℱ`, `𝒢` be `𝒪_X`-modules. The stalk at a point `x` of the Tor sheaf
`Tor_p^{𝒪_X}(ℱ, 𝒢)` is the Tor module `Tor_p^{𝒪_{X, x}}(ℱ_x, 𝒢_x)` of the two stalks over the
local ring. This is the second clause of Lemma 43.14.2 and the "basic fact we will use
frequently" with which Section 43.14 opens.

The proof is the one the source indicates, in three steps. Choose K-flat resolutions `P → ℱ` and
`Q → 𝒢`; then `Tor_p^{𝒪_X}(ℱ, 𝒢)` is the `(-p)`-th cohomology of `Tot(P ⊗_{𝒪_X} Q)`, so its
stalk is the `(-p)`-th homology of the complex of stalks of that total complex. The stalk functor
carries the total tensor complex to the total tensor complex of the stalks, and carries a K-flat
complex to a K-flat complex — the two halves of the stalk criterion for K-flatness, Tag 06YB.
Finally a K-flat resolution computes `Tor` over a ring, so contracting `Q_x` against the K-flat
`P_x` leaves `Tor_p^{𝒪_{X, x}}(ℱ_x, 𝒢_x)`.

## Main definitions

* `AlgebraicGeometry.TorFormula.flatRes` and `AlgebraicGeometry.TorFormula.flatResHom` — the
  chosen K-flat resolution of a module placed in degree `0`, and its augmentation.

## Implementation notes

The resolutions are the library's *chosen* ones, `DCAG.Cohomology.kFlatResolution`, rather than
witnesses extracted from an existence statement: the result is data, so a resolution picked by
`Classical.choose` at each use would not be well defined.

The ring of scalars is the `RingCat`-valued stalk
`TopCat.Presheaf.stalk (DCAG.SheafOfModules.Tensor.ringSheaf X.sheaf).obj x`, which is the ring
that `AlgebraicGeometry.Scheme.Modules.stalkFunctor` takes its modules over. It is the local ring
`𝒪_{X, x}` of the source, in the spelling the stalk functor produces; the `CommRingCat`-valued
stalk `X.presheaf.stalk x` is the same ring in the other spelling, and a comparison between the
two is still owed by anything that wants to read this result against
`Ideal.localIntersectionMultiplicity`, which is phrased over the latter.

`MonoidalCategory` and `MonoidalPreadditive` for the stalk module category are supplied
explicitly in each statement. They are not found by instance search: `ModuleCat` is indexed by a
`Ring` instance, the stalk carries two defeq but differently spelled ones — the `RingCat` one and
the one derived from `DCAG.StalkTensor.commRing_stalk_ringSheaf` — and search runs at a
transparency where that difference is invisible. For the same reason several instance arguments
below are passed positionally, pinned with `inferInstanceAs`, rather than left to search; `exact`
and function application then unify the two spellings at default transparency.

The result is built as two declarations composed in a third rather than as one chain, so that no
declaration has to elaborate another's interior.

### Clause (4) of Tag 0AZT is not carried

Lemma 43.14.2 also asserts that `Tor_p^{𝒪_X}(ℱ, 𝒢)` vanishes for `p > dim X` on a nonsingular
variety. That is not proved here. With the stalk comparison below it reduces to the vanishing of
`Tor_p` over a regular local ring of dimension at most `dim X`, since a sheaf is zero exactly
when all its stalks are.

## References

* [Stacks Project, Tag 0AZT](https://stacks.math.columbia.edu/tag/0AZT)
* [Stacks Project, Tag 06YB](https://stacks.math.columbia.edu/tag/06YB)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open DCAG.AlgebraicGeometry.ReflexiveModules (schemeRingedSite)

universe u

attribute [local instance 100000] HasDerivedCategory.standard

namespace AlgebraicGeometry.TorFormula

/-- The chosen K-flat resolution of an `𝒪_X`-module placed in degree `0`. -/
def flatRes (X : Scheme.{u}) (F : X.Modules) : CochainComplex X.Modules ℤ :=
  letI : HasWeakSheafify (schemeRingedSite X).J AddCommGrpCat.{u} :=
    inferInstanceAs (HasWeakSheafify (Opens.grothendieckTopology ↥X) AddCommGrpCat.{u})
  letI : (schemeRingedSite X).J.WEqualsLocallyBijective AddCommGrpCat.{u} :=
    inferInstanceAs ((Opens.grothendieckTopology ↥X).WEqualsLocallyBijective AddCommGrpCat.{u})
  DCAG.Cohomology.kFlatResolution (schemeRingedSite X)
    ((HomologicalComplex.single X.Modules (ComplexShape.up ℤ) 0).obj F)

/-- The augmentation of the chosen K-flat resolution onto the module it resolves. -/
def flatResHom (X : Scheme.{u}) (F : X.Modules) :
    flatRes X F ⟶ (HomologicalComplex.single X.Modules (ComplexShape.up ℤ) 0).obj F :=
  letI : HasWeakSheafify (schemeRingedSite X).J AddCommGrpCat.{u} :=
    inferInstanceAs (HasWeakSheafify (Opens.grothendieckTopology ↥X) AddCommGrpCat.{u})
  letI : (schemeRingedSite X).J.WEqualsLocallyBijective AddCommGrpCat.{u} :=
    inferInstanceAs ((Opens.grothendieckTopology ↥X).WEqualsLocallyBijective AddCommGrpCat.{u})
  DCAG.Cohomology.kFlatResolutionHom (schemeRingedSite X)
    ((HomologicalComplex.single X.Modules (ComplexShape.up ℤ) 0).obj F)

/-- The chosen resolution is K-flat. -/
theorem flatRes_kFlat (X : Scheme.{u}) (F : X.Modules) :
    DCAG.SheafOfModules.KFlat.{u, u, u} X.sheaf (flatRes X F) :=
  let : HasWeakSheafify (schemeRingedSite X).J AddCommGrpCat.{u} :=
    inferInstanceAs (HasWeakSheafify (Opens.grothendieckTopology ↥X) AddCommGrpCat.{u})
  let : (schemeRingedSite X).J.WEqualsLocallyBijective AddCommGrpCat.{u} :=
    inferInstanceAs ((Opens.grothendieckTopology ↥X).WEqualsLocallyBijective AddCommGrpCat.{u})
  DCAG.Cohomology.kFlatResolution_kFlat (schemeRingedSite X) _

/-- The augmentation of the chosen resolution is a quasi-isomorphism. -/
instance flatResHom_quasiIso (X : Scheme.{u}) (F : X.Modules) : QuasiIso (flatResHom X F) :=
  letI : HasWeakSheafify (schemeRingedSite X).J AddCommGrpCat.{u} :=
    inferInstanceAs (HasWeakSheafify (Opens.grothendieckTopology ↥X) AddCommGrpCat.{u})
  letI : (schemeRingedSite X).J.WEqualsLocallyBijective AddCommGrpCat.{u} :=
    inferInstanceAs ((Opens.grothendieckTopology ↥X).WEqualsLocallyBijective AddCommGrpCat.{u})
  DCAG.Cohomology.kFlatResolutionHom_quasiIso (schemeRingedSite X) _

end AlgebraicGeometry.TorFormula

end
