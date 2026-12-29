/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Perfect/AffineChartwiseBaseChangeSheafHomPseudoCoherent.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Spaces.RepresentedAffineBaseChangeCompCriterion
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleModuleKFlat
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Spaces.AffineChartwiseBaseChangeTensor
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.AffineQuadrupleEtale
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Spaces.HasFiniteTorDimension
public import Preliminaries.CohomologyOnSites.InternalHom.DerivedTensorHomDiagonalLeftTensor
public import Preliminaries.Categories.Adjunction.PullbackInternalHomPushforward
public import Preliminaries.CohomologyOnSites.DerivedTensor.Associativity
public import Preliminaries.CohomologyOnSites.DerivedTensor.AssociativityGeneral
public import Preliminaries.CohomologyOnSites.InternalHom.DerivedCurryingCounitFormula
public import Preliminaries.CohomologyOnSites.InternalHom.DerivedCurryingOnModels
public import Preliminaries.CohomologyOnSites.InternalHom.DerivedTensorMonoidalClosed
public import Preliminaries.CohomologyOnSites.InternalHom.DerivedTensorSheafHomAdjunctionSlot
public import Preliminaries.CohomologyOnSites.InternalHom.UncurryTensorHomInterchange
public import Preliminaries.CohomologyOfSheaves.InternalHom.DerivedTensorHomDiagonalModels
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Spaces.AffineChartwiseBaseChangeTensorRight
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Spaces.DualityRightAdjointBaseChangeAffine
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.CohomologyBaseChangeSheafHom
public import AlgebraicSpaceTheory.GroupoidsInAlgebraicSpaces.Spaces.Groupoids.QuasicoherentAbelian
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Spaces.QuasicoherentDerivedDirectImage
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Spaces.SmallEtaleDerivedBaseChangeComp
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleDerivedModuleAdjunction
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Spaces.SmallEtaleDerivedSheafHom
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleDerivedTensor
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleDerivedBaseChange
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.DerivedSheafHomQuasicoherent
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.DerivedTensorHomDiagonal
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.DerivedPullback
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Spaces.RepresentedAffineDerivedPullbackBoundedBelow
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Spaces.SmallEtaleDerivedBaseChangeCompCondition
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Spaces.SmallEtaleDerivedBaseChangeCompKunneth
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Spaces.DerivedPushforwardReflectsIso
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Spaces.SmallEtaleProjectionFormulaSnd
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Spaces.SmallEtaleProjectionFormulaIso
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleDerivedPullbackTensorComp
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.AffineGenerator
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Spaces.QuasicoherentDerivedPushforward
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Spaces.AffineDerivedPushforwardPullbackTensor
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleDerivedPullbackLocallyFree
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Spaces.SmallEtaleLeftTensorHomDiagonal
public import Preliminaries.CohomologyOnSites.DerivedTensor.ProjectionFormula
public import Preliminaries.Categories.Adjunction.ProjectionFormulaMap
public import Mathlib.CategoryTheory.Functor.Currying
public import Preliminaries.CohomologyOfSheaves.DerivedPushforward.KunnethIsomorphism
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.AffineQuasicoherentDerivedBaseChangeSupplement
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleDerivedModulePullbackEtale
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Spaces.SmallEtaleDerivedPullbackSheafHomMapEtaleIso
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Spaces.SmallEtaleDerivedSheafHomDinaturality
public meta import Preliminaries.HomologicalAlgebra.HEqCongr

public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Spaces.SmallEtaleDerivedSheafHomTransport
public import Preliminaries.Categories.Adjunction.LeftTensorHomDiagonalTransport
public import Preliminaries.CohomologyOnSites.Modules.CohomologyOfModules
public import Preliminaries.CohomologyOnSites.InternalHom.DerivedCurryTargetNaturality
public import Preliminaries.CohomologyOnSites.InternalHom.DerivedCurryingInternalHomNaturality
/-!
# Condition (2) of Stacks 0DKG for the derived internal Hom out of a pseudo-coherent object

Let `g' ≫ f = f' ≫ g` be a commutative square of algebraic spaces with `g` of finite Tor
dimension, `K` bounded below with quasi-coherent cohomology, `K'` with quasi-coherent cohomology
and `φ : L(g')^*K ⟶ K'`. For `E` pseudo-coherent on `X`, condition (2) of Stacks 0DKG passes from
`(K, K', φ)` to `R𝓗om(E, K)`, `R𝓗om(L(g')^*E, K')` and the map of Stacks 08JF followed by `φ`.

On an affine étale quadruple `(a, b, c, a')` the condition for `R𝓗om(E, K)` is transported along
the maps of Stacks 08JF along the étale morphisms `a`, `a'` to the condition for
`R𝓗om(a^*E, a^*K)` on the square of affine schemes.

## References

* [Stacks Project, Tag 0DKI](https://stacks.math.columbia.edu/tag/0DKI)
* [Stacks Project, Tag 0DKG](https://stacks.math.columbia.edu/tag/0DKG)
* [Stacks Project, Tag 08JF](https://stacks.math.columbia.edu/tag/08JF)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite

universe u

namespace AlgebraicGeometry.Space

attribute [local instance 5000] SheafOfModules.instAbelian
attribute [-instance] DCAG.Cohomology.SiteModules.moduleSheavesAbelian
  DCAG.Cohomology.SiteModules.moduleSheavesGrothendieck

/- The standard model of the derived category: the derived functors this file uses (derived
pullback, pushforward, tensor product and internal Hom on ringed sites and topoi) are stated
on it, so the statements here must be too. -/
attribute [local instance 10000] HasDerivedCategory.standard

attribute [local instance 20000] AddCommGrpCat.FilteredColimits.forget_preservesFilteredColimits

attribute [local instance 5000] SmallEtale.instHasSheafify SmallEtale.instWEqualsLocallyBijective

attribute [local instance] etaleModulePullback_additive preservesFiniteLimits_etaleModulePullback
  preservesFiniteColimits_etaleModulePullback

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

/-- **Derived pullback along an étale morphism preserves boundedness below**: it is étale
restriction on derived categories, an exact functor commuting with cohomology. -/
theorem isBoundedBelow_smallEtaleDerivedModulePullback_of_isEtale {X₀ Y₀ : AlgebraicSpaces B S hS}
    (a : X₀ ⟶ Y₀) (ha : IsEtale B S hS a.hom)
    (K : DerivedCategory (SheafOfModules.{u} (ringedToposStructureRingSheaf B S hS Y₀)))
    (hK : DerivedCategoryB.IsBoundedBelow K) :
    DerivedCategoryB.IsBoundedBelow ((smallEtaleDerivedModulePullback B S hS a).obj K) := by
  have := etaleModulePullback_additive B S hS a ha
  have := preservesFiniteLimits_etaleModulePullback B S hS a ha
  have := preservesFiniteColimits_etaleModulePullback B S hS a ha
  obtain ⟨n₀, hn₀⟩ := hK
  refine DerivedCategoryB.isBoundedBelow_of_iso
    ((smallEtaleDerivedModulePullbackIsoEtale B S hS a ha).app K).symm ⟨n₀, fun n hn => ?_⟩
  exact ((DCAG.PseudoCoherence.mapDerivedCategoryCompHomologyFunctorIso
    (etaleModulePullback.{u, u} B S hS a ha) n).app K).isZero_iff.mpr
      ((etaleModulePullback.{u, u} B S hS a ha).map_isZero (hn₀ n hn))

end AlgebraicGeometry.Space

end
