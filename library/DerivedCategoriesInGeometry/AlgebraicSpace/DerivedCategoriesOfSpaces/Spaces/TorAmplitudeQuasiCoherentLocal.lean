/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/TorAmplitudeQuasiCoherentLocal.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules; notation.
-/
module

public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.HigherDirectImageQuasicoherent
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.SeparatedEtaleDiagonalSplitEpi
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleDerivedTensor
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.SingleDegreeFreeLocality
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Spaces.QuasicoherentDerivedPushforwardDirectSums
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Spaces.TorAmplitudeQuasiCoherentTests
public import Preliminaries.CohomologyOfSheaves.TorAmplitude.Triangles
public import SchemeTheory.CohomologyOfSchemes.AffineCohomologyVanishing.CechAffineCover
public import SchemeTheory.ConstructionsOfSchemes.Constructions.ProjGradedRing.Basic
public import SchemeTheory.ConstructionsOfSchemes.OpensSheafificationInstances
public import SchemeTheory.Divisors.CoherentSubquotients.NowhereDense
public import SchemeTheory.Divisors.ReflexiveEquivalence.StalkDescent
public import SchemeTheory.MorphismsOfSchemes.QuasiProjectiveCompactification.AmpleRoute

/-!
# Tor amplitude on an algebraic space is local on the affine étale charts

Let `X` be an algebraic space and `E` an object of `D(𝒪_X)`. Two reductions for testing Tor
amplitude on quasi-coherent modules ([Stacks, Tag 08IL]):

* Tor amplitude in `[a, b]` holds on `X` as soon as it holds for the derived pullback of `E` to
  every affine étale chart `j : U ⟶ X`;
* if `X` is quasi-separated, the vanishing of `Hⁱ(E ⊗^L 𝓜)` for `i ∉ [a, b]` and all quasi-coherent
  `𝓜` passes from `E` to `Lj^*E`.

## Main results

* `AlgebraicGeometry.Space.etaleTensorHomologyIso`: `Hⁱ(Lf^*E ⊗^L (f^*𝓜)[0]) ≅ f^*Hⁱ(E ⊗^L 𝓜[0])`
  for an étale `f`.
* `AlgebraicGeometry.Space.hasTorAmplitude_of_forall_isAffineChart`: Tor amplitude is local on
  the affine étale charts.
* `AlgebraicGeometry.Space.hasTorAmplitudeOnQuasicoherent_chart`: this vanishing passes to the
  affine étale charts of a quasi-separated algebraic space.

## References

* [Stacks Project, Tag 08IL](https://stacks.math.columbia.edu/tag/08IL)
* [Stacks Project, Tag 0HAP](https://stacks.math.columbia.edu/tag/0HAP)
* [Stacks Project, Tag 03M9](https://stacks.math.columbia.edu/tag/03M9)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Space

open DCAG.SheafOfModules (DerivedTensorProduct)

attribute [local instance 10000] HasDerivedCategory.standard

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- For an étale morphism `f : X ⟶ Y`, an object `E` of `D(𝒪_Y)` and an `𝒪_Y`-module `𝓜`, the
cohomology sheaves of `Lf^*E ⊗^L (f^*𝓜)[0]` are the pullbacks of those of `E ⊗^L 𝓜[0]`. -/
def etaleTensorHomologyIso {X Y : AlgebraicSpaces B S hS} (f : X ⟶ Y)
    (hf : IsEtale B S hS f.hom) (E : DerivedCategory (Modules.{u, u} B S hS Y.1 Y.2))
    (M : Modules.{u, u} B S hS Y.1 Y.2) (i : ℤ) :
    (DerivedCategory.homologyFunctor (Modules.{u, u} B S hS X.1 X.2) i).obj
        (((smallEtaleDerivedTensor B S hS X).obj
          ((smallEtaleDerivedModulePullback B S hS f).obj E)).obj
            ((DerivedCategory.singleFunctor _ 0).obj ((modulePullback B S hS f).obj M))) ≅
      (modulePullback B S hS f).obj
        ((DerivedCategory.homologyFunctor (Modules.{u, u} B S hS Y.1 Y.2) i).obj
          (((smallEtaleDerivedTensor B S hS Y).obj E).obj
            ((DerivedCategory.singleFunctor _ 0).obj M))) :=
  (DerivedCategory.homologyFunctor (Modules.{u, u} B S hS X.1 X.2) i).mapIso
      (((smallEtaleDerivedTensor B S hS X).obj
          ((smallEtaleDerivedModulePullback B S hS f).obj E)).mapIso
        (smallEtaleDerivedModulePullbackSingleIsoOfIsEtale f hf M 0).symm ≪≫
      ((smallEtaleDerivedPullbackTensorIso f).app
        (E, (DerivedCategory.singleFunctor _ 0).obj M)).symm) ≪≫
    smallEtaleDerivedModulePullbackHomologyIsoOfIsEtale f hf _ i

/-- **Tor amplitude is local on the affine étale charts.**  If for every affine étale chart
`j : U ⟶ X` the derived pullback `Lj^*E` has Tor amplitude in `[a, b]`, then so has `E`. -/
theorem hasTorAmplitude_of_forall_isAffineChart (X : AlgebraicSpaces B S hS)
    (E : DerivedCategory (Modules.{u, u} B S hS X.1 X.2)) (a b : ℤ)
    (h : ∀ A : SmallEtale B S hS X.1, IsAffineChart B S hS X.1 A →
      DerivedTensorProduct.HasTorAmplitude.{u + 1, u, u}
        (smallEtaleDerivedTensorProduct B S hS (chartSpace B S hS X A))
        ((smallEtaleDerivedModulePullback B S hS (chartToSpace B S hS X A)).obj E) a b) :
    DerivedTensorProduct.HasTorAmplitude.{u + 1, u, u}
      (smallEtaleDerivedTensorProduct B S hS X) E a b := by
  intro M i hi
  refine isZero_of_forall_isAffineChart B S hS X _ fun A hA ↦ ?_
  have hj := isEtale_chartToSpace B S hS X A
  exact (h A hA ((modulePullback B S hS (chartToSpace B S hS X A)).obj M) i hi).of_iso
    ((modulePullbackIsoEtaleModulePullback B S hS _ hj).symm.app _ ≪≫
      (etaleTensorHomologyIso B S hS (chartToSpace B S hS X A) hj E M i).symm)

/-- **Tor amplitude tested on quasi-coherent modules**,
`AlgebraicGeometry.Space.HasTorAmplitudeOnQuasicoherent`, **passes to the affine étale charts of a
quasi-separated algebraic space.** -/
theorem hasTorAmplitudeOnQuasicoherent_chart
    (X : AlgebraicSpaces B S hS) (hXqs : IsAbsolutelyQuasiSeparated B S hS X.1)
    (E : DerivedCategory (Modules.{u, u} B S hS X.1 X.2)) (a b : ℤ)
    (hE : HasTorAmplitudeOnQuasicoherent B S hS X.2 (smallEtaleDerivedTensorProduct B S hS X)
      E a b)
    (A : SmallEtale B S hS X.1) (hA : IsAffineChart B S hS X.1 A) :
    HasTorAmplitudeOnQuasicoherent B S hS (chartSpace B S hS X A).2
      (smallEtaleDerivedTensorProduct B S hS (chartSpace B S hS X A))
      ((smallEtaleDerivedModulePullback B S hS (chartToSpace B S hS X A)).obj E) a b := by
  intro G hG i hi
  set j := chartToSpace B S hS X A
  have hj : IsEtale B S hS j.hom := isEtale_chartToSpace B S hS X A
  have hjsep : IsSeparated B S hS j.hom :=
    isSeparated_of_isEtale_of_isAffine B S hS X.2 _ hA j.hom hj
  have hjqc : IsQuasiCompact B S hS j.hom :=
    isQuasiCompact_of_isQuasiCompactSpace B S hS X.2 hXqs
      (isQuasiCompactSpace_chart B S hS A hA) j.hom
  have : G.IsQuasicoherentOnSite := hG
  have hjG := isQuasicoherentOnSite_modulePushforward_of_qcqs B S hS j hjqc
    (isQuasiSeparated_of_isSeparated B S hS hjsep) G hG
  have hz := (hE _ hjG i hi).of_iso (Iso.refl _)
  have hz' : IsZero ((DerivedCategory.homologyFunctor _ i).obj
      (((smallEtaleDerivedTensor B S hS (chartSpace B S hS X A)).obj
        ((smallEtaleDerivedModulePullback B S hS j).obj E)).obj
          ((DerivedCategory.singleFunctor _ 0).obj
            ((modulePullback B S hS j).obj ((modulePushforward B S hS j).obj G))))) :=
    (Functor.map_isZero (modulePullback B S hS j) hz).of_iso
      (etaleTensorHomologyIso B S hS j hj E _ i)
  let s := counitSplitEpiOfSeparatedEtale B S hS j hj hjsep G
  exact DCAG.Cohomology.TorAmplitude.isZero_obj_of_retract
    (DerivedCategory.singleFunctor (Modules.{u, u} B S hS _ _) 0 ⋙
      (smallEtaleDerivedTensor B S hS (chartSpace B S hS X A)).obj
        ((smallEtaleDerivedModulePullback B S hS j).obj E) ⋙
      DerivedCategory.homologyFunctor (Modules.{u, u} B S hS _ _) i)
    s.section_ ((modulePullbackAdjunction B S hS j).counit.app G) s.id hz'

end AlgebraicGeometry.Space

end
