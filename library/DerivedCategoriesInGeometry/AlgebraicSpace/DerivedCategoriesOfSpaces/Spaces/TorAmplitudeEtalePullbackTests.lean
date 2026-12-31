/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/TorAmplitudeEtalePullbackTests.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; notation.
-/
module

public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.SeparatedEtaleDiagonalSplitEpi
public import Preliminaries.CohomologyOfSheaves.KFlatAndDerivedPullback.StrictlyPerfectIsKFlat
public import Preliminaries.CohomologyOfSheaves.PerfectComplexes.Defs
public import Preliminaries.CohomologyOfSheaves.PseudoCoherence.Representatives
public import Preliminaries.CohomologyOfSheaves.StrictlyPerfect.LocalLiftingOverASlice
public import Preliminaries.CohomologyOfSheaves.StrictlyPerfect.LocalNullHomotopy
public import Preliminaries.CohomologyOfSheaves.StrictlyPerfect.LocalRepresentation
public import Preliminaries.CohomologyOfSheaves.StrictlyPerfectRestriction.CorrespondingOpens
public import Preliminaries.CohomologyOfSheaves.SupportedComplexes.RestrictionToComplement
public import Preliminaries.CohomologyOfSheaves.TorAmplitude.Triangles
public import Preliminaries.CohomologyOnSites.KFlat.BoundedAboveFlatComplexes
public import Preliminaries.CohomologyOnSites.TorAmplitude.Defs
public import Preliminaries.ModulesOnSites.OverFunctorFree

/-!
# Tor amplitude along a separated étale morphism is detected by the pulled-back test modules

Let `f : X ⟶ Y` be a separated étale morphism of algebraic spaces over a scheme `S` contained in a
big fppf site `B`, and let `E` be an object of `D(𝒪_X)` on the small étale ringed site of `X`. Tor
amplitude in `[a, b]` for `E`, Stacks 08FZ, asks that `Hⁱ(E ⊗^L_{𝒪_X} ℳ) = 0` for `i ∉ [a, b]` and
every `𝒪_X`-module `ℳ`. The test modules `f^*𝒩`, for `𝒩` an `𝒪_Y`-module, suffice.

## Main results

* `AlgebraicGeometry.Space.hasTorAmplitude_of_forall_modulePullback`: if `Hⁱ(E ⊗^L_{𝒪_X} f^*𝒩) = 0`
  for `i ∉ [a, b]` and every `𝒪_Y`-module `𝒩`, then `E` has Tor amplitude in `[a, b]`.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u d

namespace AlgebraicGeometry.Space

open DCAG.SheafOfModules (DerivedTensorProduct)

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
  {X Y : AlgebraicSpaces B S hS}
  [HasDerivedCategory.{d} (Modules.{u, u} B S hS X.1 X.2)]
  [(DCAG.SheafOfModules.Tensor.sheafTensor.{u + 1, u, u, u, u}
    (smallEtaleRingedSite B S hS X.1 X.2).O).Additive]
  [∀ M, ((DCAG.SheafOfModules.Tensor.sheafTensor.{u + 1, u, u, u, u}
    (smallEtaleRingedSite B S hS X.1 X.2).O).obj M).Additive]
  [∀ (K L : CochainComplex (Modules.{u, u} B S hS X.1 X.2) ℤ),
    HomologicalComplex.HasMapBifunctor K L
      (DCAG.SheafOfModules.Tensor.sheafTensor.{u + 1, u, u, u, u}
        (smallEtaleRingedSite B S hS X.1 X.2).O)
      (ComplexShape.up ℤ)]

/-- **Tor amplitude along a separated étale morphism is detected by the pulled-back test modules.**
Let `f : X ⟶ Y` be a separated étale morphism of algebraic spaces and let `E` be an object of
`D(𝒪_X)`. If `Hⁱ(E ⊗^L_{𝒪_X} (f^*𝒩)[0]) = 0` for every `𝒪_Y`-module `𝒩` and every `i ∉ [a, b]`, then
`E` has Tor amplitude in `[a, b]`. -/
theorem hasTorAmplitude_of_forall_modulePullback (f : X ⟶ Y) (het : IsEtale B S hS f.hom)
    (hsep : IsSeparated B S hS f.hom)
    (T : DerivedTensorProduct.{u + 1, u, u, d} (smallEtaleRingedSite B S hS X.1 X.2))
    (E : RingedSite.DerivedModules.{u + 1, u, u, d} (smallEtaleRingedSite B S hS X.1 X.2))
    (a b : ℤ)
    (hE : ∀ (N : Modules.{u, u} B S hS Y.1 Y.2) (i : ℤ), i ∉ Set.Icc a b →
      IsZero ((DerivedCategory.homologyFunctor (Modules.{u, u} B S hS X.1 X.2) i).obj
        ((T.tensor.obj E).obj
          ((DerivedCategory.singleFunctor (Modules.{u, u} B S hS X.1 X.2) 0).obj
            ((modulePullback B S hS f).obj N))))) :
    DerivedTensorProduct.HasTorAmplitude T E a b := fun M i hi ↦
  DCAG.Cohomology.TorAmplitude.isZero_obj_of_retract
    (DerivedCategory.singleFunctor (Modules.{u, u} B S hS X.1 X.2) 0 ⋙ T.tensor.obj E ⋙
      DerivedCategory.homologyFunctor (Modules.{u, u} B S hS X.1 X.2) i)
    (counitSplitEpiOfSeparatedEtale B S hS f het hsep M).section_
    ((modulePullbackAdjunction B S hS f).counit.app M)
    (counitSplitEpiOfSeparatedEtale B S hS f het hsep M).id
    (hE ((modulePushforward B S hS f).obj M) i hi)

end AlgebraicGeometry.Space

end
