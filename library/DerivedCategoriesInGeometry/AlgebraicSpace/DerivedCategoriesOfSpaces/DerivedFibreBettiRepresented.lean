/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Perfect/DerivedFibreBettiRepresented.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; notation.
-/
module

public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleDerivedModulePullback
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleStalkAsPullback
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.DerivedFibreBettiNumbers
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Spaces.PseudoCoherentCohomologyUnconditional
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Spaces.QuasicoherentDerivedPullback
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.DerivedFibreBettiBaseChange
public import Preliminaries.CohomologyOfSheaves.DerivedPushforward.PullbackPushforwardAdjunction
public import Preliminaries.CohomologyOfSheaves.KFlatAndDerivedPullback.DerivedPullbackOfKFlat
public import Preliminaries.CohomologyOnSites.PseudoCoherent.PerfectObjects
public import Preliminaries.DerivedCategories.DerivedCategory.ExistsKInjectiveResolution
public import Preliminaries.MoreOnAlgebra.TorAmplitude.Local

/-!
# Derived fibres on a scheme regarded as an algebraic space

Let `T` be a scheme in the big fppf site over `S` and let `ω` be an object of `D(𝒪_T)`. The
algebraic space `h_T` represented by `T` has the small étale site of `T` as its small étale site,
and `ε^*ω` is an object of `D(𝒪_{h_T})`, where `ε^*` is the associated-module functor of Stacks 03DU
(4) on derived categories. A field-valued point `p : Spec(k) ⟶ h_T` is a morphism of schemes
`r : Spec(k) ⟶ T`. The étale derived fibre of `ε^*ω` at `p` is the Zariski derived fibre of `ω`
along `r`:

`dim_k H^n(Lp^*(ε^*ω)) = dim_k H^n(Lr^*ω) = dim_{κ(t)} H^n(ω ⊗^𝐋 κ(t))`,

`t` being the image of the closed point. Consequently, for an object `K` of `D(𝒪_Y)` with
quasi-coherent cohomology on an algebraic space `Y`, in particular for a perfect `K`, the
derived-fibre Betti numbers at a field-valued point depend only on the point of `|Y|` it represents
(Stacks 03BU).

## Main results

* `AlgebraicGeometry.Space.derivedCategoryB_of_isPerfect`: a perfect object of `D(𝒪_Y)` has
  quasi-coherent cohomology.
-/

@[expose] public noncomputable section

open CategoryTheory
open DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces (derivedPullback)

universe u

namespace AlgebraicGeometry

/-! ### Modules on the spectrum of a field -/

variable {R : CommRingCat.{u}}

namespace Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/- The standard model of the derived category is forced by
`AlgebraicGeometry.Space.smallEtaleDerivedModulePullback`. -/
attribute [local instance 10000] HasDerivedCategory.standard

/-! ### Independence of the representative -/

/-- **A perfect object of `D(𝒪_Y)` has quasi-coherent cohomology** (compare Stacks 08JL). -/
theorem derivedCategoryB_of_isPerfect (Y : AlgebraicSpaces B S hS)
    (K : DerivedCategory (SheafOfModules.{u} (ringedToposStructureRingSheaf B S hS Y)))
    (hK : (smallEtaleRingedSite B S hS Y.1 Y.2).IsPerfect K) :
    DerivedCategoryB.derivedCategoryB
      (SheafOfModules.isQuasicoherentOnSite.{u + 1, u, u, u}
        ((DCAG.SheafOfModules.Tensor.ringSheaf (smallEtaleRingedSite B S hS Y.1 Y.2).O))) K :=
  fun i ↦ isQuasicoherentOnSite_homology_of_isPseudoCoherentFrom B S hS Y.1 Y.2 K
    (i - 1) i (RingedSite.isPseudoCoherentFrom_of_isPerfect _ hK (i - 1)) (by lia)

end Space

end AlgebraicGeometry

end
