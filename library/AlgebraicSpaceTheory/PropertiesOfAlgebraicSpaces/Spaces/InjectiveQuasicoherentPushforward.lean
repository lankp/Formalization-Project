/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/InjectiveQuasicoherentPushforward.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import AlgebraicSpaceTheory.DescentAndAlgebraicSpaces.Spaces.QuasicoherentCartesianOnAffineCharts
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.QuasicoherentPushforwardReduction
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.QuasicoherentKernelsOnSite
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleModulePullbackQuasicoherence
public import Mathlib.CategoryTheory.Adjunction.Restrict
public import Mathlib.CategoryTheory.Preadditive.Injective.Preserves
public import Preliminaries.CohomologyOnSites.Sites.Modules.FlatMorphisms.PushforwardInjective

/-!
# Injective quasi-coherent modules and the direct image along a flat morphism

Let `f : X ⟶ Y` be a morphism of algebraic spaces over a scheme `S` contained in a big fppf site
`B`, whose direct image and inverse image both preserve quasi-coherence and which induces a flat
morphism of small étale ringed topoi.  Then the direct image carries injective objects of
`QCoh(𝒪_X)` to injective objects of `QCoh(𝒪_Y)`.

## Main definitions

* `AlgebraicGeometry.Space.PushforwardPreservesQuasicoherence`: the direct image `f_*` carries
  quasi-coherent `𝒪_X`-modules to quasi-coherent `𝒪_Y`-modules.
* `AlgebraicGeometry.Space.quasicoherentPushforward`: the direct image
  `f_* : QCoh(𝒪_X) ⥤ QCoh(𝒪_Y)` on the categories of quasi-coherent modules, for a morphism
  whose direct image preserves quasi-coherence.

## Main results

* `AlgebraicGeometry.Space.quasicoherentPushforwardCompιIso`: composing the restricted direct
  image with the inclusion of the quasi-coherent modules gives the inclusion followed by `f_*`.
* `AlgebraicGeometry.Space.isClosedUnderKernels_quasicoherentSheaves_algebraicSpace`:
  quasi-coherence of modules on the small étale site of an algebraic space is closed under
  kernels.

## References

* [Stacks Project, Tag 09TK](https://stacks.math.columbia.edu/tag/09TK)
* [Stacks Project, Tag 015Z](https://stacks.math.columbia.edu/tag/015Z)
* [Stacks Project, Tag 03G9](https://stacks.math.columbia.edu/tag/03G9)
* [Stacks Project, Tag 03LU](https://stacks.math.columbia.edu/tag/03LU)
* [Stacks Project, Tag 03M1](https://stacks.math.columbia.edu/tag/03M1)
* [Stacks Project, Tag 03M9](https://stacks.math.columbia.edu/tag/03M9)
* [Stacks Project, Tag 03GA](https://stacks.math.columbia.edu/tag/03GA)
* [Stacks Project, Tag 04JB](https://stacks.math.columbia.edu/tag/04JB)
* [Stacks Project, Tag 04JC](https://stacks.math.columbia.edu/tag/04JC)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    {X Y : AlgebraicSpaces B S hS}

/-! ### The direct image on the quasi-coherent modules -/

/-- The direct image `f_*` along `f : X ⟶ Y` carries quasi-coherent `𝒪_X`-modules to
quasi-coherent `𝒪_Y`-modules. -/
def PushforwardPreservesQuasicoherence (f : X ⟶ Y) : Prop :=
  ∀ F : Modules.{u, u} B S hS X.1 X.2, F.IsQuasicoherentOnSite →
    ((modulePushforward B S hS f).obj F).IsQuasicoherentOnSite

/-- The direct image `f_* : QCoh(𝒪_X) ⥤ QCoh(𝒪_Y)` on the categories of quasi-coherent
modules, the corestriction of `AlgebraicGeometry.Space.modulePushforward`, for a morphism whose
direct image preserves quasi-coherence. -/
noncomputable def quasicoherentPushforward (f : X ⟶ Y)
    (hf : PushforwardPreservesQuasicoherence B S hS f) :
    QuasicoherentSheaves.{u, u} B S hS X.1 X.2 ⥤ QuasicoherentSheaves.{u, u} B S hS Y.1 Y.2 :=
  ObjectProperty.lift _ (ObjectProperty.ι _ ⋙ modulePushforward B S hS f)
    fun F => hf F.obj F.property

/-- The direct image on quasi-coherent modules followed by the inclusion into all modules is the
inclusion followed by the direct image `f_*`. -/
noncomputable def quasicoherentPushforwardCompιIso (f : X ⟶ Y)
    (hf : PushforwardPreservesQuasicoherence B S hS f) :
    quasicoherentPushforward B S hS f hf ⋙ ObjectProperty.ι _ ≅
      ObjectProperty.ι _ ⋙ modulePushforward B S hS f :=
  ObjectProperty.liftCompιIso _ _ _

/-! ### Quasi-coherence is closed under kernels -/

/-- Quasi-coherence of `𝒪_Z`-modules on the small étale site of an algebraic space `Z` is closed
under kernels. -/
instance isClosedUnderKernels_quasicoherentSheaves_algebraicSpace (Z : AlgebraicSpaces B S hS) :
    (SheafOfModules.isQuasicoherentOnSite.{u + 1, u, u, u}
      ((DCAG.SheafOfModules.Tensor.ringSheaf
        (smallEtaleRingedSite B S hS Z.1 Z.2).O))).IsClosedUnderKernels :=
  isClosedUnderKernels_quasicoherentSheaves B S hS Z.1 Z.2
    (isQuasicoherentOnSite_iff_isCartesianOnAffineCharts B S hS Z.1 Z.2)

end AlgebraicGeometry.Space

end
