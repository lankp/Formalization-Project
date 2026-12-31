/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/InjectiveQuasicoherentPushforward.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs.
-/
module

public import AlgebraicSpaceTheory.DescentAndAlgebraicSpaces.Descent.AffineHomFpqcLocal
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.QuasicoherentPushforwardReduction
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleModulePullbackQuasicoherence
public import Preliminaries.CohomologyOnSites.Sites.Modules.FlatMorphisms.PushforwardInjective
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.QuasicoherentCokernelsOnSite
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.QuasicoherentFiniteProducts
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.QuasicoherentKernelsUnconditional
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.StructureMapSharp

/-!
# The direct image on quasi-coherent modules of algebraic spaces

A morphism `f : X ⟶ Y` of algebraic spaces whose direct image preserves quasi-coherence gives a
functor `f_* : QCoh(𝒪_X) ⥤ QCoh(𝒪_Y)`.

## Main definitions

* `AlgebraicGeometry.Space.PushforwardPreservesQuasicoherence`: `f_*` preserves quasi-coherence.
* `AlgebraicGeometry.Space.quasicoherentPushforward`: the functor `f_* : QCoh(𝒪_X) ⥤ QCoh(𝒪_Y)`.
* `AlgebraicGeometry.Space.quasicoherentPushforwardCompιIso`: it is the restriction of `f_*`.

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

/-- The direct image along `f : X ⟶ Y` of every quasi-coherent `𝒪_X`-module is quasi-coherent. -/
def PushforwardPreservesQuasicoherence (f : X ⟶ Y) : Prop :=
  ∀ F : Modules.{u, u} B S hS X.1 X.2, F.IsQuasicoherentOnSite →
    ((modulePushforward B S hS f).obj F).IsQuasicoherentOnSite

/-- The direct image `f_* : QCoh(𝒪_X) ⥤ QCoh(𝒪_Y)`, for a morphism whose direct image preserves
quasi-coherence. -/
noncomputable def quasicoherentPushforward (f : X ⟶ Y)
    (hf : PushforwardPreservesQuasicoherence B S hS f) :
    QuasicoherentSheaves.{u, u} B S hS X.1 X.2 ⥤ QuasicoherentSheaves.{u, u} B S hS Y.1 Y.2 :=
  ObjectProperty.lift _ (ObjectProperty.ι _ ⋙ modulePushforward B S hS f)
    fun F ↦ hf F.obj F.property

/-- The functor `f_* : QCoh(𝒪_X) ⥤ QCoh(𝒪_Y)` followed by the inclusion into `Mod(𝒪_Y)` is the
restriction of `f_*` to `QCoh(𝒪_X)`. -/
noncomputable def quasicoherentPushforwardCompιIso (f : X ⟶ Y)
    (hf : PushforwardPreservesQuasicoherence B S hS f) :
    quasicoherentPushforward B S hS f hf ⋙ ObjectProperty.ι _ ≅
      ObjectProperty.ι _ ⋙ modulePushforward B S hS f :=
  ObjectProperty.liftCompιIso _ _ _

/-! ### Quasi-coherence is closed under kernels -/

/-- Quasi-coherence of modules on an algebraic space is closed under kernels. -/
instance isClosedUnderKernels_quasicoherentSheaves_algebraicSpace (Z : AlgebraicSpaces B S hS) :
    (SheafOfModules.isQuasicoherentOnSite.{u + 1, u, u, u}
      ((DCAG.SheafOfModules.Tensor.ringSheaf
        (smallEtaleRingedSite B S hS Z.1 Z.2).O))).IsClosedUnderKernels :=
  isClosedUnderKernels_quasicoherentSheaves_schemeUniverse B S hS Z.1 Z.2

end AlgebraicGeometry.Space
