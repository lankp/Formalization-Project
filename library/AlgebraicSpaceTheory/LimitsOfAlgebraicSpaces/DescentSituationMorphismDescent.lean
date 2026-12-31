/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Limits/DescentSituationMorphismDescent.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.Isomorphism
public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.Spaces.Perfect.Limits
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Descent.EtaleLocal.EtaleLocalAtSource
public import Preliminaries.CommutativeAlgebra.CompleteIntersection.FieldGlobalToRingMap
public import Preliminaries.DividedPowerAlgebra.CompleteIntersection.RegularSequenceQuotient
public import Preliminaries.DividedPowerAlgebra.LocalCompleteIntersection.Basic
public import Preliminaries.DividedPowerAlgebra.TateResolution.ResolutionOfAnyAlgebra
public import Preliminaries.DividedPowerAlgebra.TateResolution.TorComputation
public import Preliminaries.DividedPowerAlgebra.TateResolution.TwistedDerivation
public import Preliminaries.MoreOnAlgebra.BaseChange
public import Preliminaries.MoreOnAlgebra.Concatenation.QuasiRegularAppend
public import Preliminaries.MoreOnAlgebra.TorAmplitude.ExtendScalars
public import Preliminaries.MoreOnAlgebra.TorAmplitude.Local
public import SchemeTheory.Divisors.NormInvertible.Recognition
public import SchemeTheory.EtaleMorphismsOfSchemes.Morphisms.Permanence
public import SchemeTheory.MoreOnMorphisms.LocalCompleteIntersection.Syntomic

/-!
# A morphism over the stage of a descent situation

The situation of [Stacks Project, Tag 084R], `AlgebraicGeometry.Space.DescentSituation`, consists of
a directed system of quasi-compact and quasi-separated algebraic spaces over `S` with affine
transition morphisms, a limit and a stage. With a morphism of quasi-compact and quasi-separated
algebraic spaces over the stage it gives the situation of [Stacks Project, Tag 084W].

## Main definitions

* `AlgebraicGeometry.Space.DescentSituation.morphismDescentSystem`: the situation of [Stacks
  Project, Tag 084W] attached to a morphism `f₀ : X₀ ⟶ Y₀` of algebraic spaces of finite
  presentation over the chosen stage of a descent situation, for an index with
  `#I < B.cutoff.ord.cof`.
* `AlgebraicGeometry.Space.DescentSituation.morphismDescentSituation`: the situation of [Stacks
  Project, Tag 084W] attached to a morphism `f₀ : X₀ ⟶ Y₀` of algebraic spaces of finite
  presentation over the chosen stage of a descent situation, with no bound on the size of the index.

## Main results

* `AlgebraicGeometry.Space.DescentSituation.exists_isIso_mapAt_of_isIso_mapLimit`: [Stacks Project,
  Tag 084S] in Situation 084R. Let `f₀ : X₀ ⟶ Y₀` be a morphism of algebraic spaces of finite
  presentation over the chosen stage of a descent situation. If `f₀` is locally of finite
  presentation and its base change to the limit is an isomorphism, then its base change to some
  later stage is an isomorphism.

## References

* [Stacks Project, Tag 084R](https://stacks.math.columbia.edu/tag/084R)
* [Stacks Project, Tag 084W](https://stacks.math.columbia.edu/tag/084W)
* [Stacks Project, Tag 09RH](https://stacks.math.columbia.edu/tag/09RH)
* [Stacks Project, Tag 084S](https://stacks.math.columbia.edu/tag/084S)
* [Stacks Project, Tag 07SF](https://stacks.math.columbia.edu/tag/07SF)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Cardinal Opposite

universe u

namespace AlgebraicGeometry.Space

namespace DescentSituation

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}
  {I : Type u} [Preorder I] [IsDirected I (· ≤ ·)]
  (D : DescentSituation B S hS I)

/-- The situation of [Stacks Project, Tag 084W] attached to a morphism `f₀ : X₀ ⟶ Y₀` of algebraic
spaces of finite presentation over the chosen stage of a descent situation, for an index with
`#I < B.cutoff.ord.cof`. -/
noncomputable def morphismDescentSystem (hI : #I < B.cutoff.ord.cof)
    (X₀ Y₀ : Over (D.system.obj (op D.base)))
    (hX₀ : IsAlgebraicSpace B S hS X₀.left) (hY₀ : IsAlgebraicSpace B S hS Y₀.left)
    (hX₀fp : IsFinitePresentation B S hS X₀.hom)
    (hY₀fp : IsFinitePresentation B S hS Y₀.hom) (f₀ : X₀ ⟶ Y₀) :
    MorphismDescentSystem B S hS I where
  base := D.system
  indexSize := hI
  base_isAlgebraicSpace := D.algebraicSpace
  transition_affine := D.transition_affine
  limit_isAlgebraicSpace :=
    IsAlgebraicSpace.of_iso D.limitAlgebraicSpace
      (D.isLimit.conePointUniqueUpToIso (limit.isLimit D.system))
  initial := D.base
  source₀ := X₀.left
  target₀ := Y₀.left
  sourceToBase := X₀.hom
  targetToBase := Y₀.hom
  map₀ := f₀.left
  map₀_over := Over.w f₀
  source₀_isAlgebraicSpace := hX₀
  target₀_isAlgebraicSpace := hY₀
  base₀_quasiCompact := D.quasiCompact D.base
  base₀_quasiSeparated := D.quasiSeparated D.base
  source₀_quasiCompact :=
    isQuasiCompactSpace_of_isFinitePresentation B S hS X₀.hom (D.algebraicSpace D.base)
      (D.quasiCompact D.base) hX₀fp
  source₀_quasiSeparated :=
    isAbsolutelyQuasiSeparated_of_isQuasiSeparated B S hS hX₀ (D.quasiSeparated D.base)
      hX₀fp.2.2
  target₀_quasiCompact :=
    isQuasiCompactSpace_of_isFinitePresentation B S hS Y₀.hom (D.algebraicSpace D.base)
      (D.quasiCompact D.base) hY₀fp
  target₀_quasiSeparated :=
    isAbsolutelyQuasiSeparated_of_isQuasiSeparated B S hS hY₀ (D.quasiSeparated D.base)
      hY₀fp.2.2

section Data

variable (hI : #I < B.cutoff.ord.cof) (X₀ Y₀ : Over (D.system.obj (op D.base)))
  (hX₀ : IsAlgebraicSpace B S hS X₀.left) (hY₀ : IsAlgebraicSpace B S hS Y₀.left)
  (hX₀fp : IsFinitePresentation B S hS X₀.hom) (hY₀fp : IsFinitePresentation B S hS Y₀.hom)
  (f₀ : X₀ ⟶ Y₀)

/-- The inverse system of the morphism descent system of a morphism over the chosen stage is the
inverse system of the descent situation. -/
@[simp]
theorem morphismDescentSystem_base :
    (D.morphismDescentSystem hI X₀ Y₀ hX₀ hY₀ hX₀fp hY₀fp f₀).base = D.system := rfl

/-- The distinguished stage of the morphism descent system is the chosen stage of the descent
situation. -/
@[simp]
theorem morphismDescentSystem_initial :
    (D.morphismDescentSystem hI X₀ Y₀ hX₀ hY₀ hX₀fp hY₀fp f₀).initial = D.base := rfl

/-- The source of the morphism descent system is the given algebraic space over the stage. -/
@[simp]
theorem morphismDescentSystem_source₀ :
    (D.morphismDescentSystem hI X₀ Y₀ hX₀ hY₀ hX₀fp hY₀fp f₀).source₀ = X₀.left := rfl

/-- The target of the morphism descent system is the given algebraic space over the stage. -/
@[simp]
theorem morphismDescentSystem_target₀ :
    (D.morphismDescentSystem hI X₀ Y₀ hX₀ hY₀ hX₀fp hY₀fp f₀).target₀ = Y₀.left := rfl

/-- The structure morphism of the source of the morphism descent system is the given one. -/
@[simp]
theorem morphismDescentSystem_sourceToBase :
    (D.morphismDescentSystem hI X₀ Y₀ hX₀ hY₀ hX₀fp hY₀fp f₀).sourceToBase = X₀.hom := rfl

/-- The structure morphism of the target of the morphism descent system is the given one. -/
@[simp]
theorem morphismDescentSystem_targetToBase :
    (D.morphismDescentSystem hI X₀ Y₀ hX₀ hY₀ hX₀fp hY₀fp f₀).targetToBase = Y₀.hom := rfl

/-- The morphism to be descended is the given morphism over the stage. -/
@[simp]
theorem morphismDescentSystem_map₀ :
    (D.morphismDescentSystem hI X₀ Y₀ hX₀ hY₀ hX₀fp hY₀fp f₀).map₀ = f₀.left := rfl

end Data

/-- [Stacks Project, Tag 084S] in Situation 084R. Let `f₀ : X₀ ⟶ Y₀` be a morphism of algebraic
spaces of finite presentation over the chosen stage of a descent situation. If `f₀` is locally of
finite presentation and its base change to the limit is an isomorphism, then its base change to some
later stage is an isomorphism. -/
theorem exists_isIso_mapAt_of_isIso_mapLimit (hI : #I < B.cutoff.ord.cof)
    (X₀ Y₀ : Over (D.system.obj (op D.base)))
    (hX₀ : IsAlgebraicSpace B S hS X₀.left) (hY₀ : IsAlgebraicSpace B S hS Y₀.left)
    (hX₀fp : IsFinitePresentation B S hS X₀.hom)
    (hY₀fp : IsFinitePresentation B S hS Y₀.hom) (f₀ : X₀ ⟶ Y₀)
    (hfp : IsLocallyOfFinitePresentation B S hS f₀.left)
    (hiso : IsIso (D.morphismDescentSystem hI X₀ Y₀ hX₀ hY₀ hX₀fp hY₀fp f₀).mapLimit) :
    ∃ (i : I) (hi : D.base ≤ i),
      IsIso ((D.morphismDescentSystem hI X₀ Y₀ hX₀ hY₀ hX₀fp hY₀fp f₀).mapAt i hi) :=
  MorphismDescentSystem.exists_isIso_mapAt _ hiso hfp

/-! ### Systems with an arbitrary index -/

/-- The situation of [Stacks Project, Tag 084W] attached to a morphism `f₀ : X₀ ⟶ Y₀` of algebraic
spaces of finite presentation over the chosen stage of a descent situation, with no bound on the
size of the index. -/
noncomputable def morphismDescentSituation
    (X₀ Y₀ : Over (D.system.obj (op D.base)))
    (hX₀ : IsAlgebraicSpace B S hS X₀.left) (hY₀ : IsAlgebraicSpace B S hS Y₀.left)
    (hX₀fp : IsFinitePresentation B S hS X₀.hom)
    (hY₀fp : IsFinitePresentation B S hS Y₀.hom) (f₀ : X₀ ⟶ Y₀) :
    MorphismDescentSituation B S hS I where
  base := D.system
  base_isAlgebraicSpace := D.algebraicSpace
  transition_affine := D.transition_affine
  limit_isAlgebraicSpace :=
    IsAlgebraicSpace.of_iso D.limitAlgebraicSpace
      (D.isLimit.conePointUniqueUpToIso (limit.isLimit D.system))
  initial := D.base
  source₀ := X₀.left
  target₀ := Y₀.left
  sourceToBase := X₀.hom
  targetToBase := Y₀.hom
  map₀ := f₀.left
  map₀_over := Over.w f₀
  source₀_isAlgebraicSpace := hX₀
  target₀_isAlgebraicSpace := hY₀
  base₀_quasiCompact := D.quasiCompact D.base
  base₀_quasiSeparated := D.quasiSeparated D.base
  source₀_quasiCompact :=
    isQuasiCompactSpace_of_isFinitePresentation B S hS X₀.hom (D.algebraicSpace D.base)
      (D.quasiCompact D.base) hX₀fp
  source₀_quasiSeparated :=
    isAbsolutelyQuasiSeparated_of_isQuasiSeparated B S hS hX₀ (D.quasiSeparated D.base)
      hX₀fp.2.2
  target₀_quasiCompact :=
    isQuasiCompactSpace_of_isFinitePresentation B S hS Y₀.hom (D.algebraicSpace D.base)
      (D.quasiCompact D.base) hY₀fp
  target₀_quasiSeparated :=
    isAbsolutelyQuasiSeparated_of_isQuasiSeparated B S hS hY₀ (D.quasiSeparated D.base)
      hY₀fp.2.2

section SituationData

variable (X₀ Y₀ : Over (D.system.obj (op D.base)))
  (hX₀ : IsAlgebraicSpace B S hS X₀.left) (hY₀ : IsAlgebraicSpace B S hS Y₀.left)
  (hX₀fp : IsFinitePresentation B S hS X₀.hom) (hY₀fp : IsFinitePresentation B S hS Y₀.hom)
  (f₀ : X₀ ⟶ Y₀)

/-- The inverse system of the situation of a morphism over the chosen stage is the inverse system of
the descent situation. -/
@[simp]
theorem morphismDescentSituation_base :
    (D.morphismDescentSituation X₀ Y₀ hX₀ hY₀ hX₀fp hY₀fp f₀).base = D.system := rfl

/-- The distinguished stage of the situation is the chosen stage of the descent situation. -/
@[simp]
theorem morphismDescentSituation_initial :
    (D.morphismDescentSituation X₀ Y₀ hX₀ hY₀ hX₀fp hY₀fp f₀).initial = D.base := rfl

/-- The source of the situation is the given algebraic space over the stage. -/
@[simp]
theorem morphismDescentSituation_source₀ :
    (D.morphismDescentSituation X₀ Y₀ hX₀ hY₀ hX₀fp hY₀fp f₀).source₀ = X₀.left := rfl

/-- The target of the situation is the given algebraic space over the stage. -/
@[simp]
theorem morphismDescentSituation_target₀ :
    (D.morphismDescentSituation X₀ Y₀ hX₀ hY₀ hX₀fp hY₀fp f₀).target₀ = Y₀.left := rfl

/-- The structure morphism of the source of the situation is the given one. -/
@[simp]
theorem morphismDescentSituation_sourceToBase :
    (D.morphismDescentSituation X₀ Y₀ hX₀ hY₀ hX₀fp hY₀fp f₀).sourceToBase = X₀.hom := rfl

/-- The structure morphism of the target of the situation is the given one. -/
@[simp]
theorem morphismDescentSituation_targetToBase :
    (D.morphismDescentSituation X₀ Y₀ hX₀ hY₀ hX₀fp hY₀fp f₀).targetToBase = Y₀.hom := rfl

/-- The morphism to be descended is the given morphism over the stage. -/
@[simp]
theorem morphismDescentSituation_map₀ :
    (D.morphismDescentSituation X₀ Y₀ hX₀ hY₀ hX₀fp hY₀fp f₀).map₀ = f₀.left := rfl

end SituationData

/-- [Stacks Project, Tag 084S] in Situation 084R, for a system which satisfies the site convention
`SiteContainsBaseChangeLimits`. Let `f₀ : X₀ ⟶ Y₀` be a morphism of algebraic spaces of finite
presentation over the chosen stage of a descent situation. If `f₀` is locally of finite presentation
and its base change to the limit is an isomorphism, then its base change to some later stage is an
isomorphism. -/
theorem exists_isIso_mapAt_of_isIso_mapLimit_of_siteContainsBaseChangeLimits
    (hconv : SiteContainsBaseChangeLimits B S hS D.system)
    (X₀ Y₀ : Over (D.system.obj (op D.base)))
    (hX₀ : IsAlgebraicSpace B S hS X₀.left) (hY₀ : IsAlgebraicSpace B S hS Y₀.left)
    (hX₀fp : IsFinitePresentation B S hS X₀.hom)
    (hY₀fp : IsFinitePresentation B S hS Y₀.hom) (f₀ : X₀ ⟶ Y₀)
    (hfp : IsLocallyOfFinitePresentation B S hS f₀.left)
    (hiso : IsIso (D.morphismDescentSituation X₀ Y₀ hX₀ hY₀ hX₀fp hY₀fp f₀).mapLimit) :
    ∃ (i : I) (hi : D.base ≤ i),
      IsIso ((D.morphismDescentSituation X₀ Y₀ hX₀ hY₀ hX₀fp hY₀fp f₀).mapAt i hi) :=
  MorphismDescentSituation.exists_isIso_mapAt_of_siteContainsBaseChangeLimits _ hconv hiso hfp

end DescentSituation

end AlgebraicGeometry.Space

end
