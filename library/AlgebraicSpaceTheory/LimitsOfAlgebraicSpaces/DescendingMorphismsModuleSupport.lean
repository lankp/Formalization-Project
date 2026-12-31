/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Limits/DescendingMorphismsModuleSupport.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import SchemeTheory.MoreOnMorphisms.LocalCompleteIntersection.Syntomic
public import Preliminaries.MoreOnAlgebra.TorAmplitude.Local
public import Preliminaries.MoreOnAlgebra.TorAmplitude.ExtendScalars
public import Preliminaries.MoreOnAlgebra.CompleteLocalRing.PowerSeriesPresentation
public import Preliminaries.MoreOnAlgebra.CompleteLocalRing.PowerSeriesFormallySmooth
public import Preliminaries.DividedPowerAlgebra.TateResolution.ResolutionOfAnyAlgebra
public import Preliminaries.DividedPowerAlgebra.CompleteIntersection.RegularSequenceQuotient
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Descent.EtaleLocal.EtaleLocalAtSource
public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.DescendingMorphisms
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.ModulePullbackSupportEquality

/-!
# The inverse images of a module in a limit of algebraic spaces

Let `B = lim B_i` be a directed limit of algebraic spaces, `X₀` an algebraic space over a stage
`B₀`, and `X_i = B_i ×_{B₀} X₀` and `X = B ×_{B₀} X₀` its base changes.  A module `F₀` on `X₀` has
inverse images `F_i` on `X_i` and `F` on `X`.  If `F₀` is quasi-coherent of finite type, their
supports are the inverse images of the support of `F₀`.

## Main definitions

* `AlgebraicGeometry.Space.MorphismDescentSituation.sourceAtToSource₀`,
  `AlgebraicGeometry.Space.MorphismDescentSituation.sourceLimitToSource₀`: the projections
  `X_i ⟶ X₀` and `X ⟶ X₀`.
* `AlgebraicGeometry.Space.MorphismDescentSituation.moduleAt`,
  `AlgebraicGeometry.Space.MorphismDescentSituation.moduleLimit`: the modules `F_i` and `F`.

## Main results

* `AlgebraicGeometry.Space.MorphismDescentSituation.supportOfSheaf_moduleAt`,
  `AlgebraicGeometry.Space.MorphismDescentSituation.supportOfSheaf_moduleLimit`

## References

* [Stacks Project, Tag 084W](https://stacks.math.columbia.edu/tag/084W)
* [Stacks Project, Tag 07TZ](https://stacks.math.columbia.edu/tag/07TZ)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite

universe u

namespace AlgebraicGeometry.Space.MorphismDescentSituation

attribute [local instance] pointTopology

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}
  {I : Type u} [Preorder I] [IsDirected I (· ≤ ·)]
  (D : MorphismDescentSituation B S hS I)

/-- The algebraic space `X₀`. -/
def source₀Space : AlgebraicSpaces B S hS := ⟨D.source₀, D.source₀_isAlgebraicSpace⟩

/-- The algebraic space `X_i = B_i ×_{B₀} X₀`. -/
def sourceAtSpace (i : I) (hi : D.initial ≤ i) : AlgebraicSpaces B S hS :=
  ⟨D.sourceAt i hi, D.sourceAt_isAlgebraicSpace i hi⟩

/-- The algebraic space `X = B ×_{B₀} X₀`. -/
def sourceLimitSpace : AlgebraicSpaces B S hS :=
  ⟨D.sourceLimit, D.sourceLimit_isAlgebraicSpace⟩

/-- The projection `X_i ⟶ X₀`. -/
def sourceAtToSource₀ (i : I) (hi : D.initial ≤ i) :
    D.sourceAtSpace i hi ⟶ D.source₀Space :=
  ObjectProperty.homMk (pullback.snd (D.baseAtToInitial i hi) D.sourceToBase)

/-- The projection `X ⟶ X₀`. -/
def sourceLimitToSource₀ : D.sourceLimitSpace ⟶ D.source₀Space :=
  ObjectProperty.homMk (pullback.snd (limit.π D.base (op D.initial)) D.sourceToBase)

/-- The morphism of presheaves of `sourceAtToSource₀ i hi` is the second projection. -/
@[simp] theorem sourceAtToSource₀_hom (i : I) (hi : D.initial ≤ i) :
    (D.sourceAtToSource₀ i hi).hom =
      pullback.snd (D.baseAtToInitial i hi) D.sourceToBase := rfl

/-- The morphism of presheaves of `sourceLimitToSource₀` is the second projection. -/
@[simp] theorem sourceLimitToSource₀_hom :
    D.sourceLimitToSource₀.hom =
      pullback.snd (limit.π D.base (op D.initial)) D.sourceToBase := rfl

variable (F₀ : Modules.{u, u} B S hS D.source₀Space.1 D.source₀Space.2)

/-- The inverse image `F_i` on `X_i` of a module on `X₀`. -/
def moduleAt (i : I) (hi : D.initial ≤ i) :
    Modules.{u, u} B S hS (D.sourceAtSpace i hi).1 (D.sourceAtSpace i hi).2 :=
  (modulePullback B S hS (D.sourceAtToSource₀ i hi)).obj F₀

/-- The inverse image `F` on `X` of a module on `X₀`. -/
def moduleLimit : Modules.{u, u} B S hS D.sourceLimitSpace.1 D.sourceLimitSpace.2 :=
  (modulePullback B S hS D.sourceLimitToSource₀).obj F₀

/-- If `F₀` is quasi-coherent of finite type, the support of `F_i` is the inverse image of that of
`F₀`. -/
theorem supportOfSheaf_moduleAt (hqc : F₀.IsQuasicoherentOnSite)
    (hft : SheafOfModules.IsFiniteTypeOnSite F₀) (i : I) (hi : D.initial ≤ i) :
    supportOfSheaf B S hS (D.sourceAt i hi)
        ((SheafOfModules.toSheaf _).obj (D.moduleAt F₀ i hi)) =
      pointsMap B S hS (D.sourceAt i hi)
          (pullback.snd (D.baseAtToInitial i hi) D.sourceToBase) ⁻¹'
        supportOfSheaf B S hS D.source₀ ((SheafOfModules.toSheaf _).obj F₀) :=
  supportOfSheaf_modulePullback_eq B S hS (D.sourceAtToSource₀ i hi) F₀ hqc hft

/-- If `F₀` is quasi-coherent of finite type, the support of `F` is the inverse image of that of
`F₀`. -/
theorem supportOfSheaf_moduleLimit (hqc : F₀.IsQuasicoherentOnSite)
    (hft : SheafOfModules.IsFiniteTypeOnSite F₀) :
    supportOfSheaf B S hS D.sourceLimit
        ((SheafOfModules.toSheaf _).obj (D.moduleLimit F₀)) =
      pointsMap B S hS D.sourceLimit
          (pullback.snd (limit.π D.base (op D.initial)) D.sourceToBase) ⁻¹'
        supportOfSheaf B S hS D.source₀ ((SheafOfModules.toSheaf _).obj F₀) :=
  supportOfSheaf_modulePullback_eq B S hS D.sourceLimitToSource₀ F₀ hqc hft

/-- If `F₀` is of finite type, the support of `F_i` is closed. -/
theorem isClosed_supportOfSheaf_moduleAt
    (hft : SheafOfModules.IsFiniteTypeOnSite F₀) (i : I) (hi : D.initial ≤ i) :
    _root_.IsClosed (supportOfSheaf B S hS (D.sourceAt i hi)
      ((SheafOfModules.toSheaf _).obj (D.moduleAt F₀ i hi))) :=
  isClosed_supportOfSheaf_modulePullback B S hS (D.sourceAtToSource₀ i hi) F₀ hft

/-- If `F₀` is of finite type, the support of `F` is closed. -/
theorem isClosed_supportOfSheaf_moduleLimit
    (hft : SheafOfModules.IsFiniteTypeOnSite F₀) :
    _root_.IsClosed (supportOfSheaf B S hS D.sourceLimit
      ((SheafOfModules.toSheaf _).obj (D.moduleLimit F₀))) :=
  isClosed_supportOfSheaf_modulePullback B S hS D.sourceLimitToSource₀ F₀ hft

end AlgebraicGeometry.Space.MorphismDescentSituation
