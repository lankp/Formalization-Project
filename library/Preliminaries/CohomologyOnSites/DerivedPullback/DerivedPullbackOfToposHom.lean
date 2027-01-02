/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/Cohomology/DerivedPullback/DerivedPullbackOfToposHom.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; docstrings.
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Submodule
public import Mathlib.CategoryTheory.Subterminal
public import Preliminaries.Categories.Localization.LeftDerivedByResolutions
public import Preliminaries.CohomologyOnSites.DerivedTensor.LeftKFlatResolutions
public import Preliminaries.DerivedCategories.DerivedCategory.HigherDerivedFunctors
public import Preliminaries.ModulesOnSites.Sheaf.PushforwardFullyFaithful.PullbackModuleFunctor
public import Preliminaries.ModulesOnSites.Sheaf.RestrictScalarsFullyFaithful
public import Preliminaries.ModulesOnSites.Sheaf.RingedToposPullback
public import Preliminaries.ModulesOnSites.Sheaf.RingedToposPushforwardComp
public import Preliminaries.ModulesOnSites.Sheaf.ToposModuleAdjunction
public import Preliminaries.MoreOnAlgebra.PseudoCoherent.BaseChange
import Preliminaries.Tags.StacksAttribute

/-!
# The derived pull-back along a morphism of ringed topoi

Let `f : X ⟶ Y` be a morphism of ringed topoi. The derived pull-back `Lf^* : D(O_Y) ⟶ D(O_X)` is the
left derived functor of `f^*`. It exists if there are resolutions by a class of complexes on which
`f^*` preserves quasi-isomorphisms, and it is computed on these complexes.

## Main definitions

* `DCAG.Cohomology.DerivedPullbackOfToposHom.derivedPullback`: the functor `Lf^*`.
* `DCAG.Cohomology.DerivedPullbackOfToposHom.derivedPullbackComparison`: the morphism `Lf^* ⟶ f^*`.

## Main results

* `DCAG.Cohomology.DerivedPullbackOfToposHom.pullbackOnHomotopy_hasLeftDerivedFunctor`
* `DCAG.Cohomology.DerivedPullbackOfToposHom.isIso_derivedPullbackComparison_app`

## References

* [Stacks Project, Tag 06YY](https://stacks.math.columbia.edu/tag/06YY)
-/

@[expose] public section

open AlgebraicGeometry AlgebraicGeometry.RingedToposHom CategoryTheory CategoryTheory.Limits
open DCAG.SheafOfModules.Tensor (ringSheaf)

universe v u w v' u' w'

namespace DCAG.Cohomology.DerivedPullbackOfToposHom

attribute [local instance 10000] HasDerivedCategory.standard

variable {X : RingedTopos.{v, u, w}} {Y : RingedTopos.{v', u', w'}}
  [X.J.HasSheafCompose (forget RingCat.{w})]
  [Y.J.HasSheafCompose (forget RingCat.{w'})]
  [X.J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
  [Y.J.HasSheafCompose (forget₂ CommRingCat.{w'} RingCat.{w'})]
  [X.J.HasSheafCompose (forget AddCommGrpCat.{w})]
  [HasSheafify X.J AddCommGrpCat.{w}] [X.J.WEqualsLocallyBijective AddCommGrpCat.{w}]
  [HasSheafify Y.J AddCommGrpCat.{w'}] [Y.J.WEqualsLocallyBijective AddCommGrpCat.{w'}]
  (f : RingedToposHom X Y)

/-- The functor `K(O_Y) ⟶ D(O_X)`, `K ↦ f^* K`. -/
noncomputable abbrev pullbackOnHomotopy :
    HomotopyCategory (SheafOfModules.{w'} (ringSheaf Y.O))
        (ComplexShape.up ℤ) ⥤
      DerivedCategory (SheafOfModules.{w} (ringSheaf X.O)) :=
  (f.toModulesHom.pullbackModules).mapHomotopyCategory (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh

/-- The quasi-isomorphisms of the homotopy category `K(O_Y)`. -/
abbrev quasiIsoTarget :
    MorphismProperty
      (HomotopyCategory (SheafOfModules.{w'} (ringSheaf Y.O))
        (ComplexShape.up ℤ)) :=
  HomotopyCategory.quasiIso (SheafOfModules.{w'} (ringSheaf Y.O))
    (ComplexShape.up ℤ)

section Datum

/-- Every complex has a quasi-isomorphism from a complex of the class `P`. -/
abbrev HasResolutions
    (P : ObjectProperty
      (HomotopyCategory (SheafOfModules.{w'} (ringSheaf Y.O))
        (ComplexShape.up ℤ))) : Prop :=
  ∀ M : HomotopyCategory (SheafOfModules.{w'} (ringSheaf Y.O))
      (ComplexShape.up ℤ),
    ∃ (K : HomotopyCategory (SheafOfModules.{w'} (ringSheaf Y.O))
      (ComplexShape.up ℤ)) (_ : P K) (s : K ⟶ M), quasiIsoTarget (Y := Y) s

variable (P : ObjectProperty
  (HomotopyCategory (SheafOfModules.{w'} (ringSheaf Y.O))
    (ComplexShape.up ℤ)))

/-- The functor `f^*` sends quasi-isomorphisms between complexes of the class `P` to isomorphisms in
`D(O_X)`. -/
abbrev PullbackInvertsQuasiIso : Prop :=
  ∀ {K M : HomotopyCategory (SheafOfModules.{w'} (ringSheaf Y.O))
      (ComplexShape.up ℤ)}
    (s : K ⟶ M), quasiIsoTarget (Y := Y) s → P K → P M →
      IsIso ((pullbackOnHomotopy f).map s)

variable (hP : HasResolutions (Y := Y) P) (hinv : PullbackInvertsQuasiIso f P)

include hP hinv in
/-- If `P` has resolutions and `f^*` inverts the quasi-isomorphisms of `P`, then `f^*` has a
pointwise left derived functor. -/
theorem pullbackOnHomotopy_hasPointwiseLeftDerivedFunctor :
    (pullbackOnHomotopy f).HasPointwiseLeftDerivedFunctor (quasiIsoTarget (Y := Y)) :=
  LeftDerivedByResolutions.hasPointwiseLeftDerivedFunctor_of_resolutions
    (quasiIsoTarget (Y := Y)) P hP (pullbackOnHomotopy f) hinv

include hP hinv in
/-- If `P` has resolutions and `f^*` inverts the quasi-isomorphisms of `P`, then `f^*` has a left
derived functor. -/
theorem pullbackOnHomotopy_hasLeftDerivedFunctor :
    (pullbackOnHomotopy f).HasLeftDerivedFunctor (quasiIsoTarget (Y := Y)) :=
  have := pullbackOnHomotopy_hasPointwiseLeftDerivedFunctor f P hP hinv
  Functor.hasLeftDerivedFunctor_of_hasPointwiseLeftDerivedFunctor _ _

end Datum

section Main

variable [(pullbackOnHomotopy f).HasLeftDerivedFunctor (quasiIsoTarget (Y := Y))]

/-- **Tag 06YY.** The derived pull-back `Lf^* : D(O_Y) ⟶ D(O_X)`. -/
@[stacks 06YY "the derived pullback functor for a morphism of ringed topoi"]
noncomputable abbrev derivedPullback :
    DerivedCategory (SheafOfModules.{w'} (ringSheaf Y.O)) ⥤
      DerivedCategory (SheafOfModules.{w} (ringSheaf X.O)) :=
  (pullbackOnHomotopy f).totalLeftDerived DerivedCategory.Qh (quasiIsoTarget (Y := Y))

/-- The natural transformation `Lf^* ⟶ f^*`. -/
@[stacks 06YY "the comparison `Lf^* ⟶ f^*` for a morphism of ringed topoi"]
noncomputable abbrev derivedPullbackComparison :
    DerivedCategory.Qh ⋙ derivedPullback f ⟶ pullbackOnHomotopy f :=
  (pullbackOnHomotopy f).totalLeftDerivedCounit DerivedCategory.Qh (quasiIsoTarget (Y := Y))

/-- The functor `Lf^*` commutes with the shifts. -/
@[stacks 06YY "compatibility with shifts for a morphism of ringed topoi"]
noncomputable instance instCommShiftDerivedPullback : (derivedPullback f).CommShift ℤ :=
  DCAG.PseudoCoherence.leftDerivedCommShift (derivedPullback f)
    (derivedPullbackComparison f) (quasiIsoTarget (Y := Y)) ℤ

/-- If `P` has resolutions and `f^*` inverts the quasi-isomorphisms of `P`, then `Lf^* K ⟶ f^* K` is
an isomorphism for the complexes `K` of `P`. -/
@[stacks 06YY "computation on a class of complexes with resolutions, for ringed topoi"]
theorem isIso_derivedPullbackComparison_app
    (P : ObjectProperty
      (HomotopyCategory (SheafOfModules.{w'} (ringSheaf Y.O))
        (ComplexShape.up ℤ)))
    (hP : HasResolutions (Y := Y) P) (hinv : PullbackInvertsQuasiIso f P)
    (K : HomotopyCategory (SheafOfModules.{w'} (ringSheaf Y.O))
      (ComplexShape.up ℤ))
    (hK : P K) :
    IsIso ((derivedPullbackComparison f).app K) :=
  LeftDerivedByResolutions.isIso_app_of_resolutions (quasiIsoTarget (Y := Y)) P hP
    (pullbackOnHomotopy f) hinv DerivedCategory.Qh (derivedPullback f)
    (derivedPullbackComparison f) K hK

end Main

section Exact

omit [Y.J.HasSheafCompose (forget RingCat.{w'})]
  [Y.J.HasSheafCompose (forget₂ CommRingCat.{w'} RingCat.{w'})] in
/-- The class of all complexes has resolutions. -/
theorem hasResolutions_top :
    HasResolutions (Y := Y)
      (⊤ : ObjectProperty
        (HomotopyCategory (SheafOfModules.{w'} (ringSheaf Y.O))
          (ComplexShape.up ℤ))) :=
  fun M ↦ ⟨M, trivial, 𝟙 M, MorphismProperty.id_mem _ _⟩

variable [PreservesFiniteLimits (f.toModulesHom.pullbackModules)]

/-- If `f^*` is left exact, then it sends all quasi-isomorphisms to isomorphisms in `D(O_X)`. -/
theorem pullbackInvertsQuasiIso_top : PullbackInvertsQuasiIso f ⊤ :=
  have := pullbackModules_preservesFiniteColimits f
  fun _s hs _ _ ↦
    Functor.isInvertedBy_mapHomotopyCategory_comp_Qh
      (f.toModulesHom.pullbackModules) _ hs

end Exact

end DCAG.Cohomology.DerivedPullbackOfToposHom

end
