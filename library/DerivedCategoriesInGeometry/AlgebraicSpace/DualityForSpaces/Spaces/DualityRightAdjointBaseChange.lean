/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/DualityRightAdjointBaseChange.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library.
-/
module

public import Preliminaries.SheavesOnSpaces.Sheaf.AbelianSheavesInLargerUniverses
public import Preliminaries.DerivedCategories.HomFromSingleOfCycles
public import Preliminaries.DerivedCategories.ComponentIso
public import Preliminaries.CohomologyOnSites.DerivedPushforward.CompositesOfLeftDerivedFunctors
public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.FittingIdealChain
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.QcqsCompactGeneration
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Spaces.QuasicoherentDerivedAdjunction
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.QuasiSeparatedCriteria
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.TorIndependence
public import Preliminaries.Categories.Adjunction.RightAdjointBaseChange
import Preliminaries.Tags.StacksAttribute

/-!
# The right adjoint of the derived direct image on `D_QCoh`

Let `g ∘ f' = f ∘ g'` be a commutative square of quasi-compact quasi-separated algebraic spaces,
with `f : X ⟶ Y` and `f' : X' ⟶ Y'`. The derived direct images `Rf_*` and `Rf'_*` on `D_QCoh` have
right adjoints `a` and `a'`. The base change map `Lg^* ∘ Rf_* ⟶ Rf'_* ∘ L(g')^*` has a mate `Rg'_* ∘
a' ⟶ a ∘ Rg_*`.

## Main definitions

* `AlgebraicGeometry.Space.quasicoherentDerivedRightAdjoint`,
  `AlgebraicGeometry.Space.quasicoherentDerivedRightAdjointAdjunction`: the right adjoint `a` of
  `Rf_*` and the adjunction.
* `AlgebraicGeometry.Space.quasicoherentDerivedBaseChange`: the base change map on `D_QCoh`.
* `AlgebraicGeometry.Space.quasicoherentDerivedRightAdjointBaseChange`: its mate.

## Main results

* `AlgebraicGeometry.Space.isIso_quasicoherentDerivedBaseChange_app_iff`: the base change map on
  `D_QCoh` is an isomorphism at `K` if and only if that on the derived categories of modules is one.

## References

* [Stacks Project, Tag 0E5B](https://stacks.math.columbia.edu/tag/0E5B)
* [Stacks Project, Tag 0E55](https://stacks.math.columbia.edu/tag/0E55)
* [Stacks Project, Tag 07A7](https://stacks.math.columbia.edu/tag/07A7)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Space

attribute [local instance] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

/-! ### The right adjoint of pushforward -/

section RightAdjoint

variable {X Y : AlgebraicSpaces B S hS} (f : X ⟶ Y) (hXqc : IsQuasiCompactSpace B S hS X.1)
  (hXqs : IsAbsolutelyQuasiSeparated B S hS X.1)
  (hYqs : IsAbsolutelyQuasiSeparated B S hS Y.1)

/-- The right adjoint `a` of `Rf_* : D_QCoh(𝒪_X) ⥤ D_QCoh(𝒪_Y)`, for a morphism of quasi-compact
quasi-separated algebraic spaces. -/
def quasicoherentDerivedRightAdjoint :
    QuasicoherentDerivedCategory.{u, u} B S hS Y.1 Y.2 ⥤
      QuasicoherentDerivedCategory.{u, u} B S hS X.1 X.2 :=
  haveI := isLeftAdjoint_quasicoherentDerivedPushforward f hXqc hXqs hYqs
  (quasicoherentDerivedPushforward B S hS f
    (isQuasiCompact_of_isQuasiCompactSpace B S hS Y.2 hYqs hXqc f.hom)
    (isQuasiSeparated_of_isAbsolutelyQuasiSeparated_source B S hS X.2 hXqs f.hom)).rightAdjoint

/-- The adjunction `Rf_* ⊣ a`. Its counit `Rf_* a(K) ⟶ K` is the trace map. -/
def quasicoherentDerivedRightAdjointAdjunction
    (hfqc : IsQuasiCompact B S hS f.hom) (hfqs : IsQuasiSeparated B S hS f.hom) :
    quasicoherentDerivedPushforward B S hS f hfqc hfqs ⊣
      quasicoherentDerivedRightAdjoint f hXqc hXqs hYqs :=
  haveI := isLeftAdjoint_quasicoherentDerivedPushforward f hXqc hXqs hYqs
  Adjunction.ofIsLeftAdjoint _

end RightAdjoint

/-! ### The base change map on `D_QCoh` -/

section BaseChange

variable {X Y X' Y' : AlgebraicSpaces B S hS} (f : X ⟶ Y) (g : Y' ⟶ Y) (f' : X' ⟶ Y')
  (g' : X' ⟶ X) (w : g' ≫ f = f' ≫ g)
  (hfqc : IsQuasiCompact B S hS f.hom) (hfqs : IsQuasiSeparated B S hS f.hom)
  (hf'qc : IsQuasiCompact B S hS f'.hom) (hf'qs : IsQuasiSeparated B S hS f'.hom)

/-- The base change map `Lg^* ∘ Rf_* ⟶ Rf'_* ∘ L(g')^*` on `D_QCoh`, for a commutative square of
algebraic spaces with `f` and `f'` quasi-compact and quasi-separated. -/
def quasicoherentDerivedBaseChange :
    quasicoherentDerivedPushforward B S hS f hfqc hfqs ⋙ quasicoherentDerivedModulePullback g ⟶
      quasicoherentDerivedModulePullback g' ⋙
        quasicoherentDerivedPushforward B S hS f' hf'qc hf'qs where
  app K := ObjectProperty.homMk (smallEtaleDerivedModuleBaseChangeMap B S hS f g f' g' w K.obj)
  naturality _ _ u := ObjectProperty.hom_ext _
    (smallEtaleDerivedModuleBaseChangeMap_naturality B S hS f g f' g' w u.hom)

/-- The base change map on `D_QCoh` is the restriction of that on the derived categories of modules.
-/
@[simp]
theorem quasicoherentDerivedBaseChange_app_hom
    (K : QuasicoherentDerivedCategory.{u, u} B S hS X.1 X.2) :
    ((quasicoherentDerivedBaseChange f g f' g' w hfqc hfqs hf'qc hf'qs).app K).hom =
      smallEtaleDerivedModuleBaseChangeMap B S hS f g f' g' w K.obj :=
  rfl

/-- The base change map on `D_QCoh` is an isomorphism at `K` if and only if that on the derived
categories of modules is one. -/
theorem isIso_quasicoherentDerivedBaseChange_app_iff
    (K : QuasicoherentDerivedCategory.{u, u} B S hS X.1 X.2) :
    IsIso ((quasicoherentDerivedBaseChange f g f' g' w hfqc hfqs hf'qc hf'qs).app K) ↔
      IsIso (smallEtaleDerivedModuleBaseChangeMap B S hS f g f' g' w K.obj) := by
  exact (isIso_iff_of_reflects_iso
    ((quasicoherentDerivedBaseChange f g f' g' w hfqc hfqs hf'qc hf'qs).app K)
    (ObjectProperty.ι _)).symm

/-- If the base change map on the derived categories of modules is an isomorphism at every complex
with quasi-coherent cohomology, then the base change map on `D_QCoh` is an isomorphism. -/
theorem isIso_quasicoherentDerivedBaseChange
    (h : ∀ K : QuasicoherentDerivedCategory.{u, u} B S hS X.1 X.2,
      IsIso (smallEtaleDerivedModuleBaseChangeMap B S hS f g f' g' w K.obj)) :
    IsIso (quasicoherentDerivedBaseChange f g f' g' w hfqc hfqs hf'qc hf'qs) :=
  have : ∀ K, IsIso ((quasicoherentDerivedBaseChange f g f' g' w hfqc hfqs hf'qc hf'qs).app K) :=
    fun K ↦ (isIso_quasicoherentDerivedBaseChange_app_iff f g f' g' w hfqc hfqs hf'qc hf'qs K).2
      (h K)
  NatIso.isIso_of_isIso_app _

end BaseChange

/-! ### The base change map of the right adjoints -/

section RightAdjointBaseChange

variable {X Y X' Y' : AlgebraicSpaces B S hS} {f : X ⟶ Y} {g : Y' ⟶ Y} {f' : X' ⟶ Y'}
  {g' : X' ⟶ X} (sq : IsPullback g' f' f g)
  (hXqc : IsQuasiCompactSpace B S hS X.1) (hXqs : IsAbsolutelyQuasiSeparated B S hS X.1)
  (hYqs : IsAbsolutelyQuasiSeparated B S hS Y.1)
  (hY'qc : IsQuasiCompactSpace B S hS Y'.1) (hY'qs : IsAbsolutelyQuasiSeparated B S hS Y'.1)

include sq hXqc hYqs hY'qc in
/-- The fibre product of two quasi-compact algebraic spaces over a quasi-separated one is
quasi-compact. -/
theorem isQuasiCompactSpace_of_isPullback : IsQuasiCompactSpace B S hS X'.1 :=
  isQuasiCompactSpace_of_isQuasiCompact B S hS Y'.2 hY'qc f'.hom
    (isQuasiCompact_of_isPullback B S hS (AlgebraicSpaces.isPullback_hom B S hS sq)
      (isQuasiCompact_of_isQuasiCompactSpace B S hS Y.2 hYqs hXqc f.hom))

include sq hXqs hY'qs in
/-- The fibre product of two quasi-separated algebraic spaces is quasi-separated. -/
theorem isAbsolutelyQuasiSeparated_of_isPullback :
    IsAbsolutelyQuasiSeparated B S hS X'.1 :=
  isAbsolutelyQuasiSeparated_of_isQuasiSeparated B S hS X'.2 hY'qs
    (isQuasiSeparated_of_isPullback B S hS (AlgebraicSpaces.isPullback_hom B S hS sq)
      (isQuasiSeparated_of_isAbsolutelyQuasiSeparated_source B S hS X.2 hXqs f.hom))

/-- The map `Rg'_* ∘ a' ⟶ a ∘ Rg_*` between the right adjoints of `Rf'_*` and `Rf_*`, for a
cartesian square of quasi-compact quasi-separated algebraic spaces. It is the mate of the base
change map `Lg^* ∘ Rf_* ⟶ Rf'_* ∘ L(g')^*`. -/
@[stacks 0E5B]
def quasicoherentDerivedRightAdjointBaseChange :
    quasicoherentDerivedRightAdjoint f'
          (isQuasiCompactSpace_of_isPullback sq hXqc hYqs hY'qc)
          (isAbsolutelyQuasiSeparated_of_isPullback sq hXqs hY'qs) hY'qs ⋙
        quasicoherentDerivedPushforward B S hS g'
          (isQuasiCompact_of_isQuasiCompactSpace B S hS X.2 hXqs
            (isQuasiCompactSpace_of_isPullback sq hXqc hYqs hY'qc) g'.hom)
          (isQuasiSeparated_of_isAbsolutelyQuasiSeparated_source B S hS X'.2
            (isAbsolutelyQuasiSeparated_of_isPullback sq hXqs hY'qs) g'.hom) ⟶
      quasicoherentDerivedPushforward B S hS g
          (isQuasiCompact_of_isQuasiCompactSpace B S hS Y.2 hYqs hY'qc g.hom)
          (isQuasiSeparated_of_isAbsolutelyQuasiSeparated_source B S hS Y'.2 hY'qs g.hom) ⋙
        quasicoherentDerivedRightAdjoint f hXqc hXqs hYqs :=
  RightAdjointBaseChange.rightAdjointMate
    (quasicoherentDerivedRightAdjointAdjunction f hXqc hXqs hYqs
      (isQuasiCompact_of_isQuasiCompactSpace B S hS Y.2 hYqs hXqc f.hom)
      (isQuasiSeparated_of_isAbsolutelyQuasiSeparated_source B S hS X.2 hXqs f.hom))
    (quasicoherentDerivedRightAdjointAdjunction f'
      (isQuasiCompactSpace_of_isPullback sq hXqc hYqs hY'qc)
      (isAbsolutelyQuasiSeparated_of_isPullback sq hXqs hY'qs) hY'qs
      (isQuasiCompact_of_isQuasiCompactSpace B S hS Y'.2 hY'qs
        (isQuasiCompactSpace_of_isPullback sq hXqc hYqs hY'qc) f'.hom)
      (isQuasiSeparated_of_isAbsolutelyQuasiSeparated_source B S hS X'.2
        (isAbsolutelyQuasiSeparated_of_isPullback sq hXqs hY'qs) f'.hom))
    (quasicoherentDerivedModuleAdjunction B S hS g
      (isQuasiCompact_of_isQuasiCompactSpace B S hS Y.2 hYqs hY'qc g.hom)
      (isQuasiSeparated_of_isAbsolutelyQuasiSeparated_source B S hS Y'.2 hY'qs g.hom))
    (quasicoherentDerivedModuleAdjunction B S hS g'
      (isQuasiCompact_of_isQuasiCompactSpace B S hS X.2 hXqs
        (isQuasiCompactSpace_of_isPullback sq hXqc hYqs hY'qc) g'.hom)
      (isQuasiSeparated_of_isAbsolutelyQuasiSeparated_source B S hS X'.2
        (isAbsolutelyQuasiSeparated_of_isPullback sq hXqs hY'qs) g'.hom))
    (quasicoherentDerivedBaseChange f g f' g' sq.w
      (isQuasiCompact_of_isQuasiCompactSpace B S hS Y.2 hYqs hXqc f.hom)
      (isQuasiSeparated_of_isAbsolutelyQuasiSeparated_source B S hS X.2 hXqs f.hom)
      (isQuasiCompact_of_isQuasiCompactSpace B S hS Y'.2 hY'qs
        (isQuasiCompactSpace_of_isPullback sq hXqc hYqs hY'qc) f'.hom)
      (isQuasiSeparated_of_isAbsolutelyQuasiSeparated_source B S hS X'.2
        (isAbsolutelyQuasiSeparated_of_isPullback sq hXqs hY'qs) f'.hom))

end RightAdjointBaseChange

end AlgebraicGeometry.Space

end
