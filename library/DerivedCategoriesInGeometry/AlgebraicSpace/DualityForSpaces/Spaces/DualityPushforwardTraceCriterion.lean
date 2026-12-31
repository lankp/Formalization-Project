/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/DualityPushforwardTraceCriterion.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library.
-/
module

public import SchemeTheory.MorphismsOfSchemes.AffineSpaceImmersion.Projective
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.SheafyTraceQuasiCoherentCriterion
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.QcqsDerivedCoherator
public import DerivedCategoriesInGeometry.AlgebraicSpace.DualityForSpaces.Spaces.DualityPushforwardTrace
public import DerivedCategoriesInGeometry.AlgebraicSpace.DualityForSpaces.Spaces.DualityRightAdjointBoundedBelow
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.DerivedSheafHomQuasicoherent
import Preliminaries.Tags.StacksAttribute
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Spaces.AffineQuasicoherentDerivedPerfect
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Spaces.AffineQuasicoherentDerivedPerfectModel
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleDerivedPullbackEtale
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.DerivedFibreBettiRepresented
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleRingedToposHom
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleSetBaseChangeMate
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.Topologies.SmallEtaleBaseChangeMate
public import Mathlib.CategoryTheory.Adjunction.Mates
public import Mathlib.CategoryTheory.Equivalence
public import Preliminaries.Categories.CategoryTheory.Adjunction.Mates
public import Preliminaries.CohomologyOnSites.DerivedTensor.InterfaceUnitNaturality

/-!
# When the trace map on derived internal Homs is an isomorphism

Let `f : X ⟶ Y` be a morphism of quasi-compact quasi-separated algebraic spaces and `a` the right
adjoint of `Rf_* : D_QCoh(𝒪_X) ⥤ D_QCoh(𝒪_Y)`. If source and target of `Rf_* RHom(L, a(K)) ⟶
RHom(Rf_* L, K)` have quasi-coherent cohomology, then the coherator of `Y` can be left out and the
map is an isomorphism.

## Main results

* `AlgebraicGeometry.Space.coheratorPushforwardSheafHomIso`: the coherators and `Rf_*` commute on
  `RHom(L, a(K))`.
* `AlgebraicGeometry.Space.isIso_smallEtalePushforwardTrace_of_qcohDerived`: the criterion.
* `AlgebraicGeometry.Space.isIso_smallEtalePushforwardTrace_of_isPerfect`: the map is an isomorphism
  if `L` and `Rf_* L` are perfect.
* `AlgebraicGeometry.Space.isIso_smallEtalePushforwardTrace_of_isPseudoCoherent`: the map is an
  isomorphism if `K` is bounded below and `L` and `Rf_* L` are pseudo-coherent.

## References

* [Stacks Project, Tag 0GG4](https://stacks.math.columbia.edu/tag/0GG4)
* [Stacks Project, Tag 0CR5](https://stacks.math.columbia.edu/tag/0CR5)
* [Stacks Project, Tag 0A8A](https://stacks.math.columbia.edu/tag/0A8A)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite

universe u

namespace AlgebraicGeometry.Space

attribute [local instance 5000] SheafOfModules.instAbelian
attribute [local instance 10000] HasDerivedCategory.standard

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S} {X Y : AlgebraicSpaces B S hS}
  (f : X ⟶ Y) (hXqc : IsQuasiCompactSpace B S hS X.1)
  (hXqs : IsAbsolutelyQuasiSeparated B S hS X.1)
  (hYqs : IsAbsolutelyQuasiSeparated B S hS Y.1)

/-- Let `DQ_X` and `DQ_Y` be right adjoints of the inclusions of `D_QCoh` in the derived categories.
Then `DQ_Y(Rf_* RHom(L, a(K)))` is isomorphic to `Rf_* DQ_X(RHom(L, a(K)))`. -/
@[stacks 0GG4 "the identification of the coherators by Tag 0CR5"]
def coheratorPushforwardSheafHomIso
    {DQX : DerivedCategory (Modules.{u, u} B S hS X.1 X.2) ⥤
      QuasicoherentDerivedCategory.{u, u} B S hS X.1 X.2}
    {DQY : DerivedCategory (Modules.{u, u} B S hS Y.1 Y.2) ⥤
      QuasicoherentDerivedCategory.{u, u} B S hS Y.1 Y.2}
    (adjX : (QcohDerived B S hS X).ι ⊣ DQX) (adjY : (QcohDerived B S hS Y).ι ⊣ DQY)
    (L : QuasicoherentDerivedCategory.{u, u} B S hS X.1 X.2)
    (K : QuasicoherentDerivedCategory.{u, u} B S hS Y.1 Y.2) :
    DQY.obj ((derivedModulePushforward B S hS f).obj
        (((smallEtaleDerivedSheafHom B S hS X).obj (op L.obj)).obj
          ((quasicoherentDerivedRightAdjoint f hXqc hXqs hYqs).obj K).obj)) ≅
      (quasicoherentDerivedPushforward B S hS f
          (isQuasiCompact_of_isQuasiCompactSpace B S hS Y.2 hYqs hXqc f.hom)
          (isQuasiSeparated_of_isAbsolutelyQuasiSeparated_source B S hS X.2 hXqs f.hom)).obj
        (DQX.obj (((smallEtaleDerivedSheafHom B S hS X).obj (op L.obj)).obj
          ((quasicoherentDerivedRightAdjoint f hXqc hXqs hYqs).obj K).obj)) :=
  ((quasicoherentDerivedPushforwardCompCoheratorIso B S hS f
    (isQuasiCompact_of_isQuasiCompactSpace B S hS Y.2 hYqs hXqc f.hom)
    (isQuasiSeparated_of_isAbsolutelyQuasiSeparated_source B S hS X.2 hXqs f.hom)
    adjX adjY).app _).symm

/-- If `RHom(L, a(K))` has quasi-coherent cohomology, then `DQ_Y(Rf_* RHom(L, a(K))) ⟶ Rf_* RHom(L,
a(K))` is an isomorphism. -/
@[stacks 0GG4 "erasing the coherator on the source of the map of Tag 0E58"]
theorem isIso_coherator_counit_pushforward_sheafHom
    {DQ : DerivedCategory (Modules.{u, u} B S hS Y.1 Y.2) ⥤
      QuasicoherentDerivedCategory.{u, u} B S hS Y.1 Y.2}
    (adjQ : (QcohDerived B S hS Y).ι ⊣ DQ)
    (L : QuasicoherentDerivedCategory.{u, u} B S hS X.1 X.2)
    (K : QuasicoherentDerivedCategory.{u, u} B S hS Y.1 Y.2)
    (h : QcohDerived B S hS X (((smallEtaleDerivedSheafHom B S hS X).obj (op L.obj)).obj
      ((quasicoherentDerivedRightAdjoint f hXqc hXqs hYqs).obj K).obj)) :
    IsIso (adjQ.counit.app ((derivedModulePushforward B S hS f).obj
      (((smallEtaleDerivedSheafHom B S hS X).obj (op L.obj)).obj
        ((quasicoherentDerivedRightAdjoint f hXqc hXqs hYqs).obj K).obj))) :=
  DCAG.Duality.isIso_counit_app_of_prop adjQ
    (qcohDerived_derivedModulePushforward_obj B S hS f
      (isQuasiCompact_of_isQuasiCompactSpace B S hS Y.2 hYqs hXqc f.hom)
      (isQuasiSeparated_of_isAbsolutelyQuasiSeparated_source B S hS X.2 hXqs f.hom) _ h)

/-- If `RHom(Rf_* L, K)` has quasi-coherent cohomology, then `DQ_Y(RHom(Rf_* L, K)) ⟶ RHom(Rf_* L,
K)` is an isomorphism. -/
@[stacks 0GG4 "erasing the coherator on the target of the map of Tag 0E58"]
theorem isIso_coherator_counit_sheafHom_pushforward
    {DQ : DerivedCategory (Modules.{u, u} B S hS Y.1 Y.2) ⥤
      QuasicoherentDerivedCategory.{u, u} B S hS Y.1 Y.2}
    (adjQ : (QcohDerived B S hS Y).ι ⊣ DQ)
    (L : QuasicoherentDerivedCategory.{u, u} B S hS X.1 X.2)
    (K : QuasicoherentDerivedCategory.{u, u} B S hS Y.1 Y.2)
    (h : QcohDerived B S hS Y (((smallEtaleDerivedSheafHom B S hS Y).obj
      (op ((derivedModulePushforward B S hS f).obj L.obj))).obj K.obj)) :
    IsIso (adjQ.counit.app (((smallEtaleDerivedSheafHom B S hS Y).obj
      (op ((derivedModulePushforward B S hS f).obj L.obj))).obj K.obj)) :=
  DCAG.Duality.isIso_counit_app_of_prop adjQ h

/-- If `RHom(L, a(K))` and `RHom(Rf_* L, K)` have quasi-coherent cohomology, then the map `Rf_*
RHom(L, a(K)) ⟶ RHom(Rf_* L, K)` is an isomorphism. -/
@[stacks 0GG4
  "the map of Tag 0E57 is an isomorphism if both sides have quasi-coherent cohomology"]
theorem isIso_smallEtalePushforwardTrace_of_qcohDerived
    (L : QuasicoherentDerivedCategory.{u, u} B S hS X.1 X.2)
    (K : QuasicoherentDerivedCategory.{u, u} B S hS Y.1 Y.2)
    (hYqc : IsQuasiCompactSpace B S hS Y.1)
    (hA : QcohDerived B S hS X (((smallEtaleDerivedSheafHom B S hS X).obj (op L.obj)).obj
      ((quasicoherentDerivedRightAdjoint f hXqc hXqs hYqs).obj K).obj))
    (hB : QcohDerived B S hS Y (((smallEtaleDerivedSheafHom B S hS Y).obj
      (op ((derivedModulePushforward B S hS f).obj L.obj))).obj K.obj)) :
    IsIso (smallEtalePushforwardTrace f hXqc hXqs hYqs L K) := by
  have := isLeftAdjoint_ι_qcohDerived Y hYqc hYqs
  let adjQ := Adjunction.ofIsLeftAdjoint (QcohDerived B S hS Y).ι
  exact DCAG.Duality.isIso_of_isIso_rightAdjoint_map adjQ _
    (isIso_coherator_counit_pushforward_sheafHom f hXqc hXqs hYqs adjQ L K hA)
    (isIso_coherator_counit_sheafHom_pushforward f adjQ L K hB)
    (isIso_coherator_map_smallEtalePushforwardTrace f hXqc hXqs hYqs adjQ L K)

/-- If `L` and `Rf_* L` are perfect, then the map `Rf_* RHom(L, a(K)) ⟶ RHom(Rf_* L, K)` is an
isomorphism. -/
@[stacks 0GG4 "(1)"]
theorem isIso_smallEtalePushforwardTrace_of_isPerfect
    (L : QuasicoherentDerivedCategory.{u, u} B S hS X.1 X.2)
    (K : QuasicoherentDerivedCategory.{u, u} B S hS Y.1 Y.2)
    (hYqc : IsQuasiCompactSpace B S hS Y.1)
    (hL : RingedSite.IsPerfect (smallEtaleRingedSite B S hS X.1 X.2) L.obj)
    (hfL : RingedSite.IsPerfect (smallEtaleRingedSite B S hS Y.1 Y.2)
      ((derivedModulePushforward B S hS f).obj L.obj)) :
    IsIso (smallEtalePushforwardTrace f hXqc hXqs hYqs L K) :=
  isIso_smallEtalePushforwardTrace_of_qcohDerived f hXqc hXqs hYqs L K hYqc
    (qcohDerived_smallEtaleDerivedSheafHom X _ _
      (Or.inr ⟨hL, ((quasicoherentDerivedRightAdjoint f hXqc hXqs hYqs).obj K).property⟩))
    (qcohDerived_smallEtaleDerivedSheafHom Y _ _ (Or.inr ⟨hfL, K.property⟩))

/-- If `K` is bounded below and `L` and `Rf_* L` are pseudo-coherent, then the map `Rf_* RHom(L,
a(K)) ⟶ RHom(Rf_* L, K)` is an isomorphism. -/
@[stacks 0GG4 "(2)"]
theorem isIso_smallEtalePushforwardTrace_of_isPseudoCoherent
    (L : QuasicoherentDerivedCategory.{u, u} B S hS X.1 X.2)
    (K : QuasicoherentDerivedCategory.{u, u} B S hS Y.1 Y.2)
    (hYqc : IsQuasiCompactSpace B S hS Y.1)
    (hK : DerivedCategoryB.IsBoundedBelow K.obj)
    (hL : RingedSite.IsPseudoCoherent (smallEtaleRingedSite B S hS X.1 X.2) L.obj)
    (hfL : RingedSite.IsPseudoCoherent (smallEtaleRingedSite B S hS Y.1 Y.2)
      ((derivedModulePushforward B S hS f).obj L.obj)) :
    IsIso (smallEtalePushforwardTrace f hXqc hXqs hYqs L K) :=
  isIso_smallEtalePushforwardTrace_of_qcohDerived f hXqc hXqs hYqs L K hYqc
    (qcohDerived_smallEtaleDerivedSheafHom X _ _ (Or.inl ⟨hL,
      ⟨(quasicoherentDerivedRightAdjoint_boundedBelow f hXqc hXqs hYqs hYqc).1 K hK,
        ((quasicoherentDerivedRightAdjoint f hXqc hXqs hYqs).obj K).property⟩⟩))
    (qcohDerived_smallEtaleDerivedSheafHom Y _ _ (Or.inl ⟨hfL, ⟨hK, K.property⟩⟩))

end AlgebraicGeometry.Space

end
