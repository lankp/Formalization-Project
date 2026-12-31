/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/DualityPushforwardTrace.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library.
-/
module

public import SchemeTheory.MorphismsOfSchemes.QuasiProjectiveCompactification.AmpleRoute
public import SchemeTheory.Divisors.CoherentSubquotients.NowhereDense
public import SchemeTheory.ConstructionsOfSchemes.OpensSheafificationInstances
public import SchemeTheory.ConstructionsOfSchemes.Constructions.ProjGradedRing.Basic
public import SchemeTheory.CohomologyOfSchemes.AffineCohomologyVanishing.CechAffineCover
public import Preliminaries.SitesAndSheaves.QuasiCompact.FiniteCoproducts
public import AlgebraicSpaceTheory.SimplicialSpaces.Sites.FlatIsomorphism
public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.FittingIdealChain
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Spaces.QuasicoherentDerivedTensorClosed
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Spaces.SmallEtaleDerivedSheafHom
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Spaces.SmallEtaleProjectionFormulaSnd
public import DerivedCategoriesInGeometry.AlgebraicSpace.DualityForSpaces.Spaces.DualityRightAdjointBaseChange
public import Preliminaries.Categories.Adjunction.InternalHomTrace
import Preliminaries.Tags.StacksAttribute

/-!
# The trace map on derived internal Homs of algebraic spaces

Let `f : X ⟶ Y` be a morphism of quasi-compact quasi-separated algebraic spaces and `a` the right
adjoint of `Rf_* : D_QCoh(𝒪_X) ⥤ D_QCoh(𝒪_Y)`. For `L` in `D_QCoh(𝒪_X)` and `K` in `D_QCoh(𝒪_Y)`
there is a map `Rf_* RHom(L, a(K)) ⟶ RHom(Rf_* L, K)`.

## Main definitions

* `AlgebraicGeometry.Space.smallEtalePushforwardTrace`: the map.

## Main results

* `AlgebraicGeometry.Space.isIso_coherator_map_smallEtalePushforwardTrace`: the map becomes an
  isomorphism after applying the coherator of `Y`.

## References

* [Stacks Project, Tag 0B6D](https://stacks.math.columbia.edu/tag/0B6D)
* [Stacks Project, Tag 0E57](https://stacks.math.columbia.edu/tag/0E57)
* [Stacks Project, Tag 0E58](https://stacks.math.columbia.edu/tag/0E58)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite

universe u

namespace AlgebraicGeometry.Space

attribute [local instance 5000] SheafOfModules.instAbelian
attribute [local instance 10000] HasDerivedCategory.standard

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S} {X Y : AlgebraicSpaces B S hS}

variable (f : X ⟶ Y) (hXqc : IsQuasiCompactSpace B S hS X.1)
  (hXqs : IsAbsolutelyQuasiSeparated B S hS X.1)
  (hYqs : IsAbsolutelyQuasiSeparated B S hS Y.1)

/-- The map `Rf_* RHom(L, a(K)) ⟶ RHom(Rf_* L, K)`, for the right adjoint `a` of `Rf_* : D_QCoh(𝒪_X)
⥤ D_QCoh(𝒪_Y)`. It is the map `Rf_* RHom(L, a(K)) ⟶ RHom(Rf_* L, Rf_* a(K))` followed by the trace
`Rf_* a(K) ⟶ K`. -/
@[stacks 0E57]
def smallEtalePushforwardTrace (L : QuasicoherentDerivedCategory.{u, u} B S hS X.1 X.2)
    (K : QuasicoherentDerivedCategory.{u, u} B S hS Y.1 Y.2) :
    (derivedModulePushforward B S hS f).obj
        (((smallEtaleDerivedSheafHom B S hS X).obj (op L.obj)).obj
          ((quasicoherentDerivedRightAdjoint f hXqc hXqs hYqs).obj K).obj) ⟶
      ((smallEtaleDerivedSheafHom B S hS Y).obj
        (op ((derivedModulePushforward B S hS f).obj L.obj))).obj K.obj :=
  InternalHomTrace.pushforwardTrace (smallEtaleDerivedModuleAdjunction B S hS f)
    (smallEtaleDerivedTensor B S hS X) (smallEtaleDerivedTensor B S hS Y)
    (smallEtaleDerivedPullbackTensorIso f).hom (smallEtaleDerivedSheafHom B S hS X)
    (smallEtaleDerivedSheafHom B S hS Y) (smallEtaleDerivedTensorSheafHomAdjunction B S hS X)
    (smallEtaleDerivedTensorSheafHomAdjunction B S hS Y) L.obj
    ((quasicoherentDerivedRightAdjointAdjunction f hXqc hXqs hYqs
      (isQuasiCompact_of_isQuasiCompactSpace B S hS Y.2 hYqs hXqc f.hom)
      (isQuasiSeparated_of_isAbsolutelyQuasiSeparated_source B S hS X.2 hXqs f.hom)).counit.app
        K).hom

/-- The map `Rf_* RHom(L, a(K)) ⟶ RHom(Rf_* L, K)` becomes an isomorphism after applying a right
adjoint of the inclusion of `D_QCoh(𝒪_Y)` in `D(𝒪_Y)`. -/
@[stacks 0E58]
theorem isIso_coherator_map_smallEtalePushforwardTrace
    {DQ : DerivedCategory (Modules.{u, u} B S hS Y.1 Y.2) ⥤
      QuasicoherentDerivedCategory.{u, u} B S hS Y.1 Y.2}
    (adjQ : (QcohDerived B S hS Y).ι ⊣ DQ)
    (L : QuasicoherentDerivedCategory.{u, u} B S hS X.1 X.2)
    (K : QuasicoherentDerivedCategory.{u, u} B S hS Y.1 Y.2) :
    IsIso (DQ.map (smallEtalePushforwardTrace f hXqc hXqs hYqs L K)) := by
  have hfqc := isQuasiCompact_of_isQuasiCompactSpace B S hS Y.2 hYqs hXqc f.hom
  have hfqs := isQuasiSeparated_of_isAbsolutelyQuasiSeparated_source B S hS X.2 hXqs f.hom
  refine InternalHomTrace.isIso_map_of_bijective_comp adjQ _ fun M => ?_
  let adj := quasicoherentDerivedRightAdjointAdjunction f hXqc hXqs hYqs hfqc hfqs
  let E : QuasicoherentDerivedCategory.{u, u} B S hS X.1 X.2 :=
    ⟨((smallEtaleDerivedTensor B S hS X).obj
        ((smallEtaleDerivedModulePullback B S hS f).obj M.obj)).obj L.obj,
      qcohDerived_smallEtaleDerivedTensor X _ _
        (derivedQuasicoherent_smallEtaleDerivedModulePullback _ _ _ f M.obj M.property) L.property⟩
  refine InternalHomTrace.bijective_comp_pushforwardTrace _ _ _ _ _ _ _ _ L.obj _ M.obj
    (isIso_smallEtaleProjectionFormulaMapSnd B S hS f hfqc hfqs M.obj M.property L.obj
      L.property) ?_
  have key : (fun v : E.obj ⟶ ((quasicoherentDerivedRightAdjoint f hXqc hXqs hYqs).obj K).obj =>
      (derivedModulePushforward B S hS f).map v ≫ (adj.counit.app K).hom) =
      (fun w => w.hom) ∘ (adj.homEquiv E K).symm ∘
        ((ObjectProperty.fullyFaithfulι (QcohDerived B S hS X)).homEquiv (X := E)
          (Y := (quasicoherentDerivedRightAdjoint f hXqc hXqs hYqs).obj K)).symm := by
    funext v
    exact congrArg (fun w => w.hom) (adj.homEquiv_counit
      (g := ((ObjectProperty.fullyFaithfulι (QcohDerived B S hS X)).homEquiv (X := E)
        (Y := (quasicoherentDerivedRightAdjoint f hXqc hXqs hYqs).obj K)).symm v)).symm
  exact key ▸ ((ObjectProperty.fullyFaithfulι (QcohDerived B S hS Y)).homEquiv.bijective.comp
    ((adj.homEquiv E K).symm.bijective.comp
      (ObjectProperty.fullyFaithfulι (QcohDerived B S hS X)).homEquiv.symm.bijective))

end AlgebraicGeometry.Space

end
