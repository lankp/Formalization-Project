/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/TwistMapsInvertible/Local.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs, and revised to its conventions.
-/
module

public import Preliminaries.SitesAndSheaves.SmallSiteSheafification
public import Preliminaries.SheavesOfModules.AffineBaseChange.Basic
public import Preliminaries.ModulesOnSites.Differentials
public import SchemeTheory.PropertiesOfSchemes.CoherentFinite.Basic
public import SchemeTheory.PropertiesOfSchemes.InvertibleRankOneScheme.Basic

/-!
# Invertibility of a module on a scheme from triviality on open subschemes

An `𝒪_X`-module is invertible if it is trivial near every point; here the trivializations are
isomorphisms `M.restrict j ≅ 𝒪_Z` along open immersions `j : Z ⟶ X`.

## Main definitions

* `DCAG.AlgebraicGeometry.TwistMapsInvertible.restrictIsoUnitOfOverIsoUnit` and
  `overIsoUnitOfRestrictIsoUnit`: `M.over U` is trivial if and only if `M.restrict U.ι` is.
* `DCAG.AlgebraicGeometry.TwistMapsInvertible.restrictIsoRestrictOfIso`: Restriction along an
  isomorphism of schemes is cancellable: restricting along `e.hom` and then along `e.inv` returns
  the module it started from.
* `DCAG.AlgebraicGeometry.TwistMapsInvertible.restrictOpensRangeIsoUnit`: A trivialization of `M`
  along an open immersion gives a trivialization over its image.

## Main results

* `isInvertibleModule_of_forall_exists_restrict_isoUnit`: A module that is trivial on the open
  subschemes of a covering of `X` is invertible.
* `isInvertibleModule_of_forall_exists_isoUnit_openImmersion`: A module that is trivial along a
  family of open immersions whose images cover `X` is invertible.

## References

* [Stacks Project, Tag 0B8M](https://stacks.math.columbia.edu/tag/0B8M)
* [Stacks Project, Tag 01CS](https://stacks.math.columbia.edu/tag/01CS)
-/

@[expose] public noncomputable section

open CategoryTheory TopologicalSpace Opposite
open AlgebraicGeometry

namespace DCAG.AlgebraicGeometry.TwistMapsInvertible

universe u

variable {X : Scheme.{u}}

/-! ### The slice site and the open subscheme -/

/-- A module that is trivial on the site `Over U` has a trivial restriction to the open subscheme
`U`. -/
def restrictIsoUnitOfOverIsoUnit (M : X.Modules) (U : X.Opens)
    (e : M.over U ≅ SheafOfModules.unit (X.ringCatSheaf.over U)) :
    M.restrict U.ι ≅ SheafOfModules.unit U.toScheme.ringCatSheaf :=
  ((Scheme.Modules.overFunctorEquiv U).app M).symm ≪≫
    (Scheme.Modules.overEquiv U).functor.mapIso e ≪≫
      (DCAG.AlgebraicGeometry.CoherentFinite.overFunctorUnitIso U).symm

/-- A module with a trivial restriction to the open subscheme `U` is trivial on the site `Over U`.
-/
def overIsoUnitOfRestrictIsoUnit (M : X.Modules) (U : X.Opens)
    (e : M.restrict U.ι ≅ SheafOfModules.unit U.toScheme.ringCatSheaf) :
    M.over U ≅ SheafOfModules.unit (X.ringCatSheaf.over U) :=
  (Scheme.Modules.overEquiv U).fullyFaithfulFunctor.preimageIso
    ((Scheme.Modules.overFunctorEquiv U).app M ≪≫ e ≪≫
      DCAG.AlgebraicGeometry.CoherentFinite.overFunctorUnitIso U)

/-- A module that is trivial on the open subschemes of a covering of `X` is invertible. -/
theorem isInvertibleModule_of_forall_exists_restrict_isoUnit (M : X.Modules)
    (h : ∀ x : X, ∃ U : X.Opens, x ∈ U ∧
      Nonempty (M.restrict U.ι ≅ SheafOfModules.unit U.toScheme.ringCatSheaf)) :
    DCAG.Ample.IsInvertibleModule X M :=
  DCAG.InvertibleRankOneScheme.isInvertibleModule_of_forall_exists_mem_isoUnit_over X M
    fun x ↦ (h x).imp fun _ hU ↦ ⟨hU.1, hU.2.map (overIsoUnitOfRestrictIsoUnit M _)⟩

/-! ### Restriction along an isomorphism -/

/-- Restriction along an isomorphism of schemes is cancellable: restricting along `e.hom` and then
along `e.inv` returns the module it started from. -/
def restrictIsoRestrictOfIso {Y : Scheme.{u}} (M : X.Modules) (e : Y ≅ X) :
    M ≅ (M.restrict e.hom).restrict e.inv :=
  (Scheme.Modules.restrictFunctorId.app M).symm ≪≫
    ((Scheme.Modules.restrictFunctorCongr e.inv_hom_id).app M).symm ≪≫
      (Scheme.Modules.restrictFunctorComp e.inv e.hom).app M

/-! ### Trivialization along an open immersion, and over its image -/

/-- A trivialization of `M` along an open immersion gives a trivialization over its image. -/
def restrictOpensRangeIsoUnit (M : X.Modules) {Z : Scheme.{u}} (k : Z ⟶ X) [IsOpenImmersion k]
    (e : M.restrict k ≅ SheafOfModules.unit Z.ringCatSheaf) :
    M.restrict k.opensRange.ι ≅ SheafOfModules.unit k.opensRange.toScheme.ringCatSheaf :=
  letI i : Z ≅ k.opensRange.toScheme :=
    AlgebraicGeometry.IsOpenImmersion.isoOfRangeEq k k.opensRange.ι (by simp)
  letI hfac : i.hom ≫ k.opensRange.ι = k :=
    AlgebraicGeometry.IsOpenImmersion.isoOfRangeEq_hom_fac k k.opensRange.ι (by simp)
  restrictIsoRestrictOfIso (M.restrict k.opensRange.ι) i ≪≫
    (Scheme.Modules.restrictFunctor i.inv).mapIso
      (((Scheme.Modules.restrictFunctorComp i.hom k.opensRange.ι).app M).symm ≪≫
        (Scheme.Modules.restrictFunctorCongr hfac).app M ≪≫ e) ≪≫
    Scheme.Modules.restrictUnitIso i.inv

/-- A module that is trivial along a family of open immersions whose images cover `X` is invertible.
-/
theorem isInvertibleModule_of_forall_exists_isoUnit_openImmersion (M : X.Modules)
    (h : ∀ x : X, ∃ (Z : Scheme.{u}) (k : Z ⟶ X) (_ : IsOpenImmersion k),
      x ∈ Set.range k.base ∧
        Nonempty ((Scheme.Modules.restrictFunctor k).obj M ≅ SheafOfModules.unit Z.ringCatSheaf)) :
    DCAG.Ample.IsInvertibleModule X M := by
  refine isInvertibleModule_of_forall_exists_restrict_isoUnit M fun x ↦ ?_
  obtain ⟨Z, k, hk, hx, ⟨e⟩⟩ := h x
  have := hk
  exact ⟨k.opensRange, hx, ⟨restrictOpensRangeIsoUnit M k e⟩⟩

end DCAG.AlgebraicGeometry.TwistMapsInvertible
