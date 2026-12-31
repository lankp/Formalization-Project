/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/PullbackInvertible/Basic.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs, and revised to its conventions.
-/
module

public import SchemeTheory.LimitsOfSchemes.Invertible
public import Mathlib.AlgebraicGeometry.AffineTransitionLimit
public import SchemeTheory.LimitsOfSchemes.AlgebraicGeometry.ModuleLimits.Basic
public import Preliminaries.SheavesOfModules.InvertibleTrivialization.Sheaf
public import SchemeTheory.ConstructionsOfSchemes.ProjInvertibleLocus.Restriction
public import SchemeTheory.Descent.PullbackSectionsSheaf.UnitComparison

/-!
# Pullback of invertible modules

## Main definitions

* `DCAG.Modules.restrictPullbackIso`: the restriction to `V ⊆ f⁻¹(U)` of the pullback along `f` is
  the pullback along `V ⟶ U` of the restriction to `U`.
* `DCAG.Modules.overIsoUnitOfRestrictIsoUnit`: a trivialization of the restriction of a module to
  the open subscheme `U` gives one over the localized site.

## Main results

* `DCAG.Modules.isInvertible_pullback`: the pullback of an invertible module along a morphism of
  schemes is invertible.
* `DCAG.Modules.exists_restrict_iso_unit_of_isInvertible`: an invertible module is trivial on an
  open cover.

## References

* [Stacks Project, Tag 0B8M](https://stacks.math.columbia.edu/tag/0B8M)
* [Stacks Project, Tag 01CT](https://stacks.math.columbia.edu/tag/01CT)
* [Stacks Project, Tag 01CD](https://stacks.math.columbia.edu/tag/01CD)
-/

@[expose] public section

open CategoryTheory Opposite TopologicalSpace AlgebraicGeometry
open DCAG.SheafOfModules.TensorStalkRingedSpace

universe u

namespace DCAG.Modules

/-! ### Restriction of a pullback -/

variable {X Y : Scheme.{u}}

/-- For `f : X ⟶ Y` and opens `V ⊆ f⁻¹(U)`, the restriction to `V` of the pullback along `f` is the
pullback along `V ⟶ U` of the restriction to `U`. -/
noncomputable def restrictPullbackIso (f : X ⟶ Y) {U : Y.Opens} {V : X.Opens}
    (e : V ≤ f ⁻¹ᵁ U) :
    Scheme.Modules.pullback f ⋙ Scheme.Modules.restrictFunctor V.ι ≅
      Scheme.Modules.restrictFunctor U.ι ⋙ Scheme.Modules.pullback (f.resLE U V e) :=
  Functor.isoWhiskerLeft _ (Scheme.Modules.restrictFunctorIsoPullback V.ι) ≪≫
    Scheme.Modules.pullbackComp V.ι f ≪≫
    Scheme.Modules.pullbackCongr (Scheme.Hom.resLE_comp_ι f e).symm ≪≫
    (Scheme.Modules.pullbackComp (f.resLE U V e) U.ι).symm ≪≫
    Functor.isoWhiskerRight (Scheme.Modules.restrictFunctorIsoPullback U.ι).symm _

/-- For `f : X ⟶ Y`, opens `V ⊆ f⁻¹(U)` and a module `M` on `Y`, the restriction of `f^* M` to `V`
is the pullback along `V ⟶ U` of `M|_U`. -/
noncomputable def restrictPullbackObjIso (f : X ⟶ Y) {U : Y.Opens} {V : X.Opens}
    (e : V ≤ f ⁻¹ᵁ U) (M : Y.Modules) :
    Scheme.Modules.restrict ((Scheme.Modules.pullback f).obj M) V.ι ≅
      (Scheme.Modules.pullback (f.resLE U V e)).obj (Scheme.Modules.restrict M U.ι) :=
  (restrictPullbackIso f e).app M

/-! ### Trivializations over an open -/

/-- A trivialization of the restriction of `L` to the open subscheme `U` gives a trivialization of
`L` over the localized site `Over U`. -/
noncomputable def overIsoUnitOfRestrictIsoUnit (L : Y.Modules) (U : Y.Opens)
    (e : Scheme.Modules.restrict L U.ι ≅ SheafOfModules.unit (U.toScheme.ringCatSheaf)) :
    L.over U ≅ SheafOfModules.unit (Y.ringCatSheaf.over U) :=
  (Scheme.Modules.overEquiv U).fullyFaithfulFunctor.preimageIso
    ((Scheme.Modules.overFunctorEquiv U).app L ≪≫ e ≪≫
      (TopologicalSpace.Opens.sheafOfModulesEquivOverUnit U Y.ringCatSheaf).symm)

/-! ### Invertibility of the pullback -/

/-- An invertible module on a scheme is isomorphic to the structure sheaf on each member of an open
cover. -/
theorem exists_restrict_iso_unit_of_isInvertible (L : Y.Modules)
    [DCAG.SheafOfModules.IsInvertible Y.presheaf
      (structureSheafRing Y.toRingedSpace).property L] :
    ∃ U : Y → Y.Opens, (⨆ y, U y) = ⊤ ∧
      ∀ y, Nonempty (Scheme.Modules.restrict L (U y).ι ≅
        SheafOfModules.unit ((U y).toScheme.ringCatSheaf)) := by
  have : ∀ z : Y.toRingedSpace.carrier, IsLocalRing (ringStalk Y.toRingedSpace z) :=
    fun z ↦ Y.isLocalRing z
  choose U hyU a ha using
    DCAG.SheafOfModules.exists_bijective_smul_of_isInvertible (X := Y.toRingedSpace) L
  refine ⟨U, ?_, fun y ↦ ⟨DCAG.AlgebraicGeometry.ProjInvertibleLocus.restrictIsoUnitOfOverIsoUnit
    (U y) L (DCAG.SheafOfModules.isoUnitOver L (U y) (a y) (ha y))⟩⟩
  refine top_le_iff.1 fun y _ ↦ ?_
  exact Opens.mem_iSup.2 ⟨y, hyU y⟩

/-- The pullback of an invertible module along a morphism of schemes is invertible. -/
theorem isInvertible_pullback (f : X ⟶ Y) (L : Y.Modules)
    [DCAG.SheafOfModules.IsInvertible Y.presheaf
      (structureSheafRing Y.toRingedSpace).property L] :
    DCAG.SheafOfModules.IsInvertible X.presheaf
      (structureSheafRing X.toRingedSpace).property ((Scheme.Modules.pullback f).obj L) := by
  obtain ⟨U, hU, hiso⟩ := exists_restrict_iso_unit_of_isInvertible L
  refine DCAG.SheafOfModules.isInvertible_of_coversTop_nonempty_iso_unit
    X.presheaf (structureSheafRing X.toRingedSpace).property _
    (X := fun y : Y ↦ f ⁻¹ᵁ U y) ?_ fun y ↦ ⟨overIsoUnitOfRestrictIsoUnit _ _ ?_⟩
  · refine (Opens.coversTop_iff _ _).2 (IsOpenCover.mk (top_le_iff.1 fun x _ ↦ ?_))
    have hx : f.base x ∈ (⨆ y, U y) := by rw [hU]; exact Opens.mem_top _
    obtain ⟨y, hy⟩ := Opens.mem_iSup.1 hx
    exact Opens.mem_iSup.2 ⟨y, hy⟩
  · exact restrictPullbackObjIso f (U := U y) (V := f ⁻¹ᵁ U y) le_rfl L ≪≫
      (Scheme.Modules.pullback (f.resLE (U y) (f ⁻¹ᵁ U y) le_rfl)).mapIso (hiso y).some ≪≫
      AlgebraicGeometry.Scheme.Modules.pullbackUnitIso _

/-- The pullback of an invertible module along a morphism of schemes is invertible. -/
instance (priority := 100) instIsInvertiblePullbackObj (f : X ⟶ Y) (L : Y.Modules)
    [DCAG.SheafOfModules.IsInvertible Y.presheaf
      (structureSheafRing Y.toRingedSpace).property L] :
    DCAG.SheafOfModules.IsInvertible X.presheaf
      (structureSheafRing X.toRingedSpace).property ((Scheme.Modules.pullback f).obj L) :=
  isInvertible_pullback f L

end DCAG.Modules
