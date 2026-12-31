/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Duality/RelativeDualizing/
NormalizedDualizingComplexNagataCharts.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to what this library needs,
and revised to its conventions.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.AffineDerivedEquivalence
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.NormalizedOnOpensOpenImmersion
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.RelativeDualizing.NormalizedAtClosedPointCharts
public import Preliminaries.SheavesOnSpaces.RingedSpace.PushforwardStructureSheaf
public import SchemeTheory.Descent.QuasiCoherent.FpqcEffective

/-!
# Relatively normalized complexes on affine opens

Let `S` be a Noetherian scheme, `p : X ⟶ S` of finite type and `ω_X` a complex normalized relative
to a complex `ω_S` on `S`.  Then every point of `X` has an affine open neighbourhood `U` on which
`ω_X` is `(U ⟶ S)^! ω_S`.

## Main results

* `DCAG.Duality.NormalizedOnOpens.exists_isAffine_restrict_iso_upperShriek`: this statement.

## References

* [Stacks Project, Tag 0AU0](https://stacks.math.columbia.edu/tag/0AU0)
-/

-- The locally small derived categories, which are not global instances.
attribute [local instance] AlgebraicGeometry.Scheme.Modules.hasDerivedCategory

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory

universe u

namespace DCAG.Duality

namespace NormalizedOnOpens

variable (c : ∀ {X Y : Scheme.{u}} (f : X ⟶ Y), IsShriekable f → CompactificationOf (Over.mk f))
  {X S : Scheme.{u}} {p : X ⟶ S} {hp : IsFiniteTypeOverNoetherian p}
  {ωS : quasiCoherentDerivedCategoryPlusOfModel S}

/-- Let `K` be normalized relative to `ω_S`.  Every point of `X` has an affine open neighbourhood
`U` with `K|_U ≅ (U ⟶ S)^! ω_S` in `D(𝒪_U)`, for a compactification of `U` over `S`.  See [Stacks,
Tag 0AU0]. -/
theorem exists_isAffine_restrict_iso_upperShriek
    (𝒦 : NormalizedOnOpens (UpperShriek.ofCompactifications c) hp ωS) (x : X) :
    haveI := hp.base_noetherian
    haveI := hp.locallyOfFiniteType
    ∃ (U : X.Opens) (_ : IsAffine U.toScheme) (_ : x ∈ U)
      (j : CompactificationOf (Over.mk (ftsHomToBase (U.ι ≫ p)).left)),
      Nonempty ((Scheme.Modules.restrictFunctor U.ι).mapDerivedCategory.obj 𝒦.complex.obj.obj ≅
        ((schemeShriek (ftsHomToBase (U.ι ≫ p)) j).obj ωS.obj).obj) := by
  have := hp.base_noetherian
  have := hp.locallyOfFiniteType
  obtain ⟨_, ⟨(U : X.Opens), hU, rfl⟩, hxU, -⟩ :=
    X.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ x) isOpen_univ
  have : IsAffine U.toScheme := hU
  have := hp.opens_noetherian U
  have hW : IsShriekable (U.ι ≫ p) :=
    { target_noetherian := hp.base_noetherian
      separatedFiniteType := ⟨⟨inferInstance, inferInstance⟩,
        quasiCompact_of_noetherianSpace_source _⟩ }
  exact ⟨U, hU, hxU, c (U.ι ≫ p) hW,
    ⟨(UpperShriek.shriekObjIsoDerivedRestrict c U.ι (hp.isShriekable_ι U) 𝒦.complex).symm ≪≫
      (ObjectProperty.ι _ ⋙ ObjectProperty.ι _).mapIso (𝒦.localIso U hW)⟩⟩

end NormalizedOnOpens

end DCAG.Duality

end
