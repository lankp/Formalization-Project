/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/NagataCompactification/Basic.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library.
-/
module

public import SchemeTheory.LimitsOfSchemes.Descent.Finiteness.ClosedImmersionLimit
public import SchemeTheory.LimitsOfSchemes.FiniteTypeLimitFinitePresentation.Basic
public import SchemeTheory.LimitsOfSchemes.OverPullback
public import SchemeTheory.MoreOnFlatness.NagataCompactification.NoetherianCase
public import SchemeTheory.MoreOnFlatness.SubschemeLimitQcqs

/-!
# Nagata compactification

## Main results

* `AlgebraicGeometry.hasCompactification_of_compactSpace_quasiSeparatedSpace`: a separated morphism
  of finite type to a quasi-compact and quasi-separated scheme has a compactification.

## References

* [Stacks Project, Tag 01ZA](https://stacks.math.columbia.edu/tag/01ZA)
* [Stacks Project, Tag 01ZJ](https://stacks.math.columbia.edu/tag/01ZJ)
* [Stacks Project, Tag 01ZM](https://stacks.math.columbia.edu/tag/01ZM)
* [Stacks Project, Tag 01ZQ](https://stacks.math.columbia.edu/tag/01ZQ)
* [Stacks Project, Tag 0F41](https://stacks.math.columbia.edu/tag/0F41)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry

/-- A separated morphism of finite presentation to a quasi-compact and quasi-separated scheme is a
base change of a separated morphism of finite type to a Noetherian scheme. -/
private theorem exists_isPullback_isNoetherian {X S : Scheme.{u}} (f : X ⟶ S)
    [CompactSpace S] [QuasiSeparatedSpace S] [IsSeparated f] (hf : FinitePresentation f) :
    ∃ (S₀ X₀ : Scheme.{u}) (f₀ : X₀ ⟶ S₀) (g : S ⟶ S₀) (p : X ⟶ X₀), IsNoetherian S₀ ∧
      IsSeparated f₀ ∧ LocallyOfFiniteType f₀ ∧ QuasiCompact f₀ ∧ IsPullback p f f₀ g := by
  obtain ⟨I, _, _, _, D, c, hD, hft, hqc, ⟨hc⟩, rfl⟩ := exists_isLimit_finiteType S
  have {i j : Iᵒᵖ} (v : i ⟶ j) : IsAffineHom (D.map v) := hD v
  have (i : Iᵒᵖ) : IsNoetherian (D.obj i) :=
    have := hft i
    have := hqc i
    isNoetherian_of_locallyOfFiniteType_terminal_from _
  obtain ⟨i, Y, p, g, hp, hpb⟩ :=
    AlgebraicGeometry.LimitFPObjectDescent.exists_isPullback_of_finitePresentation D c hc f hf
  have : LocallyOfFinitePresentation p := hp.1
  have : QuasiCompact p := hp.2.1
  have : IsNoetherian Y := isNoetherian_of_locallyOfFiniteType p
  have hs : IsSeparated (pullback.snd p (c.π.app i)) := by
    rw [← hpb.isoPullback.inv_comp_eq.mpr hpb.isoPullback_hom_snd.symm]
    infer_instance
  let q : Over.mk p ⟶ Over.mk (𝟙 (D.obj i)) := Over.homMk p (by simp)
  have : IsSeparated ((Over.pullback (c.π.app i)).map q).left :=
    (isSeparated_overPullback_map_left_iff _ p q).mpr hs
  have : IsNoetherian (Over.mk p).left := inferInstanceAs (IsNoetherian Y)
  have : IsNoetherian (Over.mk (𝟙 (D.obj i))).left := inferInstanceAs (IsNoetherian (D.obj i))
  obtain ⟨j, w, hw⟩ :=
    exists_isSeparated_baseChange_of_isLimit D c i (Over.mk p) (Over.mk (𝟙 (D.obj i))) q hc
  rw [← c.w w] at hpb
  exact ⟨D.obj j, _, pullback.snd p (D.map w), c.π.app j, _, inferInstance,
    (isSeparated_overPullback_map_left_iff _ p q).mp hw, inferInstance, inferInstance,
    IsPullback.of_right' hpb (IsPullback.of_hasPullback p (D.map w))⟩

/-- A separated morphism of finite presentation to a quasi-compact and quasi-separated scheme has a
compactification.  See also [SGA, 7 XIII 2.1.6]. -/
@[sga "4 XVII 3.2.2" "(ii)"]
theorem hasCompactification_of_finitePresentation {X S : Scheme.{u}} (f : X ⟶ S)
    [CompactSpace S] [QuasiSeparatedSpace S] [IsSeparated f] (hf : FinitePresentation f) :
    HasCompactification f := by
  obtain ⟨S₀, X₀, f₀, g, p, _, _, _, _, h⟩ := exists_isPullback_isNoetherian f hf
  exact HasCompactification.of_isPullback h (hasCompactification_of_isNoetherian f₀)

/-- Let `S` be a quasi-compact and quasi-separated scheme and `f : X ⟶ S` separated and of finite
type.  Then `X` has a compactification over `S`.  See also [SGA, 4 XVII 3.2.2], [SGA, 4 XVII 3.2.3],
[SGA, 4½ Th_finitude 2.8], [SGA, 7 XIII 2.1.6]. -/
@[stacks 0F41]
theorem hasCompactification_of_compactSpace_quasiSeparatedSpace {X S : Scheme.{u}} (f : X ⟶ S)
    [CompactSpace S] [QuasiSeparatedSpace S] [IsSeparated f] [LocallyOfFiniteType f]
    [QuasiCompact f] : HasCompactification f := by
  obtain ⟨Y, g, i, _, hg, _, rfl⟩ :=
    exists_isClosedImmersion_into_isSeparated_finitePresentation f
  have : QuasiCompact g := hg.2.1
  exact HasCompactification.of_isClosedImmersion i (hasCompactification_of_finitePresentation g hg)

end AlgebraicGeometry
