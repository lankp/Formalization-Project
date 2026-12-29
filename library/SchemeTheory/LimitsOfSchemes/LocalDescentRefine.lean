/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/ModuleLimits/LocalDescentRefine.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import SchemeTheory.LimitsOfSchemes.LocalDescentGlue
public import SchemeTheory.LimitsOfSchemes.CanonicalDescent
public import SchemeTheory.LimitsOfSchemes.EventualLimitProperties.Basic
public import SchemeTheory.LimitsOfSchemes.EventualMapEq
public import SchemeTheory.LimitsOfSchemes.AffineFaithful
public import SchemeTheory.LimitsOfSchemes.Descend
public import Mathlib.CategoryTheory.Presentable.Directed
public import SchemeTheory.LimitsOfSchemes.IndexHomUniverse
public import Mathlib.CategoryTheory.Filtered.Final

/-!
# Descent of morphisms of finitely presented modules along a cofiltered limit of schemes

Let `D : I ⥤ Scheme` be a cofiltered diagram with affine transition morphisms and limit cone `c`,
and let `F`, `G` be sheaves of modules of finite presentation on a quasi-compact quasi-separated
stage `D.obj i`. A morphism between the pullbacks of `F` and `G` to the limit is, at some later
stage, the base change of a morphism there. It follows that, given that filtered colimits of
quasi-coherent modules of finite presentation behave as in
`DCAG.AlgebraicGeometry.ModuleLimits.QcohFilteredColimitFinitePresentation`, every module of
finite presentation on the limit comes from a stage.

## Main results

* `DCAG.AlgebraicGeometry.ModuleLimits.exists_finite_affineOpen_cover`: a quasi-compact scheme
  has a finite cover by affine opens, indexed by a type in the scheme's own universe.

## References

* [Stacks Project, Tag 01ZR](https://stacks.math.columbia.edu/tag/01ZR)
* [Stacks Project, Tag 01PJ](https://stacks.math.columbia.edu/tag/01PJ)
-/
@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace Opposite

universe v u

namespace DCAG.AlgebraicGeometry.ModuleLimits

/-- A quasi-compact scheme is covered by finitely many affine opens, indexed by a type in the
scheme's own universe. -/
theorem exists_finite_affineOpen_cover (X : Scheme.{u}) [CompactSpace X] :
    ∃ (ι : Type u) (_ : Finite ι) (V : ι → X.Opens),
      (∀ a, IsAffineOpen (V a)) ∧ ∀ x : X, ∃ a, x ∈ V a := by
  obtain ⟨s, hs, hu⟩ :=
    AlgebraicGeometry.isCompact_and_isOpen_iff_finite_and_eq_biUnion_affineOpens
      (X := X) (U := (Set.univ : Set X)) |>.mp ⟨isCompact_univ, isOpen_univ⟩
  refine ⟨{U : X.affineOpens // U ∈ s}, hs.to_subtype, fun a ↦ a.1.1, fun a ↦ a.1.2,
    fun x ↦ ?_⟩
  obtain ⟨U, hU, hxU⟩ := Set.mem_iUnion₂.mp (hu ▸ Set.mem_univ x)
  exact ⟨⟨U, hU⟩, hxU⟩

end DCAG.AlgebraicGeometry.ModuleLimits

end
