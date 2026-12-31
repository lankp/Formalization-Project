/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/ChowLemma/ProperRefinedValuative.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library.
-/
module

public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.RefinedValuativeCriterion

/-!
# Properness by the refined valuative criterion

## Main results

* `AlgebraicGeometry.Space.isProper_of_refinedValuativeCriterion`: valuative squares whose generic
  point lies in a dense part of the source are enough to test properness.

## References

* [Stacks Project, Tag 089G](https://stacks.math.columbia.edu/tag/089G)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Space

/-- Let `f : X ⟶ Y` be quasi-compact, quasi-separated and locally of finite type, and `h : U ⟶ X`
quasi-compact with dense image on points. If every valuative square for `f` whose generic point
comes from `U` has a lift after an extension, and at most one lift, then `f` is proper. -/
theorem isProper_of_refinedValuativeCriterion
    (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    {U X Y : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    (hU : IsAlgebraicSpace B S hS U)
    (hX : IsAlgebraicSpace B S hS X)
    (hY : IsAlgebraicSpace B S hS Y)
    (h : U ⟶ X) (f : X ⟶ Y)
    (hf : IsQuasiCompact B S hS f)
    (hh : IsQuasiCompact B S hS h)
    (hqs : IsQuasiSeparated B S hS f)
    (hlft : IsLocallyOfFiniteType B S hS f)
    (hdense : letI : TopologicalSpace (AlgebraicGeometry.Space.points B S hS X) :=
        pointTopology B S hS X
      DenseRange (pointsMap B S hS U h))
    (hunique : ∀ (q : ValuativeSquare f)
      (g : yoneda.obj (siteObject B S hS q.field_mem
        (Spec.map (CommRingCat.ofHom (algebraMap q.R q.K)) ≫ q.base)) ⟶ U),
      g ≫ h = q.generic → Subsingleton q.Lift)
    (hexists : ∀ (q : ValuativeSquare f)
      (g : yoneda.obj (siteObject B S hS q.field_mem
        (Spec.map (CommRingCat.ofHom (algebraMap q.R q.K)) ≫ q.base)) ⟶ U),
      g ≫ h = q.generic →
        ∃ e : q.DominatingExtension, Nonempty e.square.Lift) :
    IsProper B S hS f :=
  ⟨isSeparated_of_refinedValuativeCriterion B S hS hU hX hY h f hh hqs hdense hunique hexists,
    ⟨hlft, hf⟩,
    universallyClosed_of_refinedValuativeCriterion B S hS hU hX hY h f hf hh hdense hunique
      hexists⟩

end AlgebraicGeometry.Space

end
