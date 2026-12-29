/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/MoreMorphisms/RegularIdealSheaf/RegularFromRelativeQuasiRegular.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: names of modules.
-/
module

public import SchemeTheory.Divisors.Relative
public import SchemeTheory.MoreOnMorphisms.CohenMacaulaySlice.SlicingHypotheses
public import SchemeTheory.Divisors.Immersion

/-!
# Statement 063W from its relative quasi-regular half

`DCAG.AlgebraicGeometry.FlatSubschemeRelativelyQuasiRegular` asks, on a neighbourhood `U` of the
point, both that the
closed subscheme be a relative quasi-regular immersion over the base and that it be a regular
immersion. The second is a consequence of the first: over a base to which the ambient scheme is
flat and locally of finite presentation, Stacks tag 063U turns a relative quasi-regular immersion
into a regular immersion, and the restriction `U.ι ≫ f` of the structure morphism to an open is
again flat and locally of finite presentation.

## Main results

* `DCAG.AlgebraicGeometry.flatSubschemeRelativelyQuasiRegular_of_exists_isRelativeQuasiRegularImmersion`: a proof of
  the relative quasi-regular half of `DCAG.AlgebraicGeometry.FlatSubschemeRelativelyQuasiRegular`
  yields
  `DCAG.AlgebraicGeometry.FlatSubschemeRelativelyQuasiRegular` itself.

## References

* [Stacks Project, Lemma 31.22.8 (Tag 063W)](https://stacks.math.columbia.edu/tag/063W)
* [Stacks Project, Lemma 31.22.4 (Tag 063U)](https://stacks.math.columbia.edu/tag/063U)
-/

@[expose] public section

open CategoryTheory TopologicalSpace AlgebraicGeometry
open DCAG.AlgebraicGeometry.RegularIdealSheaf

namespace DCAG.AlgebraicGeometry

universe u

/-- **The regular half of `DCAG.AlgebraicGeometry.FlatSubschemeRelativelyQuasiRegular` follows from
its relative
quasi-regular half.** -/
theorem flatSubschemeRelativelyQuasiRegular_of_exists_isRelativeQuasiRegularImmersion
    (h : ∀ {X S : Scheme.{u}} (f : X ⟶ S), Flat f → LocallyOfFinitePresentation f →
      ∀ (T : X.IdealSheafData), LocallyOfFinitePresentation T.subschemeι →
        ∀ (x : X) (hx : x ∈ T.support),
          (∃ V : (f.fiber (f x)).Opens, f.asFiber x ∈ V ∧ IsQuasiRegularImmersion
            (((T.comap (f.fiberι (f x))).comap V.ι).subschemeι)) →
          ((T.subschemeι ≫ f).stalkMap (⟨x, hx⟩ : T.subscheme)).hom.Flat →
          ∃ U : X.Opens, x ∈ U ∧
            IsRelativeQuasiRegularImmersion (U.ι ≫ f) (T.comap U.ι).subschemeι) :
    FlatSubschemeRelativelyQuasiRegular.{u} := by
  intro X S f hf hfp T hT x hx hfib hflat
  obtain ⟨U, hxU, hrel⟩ := h f hf hfp T hT x hx hfib hflat
  exact ⟨U, hxU, hrel, isRegularImmersion_of_isRelativeQuasiRegularImmersion _ _ hrel⟩

end DCAG.AlgebraicGeometry

end
