/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Divisors/EffectiveCartier/SumPullback.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import SchemeTheory.PropertiesOfSchemes.InvertibleClasses.Basic
public import Preliminaries.Topology.Dimension.CatenaryOfDimensionFunction
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.QuasicoherentClosure
public import SchemeTheory.Divisors.DivisorFlatPullback.Basic

/-!
# The inverse image of a product of ideal sheaves

Let `f : X ⟶ Y` be a morphism of schemes and `I`, `J` quasi-coherent ideal sheaves on `Y`. The
inverse image of `I · J` is the product of the inverse images. For effective Cartier divisors this
is `f^*(D₁ + D₂) = f^*D₁ + f^*D₂` ([Stacks, Tag 01WW]).

## Main results

* `AlgebraicGeometry.comap_mul`

## References

* [Stacks Project, Tag 01WW](https://stacks.math.columbia.edu/tag/01WW)
-/

@[expose] public section

open CategoryTheory DCAG.Divisors

universe u

namespace AlgebraicGeometry

/-- For a morphism of schemes `f : X ⟶ Y` and quasi-coherent ideal sheaves `I`, `J` on `Y`, the
inverse image of `I * J` is the product of the inverse images. -/
@[stacks 01WW "pullback of the sum"]
theorem comap_mul {X Y : Scheme.{u}} (f : X ⟶ Y) (I J : Y.IdealSheafData) :
    (I * J).comap f = I.comap f * J.comap f := by
  refine Scheme.IdealSheafData.ext_of_iSup_eq_top
    (ι := Σ U : Y.affineOpens, {V : X.affineOpens // (V : X.Opens) ≤ f ⁻¹ᵁ (U : Y.Opens)})
    (fun i ↦ i.2.1) (top_le_iff.mp fun x _ ↦ ?_) ?_
  · obtain ⟨-, ⟨U, hU, rfl⟩, hxU, -⟩ :=
      Y.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ (f.base x)) isOpen_univ
    obtain ⟨-, ⟨V, hV, rfl⟩, hxV, hVU⟩ :=
      X.isBasis_affineOpens.exists_subset_of_mem_open (show x ∈ f ⁻¹ᵁ U from hxU) (f ⁻¹ᵁ U).isOpen
    exact TopologicalSpace.Opens.mem_iSup.mpr ⟨⟨⟨U, hU⟩, ⟨V, hV⟩, hVU⟩, hxV⟩
  · rintro ⟨U, V, hVU⟩
    exact (DCAG.IdealSheaf.ideal_comap_appLE (I * J) f U V hVU).trans ((Ideal.map_mul _ _ _).trans
      (congrArg₂ (· * ·) (DCAG.IdealSheaf.ideal_comap_appLE I f U V hVU)
        (DCAG.IdealSheaf.ideal_comap_appLE J f U V hVU)).symm)

end AlgebraicGeometry

end
