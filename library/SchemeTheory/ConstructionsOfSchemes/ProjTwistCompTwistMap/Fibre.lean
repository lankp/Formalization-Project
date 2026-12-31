/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/ProjTwistCompTwistMap/Fibre.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import SchemeTheory.ConstructionsOfSchemes.TwistBaseChange.General

/-!
# The maps on the fibres of the twists for a composite, on sections

Let `φ : 𝒜 →+*ᵍ ℬ` and `χ : ℬ →+*ᵍ 𝒞` be homomorphisms of graded rings. On the value of a section of
a twist at a point, the map on fibres of `χ.comp φ` is the map of `φ` followed by that of `χ`.

## Main results

* `fibreMap_apply_congr`: at equal points, the map on fibres has equal values on a section.
* `fibreMap_comp_apply`: the map on fibres of `χ.comp φ`, applied to the value of a section at `x`,
  is the map of `χ` applied to that of `φ` on the value at `x' = x`.

## References

* [Stacks Project, Tag 01MZ](https://stacks.math.columbia.edu/tag/01MZ)
* [Stacks Project, Tag 01MY](https://stacks.math.columbia.edu/tag/01MY)
-/

@[expose] public noncomputable section

open AlgebraicGeometry HomogeneousIdeal HomogeneousLocalization TopologicalSpace CategoryTheory
open Opposite
open AlgebraicGeometry.ProjectiveSpectrum.Proj
open DCAG.AlgebraicGeometry.ProjShared DCAG.AlgebraicGeometry.ProjTwistChain
open DCAG.AlgebraicGeometry.ProjTwistCompare
open DCAG.AlgebraicGeometry.TwistBaseChange

namespace DCAG.AlgebraicGeometry.ProjTwistCompTwistMap

attribute [local instance] ProjectiveSpectrum.isPrime
attribute [local instance_reducible] ProjectiveSpectrum.top

universe u w w' w''

variable {A B C : Type u} {σ : Type w} {τ : Type w'} {υ : Type w''}
  [CommRing A] [CommRing B] [CommRing C]
  [SetLike σ A] [AddSubgroupClass σ A] [SetLike τ B] [AddSubgroupClass τ B]
  [SetLike υ C] [AddSubgroupClass υ C]
  (𝒜 : ℕ → σ) (ℬ : ℕ → τ) (𝒞 : ℕ → υ) [GradedRing 𝒜] [GradedRing ℬ] [GradedRing 𝒞]

/-- At equal points `x` and `x'`, the homomorphism of homogeneous fractions carries the value of a
section at `x` and its value at `x'` to the same element. -/
theorem fibreMap_apply_congr (ξ : 𝒜 →+*ᵍ ℬ) (n : ℤ)
    {T : (AlgebraicGeometry.Proj 𝒜).Opens} (a : (twistingSheaf 𝒜 n).val.obj (op T))
    (x x' : ProjectiveSpectrum 𝒜) (hx : x ∈ T) (hx' : x' ∈ T) (h : x = x')
    (y : ProjectiveSpectrum ℬ)
    (e : x.asHomogeneousIdeal = y.asHomogeneousIdeal.comap ξ)
    (e' : x'.asHomogeneousIdeal = y.asHomogeneousIdeal.comap ξ) :
    fibreMap 𝒜 ℬ ξ x y e (a.1 ⟨x, hx⟩) = fibreMap 𝒜 ℬ ξ x' y e' (a.1 ⟨x', hx'⟩) := by
  subst h
  rfl

/-- The map on fibres of `χ.comp φ`, applied to the value of a section at `x`, is the map of `χ`
applied to that of `φ` on the value at `x' = x`. -/
theorem fibreMap_comp_apply (φ : 𝒜 →+*ᵍ ℬ) (χ : ℬ →+*ᵍ 𝒞) (n : ℤ)
    (x x' : ProjectiveSpectrum 𝒜) (y : ProjectiveSpectrum ℬ) (z : ProjectiveSpectrum 𝒞)
    (hxx' : x = x')
    (hxy : x.asHomogeneousIdeal = y.asHomogeneousIdeal.comap φ)
    (hxy' : x'.asHomogeneousIdeal = y.asHomogeneousIdeal.comap φ)
    (hyz : y.asHomogeneousIdeal = z.asHomogeneousIdeal.comap χ)
    (hxz : x.asHomogeneousIdeal = z.asHomogeneousIdeal.comap (χ.comp φ))
    {T : (AlgebraicGeometry.Proj 𝒜).Opens}
    (a : (twistingSheaf 𝒜 n).val.obj (op T)) (hx : x ∈ T) (hx' : x' ∈ T) :
    fibreMap 𝒜 𝒞 (χ.comp φ) x z hxz (a.1 ⟨x, hx⟩)
      = fibreMap ℬ 𝒞 χ y z hyz (fibreMap 𝒜 ℬ φ x' y hxy' (a.1 ⟨x', hx'⟩)) := by
  refine Eq.trans (DFunLike.congr_fun
    (fibreMap_comp 𝒜 ℬ 𝒞 φ χ x y z hxy hyz hxz) (a.1 ⟨x, hx⟩)) ?_
  exact congrArg (fibreMap ℬ 𝒞 χ y z hyz)
    (fibreMap_apply_congr 𝒜 ℬ φ n a x x' hx hx' hxx' y hxy hxy')

end DCAG.AlgebraicGeometry.ProjTwistCompTwistMap

end
