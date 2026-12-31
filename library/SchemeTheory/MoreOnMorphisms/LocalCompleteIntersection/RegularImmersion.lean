/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/MoreMorphisms/LocalCompleteIntersection/RegularImmersion.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import SchemeTheory.Divisors.QuasiRegular
public import SchemeTheory.Divisors.Independence
public import SchemeTheory.MoreOnMorphisms.LocalCompleteIntersection.Defs

/-!
# Regular immersions are local complete intersection morphisms

A Koszul-regular immersion, and hence a regular immersion, is a local complete intersection morphism
(Tag 069L).

## Main results

* `AlgebraicGeometry.isLocalCompleteIntersectionMorphism_of_isKoszulRegularImmersion`

## References

* [Stacks Project, Lemma 37.62.9 (Tag 069L)](https://stacks.math.columbia.edu/tag/069L)
* [Stacks Project, Definition 37.62.2 (Tag 069F)](https://stacks.math.columbia.edu/tag/069F)
* [Stacks Project, Definition 31.22.1 (Tag 063J)](https://stacks.math.columbia.edu/tag/063J)
* [Stacks Project, Lemma 31.22.2 (Tag 063K)](https://stacks.math.columbia.edu/tag/063K)
-/

@[expose] public section

open CategoryTheory DCAG.AlgebraicGeometry.RegularIdealSheaf

universe u

namespace AlgebraicGeometry

/-- A Koszul-regular immersion of schemes is a local complete intersection morphism. -/
@[stacks 069L, sga "5 III 6.8" "Direction"]
theorem isLocalCompleteIntersectionMorphism_of_isKoszulRegularImmersion {X S : Scheme.{u}}
    (i : X ⟶ S) [IsImmersion i] (hi : IsKoszulRegularImmersion i) :
    IsLocalCompleteIntersectionMorphism i := by
  intro x
  refine ⟨?_, ?_⟩
  · obtain ⟨_, ⟨U, hU, rfl⟩, hxU, -⟩ :=
      S.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ (i.base x)) isOpen_univ
    obtain ⟨_, ⟨V, hV, rfl⟩, hxV, hVU⟩ :=
      X.isBasis_affineOpens.exists_subset_of_mem_open hxU (i ⁻¹ᵁ U).2
    exact ⟨⟨U, hU⟩, ⟨V, hV⟩, hxV, hVU, i.finiteType_appLE hU hV hVU⟩
  refine ⟨i ⁻¹ᵁ ⊤, by simp, _, i.resLE ⊤ (i ⁻¹ᵁ ⊤) le_rfl, (⊤ : S.Opens).ι, by infer_instance,
    ?_, ?_, ?_⟩
  · exact isKoszulRegularImmersion_resLE i hi ⊤
  · infer_instance
  · exact (Scheme.Hom.resLE_comp_ι i le_rfl).symm

end AlgebraicGeometry
