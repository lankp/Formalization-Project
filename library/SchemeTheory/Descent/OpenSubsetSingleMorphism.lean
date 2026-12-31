/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Descent/OpenSubsetSingleMorphism.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.Flat

/-!
# Descent of opens along a surjective flat quasi-compact morphism

Let $f : T' \to T$ be a surjective flat quasi-compact morphism of schemes. An open of $T'$ whose two
preimages in $T' \times_T T'$ agree is the preimage of a unique open of $T$.

## Main results

* `AlgebraicGeometry.existsUnique_isOpen_preimage_eq_of_flat_of_quasiCompact_of_surjective`: the
  statement for open subsets.
* `AlgebraicGeometry.existsUnique_opens_preimage_eq_of_flat_of_quasiCompact_of_surjective`: the
  statement for `Scheme.Opens`.

## References

* [Stacks Project, Tag 03N0](https://stacks.math.columbia.edu/tag/03N0)
* [Stacks Project, Tag 02JY](https://stacks.math.columbia.edu/tag/02JY)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits TopologicalSpace

universe u

namespace AlgebraicGeometry

variable {T' T : Scheme.{u}} (f : T' ⟶ T) [Surjective f] [Flat f] [QuasiCompact f]

omit [Surjective f] [Flat f] [QuasiCompact f] in
/-- A subset of `T'` whose two preimages in `T' ×[T] T'` agree is the preimage of its image. -/
theorem preimage_image_eq_of_preimage_fst_eq_preimage_snd {W' : Set T'}
    (hcompat : (pullback.fst f f).base ⁻¹' W' = (pullback.snd f f).base ⁻¹' W') :
    f.base ⁻¹' (f.base '' W') = W' := by
  refine Set.Subset.antisymm ?_ (Set.subset_preimage_image _ _)
  rintro x ⟨y, hy, hfy⟩
  obtain ⟨z, hz₁, hz₂⟩ :=
    Scheme.Pullback.exists_preimage_pullback (f := f) (g := f) y x hfy
  have hzmem : z ∈ (pullback.fst f f).base ⁻¹' W' := by
    change (pullback.fst f f).base z ∈ W'
    rw [hz₁]
    exact hy
  rw [hcompat] at hzmem
  change (pullback.snd f f).base z ∈ W' at hzmem
  rwa [hz₂] at hzmem

/-- Let `f : T' ⟶ T` be surjective, flat and quasi-compact. An open subset of `T'` whose two
preimages in `T' ×[T] T'` agree is the preimage of a unique open subset of `T`. -/
@[stacks 03N0 "covering by a single surjective flat quasi-compact morphism"]
theorem existsUnique_isOpen_preimage_eq_of_flat_of_quasiCompact_of_surjective {W' : Set T'}
    (hW' : IsOpen W')
    (hcompat : (pullback.fst f f).base ⁻¹' W' = (pullback.snd f f).base ⁻¹' W') :
    ∃! W : Set T, IsOpen W ∧ f.base ⁻¹' W = W' := by
  have hpre : f.base ⁻¹' (f.base '' W') = W' :=
    preimage_image_eq_of_preimage_fst_eq_preimage_snd f hcompat
  refine ⟨f.base '' W', ⟨?_, hpre⟩, ?_⟩
  · have hq := Flat.isQuotientMap_of_surjective f
    refine hq.isCoinducing.isOpen_preimage.mp ?_
    rw [hpre]
    exact hW'
  · rintro W ⟨-, hWpre⟩
    rw [← hWpre, Set.image_preimage_eq _ f.surjective]

/-- Let `f : T' ⟶ T` be surjective, flat and quasi-compact. An open subscheme of `T'` whose two
preimages in `T' ×[T] T'` agree is the preimage of a unique open subscheme of `T`. -/
@[stacks 03N0 "covering by a single surjective flat quasi-compact morphism, as open subschemes"]
theorem existsUnique_opens_preimage_eq_of_flat_of_quasiCompact_of_surjective (W' : T'.Opens)
    (hcompat : (pullback.fst f f).base ⁻¹' (W' : Set T') =
      (pullback.snd f f).base ⁻¹' (W' : Set T')) :
    ∃! W : T.Opens, f ⁻¹ᵁ W = W' := by
  obtain ⟨W, ⟨hWo, hWpre⟩, hWuniq⟩ :=
    existsUnique_isOpen_preimage_eq_of_flat_of_quasiCompact_of_surjective f W'.2 hcompat
  refine ⟨⟨W, hWo⟩, TopologicalSpace.Opens.ext hWpre, ?_⟩
  intro V hV
  refine TopologicalSpace.Opens.ext (hWuniq (V : Set T) ⟨V.2, ?_⟩)
  exact congrArg (fun U : T'.Opens ↦ (U : Set T')) hV

end AlgebraicGeometry
