/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/Cohomology/ModulesOnACategory/BrownRepresentabilityFromSizeBound.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.CategoryTheory.ObjectProperty.ShiftAdditive
public import Mathlib.CategoryTheory.Triangulated.Opposite.Pretriangulated
public import Mathlib.CategoryTheory.Triangulated.Subcategory
public import Mathlib.CategoryTheory.Triangulated.Yoneda
public import Preliminaries.DerivedCategories.WeakBrownRepresentability
public import Preliminaries.CohomologyOnSites.ModulesOnACategory.CartesianObjectsLocalizing
public import Preliminaries.CohomologyOnSites.ModulesOnACategory.DerivedObjectSizeSmall
import Preliminaries.Tags.StacksAttribute

/-!
# Brown representability for cartesian objects from a cardinal bound

Let `C` be a category, regarded as a site with the chaotic topology, let `O` be a presheaf of
rings on `C` and let `bc` be derived base-change data for `O`. Stacks 0GZ0(2) says that a
contravariant cohomological functor on `QC(O)` which sends direct sums to products is
representable, and the source deduces it from Stacks 0GYZ together with weak Brown
representability (Stacks 0GYG).

Stacks 0GYZ produces a *cardinal* `κ` with two properties, while Stacks 0GYG consumes an
*indexed family* of objects.
  `exists_small_qc_family_of_derivedObjectSize_le` bridges
the two: the cartesian objects of size at most `κ` are, up to isomorphism, the members of a
family indexed by a type in the module universe. That is the content of
`DCAG.Ch21.Sec43.DerivedObjectSizeSmall`, specialized to `QC(O)` using the strict
fullness of `QC(O)` (Stacks 0GYW).

`exists_iso_preadditiveYoneda_of_isHomological_of_sizeBound` is the resulting form of
Stacks 0GZ0(2): it takes exactly the two conclusions of Stacks 0GYZ as hypotheses and produces
the representing object. Combined with a proof of Stacks 0GYZ it gives the unconditional
statement.

## Main results

* `exists_small_qc_family_of_derivedObjectSize_le`: the cartesian objects of size at
  most `κ` form, up to isomorphism, a family indexed by a type in the module universe.

## Implementation notes

The two hypotheses are stated as the source states the two conclusions of Stacks 0GYZ: a
nonzero cartesian object receives a nonzero map from one of size at most `κ`, and a map from an
object of size at most `κ` into a countable direct sum factors through a direct sum of objects
of size at most `κ` mapping to the summands. The factorization is phrased with `Limits.Sigma.map`
on the canonical coproducts, which is the shape `Stacks 0GYG` consumes; a formulation over an
arbitrary coproduct cocone implies this one by instantiating the cocone at the canonical
coproduct.

The size of a cartesian object means the size of the underlying object of `D(O)`, which is what
`DCAG.ModulesOnACategory.QuasiCoherentEquivalence.derivedObjectSize` measures; `QC(O)` is a full
  subcategory, so no separate notion is
needed. Vanishing may equally be read in `QC(O)` or in `D(O)`:
`DCAG.ModulesOnACategory.QuasiCoherentEquivalence.isZero_qc_iff_isZero_obj` identifies the two,
  because the inclusion is fully
faithful and preserves zero morphisms.

The statement is given for an arbitrary `bc :
  DCAG.ModulesOnACategory.QuasiCoherentEquivalence.BaseChangeData O`, which generalizes
the source: specializing `bc` to the derived extension of scalars along the restriction maps of
`O` recovers the assertion of the source verbatim.

## References

* [Stacks Project, Tag 0GZ0](https://stacks.math.columbia.edu/tag/0GZ0)
* [Stacks Project, Tag 0GYZ](https://stacks.math.columbia.edu/tag/0GYZ)
* [Stacks Project, Tag 0GYG](https://stacks.math.columbia.edu/tag/0GYG)
* [Stacks Project, Tag 0GYW](https://stacks.math.columbia.edu/tag/0GYW)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits
open CategoryTheory.Pretriangulated.Opposite

namespace DCAG.ModulesOnACategory.QuasiCoherentEquivalence

universe w u v r

variable {C : Type u} [Category.{v} C] {O : Cᵒᵖ ⥤ RingCat.{r}}

/-- A cartesian object is zero exactly when the underlying object of `D(O)` is zero: the
inclusion of a full subcategory is faithful and preserves zero morphisms, so it detects and
preserves the identity being zero. -/
lemma isZero_qc_iff_isZero_obj (bc : BaseChangeData.{w} O) (X : QC.{w} bc) :
    IsZero X ↔ IsZero X.obj := by
  rw [IsZero.iff_id_eq_zero, IsZero.iff_id_eq_zero]
  refine ⟨fun h => by simpa using congrArg (ObjectProperty.ι (fun K => IsQC.{w} bc K)).map h,
    fun h => (ObjectProperty.ι (fun K => IsQC.{w} bc K)).map_injective (by simpa using h)⟩

/-- **The cartesian objects of bounded size form a small family up to isomorphism.** The objects
of `D(O)` of size at most `κ` do, by
`DCAG.ModulesOnACategory.QuasiCoherentEquivalence.exists_small_family_of_derivedObjectSize_le`;
  keeping those that are cartesian keeps
the index type in the module universe, and every cartesian object of size at most `κ` is
isomorphic to one of them because `QC(O)` is strictly full (Stacks 0GYW). -/
theorem exists_small_qc_family_of_derivedObjectSize_le (bc : BaseChangeData.{w} O)
    (κ : Cardinal.{max u v r w}) :
    ∃ (ι : Type (max u v r w)) (E : ι → QC.{w} bc),
      (∀ i, derivedObjectSize.{w} O (E i).obj ≤ κ) ∧
        ∀ K : QC.{w} bc, derivedObjectSize.{w} O K.obj ≤ κ → ∃ i, Nonempty (E i ≅ K) := by
  obtain ⟨ι₀, E₀, hsize₀, hcov₀⟩ := exists_small_family_of_derivedObjectSize_le.{w} O κ
  refine ⟨{i : ι₀ // IsQC.{w} bc (E₀ i)}, fun i => ⟨E₀ i.1, i.2⟩, fun i => hsize₀ i.1, ?_⟩
  intro K hK
  obtain ⟨i, hi⟩ := hcov₀ K.obj hK
  exact ⟨⟨i, ObjectProperty.prop_of_iso (fun L => IsQC.{w} bc L) hi.some.symm K.property⟩,
    ⟨ObjectProperty.isoMk (fun L => IsQC.{w} bc L) hi.some⟩⟩

end DCAG.ModulesOnACategory.QuasiCoherentEquivalence

end
