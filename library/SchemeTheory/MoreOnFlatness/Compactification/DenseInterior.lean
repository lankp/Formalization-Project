/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Flatness/Compactification/DenseInterior.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.CategoryTheory.Limits.Final
public import SchemeTheory.MoreOnFlatness.Flattening.Compactifications
public import SchemeTheory.MorphismsOfSchemes.Closure.ImmersionImage
public import SchemeTheory.MorphismsOfSchemes.Closure.SchemeTheoreticallyDense
public import Preliminaries.Tags.StacksAttribute

/-!
# Compactifications with dense interior

Let `S` be a quasi-compact and quasi-separated scheme and let `X` be a scheme over `S` which is
compactifiable over `S`. Among the compactifications of `X` over `S` are those whose interior is
dense and scheme-theoretically dense in the ambient proper scheme. There are enough of them: the
scheme-theoretic closure of the interior inside any compactification is again a compactification,
with the same interior, now dense; and a compactification whose interior is scheme-theoretically
dense admits *at most one* morphism to any other compactification, because two such morphisms
agree on the interior and the target is separated over the base. Those two facts give both the
cofilteredness of the category of compactifications and the initiality of the dense ones.

## Main definitions

* `AlgebraicGeometry.HasDenseInterior` is the property of a compactification that its interior is
  dense and scheme-theoretically dense in the ambient scheme.
* `AlgebraicGeometry.CategoryOfCompactifications.interiorClosure` is the scheme-theoretic closure
  of the interior inside a compactification, with
  `...interiorClosureHom` the morphism to the given compactification.
* `AlgebraicGeometry.CategoryOfCompactifications.commonRefinement` is the scheme-theoretic
  closure of the interior inside the fibre product of two compactifications over the base, with
  `...commonRefinementFst` and `...commonRefinementSnd` its two projections.

## Main results

* `AlgebraicGeometry.CategoryOfCompactifications.hom_ext_of_hasDenseInterior`: a compactification
  with scheme-theoretically dense interior admits at most one morphism to a given
  compactification.

Part (c) is `AlgebraicGeometry.preimage_range_immersion_eq` of
`library/SchemeTheory/MoreOnFlatness/Flattening/Compactifications.lean`.

## Implementation notes

The notion of an initial functor in the sense of Categories, Definition 4.17.3
([Stacks, Tag 09WP]) is `CategoryTheory.Functor.Initial`, which carries that tag in
`StacksCore/CategoryTheory/FinalFunctors.lean`; "the full subcategory is initial" is initiality of
its inclusion functor `CategoryTheory.ObjectProperty.ι`. Cofilteredness in the sense of
Categories, Definition 4.21.1 ([Stacks, Tag 04AZ]) is `CategoryTheory.IsCofiltered`, compared
with the source's formulation in `StacksFrontier/CategoryTheory/Filtered/Cofiltered.lean`.

That a morphism into the fibre product is an immersion is `AlgebraicGeometry.IsImmersion.of_comp`
applied to the first projection; no separatedness is needed, so the graph construction of the
source's proof is not required. Quasi-compactness of the morphisms whose scheme-theoretic image
is taken comes from `AlgebraicGeometry.quasiCompact_of_compactSpace`: the interior is a compact
space because some compactification of it is quasi-compact over a proper scheme over a compact
base, and the fibre product is quasi-separated because it is proper over the quasi-separated
base.

`initial_of_exists_hom_of_exists_refinement` is the dual of
`CategoryTheory.Functor.final_of_exists_hom_of_exists_refinement` of
`StacksFrontier/CategoryTheory/Limits/FinalFromRefinement.lean`. It is kept `private` here rather
than added next to its sibling, which is outside the scope of this change; it should be moved
there when that file is next touched.

## References

* [Stacks Project, Tag 0ATU](https://stacks.math.columbia.edu/tag/0ATU)
* [Stacks Project, Tag 01RG](https://stacks.math.columbia.edu/tag/01RG)
* [Stacks Project, Tag 01RH](https://stacks.math.columbia.edu/tag/01RH)
* [Stacks Project, Tag 04AZ](https://stacks.math.columbia.edu/tag/04AZ)
* [Stacks Project, Tag 09WP](https://stacks.math.columbia.edu/tag/09WP)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe v₁ v₂ u₁ u₂ u

namespace AlgebraicGeometry

/-- A compactification *has dense interior* when its interior is both topologically dense and
scheme-theoretically dense in the ambient scheme. -/
def HasDenseInterior {S : Scheme.{u}} (X : Over S) : ObjectProperty (CompactificationOf X) :=
  fun j =>
    IsDominant j.immersion ∧ Scheme.Opens.IsSchemeTheoreticallyDense j.immersion.opensRange

namespace CategoryOfCompactifications

variable (D : CategoryOfCompactifications.{u})

/-- The interior of a compactifiable scheme over a quasi-compact base is a compact space. -/
instance compactSpace_interior : CompactSpace D.X.left := by
  obtain ⟨j, hj⟩ := D.exists_quasiCompact_compactification
  let := hj
  let : CompactSpace j.space := QuasiCompact.compactSpace_of_compactSpace j.toBase
  exact QuasiCompact.compactSpace_of_compactSpace j.immersion

/-- The ambient scheme of a compactification is quasi-separated. -/
instance quasiSeparatedSpace_ambient (j : D.category) : QuasiSeparatedSpace j.space :=
  quasiSeparatedSpace_of_quasiSeparated j.toBase

/-- The scheme-theoretic closure of the interior inside a compactification: the interior is an
open subscheme of it, now dense, and it is again proper over the base. -/
def interiorClosure (j : D.category) : D.category :=
  ⟨StructuredArrow.mk (Y := Over.mk (j.immersion.imageι ≫ j.toBase))
      (Over.homMk j.immersion.toImage (by
        change j.immersion.toImage ≫ j.immersion.imageι ≫ j.toBase = D.X.hom
        rw [← Category.assoc, Scheme.Hom.toImage_imageι]
        simp [CompactificationOf.immersion, CompactificationOf.toBase])),
    ⟨isOpenImmersion_toImage j.immersion (Or.inl inferInstance),
      show IsProper (j.immersion.imageι ≫ j.toBase) from inferInstance⟩⟩

/-- The canonical morphism from the scheme-theoretic closure of the interior to the given
compactification. -/
def interiorClosureHom (j : D.category) : interiorClosure D j ⟶ j :=
  ObjectProperty.homMk (StructuredArrow.homMk (Over.homMk j.immersion.imageι rfl) (by
    apply Over.OverMorphism.ext
    simp only [Functor.id_obj, Functor.id_map, Over.comp_left, Over.homMk_left, interiorClosure,
      StructuredArrow.mk_hom_eq_self]
    exact j.immersion.toImage_imageι))

/-! ### The common refinement of two compactifications -/

section CommonRefinement

variable (j k : D.category)

/-- The fibre product of the ambient schemes of two compactifications is quasi-separated. -/
instance quasiSeparatedSpace_pullback_ambient :
    QuasiSeparatedSpace (pullback j.toBase k.toBase : Scheme.{u}) :=
  quasiSeparatedSpace_of_quasiSeparated (pullback.fst j.toBase k.toBase ≫ j.toBase)

/-- The morphism from the interior into the fibre product of two compactifications of it. -/
def commonRefinementMap : D.X.left ⟶ (pullback j.toBase k.toBase : Scheme.{u}) :=
  pullback.lift j.immersion k.immersion
    (by simp [CompactificationOf.immersion, CompactificationOf.toBase])

/-- The first projection recovers the first open immersion. -/
lemma commonRefinementMap_fst :
    commonRefinementMap D j k ≫ pullback.fst j.toBase k.toBase = j.immersion :=
  pullback.lift_fst _ _ _

/-- The second projection recovers the second open immersion. -/
lemma commonRefinementMap_snd :
    commonRefinementMap D j k ≫ pullback.snd j.toBase k.toBase = k.immersion :=
  pullback.lift_snd _ _ _

/-- The morphism into the fibre product is an immersion, because its composite with the first
projection is the open immersion of the first compactification. -/
instance isImmersion_commonRefinementMap : IsImmersion (commonRefinementMap D j k) := by
  have h : IsImmersion (commonRefinementMap D j k ≫ pullback.fst j.toBase k.toBase) := by
    rw [commonRefinementMap_fst]; infer_instance
  exact IsImmersion.of_comp _ (pullback.fst j.toBase k.toBase)

/-- The interior maps to the base through the common refinement as it does directly. -/
lemma commonRefinementMap_toImage_imageι_fst_toBase :
    (commonRefinementMap D j k).toImage ≫ (commonRefinementMap D j k).imageι ≫
      pullback.fst j.toBase k.toBase ≫ j.toBase = D.X.hom := by
  rw [← Category.assoc, ← Category.assoc, Scheme.Hom.toImage_imageι, commonRefinementMap_fst]
  simp [CompactificationOf.immersion, CompactificationOf.toBase]

/-- The common refinement of two compactifications: the scheme-theoretic interiorClosure of the
interior inside their fibre product over the base. -/
def commonRefinement : D.category :=
  ⟨StructuredArrow.mk (Y := Over.mk ((commonRefinementMap D j k).imageι ≫
      pullback.fst j.toBase k.toBase ≫ j.toBase))
      (Over.homMk (commonRefinementMap D j k).toImage
        (commonRefinementMap_toImage_imageι_fst_toBase D j k)),
    ⟨isOpenImmersion_toImage (commonRefinementMap D j k) (Or.inl inferInstance),
      show IsProper ((commonRefinementMap D j k).imageι ≫
        pullback.fst j.toBase k.toBase ≫ j.toBase) from inferInstance⟩⟩

/-- The projection of the common refinement to the first compactification. -/
def commonRefinementFst : commonRefinement D j k ⟶ j :=
  ObjectProperty.homMk (StructuredArrow.homMk
    (Over.homMk ((commonRefinementMap D j k).imageι ≫ pullback.fst j.toBase k.toBase)
      (Category.assoc _ _ _)) (by
    apply Over.OverMorphism.ext
    simp only [Functor.id_obj, Functor.id_map, Over.comp_left, Over.homMk_left, commonRefinement,
      StructuredArrow.mk_hom_eq_self, ← Category.assoc, Scheme.Hom.toImage_imageι]
    exact commonRefinementMap_fst D j k))

/-- The projection of the common refinement to the second compactification. -/
def commonRefinementSnd : commonRefinement D j k ⟶ k :=
  ObjectProperty.homMk (StructuredArrow.homMk
    (Over.homMk ((commonRefinementMap D j k).imageι ≫ pullback.snd j.toBase k.toBase)
      (by
        change ((commonRefinementMap D j k).imageι ≫ pullback.snd j.toBase k.toBase) ≫ k.toBase =
          (commonRefinementMap D j k).imageι ≫ pullback.fst j.toBase k.toBase ≫ j.toBase
        rw [Category.assoc, ← pullback.condition])) (by
    apply Over.OverMorphism.ext
    simp only [Functor.id_obj, Functor.id_map, Over.comp_left, Over.homMk_left, commonRefinement,
      StructuredArrow.mk_hom_eq_self, ← Category.assoc, Scheme.Hom.toImage_imageι]
    exact commonRefinementMap_snd D j k))

end CommonRefinement

/-! ### Density, rigidity, cofilteredness and initiality -/

/-- The scheme-theoretic closure of the interior has dense interior. -/
lemma hasDenseInterior_interiorClosure (j : D.category) :
    HasDenseInterior D.X (interiorClosure D j) :=
  ⟨isDominant_toImage j.immersion (Or.inl inferInstance),
    isSchemeTheoreticallyDense_toImage j.immersion (Or.inl inferInstance)⟩

/-- The common refinement of two compactifications has dense interior. -/
lemma hasDenseInterior_commonRefinement (j k : D.category) :
    HasDenseInterior D.X (commonRefinement D j k) :=
  ⟨isDominant_toImage (commonRefinementMap D j k) (Or.inl inferInstance),
    isSchemeTheoreticallyDense_toImage (commonRefinementMap D j k) (Or.inl inferInstance)⟩

/-- There is at most one morphism out of a compactification whose interior is
scheme-theoretically dense: two such morphisms agree on the interior, and the target is
separated over the base. -/
@[ega "IV 11.10.1" "(a) ⇒ (d), special case"]
theorem hom_ext_of_hasDenseInterior {j k : D.category} (hj : HasDenseInterior D.X j)
    (a b : j ⟶ k) : a = b := by
  have key (c : j ⟶ k) : j.immersion ≫ CompactificationOf.Hom.map c = k.immersion := by
    simpa [CompactificationOf.Hom.map] using congrArg (Over.forget D.S).map c.hom.w
  apply ObjectProperty.hom_ext
  apply StructuredArrow.ext
  refine eq_of_isSchemeTheoreticallyDense a.hom.right b.hom.right
    j.immersion.opensRange hj.2 ?_
  rw [← cancel_epi j.immersion.isoOpensRange.hom, ← Category.assoc, ← Category.assoc,
    j.immersion.isoOpensRange_hom_ι]
  exact (key a).trans (key b).symm

/-- The category of compactifications satisfies the two cone axioms: the common refinement for
objects, and the closure of the interior for parallel morphisms. -/
@[sga "4 XVII 3.2.6" "(ii)"]
instance isCofilteredOrEmpty_category : IsCofilteredOrEmpty D.category where
  cone_objs j k :=
    ⟨commonRefinement D j k, commonRefinementFst D j k, commonRefinementSnd D j k, trivial⟩
  cone_maps {j _} _ _ :=
    ⟨interiorClosure D j, interiorClosureHom D j,
      hom_ext_of_hasDenseInterior D (hasDenseInterior_interiorClosure D j) _ _⟩

end CategoryOfCompactifications

end AlgebraicGeometry

end
