/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Flatness/Compactification/DenseInterior.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs.
-/
module

public import SchemeTheory.MoreOnFlatness.Flattening.Compactifications
public import SchemeTheory.MorphismsOfSchemes.Closure.ImmersionImage

/-!
# Compactifications with dense interior

Let `X` be a scheme over a quasi-compact and quasi-separated scheme `S`, with a
compactification.

## Main definitions

* `AlgebraicGeometry.HasDenseInterior`: `X` is dense and scheme-theoretically dense in the
  compactification.
* `AlgebraicGeometry.CategoryOfCompactifications.interiorClosure`: the scheme-theoretic closure of
  `X` in a compactification.
* `AlgebraicGeometry.CategoryOfCompactifications.commonRefinement`: the scheme-theoretic closure of
  `X` in the fibre product of two compactifications.

## Main results

* `AlgebraicGeometry.CategoryOfCompactifications.hom_ext_of_hasDenseInterior`: there is at most one
  morphism from a compactification with dense interior to a given one.
* `AlgebraicGeometry.CategoryOfCompactifications.isCofilteredOrEmpty_category`: the category of
  compactifications is cofiltered or empty.

## References

* [Stacks Project, Tag 0ATU](https://stacks.math.columbia.edu/tag/0ATU)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe v₁ v₂ u₁ u₂ u

namespace AlgebraicGeometry

/-- The compactifications of `X` in which `X` is dense and scheme-theoretically dense. -/
def HasDenseInterior {S : Scheme.{u}} (X : Over S) : ObjectProperty (CompactificationOf X) :=
  fun j =>
    IsDominant j.immersion ∧ Scheme.Opens.IsSchemeTheoreticallyDense j.immersion.opensRange

namespace CategoryOfCompactifications

variable (D : CategoryOfCompactifications.{u})

/-- A scheme with a compactification over a quasi-compact scheme is quasi-compact. -/
instance compactSpace_interior : CompactSpace D.X.left := by
  obtain ⟨j, hj⟩ := D.exists_quasiCompact_compactification
  have := hj
  have : CompactSpace j.space := QuasiCompact.compactSpace_of_compactSpace j.toBase
  exact QuasiCompact.compactSpace_of_compactSpace j.immersion

/-- A compactification over a quasi-separated scheme is quasi-separated. -/
instance quasiSeparatedSpace_ambient (j : D.category) : QuasiSeparatedSpace j.space :=
  quasiSeparatedSpace_of_quasiSeparated j.toBase

/-- The scheme-theoretic closure of `X` in a compactification, as a compactification. -/
def interiorClosure (j : D.category) : D.category :=
  ⟨StructuredArrow.mk (Y := Over.mk (j.immersion.imageι ≫ j.toBase))
      (Over.homMk j.immersion.toImage (by
        change j.immersion.toImage ≫ j.immersion.imageι ≫ j.toBase = D.X.hom
        rw [← Category.assoc, Scheme.Hom.toImage_imageι]
        simp [CompactificationOf.immersion, CompactificationOf.toBase])),
    ⟨isOpenImmersion_toImage j.immersion (Or.inl inferInstance),
      show IsProper (j.immersion.imageι ≫ j.toBase) from inferInstance⟩⟩

/-- The morphism from the closure of `X` in a compactification to the compactification. -/
def interiorClosureHom (j : D.category) : interiorClosure D j ⟶ j :=
  ObjectProperty.homMk (StructuredArrow.homMk (Over.homMk j.immersion.imageι rfl) (by
    apply Over.OverMorphism.ext
    simp only [Functor.id_obj, Functor.id_map, Over.comp_left, Over.homMk_left, interiorClosure,
      StructuredArrow.mk_hom_eq_self]
    exact j.immersion.toImage_imageι))

/-! ### The common refinement of two compactifications -/

section CommonRefinement

variable (j k : D.category)

/-- The fibre product of two compactifications is quasi-separated. -/
instance quasiSeparatedSpace_pullback_ambient :
    QuasiSeparatedSpace (pullback j.toBase k.toBase : Scheme.{u}) :=
  quasiSeparatedSpace_of_quasiSeparated (pullback.fst j.toBase k.toBase ≫ j.toBase)

/-- The morphism from `X` to the fibre product of two compactifications. -/
def commonRefinementMap : D.X.left ⟶ (pullback j.toBase k.toBase : Scheme.{u}) :=
  pullback.lift j.immersion k.immersion
    (by simp [CompactificationOf.immersion, CompactificationOf.toBase])

/-- The first component of `commonRefinementMap` is the inclusion in the first compactification. -/
lemma commonRefinementMap_fst :
    commonRefinementMap D j k ≫ pullback.fst j.toBase k.toBase = j.immersion :=
  pullback.lift_fst _ _ _

/-- The second component of `commonRefinementMap` is the inclusion in the second compactification.
-/
lemma commonRefinementMap_snd :
    commonRefinementMap D j k ≫ pullback.snd j.toBase k.toBase = k.immersion :=
  pullback.lift_snd _ _ _

/-- The morphism from `X` to the fibre product of two compactifications is an immersion. -/
instance isImmersion_commonRefinementMap : IsImmersion (commonRefinementMap D j k) := by
  have h : IsImmersion (commonRefinementMap D j k ≫ pullback.fst j.toBase k.toBase) := by
    rw [commonRefinementMap_fst]; infer_instance
  exact IsImmersion.of_comp _ (pullback.fst j.toBase k.toBase)

/-- The morphism from `X` to its closure in the fibre product of two compactifications is a morphism
over the base. -/
lemma commonRefinementMap_toImage_imageι_fst_toBase :
    (commonRefinementMap D j k).toImage ≫ (commonRefinementMap D j k).imageι ≫
      pullback.fst j.toBase k.toBase ≫ j.toBase = D.X.hom := by
  rw [← Category.assoc, ← Category.assoc, Scheme.Hom.toImage_imageι, commonRefinementMap_fst]
  simp [CompactificationOf.immersion, CompactificationOf.toBase]

/-- The scheme-theoretic closure of `X` in the fibre product of two compactifications, as a
compactification. -/
def commonRefinement : D.category :=
  ⟨StructuredArrow.mk (Y := Over.mk ((commonRefinementMap D j k).imageι ≫
      pullback.fst j.toBase k.toBase ≫ j.toBase))
      (Over.homMk (commonRefinementMap D j k).toImage
        (commonRefinementMap_toImage_imageι_fst_toBase D j k)),
    ⟨isOpenImmersion_toImage (commonRefinementMap D j k) (Or.inl inferInstance),
      show IsProper ((commonRefinementMap D j k).imageι ≫
        pullback.fst j.toBase k.toBase ≫ j.toBase) from inferInstance⟩⟩

/-- The morphism from the common refinement to the first compactification. -/
def commonRefinementFst : commonRefinement D j k ⟶ j :=
  ObjectProperty.homMk (StructuredArrow.homMk
    (Over.homMk ((commonRefinementMap D j k).imageι ≫ pullback.fst j.toBase k.toBase)
      (Category.assoc _ _ _)) (by
    apply Over.OverMorphism.ext
    simp only [Functor.id_obj, Functor.id_map, Over.comp_left, Over.homMk_left, commonRefinement,
      StructuredArrow.mk_hom_eq_self, ← Category.assoc, Scheme.Hom.toImage_imageι]
    exact commonRefinementMap_fst D j k))

/-- The morphism from the common refinement to the second compactification. -/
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

/-! ### Compactifications with dense interior -/

/-- `X` is dense in its scheme-theoretic closure in a compactification. -/
lemma hasDenseInterior_interiorClosure (j : D.category) :
    HasDenseInterior D.X (interiorClosure D j) :=
  ⟨isDominant_toImage j.immersion (Or.inl inferInstance),
    isSchemeTheoreticallyDense_toImage j.immersion (Or.inl inferInstance)⟩

/-- `X` is dense in the common refinement of two compactifications. -/
lemma hasDenseInterior_commonRefinement (j k : D.category) :
    HasDenseInterior D.X (commonRefinement D j k) :=
  ⟨isDominant_toImage (commonRefinementMap D j k) (Or.inl inferInstance),
    isSchemeTheoreticallyDense_toImage (commonRefinementMap D j k) (Or.inl inferInstance)⟩

/-- There is at most one morphism to a compactification from a compactification with dense
interior.  See also [EGA, IV 11.10.1]. -/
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

/-- The category of compactifications is cofiltered or empty. -/
@[sga "4 XVII 3.2.6" "(ii)"]
instance isCofilteredOrEmpty_category : IsCofilteredOrEmpty D.category where
  cone_objs j k :=
    ⟨commonRefinement D j k, commonRefinementFst D j k, commonRefinementSnd D j k, trivial⟩
  cone_maps {j _} _ _ :=
    ⟨interiorClosure D j, interiorClosureHom D j,
      hom_ext_of_hasDenseInterior D (hasDenseInterior_interiorClosure D j) _ _⟩

end CategoryOfCompactifications

end AlgebraicGeometry
