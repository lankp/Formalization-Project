/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Flatness/Flattening/Compactifications.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library.
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.Proper

/-!
# The category of compactifications

## Main definitions

* `AlgebraicGeometry.CompactificationOf`: the category of open immersions of a scheme `X` over `S`
  into schemes proper over `S`.
* `AlgebraicGeometry.CategoryOfCompactifications`: a scheme over a quasi-compact and quasi-separated
  scheme that is a quasi-compact open subscheme of a scheme proper over it.

## Main results

* `AlgebraicGeometry.preimage_range_immersion_eq`: if `X` is dense in the source of a morphism of
  compactifications, then its inverse image in the source is `X`.

## References

* [Stacks Project, Tag 0ATU](https://stacks.math.columbia.edu/tag/0ATU)
-/

@[expose] public section

open CategoryTheory

universe u

namespace AlgebraicGeometry

/-- The morphism from `X` to a scheme over `S` is an open immersion, and the scheme is proper over
`S`. -/
def IsCompactificationOf {S : Scheme.{u}} (X : Over S)
    (j : StructuredArrow X (𝟭 (Over S))) : Prop :=
  IsOpenImmersion j.hom.left ∧ IsProper j.right.hom

/-- The category of compactifications of a scheme `X` over `S`. -/
abbrev CompactificationOf {S : Scheme.{u}} (X : Over S) :=
  ObjectProperty.FullSubcategory (IsCompactificationOf X)

namespace CompactificationOf

variable {S : Scheme.{u}} {X : Over S}

/-- The scheme proper over `S`. -/
abbrev space (j : CompactificationOf X) : Scheme.{u} := j.obj.right.left

/-- The open immersion of `X`. -/
abbrev immersion (j : CompactificationOf X) : X.left ⟶ j.space := j.obj.hom.left

/-- The morphism to `S`. -/
abbrev toBase (j : CompactificationOf X) : j.space ⟶ S := j.obj.right.hom

/-- The morphism of schemes given by a morphism of compactifications. -/
abbrev Hom.map {j k : CompactificationOf X} (f : j ⟶ k) : j.space ⟶ k.space :=
  f.hom.right.left

/-- `X` is an open subscheme of a compactification. -/
instance instIsOpenImmersionImmersion (j : CompactificationOf X) : IsOpenImmersion j.immersion :=
  j.property.1

/-- A compactification is proper over `S`. -/
instance instIsProperToBase (j : CompactificationOf X) : IsProper j.toBase := j.property.2

end CompactificationOf

/-- A scheme over a quasi-compact and quasi-separated scheme that is a quasi-compact open subscheme
of a scheme proper over it. -/
structure CategoryOfCompactifications where
  /-- The base scheme. -/
  S : Scheme.{u}
  /-- The scheme over the base. -/
  X : Over S
  /-- The base scheme is quasi-compact. -/
  isQuasiCompact : CompactSpace S
  /-- The base scheme is quasi-separated. -/
  isQuasiSeparated : QuasiSeparatedSpace S
  /-- The scheme is a quasi-compact open subscheme of a scheme proper over the base. -/
  exists_quasiCompact_compactification :
    ∃ j : CompactificationOf X, QuasiCompact j.immersion

namespace CategoryOfCompactifications

/-- The base is quasi-compact. -/
instance instCompactSpaceS (C : CategoryOfCompactifications.{u}) : CompactSpace C.S :=
  C.isQuasiCompact

/-- The base is quasi-separated. -/
instance instQuasiSeparatedSpaceS (C : CategoryOfCompactifications.{u}) : QuasiSeparatedSpace C.S :=
  C.isQuasiSeparated

/-- The category of compactifications of the scheme. -/
abbrev category (D : CategoryOfCompactifications.{u}) := CompactificationOf D.X

/-- The category of compactifications is not empty. -/
instance instNonemptyCategory (D : CategoryOfCompactifications.{u}) : Nonempty D.category :=
  D.exists_quasiCompact_compactification.elim fun j _ ↦ ⟨j⟩

end CategoryOfCompactifications

/-- A section of a separated morphism is surjective if its image is dense. -/
private theorem surjective_of_comp_eq_id {X V : Scheme.{u}} (q : X ⟶ V) (s : V ⟶ X)
    [IsSeparated s] (hqs : q ≫ s = 𝟙 X) (hq : DenseRange q) : Function.Surjective q := by
  have : IsClosedImmersion (q ≫ s) := hqs ▸ inferInstance
  have : IsClosedImmersion q := IsClosedImmersion.of_comp q s
  exact Set.range_eq_univ.mp
    (q.isClosedEmbedding.isClosed_range.closure_eq.symm.trans hq.closure_range)

/-- Let `f` be a morphism of compactifications of `X`.  If `X` is dense in the source, then the
inverse image of `X` under `f` is `X`. -/
@[stacks 0ATU "preimage_of_interior"]
lemma preimage_range_immersion_eq
    (D : CategoryOfCompactifications.{u}) (j' j : D.category) (f : j' ⟶ j)
    (hdense : DenseRange j'.immersion.base) :
    (CompactificationOf.Hom.map f).base ⁻¹'
      Set.range j.immersion.base = Set.range j'.immersion.base := by
  let F := CompactificationOf.Hom.map f
  have hF : j'.immersion ≫ F = j.immersion := by
    simpa [F, CompactificationOf.Hom.map] using congrArg (Over.forget D.S).map f.hom.w
  let V : j'.space.Opens := F ⁻¹ᵁ j.immersion.opensRange
  let q : D.X.left ⟶ V.toScheme := IsOpenImmersion.lift V.ι j'.immersion (by
    rintro _ ⟨x, rfl⟩
    exact ⟨⟨j'.immersion x, x, by rw [← hF]; rfl⟩, rfl⟩)
  have hq : q ≫ V.ι = j'.immersion := IsOpenImmersion.lift_fac _ _ _
  let s : V.toScheme ⟶ D.X.left := IsOpenImmersion.lift j.immersion (V.ι ≫ F) (by
    rintro _ ⟨v, rfl⟩
    exact v.2)
  have hs : s ≫ j.immersion = V.ι ≫ F := IsOpenImmersion.lift_fac _ _ _
  have hqs : q ≫ s = 𝟙 _ := by
    rw [← cancel_mono j.immersion, Category.assoc, hs, reassoc_of% hq, hF, Category.id_comp]
  have : IsSeparated (s ≫ j.immersion ≫ j.toBase) := by
    rw [reassoc_of% hs, show F ≫ j.toBase = j'.toBase from Over.w f.hom.right]
    infer_instance
  have : IsSeparated s := IsSeparated.of_comp s (j.immersion ≫ j.toBase)
  have hd : DenseRange q := by
    refine (hdense.preimage V.ι.isOpenEmbedding.isOpenMap).mono ?_
    rintro v ⟨x, hx⟩
    exact ⟨x, V.ι.isOpenEmbedding.injective (by rw [← Scheme.Hom.comp_apply, hq]; exact hx)⟩
  ext y
  refine ⟨fun hy ↦ ?_, fun ⟨x, hx⟩ ↦ ⟨x, by rw [← hF, ← hx]; rfl⟩⟩
  obtain ⟨x, hx⟩ := surjective_of_comp_eq_id q s hqs hd ⟨y, hy⟩
  exact ⟨x, by rw [← hq]; exact congrArg V.ι hx⟩

end AlgebraicGeometry
