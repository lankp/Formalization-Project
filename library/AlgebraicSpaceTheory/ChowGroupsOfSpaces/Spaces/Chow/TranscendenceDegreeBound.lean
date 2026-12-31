/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Chow/InverseImageDeltaDimension.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.FibreDimension

/-!
# Transcendence degree and relative dimension at a point

Let `f : F ⟶ G` be a morphism locally of finite type of algebraic spaces.  The transcendence degree
of a point of `F` over its image is at most the relative dimension of `f` at the point.

## Main results

* `AlgebraicGeometry.Space.exists_hasFiberLocalRingDimension`: the local ring of the fibre at a
  point of `F` has a dimension.
* `AlgebraicGeometry.Space.transcendenceDegreeAt_le_of_hasRelativeDimensionAt`: the bound above.

## References

* [Stacks Project](https://stacks.math.columbia.edu), Tags 04NM, 04NQ
-/

@[expose] public section

open CategoryTheory

universe u

namespace AlgebraicGeometry

/-- The local ring of the fibre of a morphism of germs of schemes at its point has a Krull dimension
in `ℕ∞`. -/
private theorem exists_germHasFiberLocalRingDimension {X Y : GermOfScheme.{u}}
    (f : MorphismOfGerms X Y) : ∃ d : ℕ∞, HasFiberLocalRingDimension d f := by
  obtain ⟨g, hg⟩ := MorphismOfGerms.exists_rep f
  have hne : ringKrullDim ((g.hom.fiber (g.hom ⟨X.point, g.mem_source⟩)).presheaf.stalk
      (g.hom.asFiber ⟨X.point, g.mem_source⟩)) ≠ ⊥ :=
    ne_bot_of_le_ne_bot WithBot.zero_ne_bot ringKrullDim_nonneg_of_nontrivial
  exact ⟨_, g, hg, (WithBot.coe_unbot _ hne).symm⟩

namespace Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    {F G : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}

/-- The local ring of the fibre of a morphism of algebraic spaces at a point of the source has a
dimension in `ℕ∞`. -/
theorem exists_hasFiberLocalRingDimension (hF : IsAlgebraicSpace B S hS F)
    (hG : IsAlgebraicSpace B S hS G) (f : F ⟶ G) (x : points B S hS F) :
    ∃ e : ℕ∞, HasFiberLocalRingDimension e B S hS hF hG f x := by
  obtain ⟨c⟩ := exists_etaleChartAtPoint B S hS hF hG f x
  obtain ⟨e, he⟩ := exists_germHasFiberLocalRingDimension
    (MorphismOfGerms.ofSchemeHom ((BigFppfOver.toScheme B S hS).map c.h) (c.sourcePoint B S hS))
  exact ⟨e, (holdsOnEveryEtaleChartAtPoint_iff_of_chart B S hS
    (@_root_.AlgebraicGeometry.HasFiberLocalRingDimension.{u} e)
    (fiberLocalRingDimension_isEtaleLocalOnSourceAndTarget e) f x c).2 he⟩

/-- Let `f : F ⟶ G` be a morphism locally of finite type of algebraic spaces and `x` a point of
`F`.  The transcendence degree of `x` over `f x` is at most the relative dimension of `f` at `x`. -/
theorem transcendenceDegreeAt_le_of_hasRelativeDimensionAt (hF : IsAlgebraicSpace B S hS F)
    (hG : IsAlgebraicSpace B S hS G) (f : F ⟶ G) (hf : IsLocallyOfFiniteType B S hS f)
    (x : points B S hS F) (d t : ℕ∞) (hd : HasRelativeDimensionAt d B S hS f x)
    (ht : HasTranscendenceDegreeAt B S hS f x t) : t ≤ d := by
  obtain ⟨e, he⟩ := exists_hasFiberLocalRingDimension B S hS hF hG f x
  exact relativeDimensionAt_eq_fiberLocalRingDimension_add_transcendenceDegreeAt
    B S hS hF hG f x hf d e t hd he ht ▸ le_add_self

end Space

end AlgebraicGeometry

end
