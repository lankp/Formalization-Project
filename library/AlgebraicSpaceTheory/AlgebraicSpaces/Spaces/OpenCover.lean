/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/OpenCover.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.Basic
public import Mathlib.AlgebraicGeometry.OpenImmersion
public import Mathlib.CategoryTheory.Limits.Constructions.Over.Products
public import Preliminaries.Tags.StacksAttribute
public import SchemeTheory.TopologiesOnSchemes.Fppf.FibreProducts

/-!
# Fibre products over a presheaf covered by open algebraic subspaces

Let `F` be a presheaf on the big fppf site of `S` and let `p : P ⟶ F` be a relative open
immersion whose source is an algebraic space. For any two objects `a` and `b` of the site
and any `u : yoneda.obj a ⟶ F`, `v : yoneda.obj b ⟶ F`, the pullback of `p` along the
canonical map `yoneda.obj a ×_F yoneda.obj b ⟶ F` is again representable, and the resulting
morphism into `yoneda.obj a ×_F yoneda.obj b` is a relative open immersion.

The representing object is `(a ×_F P) ×_P (b ×_F P)`, where `a ×_F P` and `b ×_F P` are the
open subschemes of `a` and of `b` cut out by `P`.

## Main results

* `AlgebraicGeometry.Space.inverseImage_isOpenImmersion_le_monomorphisms`: a morphism of the
  big fppf category over `S` whose underlying morphism of schemes is an open immersion is a
  monomorphism.
* `AlgebraicGeometry.Space.mono_of_presheaf_isOpenImmersion`: a relative open immersion of
  presheaves is a monomorphism.
* `AlgebraicGeometry.Space.relativelyRepresentable_diag_of_forall`: a presheaf has a
  representable diagonal as soon as every morphism to it from a representable presheaf is
  relatively representable.

## Implementation notes

Binary products in the big fppf category over `S` are Mathlib's binary products in a slice,
constructed from fibre products and installed as a local instance.

## References

* [Stacks Project, Tag 01JJ](https://stacks.math.columbia.edu/tag/01JJ)
* [Stacks Project, Tag 02WR](https://stacks.math.columbia.edu/tag/02WR)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Space

attribute [local instance] Over.ConstructProducts.over_binaryProduct_of_pullback

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

/-- A morphism of the big fppf category over `S` whose underlying morphism of schemes is an
open immersion is a monomorphism. -/
lemma inverseImage_isOpenImmersion_le_monomorphisms :
    (MorphismProperty.inverseImage (@_root_.AlgebraicGeometry.IsOpenImmersion.{u} : MorphismProperty
      Scheme.{u})
        (BigFppfOver.toScheme B S hS)) ≤
      MorphismProperty.monomorphisms (BigFppfOver B S hS) := by
  intro _ _ f hf
  have : IsOpenImmersion ((BigFppfOver.toScheme B S hS).map f) := hf
  exact (BigFppfOver.toScheme B S hS).mono_of_mono_map inferInstance

/-- A relative open immersion of presheaves on the big fppf site of `S` is a monomorphism. -/
lemma mono_of_presheaf_isOpenImmersion {F P : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} {p : P ⟶ F}
    (hp : (MorphismProperty.inverseImage (@_root_.AlgebraicGeometry.IsOpenImmersion.{u} :
      MorphismProperty Scheme.{u})
      (BigFppfOver.toScheme B S hS)).presheaf p) : Mono p :=
  MorphismProperty.presheaf_monomorphisms_le_monomorphisms _
    (MorphismProperty.relative_monotone inverseImage_isOpenImmersion_le_monomorphisms _ hp)

/-- A presheaf on the big fppf site of `S` has a representable diagonal as soon as every
morphism to it from a representable presheaf is relatively representable. -/
lemma relativelyRepresentable_diag_of_forall {F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    (h : ∀ ⦃a : BigFppfOver B S hS⦄ (q : yoneda.obj a ⟶ F),
      yoneda.relativelyRepresentable q) :
    yoneda.relativelyRepresentable (diag F) :=
  Functor.relativelyRepresentable.diag_of_map_from_obj h

end AlgebraicGeometry.Space

end
