/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Morphisms/Monomorphisms.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.CategoryTheory.Limits.FunctorCategory.Shapes.Products
public import Mathlib.CategoryTheory.Limits.EpiMono
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.EtaleMorphisms
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.SchematicLocusRelative
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.PointsMono
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.AffineHomTfae
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.OpenCoverAlgebraic
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.Immersions

/-!
# Immersions of algebraic spaces are monomorphisms

## Main results

* `AlgebraicGeometry.Space.mono_of_isImmersion`: an immersion is a monomorphism.
* `AlgebraicGeometry.Space.isSeparated_of_isImmersion`: an immersion is separated.

## References

* [Stacks Project, Tag 042R](https://stacks.math.columbia.edu/tag/042R)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite

universe v u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-! ### Immersions -/

/-- **Stacks 042R.** An immersion of algebraic spaces over `S` is a monomorphism. -/
@[stacks 042R "monomorphism"]
theorem mono_of_isImmersion {F G : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} {f : F ⟶ G}
    (hf : IsImmersion B S hS f) : Mono f := by
  have hP : MorphismProperty.inverseImage
      (@_root_.AlgebraicGeometry.IsImmersion.{u} : MorphismProperty Scheme.{u})
      (BigFppfOver.toScheme B S hS) ≤ MorphismProperty.monomorphisms _ := by
    intro U V m hm
    have : _root_.AlgebraicGeometry.IsImmersion ((BigFppfOver.toScheme B S hS).map m) := hm
    exact (BigFppfOver.toScheme B S hS).mono_of_mono_map
      (inferInstanceAs (Mono ((BigFppfOver.toScheme B S hS).map m)))
  exact MorphismProperty.presheaf_monomorphisms_le_monomorphisms f
    (MorphismProperty.relative_monotone (F := yoneda) hP f hf)

/-- **Stacks 042R.** An immersion of algebraic spaces over `S` is separated. -/
@[stacks 042R "separatedness", ega "I 5.5.1" "(i) immersions"]
theorem isSeparated_of_isImmersion {F G : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} {f : F ⟶ G}
    (hf : IsImmersion B S hS f) : IsSeparated B S hS f := by
  have : Mono f := mono_of_isImmersion B S hS hf
  have : (MorphismProperty.inverseImage
      (@_root_.AlgebraicGeometry.IsClosedImmersion.{u} : MorphismProperty Scheme.{u})
      (BigFppfOver.toScheme B S hS)).ContainsIdentities := by
    refine ⟨fun T ↦ ?_⟩
    change _root_.AlgebraicGeometry.IsClosedImmersion ((BigFppfOver.toScheme B S hS).map (𝟙 T))
    rw [CategoryTheory.Functor.map_id]
    infer_instance
  have : (MorphismProperty.inverseImage
      (@_root_.AlgebraicGeometry.IsClosedImmersion.{u} : MorphismProperty Scheme.{u})
      (BigFppfOver.toScheme B S hS)).RespectsIso :=
    MorphismProperty.RespectsIso.inverseImage _ _
  exact MorphismProperty.presheaf_of_isIso _ (pullback.diagonal f)

end AlgebraicGeometry.Space

end
