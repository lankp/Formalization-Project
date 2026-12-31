/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/FpqcCoveringComposition.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules, docstrings and
proofs.
-/
module

public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.AtlasCovering
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.FlatComposition

/-!
# Composition of fpqc coverings of algebraic spaces

Fpqc coverings of algebraic spaces are stable under composition.

## Main results

* `AlgebraicGeometry.Space.isFpqcCovering_comp`

## References

* [Stacks Project](https://stacks.math.columbia.edu), Tag 03MR
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

namespace AlgebraicGeometry.Space

universe u v w

/-- **Stacks 03MR.** Fpqc coverings of the members of an fpqc covering compose to an fpqc
covering. -/
@[stacks 03MR "composition"]
theorem isFpqcCovering_comp
    (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    {I : Type v} {J : I → Type w}
    {X : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    {Xi : I → (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    {Xij : (Σ i, J i) → (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    (hX : IsAlgebraicSpace B S hS X)
    (hXi : ∀ i, IsAlgebraicSpace B S hS (Xi i))
    (hXij : ∀ (i : I) (j : J i), IsAlgebraicSpace B S hS (Xij ⟨i, j⟩))
    (f : ∀ i, Xi i ⟶ X)
    (g : ∀ (i : I) (j : J i), Xij ⟨i, j⟩ ⟶ Xi i)
    (hf : IsFpqcCovering B S hS f)
    (hg : ∀ i, IsFpqcCovering B S hS (g i)) :
    IsFpqcCovering B S hS (fun ij : Σ i, J i ↦ g ij.1 ij.2 ≫ f ij.1) := by
  refine ⟨fun ij ↦ isFlat_comp B S hS (hXij ij.1 ij.2) (hXi ij.1) hX
    (g ij.1 ij.2) (f ij.1) ((hg ij.1).1 ij.2) (hf.1 ij.1), fun T h ↦ ?_⟩
  rcases hf.2 T h with ⟨U, hUfinite, hUcover, hUfactor⟩
  choose i a ha using hUfactor
  choose V hVfinite hVcover hVfactor using fun j ↦ (hg (i j)).2 (U.X j) (a j)
  let F := BigAffineFppf.toScheme B S hS
  let W : PreZeroHypercover T :=
    { I₀ := Σ j, (V j).I₀
      X p := (V p.1).X p.2
      f p := (V p.1).f p.2 ≫ U.f p.1 }
  let : Finite U.I₀ := hUfinite
  have (j : U.I₀) : Finite (V j).I₀ := hVfinite j
  refine ⟨W, inferInstance, ?_, ?_⟩
  · change Presieve.map F W.presieve₀ ∈ Scheme.fpqcPrecoverage (F.obj T)
    simpa [W, PreZeroHypercover.presieve₀_map, Functor.map_comp] using
      (Precoverage.comp_mem_coverings (J := Scheme.fpqcPrecoverage)
        (f := fun j ↦ F.map (U.f j))
        (by simpa [F, PreZeroHypercover.presieve₀] using hUcover)
        (g := fun j l ↦ F.map ((V j).f l)) (fun j ↦ by
          simpa [F, PreZeroHypercover.presieve₀] using hVcover j))
  · intro jl
    obtain ⟨k, b, hb⟩ := hVfactor jl.1 jl.2
    refine ⟨⟨i jl.1, k⟩, b, ?_⟩
    rw [← Category.assoc, hb, Category.assoc, ha, ← Category.assoc, ← yoneda.map_comp,
      ← Functor.map_comp]

end AlgebraicGeometry.Space

end
