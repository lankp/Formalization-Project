/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/FpqcMorphismDescent.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules, docstrings and
proofs.
-/
module

public import AlgebraicSpaceTheory.TopologiesOnAlgebraicSpaces.Spaces.Coverings
import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.SchematicLocusRelative

/-!
# Refinements of fpqc coverings of algebraic spaces by schemes

## Main results

* `AlgebraicGeometry.BigFppfOver.exists_affine_zariskiCover`: an object of the big fppf site is
  covered by affine opens in the site.
* `AlgebraicGeometry.Space.exists_fpqcCovering_refinement`: a scheme over an algebraic space with
  an fpqc covering has an fpqc covering by schemes whose members factor through those of the given
  one.
-/

public section

open CategoryTheory CategoryTheory.Limits

universe u v

namespace AlgebraicGeometry

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

/-- An object of the big fppf site of `S` has a Zariski covering in the site by affine schemes. -/
theorem BigFppfOver.exists_affine_zariskiCover (T : BigFppfOver B S hS) :
    ∃ (W : ((BigFppfOver.toScheme B S hS).obj T).affineOpens → BigFppfOver B S hS)
      (j : ∀ O, W O ⟶ T), (∀ O, IsAffine ((BigFppfOver.toScheme B S hS).obj (W O))) ∧
        Presieve.ofArrows (fun O ↦ (BigFppfOver.toScheme B S hS).obj (W O))
          (fun O ↦ (BigFppfOver.toScheme B S hS).map (j O)) ∈
            Scheme.zariskiPrecoverage ((BigFppfOver.toScheme B S hS).obj T) := by
  choose W j hj hjr hW using BigFppfOver.exists_affineOpen_restrict B S hS T
  refine ⟨W, j, hW, (Scheme.ofArrows_mem_precoverage_iff _).2 ⟨fun x ↦ ?_, hj⟩⟩
  obtain ⟨O, hO⟩ := TopologicalSpace.Opens.mem_iSup.1 ((iSup_affineOpens_eq_top _).ge
    (show x ∈ (⊤ : ((BigFppfOver.toScheme B S hS).obj T).Opens) from trivial))
  exact ⟨O, (hjr O).ge hO⟩

/-- Let `{Xᵢ ⟶ Y}` be an fpqc covering family of algebraic spaces and `y : T ⟶ Y` a morphism from an
object of the site. There is an fpqc covering family `{Wₖ ⟶ T}` of schemes in the site such that
each `Wₖ ⟶ Y` factors through some `Xᵢ`. -/
theorem Space.exists_fpqcCovering_refinement {I : Type v}
    {X : I → (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} {Y : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    {f : ∀ i, X i ⟶ Y} (hf : Space.IsFpqcCovering B S hS f) {T : BigFppfOver B S hS}
    (y : yoneda.obj T ⟶ Y) :
    ∃ W : PreZeroHypercover.{u + 1} T,
      Presieve.ofArrows (fun k ↦ (BigFppfOver.toScheme B S hS).obj (W.X k))
        (fun k ↦ (BigFppfOver.toScheme B S hS).map (W.f k)) ∈
          Scheme.fpqcPrecoverage ((BigFppfOver.toScheme B S hS).obj T) ∧
      ∀ k, ∃ (i : I) (l : yoneda.obj (W.X k) ⟶ X i), l ≫ f i = yoneda.map (W.f k) ≫ y := by
  obtain ⟨A, j, hA, hj⟩ := BigFppfOver.exists_affine_zariskiCover T
  choose E _ hE hEf using fun O ↦ hf.2 ⟨A O, hA O⟩ (yoneda.map (j O) ≫ y)
  refine ⟨⟨Σ O, (E O).I₀, fun p ↦ (BigAffineFppf.inclusion B S hS).obj ((E p.1).X p.2),
    fun p ↦ (BigAffineFppf.inclusion B S hS).map ((E p.1).f p.2) ≫ j p.1⟩, ?_, fun p ↦ ?_⟩
  · have h := Precoverage.comp_mem_coverings (J := Scheme.fpqcPrecoverage)
      (f := fun O ↦ (BigFppfOver.toScheme B S hS).map (j O))
      (Scheme.zariskiPrecoverage_le_fpqcPrecoverage _ hj)
      (g := fun O k ↦ (BigAffineFppf.toScheme B S hS).map ((E O).f k)) fun O ↦ by
        have h := hE O
        rwa [PreZeroHypercover.presieve₀, Presieve.map_ofArrows] at h
    simp only [Functor.map_comp]
    exact h
  · obtain ⟨i, l, hl⟩ := hEf p.1 p.2
    exact ⟨i, l, by rw [hl, Functor.map_comp, Category.assoc]⟩

end AlgebraicGeometry

end
