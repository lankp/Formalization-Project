/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/SeparatedAffineBase.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs.
-/
module

public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.SeparatedVariants
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.SeparatedTfae
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.FiniteEtaleAtlasQuasiSeparated

/-!
# Algebraic spaces separated over an affine scheme

## Main results

* `AlgebraicGeometry.Space.isAbsolutelySeparated_of_isSeparated_to_affine`: an algebraic space that
  is separated over an affine scheme is separated. This is a step of the proof of Stacks 082H.

## References

* [Stacks Project, Tag 03BS](https://stacks.math.columbia.edu/tag/03BS)
* [Stacks Project, Tag 03HL](https://stacks.math.columbia.edu/tag/03HL)
* [Stacks Project, Tag 03I4](https://stacks.math.columbia.edu/tag/03I4)
* [Stacks Project, Tag 03KM](https://stacks.math.columbia.edu/tag/03KM)
* [Stacks Project, Tag 082H](https://stacks.math.columbia.edu/tag/082H)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
  {X : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}

/-- Let `f : X ⟶ T` be a separated morphism from an algebraic space to an affine scheme. Then `X` is
separated (over the terminal scheme, Stacks 03BS, part (1)). -/
theorem isAbsolutelySeparated_of_isSeparated_to_affine (T : BigFppfOver B S hS)
    (hT : IsAffine ((BigFppfOver.toScheme B S hS).obj T)) (f : X ⟶ yoneda.obj T)
    (hf : IsSeparated B S hS f) : IsAbsolutelySeparated B S hS X := by
  have hterm : IsTerminal (Over.mk (𝟙 (B.obj B.contains_terminal))) := Over.mkIdTerminal
  have haffT : IsAffine ((BigFppfOver.toScheme B (⊤_ Scheme.{u}) B.contains_terminal).obj
      ((Over.map (⟨terminal.from S⟩ : B.obj hS ⟶ B.obj B.contains_terminal)).obj T)) := hT
  have haff0 : IsAffine ((BigFppfOver.toScheme B (⊤_ Scheme.{u}) B.contains_terminal).obj
      (Over.mk (𝟙 (B.obj B.contains_terminal)))) := inferInstanceAs (IsAffine (⊤_ Scheme.{u}))
  have hm : IsSeparated B (⊤_ Scheme.{u}) B.contains_terminal (yoneda.map (hterm.from
      ((Over.map (⟨terminal.from S⟩ : B.obj hS ⟶ B.obj B.contains_terminal)).obj T))) :=
    isSeparated_yoneda_map_of_isAffine B (⊤_ Scheme.{u}) B.contains_terminal _ haffT haff0
  have hiso := (OverShriek.relocalizeYonedaIso
    (⟨terminal.from S⟩ : B.obj hS ⟶ B.obj B.contains_terminal)).app T
  have hterm' :=
    IsTerminal.isTerminalObj
      (yoneda (C := BigFppfOver B (⊤_ Scheme.{u}) B.contains_terminal)) _ hterm
  have h1 := isSeparated_relocalize B S hS B.contains_terminal
    (⟨terminal.from S⟩ : B.obj hS ⟶ B.obj B.contains_terminal) hf
  have h2 := isSeparated_comp B (⊤_ Scheme.{u}) B.contains_terminal _ _ h1
    (isSeparated_of_isIso B (⊤_ Scheme.{u}) B.contains_terminal hiso.hom)
  have h3 := isSeparated_comp B (⊤_ Scheme.{u}) B.contains_terminal _ _ h2 hm
  exact (isSeparatedOver_iff_isSeparated_of_isTerminal B (⊤_ Scheme.{u}) B.contains_terminal hterm'
    _).2 h3

end AlgebraicGeometry.Space
