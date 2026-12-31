/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/AffineOverQuasiCompactQuasiSeparated.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings.
-/
module

public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.QuasiCompactBase
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.NoetherianSpaces
public import Mathlib.CategoryTheory.Sites.LocalSite
import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.QuasiCompactSmallerBase
import AlgebraicSpaceTheory.TopologiesOnAlgebraicSpaces.Spaces.Topologies.FppfCoverings
import SchemeTheory.LimitsOfSchemes.FiniteTypeApproximation.MapToFiniteType

/-!
# Noetherian algebraic spaces over the integers

## References

* [Stacks Project, Tag 04ZL](https://stacks.math.columbia.edu/tag/04ZL)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- A quasi-separated algebraic space of finite type over `Spec ℤ` is Noetherian. -/
theorem isNoetherian_of_isFiniteType_viewOverIntegers
    (X : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u) (hX : IsAlgebraicSpace B S hS X)
    (hqs : IsAbsolutelyQuasiSeparated B S hS X)
    (hft : IsFiniteType B (⊤_ Scheme.{u}) B.contains_terminal
      (terminal.from (viewOverIntegers B S hS X))) :
    IsNoetherian B S hS X := by
  let h : B.obj hS ⟶ B.obj B.contains_terminal := ⟨terminal.from S⟩
  refine ⟨isQuasiCompactSpace_of_relocalize B S (⊤_ Scheme.{u}) hS B.contains_terminal h X
    (isQuasiCompactSpace_source_of_isQuasiCompact B (⊤_ Scheme.{u}) B.contains_terminal
      (isAlgebraicSpace_terminal B (⊤_ Scheme.{u}) B.contains_terminal)
      (isQuasiCompactSpace_terminal_of_isAffine B _ B.contains_terminal) hft.2), hqs, ?_⟩
  obtain ⟨U, c, hsurj, hetale⟩ := hX.exists_atlas
  have _ : MorphismProperty.ContainsIdentities (@Etale.{u} : MorphismProperty Scheme.{u}) :=
    MorphismProperty.IsMultiplicative.toContainsIdentities
  have _ : MorphismProperty.RespectsIso (@Etale.{u} : MorphismProperty Scheme.{u}) :=
    MorphismProperty.IsStableUnderBaseChange.respectsIso
  refine ⟨U, c, hsurj, hetale, ?_⟩
  let V : BigFppfOver B _ B.contains_terminal := Over.mk (𝟙 (B.obj B.contains_terminal))
  let b : yoneda.obj V ⟶ ⊤_ ((BigFppfOver B (⊤_ Scheme.{u}) B.contains_terminal)ᵒᵖ ⥤ Type u) :=
    (((Over.mkIdTerminal (X := B.obj B.contains_terminal)).isTerminalObj yoneda _).uniqueUpToIso
      terminalIsTerminal).hom
  have hb : (MorphismProperty.inverseImage (@Etale.{u} : MorphismProperty Scheme.{u})
      (BigFppfOver.toScheme B (⊤_ Scheme.{u}) B.contains_terminal)).presheaf b :=
    presheaf_of_isIso B _ B.contains_terminal (MorphismProperty.RespectsIso.inverseImage _ _)
      (fun W ↦ by
        change Etale ((BigFppfOver.toScheme B (⊤_ Scheme.{u}) B.contains_terminal).map (𝟙 W))
        rw [CategoryTheory.Functor.map_id]
        exact MorphismProperty.id_mem _ _) b
  let k : (Over.map h).obj U ⟶ V := Over.homMk ((Over.map h).obj U).hom (Category.comp_id _)
  have hk : LocallyOfFiniteType ((BigFppfOver.toScheme B _ B.contains_terminal).map k) :=
    hft.1 _ _ _ b k ((presheaf_relocalizeChart_iff B S _ hS B.contains_terminal h _ c).2 hetale) hb
      (terminal.hom_ext _ _)
  have : IsLocallyNoetherian ((BigFppfOver.toScheme B (⊤_ Scheme.{u}) B.contains_terminal).obj V) :=
    isLocallyNoetherian_terminal
  exact LocallyOfFiniteType.isLocallyNoetherian
    ((BigFppfOver.toScheme B (⊤_ Scheme.{u}) B.contains_terminal).map k)

end AlgebraicGeometry.Space
