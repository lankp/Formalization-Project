/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Morphisms/SeparationAxioms.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.QuasiSeparatedTfae
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.FiniteEtaleAtlasQuasiSeparated

/-!
# Permanence of the separation axioms

A composite of quasi-separated morphisms is quasi-separated. If `F ⟶ G` satisfies a separation axiom
and so does `G`, then so does `F`, both over `S` and absolutely. An algebraic space with an absolute
separation axiom satisfies it over `S`.

## Main results

* `AlgebraicGeometry.Space.isQuasiSeparated_comp`: **Stacks 03KQ**, quasi-separated morphisms.
* `AlgebraicGeometry.Space.isAbsolutelySeparated_of_isSeparated`,
  `AlgebraicGeometry.Space.isAbsolutelyQuasiSeparated_of_isQuasiSeparated`,
  `AlgebraicGeometry.Space.isSeparatedOver_of_isSeparated`: if `F ⟶ G` is separated
  (quasi-separated) and `G` is, then so is `F`, also over the base ([Stacks, Tag 04ZH], (1), (2) and
  (4)).
* `AlgebraicGeometry.Space.isSeparatedOver_of_isAbsolutelySeparated`,
  `AlgebraicGeometry.Space.isQuasiSeparatedOver_of_isAbsolutelyQuasiSeparated`,
  `AlgebraicGeometry.Space.isQuasiSeparated_of_isQuasiSeparatedOver`: a separated (quasi-separated)
  algebraic space is so over the base, and the morphisms out of a space that is quasi-separated over
  the base are quasi-separated ([Stacks, Tag 04ZI], (1), (3) and (6)).

## References

* [Stacks Project, Tag 03KQ](https://stacks.math.columbia.edu/tag/03KQ)
* [Stacks Project, Tag 04ZH](https://stacks.math.columbia.edu/tag/04ZH)
* [Stacks Project, Tag 04ZI](https://stacks.math.columbia.edu/tag/04ZI)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits DCAG.SeparationLocal

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
  {F G H : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}

/-- **Stacks 03KQ, quasi-separated.** A composite of quasi-separated morphisms of algebraic spaces
is quasi-separated. -/
@[stacks 03KQ "quasi-separated"]
theorem isQuasiSeparated_comp (hF : IsAlgebraicSpace B S hS F) (hG : IsAlgebraicSpace B S hS G)
    (p : F ⟶ G) (q : G ⟶ H) (hp : IsQuasiSeparated B S hS p)
    (hq : IsQuasiSeparated B S hS q) : IsQuasiSeparated B S hS (p ≫ q) :=
  isQuasiSeparated_of_diagonalProp_quasiCompact B S hS <| DiagonalProp.comp B S hS
    (diagonalProp_quasiCompact_of_isQuasiSeparated B S hS
      (relativelyRepresentable_pullbackDiagonal B S hS p hF) hp)
    (diagonalProp_quasiCompact_of_isQuasiSeparated B S hS
      (relativelyRepresentable_pullbackDiagonal B S hS q hG) hq)

/-- Quasi-separated morphisms of algebraic spaces are stable under composition. -/
instance isQuasiSeparated_isStableUnderComposition :
    MorphismProperty.IsStableUnderComposition
      (fun ⦃F' G' : AlgebraicSpaces B S hS⦄ (f : F' ⟶ G') ↦ IsQuasiSeparated B S hS f.hom) where
  comp_mem {X' Y' _} k l hk hl :=
    isQuasiSeparated_comp B S hS X'.property Y'.property k.hom l.hom hk hl

/-! ### The source of a morphism -/

/-- If `f : F ⟶ G` has `DiagonalProp P` and the diagonal of `G` has `P`, then the diagonal of `F`
has `P`. -/
private theorem presheaf_diag_of_diagonalProp {P : MorphismProperty Scheme.{u}}
    [P.IsMultiplicative] [P.IsStableUnderBaseChange] {f : F ⟶ G}
    (hG : (MorphismProperty.inverseImage P (BigFppfOver.toScheme B S hS)).presheaf (diag G))
    (hf : DiagonalProp B S hS P f) :
    (MorphismProperty.inverseImage P (BigFppfOver.toScheme B S hS)).presheaf (diag F) :=
  have : P.RespectsIso := MorphismProperty.IsStableUnderBaseChange.respectsIso
  (diagonalProp_iff_diag_of_isTerminal B S hS terminalIsTerminal _).1 <|
    DiagonalProp.comp B S hS hf
      ((diagonalProp_iff_diag_of_isTerminal B S hS terminalIsTerminal (terminal.from G)).2 hG)

/-- **Stacks 04ZH, (4).** If `G` is separated over `S` and `f : F ⟶ G` is separated, then `F` is
separated over `S`. -/
@[stacks 04ZH "part (4)"]
theorem isSeparatedOver_of_isSeparated {f : F ⟶ G} (hG : IsSeparatedOver B S hS G)
    (hf : IsSeparated B S hS f) : IsSeparatedOver B S hS F :=
  presheaf_diag_of_diagonalProp B S hS hG hf


/-- **Stacks 04ZH, (1).** If `G` is separated and `f : F ⟶ G` is separated, then `F` is separated.
-/
@[stacks 04ZH "part (1)"]
theorem isAbsolutelySeparated_of_isSeparated {f : F ⟶ G}
    (hG : IsAbsolutelySeparated B S hS G) (hf : IsSeparated B S hS f) :
    IsAbsolutelySeparated B S hS F :=
  isSeparatedOver_of_isSeparated B (⊤_ Scheme.{u}) B.contains_terminal hG
    (isSeparated_relocalize B S hS B.contains_terminal
      (⟨terminal.from S⟩ : B.obj hS ⟶ B.obj B.contains_terminal) hf)

/-- **Stacks 04ZH, (2).** If `G` is quasi-separated and `f : F ⟶ G` is quasi-separated, then `F` is
quasi-separated. -/
@[stacks 04ZH "part (2)"]
theorem isAbsolutelyQuasiSeparated_of_isQuasiSeparated (hF : IsAlgebraicSpace B S hS F)
    {f : F ⟶ G} (hG : IsAbsolutelyQuasiSeparated B S hS G)
    (hf : IsQuasiSeparated B S hS f) : IsAbsolutelyQuasiSeparated B S hS F :=
  have : MorphismProperty.RespectsIso (@AlgebraicGeometry.QuasiCompact.{u}) :=
    MorphismProperty.IsStableUnderBaseChange.respectsIso
  presheaf_diag_of_diagonalProp B (⊤_ Scheme.{u}) B.contains_terminal hG
    (DiagonalProp.relocalize B S hS B.contains_terminal
      (⟨terminal.from S⟩ : B.obj hS ⟶ B.obj B.contains_terminal)
      (diagonalProp_quasiCompact_of_isQuasiSeparated B S hS
        (relativelyRepresentable_pullbackDiagonal B S hS f hF) hf))

/-! ### The absolute axioms and the axioms over the base -/

/-- If the absolute diagonal of an algebraic space `F` has `P`, then so does the diagonal of `F`
over `S`. -/
private theorem presheaf_diag_of_viewOverIntegers {P : MorphismProperty Scheme.{u}}
    [P.RespectsIso] (hF : IsAlgebraicSpace B S hS F)
    (h : (MorphismProperty.inverseImage P
      (BigFppfOver.toScheme B (⊤_ Scheme.{u}) B.contains_terminal)).presheaf
      (diag (viewOverIntegers B S hS F))) :
    (MorphismProperty.inverseImage P (BigFppfOver.toScheme B S hS)).presheaf (diag F) :=
  (diagonalProp_iff_diag_of_isTerminal B S hS terminalIsTerminal (terminal.from F)).1 <|
    DiagonalProp.of_relocalize B S hS B.contains_terminal
      (⟨terminal.from S⟩ : B.obj hS ⟶ B.obj B.contains_terminal)
      (relativelyRepresentable_pullbackDiagonal B S hS (terminal.from F) hF)
      (presheaf_pullbackDiagonal_of_diag B (⊤_ Scheme.{u}) B.contains_terminal _ _ h)

/-- **Stacks 04ZI, (1).** A separated algebraic space is separated over `S`. -/
@[stacks 04ZI "part (1)"]
theorem isSeparatedOver_of_isAbsolutelySeparated (hF : IsAlgebraicSpace B S hS F)
    (h : IsAbsolutelySeparated B S hS F) : IsSeparatedOver B S hS F :=
  have : MorphismProperty.RespectsIso (@AlgebraicGeometry.IsClosedImmersion.{u}) :=
    MorphismProperty.IsStableUnderBaseChange.respectsIso
  presheaf_diag_of_viewOverIntegers B S hS hF h

/-- **Stacks 04ZI, (3).** A quasi-separated algebraic space is quasi-separated over `S`. -/
@[stacks 04ZI "part (3)"]
theorem isQuasiSeparatedOver_of_isAbsolutelyQuasiSeparated (hF : IsAlgebraicSpace B S hS F)
    (h : IsAbsolutelyQuasiSeparated B S hS F) : IsQuasiSeparatedOver B S hS F :=
  have : MorphismProperty.RespectsIso (@AlgebraicGeometry.QuasiCompact.{u}) :=
    MorphismProperty.IsStableUnderBaseChange.respectsIso
  presheaf_diag_of_viewOverIntegers B S hS hF h

/-- **Stacks 04ZI, (6).** Every morphism out of an algebraic space quasi-separated over `S` is
quasi-separated. -/
@[stacks 04ZI "part (6)"]
theorem isQuasiSeparated_of_isQuasiSeparatedOver (hF : IsQuasiSeparatedOver B S hS F)
    (p : F ⟶ G) : IsQuasiSeparated B S hS p :=
  isQuasiSeparated_of_diagonalProp_quasiCompact B S hS
    (presheaf_pullbackDiagonal_of_diag B S hS p _ hF)

end AlgebraicGeometry.Space

end
