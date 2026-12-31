/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Limits/FinitePresentationLimit.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.Spaces.AffineLimitExistence
public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.Spaces.NoetherianApproximation
public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.Spaces.RelativeApproximation
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.EtaleChartRespectsIso
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.UniversallyClosed
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.FiniteEtaleAtlasQuasiSeparated

/-!
# Algebraic spaces of finite type over `Spec ℤ`

An algebraic space over `Spec ℤ` whose structure morphism is of finite type is quasi-compact and
locally Noetherian. A presheaf on the big fppf site of `Spec ℤ` is isomorphic to its view over the
terminal scheme, and one is of finite type if and only if the other is.

## Main definitions

* `AlgebraicGeometry.Space.selfIsoViewOverIntegers`: a presheaf on the big fppf site of the
  terminal scheme is isomorphic to its own view over the terminal scheme.

## Main results

* `AlgebraicGeometry.Space.isFiniteType_terminal_of_isFiniteType_viewOverIntegers`: an algebraic
  space over the terminal scheme whose view over the terminal scheme is of finite type over it is
  itself of finite type over it.
* `AlgebraicGeometry.Space.isQuasiCompactSpace_of_isFiniteType_terminal`: an algebraic space of
  finite type over `Spec ℤ` is quasi-compact.

## References

* [Stacks Project, Tag 03E6](https://stacks.math.columbia.edu/tag/03E6)
* [Stacks Project, Tag 03BS](https://stacks.math.columbia.edu/tag/03BS)
* [Stacks Project, Tag 03XF](https://stacks.math.columbia.edu/tag/03XF)
* [Stacks Project, Tag 0GS3](https://stacks.math.columbia.edu/tag/0GS3)
* [Stacks Project, Tag 09NS](https://stacks.math.columbia.edu/tag/09NS)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite

universe u

namespace AlgebraicGeometry.Space

/-! ### The view over `Spec ℤ` of a space over `Spec ℤ` -/

section Terminal

variable (B : BigFppfSite.{u})

/-- A presheaf on the big fppf site of the terminal scheme is isomorphic to its own view over the
terminal scheme. -/
def selfIsoViewOverIntegers (F : (BigFppfOver B (⊤_ Scheme.{u}) B.contains_terminal)ᵒᵖ ⥤ Type u) :
    F ≅ viewOverIntegers B (⊤_ Scheme.{u}) B.contains_terminal F :=
  have hg : (𝟙 (B.obj B.contains_terminal) : B.obj B.contains_terminal ⟶ B.obj B.contains_terminal)
    =
      (⟨terminal.from (⊤_ Scheme.{u})⟩ : B.obj B.contains_terminal ⟶ B.obj B.contains_terminal) :=
    B.inclusion.map_injective (terminal.hom_ext _ _)
  let hrestrict : (𝟭 ((Over (B.obj B.contains_terminal))ᵒᵖ ⥤ Type u)) ≅
      OverShriek.relocalizeRestrict (𝟙 (B.obj B.contains_terminal)) :=
    (Functor.whiskeringLeft (Over (B.obj B.contains_terminal))ᵒᵖ
      (Over (B.obj B.contains_terminal))ᵒᵖ (Type u)).mapIso
      (NatIso.op (Over.mapId (B.obj B.contains_terminal)))
  let hfunctor : OverShriek.relocalizePresheafFunctor (𝟙 (B.obj B.contains_terminal)) ≅
      𝟭 ((Over (B.obj B.contains_terminal))ᵒᵖ ⥤ Type u) :=
    Adjunction.leftAdjointUniq (OverShriek.relocalizeAdjunction (𝟙 (B.obj B.contains_terminal)))
      (Adjunction.id.ofNatIsoRight hrestrict)
  (hfunctor.app F).symm ≪≫
    eqToIso (congrArg (fun m ↦ (OverShriek.relocalizePresheafFunctor m).obj F) hg)

variable {F : (BigFppfOver B (⊤_ Scheme.{u}) B.contains_terminal)ᵒᵖ ⥤ Type u}

/-- An algebraic space over the terminal scheme whose view over the terminal scheme is of finite
type over it is itself of finite type over it. -/
theorem isFiniteType_terminal_of_isFiniteType_viewOverIntegers
    (h : IsFiniteType B (⊤_ Scheme.{u}) B.contains_terminal
      (terminal.from (viewOverIntegers B (⊤_ Scheme.{u}) B.contains_terminal F))) :
    IsFiniteType B (⊤_ Scheme.{u}) B.contains_terminal (terminal.from F) := by
  refine ⟨(isLocallyOfFiniteType_terminal_iff_of_iso B (⊤_ Scheme.{u}) B.contains_terminal
    (selfIsoViewOverIntegers B F)).mpr h.1, ?_⟩
  have hsq : IsPullback (selfIsoViewOverIntegers B F).hom (terminal.from F)
      (terminal.from (viewOverIntegers B (⊤_ Scheme.{u}) B.contains_terminal F))
      (𝟙 (⊤_ ((BigFppfOver B (⊤_ Scheme.{u}) B.contains_terminal)ᵒᵖ ⥤ Type u))) :=
    IsPullback.of_horiz_isIso ⟨terminal.hom_ext _ _⟩
  exact isQuasiCompact_of_isPullback B (⊤_ Scheme.{u}) B.contains_terminal hsq h.2

/-- The presheaf represented by the identity of the base is isomorphic to the terminal presheaf. -/
private def yonedaMkIdIsoTerminal :
    yoneda.obj (Over.mk (𝟙 (B.obj B.contains_terminal)) :
      BigFppfOver B (⊤_ Scheme.{u}) B.contains_terminal) ≅
      ⊤_ ((BigFppfOver B (⊤_ Scheme.{u}) B.contains_terminal)ᵒᵖ ⥤ Type u) :=
  ((Over.mkIdTerminal (X := B.obj B.contains_terminal)).isTerminalObj yoneda _).uniqueUpToIso
    terminalIsTerminal

/-- An algebraic space of finite type over `Spec ℤ` is quasi-compact. -/
theorem isQuasiCompactSpace_of_isFiniteType_terminal
    (h : IsFiniteType B (⊤_ Scheme.{u}) B.contains_terminal (terminal.from F)) :
    IsQuasiCompactSpace B (⊤_ Scheme.{u}) B.contains_terminal F := by
  have hTaff : IsAffine (⊤_ Scheme.{u}) :=
    IsAffine.of_isIso (specULiftZIsTerminal.{u}.uniqueUpToIso terminalIsTerminal).inv
  have hTqc : IsQuasiCompactSpace B (⊤_ Scheme.{u}) B.contains_terminal
      (⊤_ ((BigFppfOver B (⊤_ Scheme.{u}) B.contains_terminal)ᵒᵖ ⥤ Type u)) :=
    isQuasiCompactSpace_of_iso B (⊤_ Scheme.{u}) B.contains_terminal
      (yonedaMkIdIsoTerminal B)
      (isQuasiCompactSpace_yoneda_of_isAffine B (⊤_ Scheme.{u}) B.contains_terminal
        (Over.mk (𝟙 (B.obj B.contains_terminal))) hTaff)
  have hpb := h.2 (⊤_ ((BigFppfOver B (⊤_ Scheme.{u}) B.contains_terminal)ᵒᵖ ⥤ Type u))
    (isAlgebraicSpace_terminal B (⊤_ Scheme.{u}) B.contains_terminal) hTqc (𝟙 _)
  exact isQuasiCompactSpace_of_iso B (⊤_ Scheme.{u}) B.contains_terminal
    (asIso (pullback.snd (𝟙 (⊤_ ((BigFppfOver B (⊤_ Scheme.{u}) B.contains_terminal)ᵒᵖ ⥤ Type u)))
      (terminal.from F))) hpb

end Terminal

end AlgebraicGeometry.Space

end
