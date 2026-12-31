/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Limits/NoetherianApproximationStep.lean
StacksFrontier/AlgebraicGeometry/Spaces/Limits/NoetherianApproximationInduction.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; merged from the files above and
reduced to the declarations that this library needs; names, documentation, imports and proofs
revised to its conventions.
-/
module

public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.FinitePresentationLimit
public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.GluedEtaleQuotient
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.FiniteTypeTfae

/-!
# Algebraic spaces of finite type over the integers

An algebraic space over `Spec ℤ` with a surjective étale chart by a quasi-compact scheme of finite
type over `ℤ` is of finite type over `ℤ`. This applies to the étale quotients `V/R`.

## Main results

* `AlgebraicGeometry.Space.GluedEtaleQuotient.isAbsolutelyQuasiSeparated_terminal`: the terminal
  presheaf on the big fppf site of `Spec ℤ` is a quasi-separated algebraic space.
* `AlgebraicGeometry.Space.GluedEtaleQuotient.isFiniteType_of_chart`: an algebraic space over
  `Spec ℤ` with a surjective étale chart from a quasi-compact scheme locally of finite type over
  `Spec ℤ` is of finite type over `Spec ℤ`.
* `AlgebraicGeometry.Space.GluedEtaleQuotient.isFiniteType_quotient`: a glued étale quotient of a
  quasi-compact scheme of finite type over `Spec ℤ` is of finite type over `Spec ℤ`.

## References

* [Stacks Project, Tag 07SU](https://stacks.math.columbia.edu/tag/07SU)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite

universe u

namespace AlgebraicGeometry.Space.GluedEtaleQuotient

variable {B : BigFppfSite.{u}}

/-! ### Diagrams of the site over `Spec ℤ` -/

/-- The terminal scheme is terminal among the schemes of the site. -/
def isTerminalObjTerminal : IsTerminal (B.obj B.contains_terminal) :=
  IsTerminal.ofUniqueHom (fun Y ↦ B.inclusion.preimage (terminal.from (B.inclusion.obj Y)))
    (fun _ _ ↦ B.inclusion.map_injective (terminal.hom_ext _ _))

/-- A diagram of schemes contained in the site, regarded as a diagram in the site over `Spec ℤ`. -/
def liftDiagram {J : Type*} [Category J] (F : J ⥤ Scheme.{u}) (hF : ∀ j, B.Contains (F.obj j)) :
    J ⥤ BigFppfOver B (⊤_ Scheme.{u}) B.contains_terminal :=
  ObjectProperty.lift _ F hF ⋙
    (Over.equivalenceOfIsTerminal (isTerminalObjTerminal)).inverse

/-- The underlying morphism of schemes of `(liftDiagram F hF).map g` is `F.map g`. -/
@[simp]
theorem toScheme_map_liftDiagram {J : Type*} [Category J] (F : J ⥤ Scheme.{u})
    (hF : ∀ j, B.Contains (F.obj j)) {a b : J} (g : a ⟶ b) :
    (BigFppfOver.toScheme B (⊤_ Scheme.{u}) B.contains_terminal).map ((liftDiagram F hF).map g) =
      F.map g :=
  rfl

/-- Over `Spec ℤ`, a cone of the site whose underlying cone of schemes is a limit cone is a limit
cone. -/
def isLimitOfIsLimitToScheme {J : Type*} [Category J]
    {F : J ⥤ BigFppfOver B (⊤_ Scheme.{u}) B.contains_terminal}
    {c : Cone F} (hc : IsLimit
      ((BigFppfOver.toScheme B (⊤_ Scheme.{u}) B.contains_terminal).mapCone c)) :
    IsLimit c :=
  IsLimit.ofFaithful (BigFppfOver.toScheme B (⊤_ Scheme.{u}) B.contains_terminal) hc
    (fun s ↦ homOfScheme (hc.lift
      ((BigFppfOver.toScheme B (⊤_ Scheme.{u}) B.contains_terminal).mapCone s)))
    (fun _ ↦ toScheme_map_homOfScheme _)

/-! ### Finite type over `Spec ℤ` -/

/-- An isomorphism of presheaves on the site has every relatively representable property given by a
multiplicative property of schemes which is stable under base change. -/
theorem presheaf_inverseImage_of_isIso {P : MorphismProperty Scheme.{u}}
    [P.IsStableUnderBaseChange] [P.IsMultiplicative]
    {F G : (BigFppfOver B (⊤_ Scheme.{u}) B.contains_terminal)ᵒᵖ ⥤ Type u}
    (e : F ⟶ G) [IsIso e] :
    (P.inverseImage (BigFppfOver.toScheme B (⊤_ Scheme.{u}) B.contains_terminal)).presheaf e :=
  have := MorphismProperty.IsStableUnderBaseChange.respectsIso (P := P)
  presheaf_of_isIso B (⊤_ Scheme.{u}) B.contains_terminal
    (MorphismProperty.RespectsIso.inverseImage _ _)
    (fun _ ↦ by simpa using P.id_mem _) e

/-- An object of the site with an étale morphism to an algebraic space of finite type over `Spec ℤ`
is locally of finite type over `Spec ℤ`. -/
theorem locallyOfFiniteType_of_etale
    {Y : (BigFppfOver B (⊤_ Scheme.{u}) B.contains_terminal)ᵒᵖ ⥤ Type u}
    (hY : IsFiniteType B (⊤_ Scheme.{u}) B.contains_terminal
      (terminal.from (viewOverIntegers B (⊤_ Scheme.{u}) B.contains_terminal Y)))
    {W : BigFppfOver B (⊤_ Scheme.{u}) B.contains_terminal} (w : yoneda.obj W ⟶ Y)
    (hw : (MorphismProperty.inverseImage (@Etale.{u} : MorphismProperty Scheme.{u})
      (BigFppfOver.toScheme B (⊤_ Scheme.{u}) B.contains_terminal)).presheaf w) :
    LocallyOfFiniteType (terminal.from
      ((BigFppfOver.toScheme B (⊤_ Scheme.{u}) B.contains_terminal).obj W)) := by
  let O : BigFppfOver B (⊤_ Scheme.{u}) B.contains_terminal :=
    Over.mk (𝟙 (B.obj B.contains_terminal))
  have hterm : IsTerminal (yoneda.obj O) :=
    (Over.mkIdTerminal (X := B.obj B.contains_terminal)).isTerminalObj yoneda _
  let eT := hterm.uniqueUpToIso terminalIsTerminal
  have hlft := (isFiniteType_terminal_of_isFiniteType_viewOverIntegers B hY).1
  have hO : (MorphismProperty.inverseImage (@Etale.{u} : MorphismProperty Scheme.{u})
      (BigFppfOver.toScheme B (⊤_ Scheme.{u}) B.contains_terminal)).presheaf eT.hom :=
    presheaf_inverseImage_of_isIso eT.hom
  have := hlft W O w eT.hom (homOfScheme (X := W) (Y := O) (terminal.from _)) hw hO
    (terminal.hom_ext _ _)
  rwa [toScheme_map_homOfScheme] at this

/-- The representable presheaf of the identity object is terminal. -/
private def isTerminalYonedaObjMkId :
    IsTerminal (yoneda.obj
      (Over.mk (𝟙 (B.obj B.contains_terminal)) :
        BigFppfOver B (⊤_ Scheme.{u}) B.contains_terminal)) :=
  (Over.mkIdTerminal (X := B.obj B.contains_terminal)).isTerminalObj yoneda _

/-- The terminal presheaf on the big fppf site of `Spec ℤ` is a quasi-separated algebraic space. -/
theorem isAbsolutelyQuasiSeparated_terminal :
    IsAbsolutelyQuasiSeparated B (⊤_ Scheme.{u}) B.contains_terminal
      (⊤_ ((BigFppfOver B (⊤_ Scheme.{u}) B.contains_terminal)ᵒᵖ ⥤ Type u)) := by
  have hTaff : IsAffine (⊤_ Scheme.{u}) :=
    IsAffine.of_isIso (specULiftZIsTerminal.{u}.uniqueUpToIso terminalIsTerminal).inv
  refine isAbsolutelyQuasiSeparated_of_isQuasiSeparatedScheme B
    (⊤_ Scheme.{u}) B.contains_terminal _
    ⟨Over.mk (𝟙 (B.obj B.contains_terminal)), ?_, ⟨Functor.representableByEquiv.symm
      (isTerminalYonedaObjMkId.uniqueUpToIso terminalIsTerminal)⟩⟩
  change QuasiSeparatedSpace (⊤_ Scheme.{u})
  infer_instance

variable {U : (BigFppfOver B (⊤_ Scheme.{u}) B.contains_terminal)ᵒᵖ ⥤ Type u}
  {W V : BigFppfOver B (⊤_ Scheme.{u}) B.contains_terminal}
  (w : yoneda.obj W ⟶ U)
  (hw : (MorphismProperty.inverseImage (@Etale.{u} : MorphismProperty Scheme.{u})
    (BigFppfOver.toScheme B (⊤_ Scheme.{u}) B.contains_terminal)).presheaf w)
  (ι : W ⟶ V)
  [AlgebraicGeometry.IsOpenImmersion
    ((BigFppfOver.toScheme B (⊤_ Scheme.{u}) B.contains_terminal).map ι)]

/-- An algebraic space over `Spec ℤ` with a surjective étale chart from a quasi-compact scheme
locally of finite type over `Spec ℤ` is of finite type over `Spec ℤ`. -/
theorem isFiniteType_of_chart {Xs : (BigFppfOver B (⊤_ Scheme.{u}) B.contains_terminal)ᵒᵖ ⥤ Type u}
    (hX : IsAlgebraicSpace B (⊤_ Scheme.{u}) B.contains_terminal Xs) (a : yoneda.obj V ⟶ Xs)
    (ha : (MorphismProperty.presheaf (MorphismProperty.inverseImage
      (@Etale.{u} : MorphismProperty Scheme.{u})
      (BigFppfOver.toScheme B (⊤_ Scheme.{u}) B.contains_terminal))) a)
    (has : (MorphismProperty.presheaf (MorphismProperty.inverseImage
      (@Surjective.{u} : MorphismProperty Scheme.{u})
        (BigFppfOver.toScheme B (⊤_ Scheme.{u}) B.contains_terminal))) a)
    [hVc : CompactSpace ((BigFppfOver.toScheme B (⊤_ Scheme.{u}) B.contains_terminal).obj V)]
    (hV : LocallyOfFiniteType
      (terminal.from ((BigFppfOver.toScheme B (⊤_ Scheme.{u}) B.contains_terminal).obj V))) :
    IsFiniteType B (⊤_ Scheme.{u}) B.contains_terminal
      (terminal.from (viewOverIntegers B (⊤_ Scheme.{u}) B.contains_terminal Xs)) := by
  let O : BigFppfOver B (⊤_ Scheme.{u}) B.contains_terminal :=
    Over.mk (𝟙 (B.obj B.contains_terminal))
  let eT := (isTerminalYonedaObjMkId (B := B)).uniqueUpToIso terminalIsTerminal
  have hXqc : IsQuasiCompactSpace B (⊤_ Scheme.{u}) B.contains_terminal Xs :=
    isQuasiCompactSpace_of_isSurjective B (⊤_ Scheme.{u}) B.contains_terminal
      (isAlgebraicSpace_yoneda B (⊤_ Scheme.{u}) B.contains_terminal V) hX _
      (isSurjective_of_presheafSurjective B (⊤_ Scheme.{u}) B.contains_terminal _ has)
      (isQuasiCompactSpace_yoneda_obj B (⊤_ Scheme.{u}) B.contains_terminal hVc)
  have hlft : IsLocallyOfFiniteType B (⊤_ Scheme.{u}) B.contains_terminal (terminal.from Xs) := by
    refine isLocallyOfFiniteType_of_holdsOnSurjectiveEtaleChart B _ B.contains_terminal
      ⟨V, O, a, eT.hom, homOfScheme (X := V) (Y := O) (terminal.from _),
        ha, ?_, has, terminal.hom_ext _ _, ?_⟩
    · exact presheaf_of_isIso B (⊤_ Scheme.{u}) B.contains_terminal
        (MorphismProperty.RespectsIso.inverseImage _ _) (fun _ ↦ by
          change Etale ((BigFppfOver.toScheme B (⊤_ Scheme.{u}) B.contains_terminal).map (𝟙 _))
          rw [CategoryTheory.Functor.map_id]
          infer_instance) eT.hom
    · rw [toScheme_map_homOfScheme]
      exact hV
  have hqc : IsQuasiCompact B (⊤_ Scheme.{u}) B.contains_terminal (terminal.from Xs) :=
    isQuasiCompact_of_isQuasiCompactSpace B (⊤_ Scheme.{u}) B.contains_terminal
      (isAlgebraicSpace_terminal B _ _) isAbsolutelyQuasiSeparated_terminal hXqc _
  let e := Space.selfIsoViewOverIntegers B Xs
  refine ⟨(isLocallyOfFiniteType_terminal_iff_of_iso B _ B.contains_terminal e).mp hlft, ?_⟩
  have hsq : IsPullback e.inv
    (terminal.from (viewOverIntegers B (⊤_ Scheme.{u}) B.contains_terminal _))
      (terminal.from Xs)
      (𝟙 (⊤_ ((BigFppfOver B (⊤_ Scheme.{u}) B.contains_terminal)ᵒᵖ ⥤ Type u))) :=
    IsPullback.of_horiz_isIso ⟨terminal.hom_ext _ _⟩
  exact isQuasiCompact_of_isPullback B (⊤_ Scheme.{u}) B.contains_terminal hsq hqc

/-- A glued étale quotient of a quasi-compact scheme of finite type over `Spec ℤ` is of finite type
over `Spec ℤ`. -/
theorem isFiniteType_quotient
    [CompactSpace ((BigFppfOver.toScheme B (⊤_ Scheme.{u}) B.contains_terminal).obj V)]
    (hV : LocallyOfFiniteType
      (terminal.from ((BigFppfOver.toScheme B (⊤_ Scheme.{u}) B.contains_terminal).obj V))) :
    IsFiniteType B (⊤_ Scheme.{u}) B.contains_terminal
      (terminal.from (viewOverIntegers B (⊤_ Scheme.{u}) B.contains_terminal (quotient w hw ι))) :=
  isFiniteType_of_chart (isAlgebraicSpace_quotient w hw ι) (qmap w hw ι) (qmap_etale w hw ι)
    (qmap_surjective w hw ι) hV

end AlgebraicGeometry.Space.GluedEtaleQuotient

end
