/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Chow/UniversalPrincipalDivisor.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Mathlib.AlgebraicGeometry.Morphisms.SchemeTheoreticallyDominant
public import SchemeTheory.ChowHomologyAndChernClasses.FibreCycles.SectionRange
public import Mathlib.AlgebraicGeometry.AffineSpace
public import Mathlib.AlgebraicGeometry.Birational.RationalMap
public import Mathlib.AlgebraicGeometry.Limits
public import Preliminaries.Tags.StacksAttribute
public import SchemeTheory.Schemes.Glueing.ProjectiveLineProper

/-!
# Sections and the affine chart of the relative projective line

Let `ℙ¹_S` be the relative projective line over a scheme `S`. It is proper over `S`. An integral
point `e` of `ℙ¹_ℤ` gives a section `S ⟶ ℙ¹_S`, which is a closed immersion, and the first chart of
`ℙ¹_ℤ` gives an open immersion `𝔸¹_S ⟶ ℙ¹_S`. Both are base changes along the projection
`ℙ¹_S ⟶ ℙ¹_ℤ`, so their images are preimages.

## Main definitions

* `DCAG.Chow.lineConstantSection`: the section `S ⟶ ℙ¹_S` of an integral point of `ℙ¹_ℤ`.
* `DCAG.Chow.affineChart`: the morphism `𝔸¹_S ⟶ ℙ¹_S`.

## Main results

* `DCAG.Chow.isProper_relativeProjectiveLine_over` and
  `DCAG.Chow.isProper_projectiveLineProduct_fst`: `ℙ¹_S ⟶ S` and `X ×_S ℙ¹_S ⟶ X` are proper.
* `DCAG.Chow.isOpenImmersion_affineChart`: `𝔸¹_S ⟶ ℙ¹_S` is an open immersion.
* `DCAG.Chow.isClosedImmersion_lineConstantSection`: a constant section of `ℙ¹_S ⟶ S` is a closed
  immersion.
* `DCAG.Chow.range_affineChart` and `DCAG.Chow.range_lineConstantSection`: their images.

## References

* [Stacks Project, Tag 02RQ](https://stacks.math.columbia.edu/tag/02RQ)
* [Stacks Project, Tag 02S5](https://stacks.math.columbia.edu/tag/02S5)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace

universe u

namespace DCAG.Chow

/-! ### Properness of the relative projective line -/

/-- The relative projective line is proper over its base. -/
instance isProper_relativeProjectiveLine_over (S : Scheme.{u}) :
    IsProper (relativeProjectiveLine S ↘ S) := by
  rw [relativeProjectiveLine_over_hom]
  infer_instance

/-- The family `X ×_S ℙ¹_S` is proper over `X`. -/
instance isProper_projectiveLineProduct_fst {X S : Scheme.{u}} (f : X ⟶ S) :
    IsProper (pullback.fst f (relativeProjectiveLine S ↘ S)) :=
  inferInstance

/-! ### The sections of `ℙ¹_S` over `S` -/

/-- The section `S ⟶ ℙ¹_S` determined by an integral point `e` of `ℙ¹_ℤ`. -/
def lineConstantSection (S : Scheme.{u})
    (e : (⊤_ Scheme.{u}) ⟶ projectiveLine (ULift.{u} ℤ)) :
    S ⟶ relativeProjectiveLine S :=
  pullback.lift (𝟙 S) (terminal.from S ≫ e) (by simp)

/-- A constant section really is a section of `ℙ¹_S ⟶ S`. -/
@[simp]
theorem lineConstantSection_comp (S : Scheme.{u})
    (e : (⊤_ Scheme.{u}) ⟶ projectiveLine (ULift.{u} ℤ)) :
    lineConstantSection S e ≫ (relativeProjectiveLine S ↘ S) = 𝟙 S := by
  change lineConstantSection S e ≫ pullback.fst _ _ = _
  exact pullback.lift_fst _ _ _

/-- A constant section of `ℙ¹_S ⟶ S` is a closed immersion: it is a section of a separated
morphism. -/
instance isClosedImmersion_lineConstantSection (S : Scheme.{u})
    (e : (⊤_ Scheme.{u}) ⟶ projectiveLine (ULift.{u} ℤ)) :
    IsClosedImmersion (lineConstantSection S e) := by
  have hsep : IsSeparated (relativeProjectiveLine S ↘ S) := inferInstance
  have : IsClosedImmersion (lineConstantSection S e ≫ (relativeProjectiveLine S ↘ S)) := by
    rw [lineConstantSection_comp]
    infer_instance
  exact IsClosedImmersion.of_comp _ (relativeProjectiveLine S ↘ S)

/-! ### The affine chart of `ℙ¹_S` and its coordinate -/

/-- The affine line `𝔸¹_S` over `S`, as the base change of the coordinate chart of `ℙ¹_ℤ`. -/
abbrev affineLineOver (S : Scheme.{u}) : Scheme.{u} :=
  pullback (terminal.from S) (terminal.from (Spec (.of (Polynomial (ULift.{u} ℤ)))))

/-- The canonical morphism `𝔸¹_S ⟶ ℙ¹_S`, the base change of the first chart of the two-chart
gluing of `ℙ¹_ℤ`. -/
def affineChart (S : Scheme.{u}) : affineLineOver S ⟶ relativeProjectiveLine S :=
  pullback.lift (pullback.fst _ _)
    (pullback.snd _ _ ≫ projectiveLineXChart (ULift.{u} ℤ)) (by simp)

/-- The affine chart lies over `S`. -/
@[simp]
theorem affineChart_comp (S : Scheme.{u}) :
    affineChart S ≫ (relativeProjectiveLine S ↘ S) = pullback.fst _ _ := by
  change affineChart S ≫ pullback.fst _ _ = _
  exact pullback.lift_fst _ _ _

/-- The affine chart is the base change of the chart `𝔸¹_ℤ ⟶ ℙ¹_ℤ` along the projection of
`ℙ¹_S` to `ℙ¹_ℤ`. -/
theorem isPullback_affineChart (S : Scheme.{u}) :
    IsPullback (affineChart S)
      (pullback.snd (terminal.from S) (terminal.from (Spec (.of (Polynomial (ULift.{u} ℤ))))))
      (pullback.snd (terminal.from S) (terminal.from (projectiveLine (ULift.{u} ℤ))))
      (projectiveLineXChart (ULift.{u} ℤ)) := by
  refine IsPullback.of_right (h₁₂ := pullback.fst (terminal.from S)
      (terminal.from (projectiveLine (ULift.{u} ℤ)))) ?_ (pullback.lift_snd _ _ _)
    (IsPullback.of_hasPullback _ _)
  rw [show affineChart S ≫ pullback.fst (terminal.from S)
      (terminal.from (projectiveLine (ULift.{u} ℤ))) = pullback.fst _ _ from affineChart_comp S,
    show projectiveLineXChart (ULift.{u} ℤ) ≫ terminal.from (projectiveLine (ULift.{u} ℤ)) =
      terminal.from (Spec (.of (Polynomial (ULift.{u} ℤ)))) from terminal.hom_ext _ _]
  exact IsPullback.of_hasPullback _ _

/-- The affine chart is an open immersion. -/
instance isOpenImmersion_affineChart (S : Scheme.{u}) : IsOpenImmersion (affineChart S) :=
  MorphismProperty.IsStableUnderBaseChange.of_isPullback (P := @IsOpenImmersion)
    (isPullback_affineChart S).flip inferInstance

/-- In a pullback square, the image of the first projection is the preimage of the image of the
second structure morphism. -/
private theorem range_eq_preimage_range_of_isPullback {P X Y Z : Scheme.{u}} {fst : P ⟶ X}
    {snd : P ⟶ Y} {f : X ⟶ Z} {g : Y ⟶ Z} (h : IsPullback fst snd f g) :
    Set.range fst = f ⁻¹' Set.range g := by
  rw [← h.isoPullback_hom_fst, range_comp_scheme, (surjective_of_isIso h.isoPullback.hom).range_eq,
    Set.image_univ, Scheme.Pullback.range_fst]

/-- The image of the affine chart is the preimage of the first chart of `ℙ¹_ℤ`. -/
theorem range_affineChart (S : Scheme.{u}) :
    Set.range (affineChart S) =
      pullback.snd (terminal.from S) (terminal.from (projectiveLine (ULift.{u} ℤ))) ⁻¹'
        Set.range (projectiveLineXChart (ULift.{u} ℤ)) :=
  range_eq_preimage_range_of_isPullback (isPullback_affineChart S)

/-! ### The two distinguished divisors of `ℙ¹_S` -/

/-- A constant section of `ℙ¹_S ⟶ S` is the base change of the corresponding integral point of
`ℙ¹_ℤ` along the projection of `ℙ¹_S` to `ℙ¹_ℤ`. -/
theorem isPullback_lineConstantSection (S : Scheme.{u})
    (e : (⊤_ Scheme.{u}) ⟶ projectiveLine (ULift.{u} ℤ)) :
    IsPullback (lineConstantSection S e) (terminal.from S)
      (pullback.snd (terminal.from S) (terminal.from (projectiveLine (ULift.{u} ℤ)))) e := by
  refine IsPullback.of_right (h₁₂ := pullback.fst (terminal.from S)
      (terminal.from (projectiveLine (ULift.{u} ℤ)))) ?_ (pullback.lift_snd _ _ _)
    (IsPullback.of_hasPullback _ _)
  rw [show lineConstantSection S e ≫ pullback.fst (terminal.from S)
      (terminal.from (projectiveLine (ULift.{u} ℤ))) = 𝟙 S from lineConstantSection_comp S e,
    show e ≫ terminal.from (projectiveLine (ULift.{u} ℤ)) = 𝟙 (⊤_ Scheme.{u}) from
      terminal.hom_ext _ _]
  exact IsPullback.of_horiz_isIso ⟨terminal.hom_ext _ _⟩

/-- The image of a constant section of `ℙ¹_S ⟶ S` is the preimage of the image of the
corresponding integral point of `ℙ¹_ℤ`. -/
theorem range_lineConstantSection (S : Scheme.{u})
    (e : (⊤_ Scheme.{u}) ⟶ projectiveLine (ULift.{u} ℤ)) :
    Set.range (lineConstantSection S e) =
      pullback.snd (terminal.from S) (terminal.from (projectiveLine (ULift.{u} ℤ))) ⁻¹'
        Set.range e :=
  range_eq_preimage_range_of_isPullback (isPullback_lineConstantSection S e)

end DCAG.Chow

end
