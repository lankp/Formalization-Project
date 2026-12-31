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
# The graph of a rational function in `X ×_S ℙ¹_S`

Let `f : X ⟶ S` and let `s` be a section of `𝒪_X` over an open `U ⊆ X`. Because the first
affine chart of the projective line is `Spec ℤ[T]`, the section `s` is the coordinate of a
morphism `U ⟶ 𝔸¹_S ⟶ ℙ¹_S` over `S`, and pairing it with the inclusion `U ⟶ X` gives the
*graph* `U ⟶ X ×_S ℙ¹_S`. The scheme-theoretic image `Y` of the graph is the closure of the
graph, and this file constructs it together with its two projections `p : Y ⟶ X`,
`q : Y ⟶ ℙ¹_S`, the open `p⁻¹(U) ⊆ Y`, and the pullbacks `Y₀ = q⁻¹D₀`, `Y_∞ = q⁻¹D_∞` of the
two distinguished divisors of `ℙ¹_S`.

The divisors themselves are the kernel ideal sheaves of the zero and the infinity section
`S ⟶ ℙ¹_S`; since `ℙ¹_S ⟶ S` is separated, those sections are closed immersions, so `D₀` and
`D_∞` are genuinely the images of the sections and each is isomorphic to `S`.

Tag 02RQ asserts, for `X` integral locally of finite type over a Chow base and `s` a unit
section on a dense open, that `p` is proper, that it restricts to an isomorphism over `U`, that
the pullbacks of `D₀` and `D_∞` along `q` are defined, and that the resulting cycles compute
the principal divisor `div(s) = [Y₀] - [Y_∞]` on `Y` and, after proper pushforward along `p`,
on `X`. What is proved here is the geometry those statements are about, together with parts (1)
and (2). Part (1) holds for an arbitrary section of an arbitrary open, because `Y` is closed in
`X ×_S ℙ¹_S` and `X ×_S ℙ¹_S ⟶ X` is proper, being a base change of `ℙ¹_ℤ ⟶ Spec ℤ`. Part (2)
is proved here for `U ⟶ X` quasi-compact, which is what makes `Y` the *closure* of the graph
rather than a larger closed subscheme, and which holds in a Chow situation; see the
implementation notes.

## Main definitions

* `DCAG.Chow.lineConstantSection`: the section `S ⟶ ℙ¹_S` cut out by an integral point of
  `ℙ¹_ℤ`, with `DCAG.Chow.lineZeroSection` and `DCAG.Chow.lineInfinitySection` its two
  distinguished instances. These are the sections of `ℙ¹_S` over `S`; the sections of
  `X ×_S ℙ¹_S` over `X` of `DCAG.Chow.FibreCycles` are their pullbacks, by
  `DCAG.Chow.zeroSection_comp_snd`.
* `DCAG.AlgebraicGeometry.GenericPointDecomposition.affineLineOver`, `DCAG.Chow.affineChart`
  and `DCAG.Chow.affineCoordinate`: the affine line `𝔸¹_S`, its canonical open immersion into
  `ℙ¹_S`, and its coordinate `T₁/T₀`.

## Main results

* `DCAG.Chow.isProper_relativeProjectiveLine_over` and
  `DCAG.Chow.isProper_projectiveLineProduct_fst`: `ℙ¹_S ⟶ S` and `X ×_S ℙ¹_S ⟶ X` are
  proper.
* `DCAG.Chow.isOpenImmersion_affineChart`: `𝔸¹_S ⟶ ℙ¹_S` is an open immersion, being a base
  change of the chart `𝔸¹_ℤ ⟶ ℙ¹_ℤ`.
* `DCAG.Chow.isClosedImmersion_lineConstantSection`: a constant section of `ℙ¹_S ⟶ S` is a
  closed immersion, and `DCAG.Chow.isIso_lineZeroDivisor_over`,
  `DCAG.Chow.isIso_lineInfinityDivisor_over`: consequently `D₀ ⟶ S` and `D_∞ ⟶ S` are
  isomorphisms.

## Implementation notes

The model of the relative projective line is the glued one, `ℙ¹_S = S ×_{Spec ℤ} ℙ¹_ℤ` with
`ℙ¹_ℤ` the two-chart gluing of Tag 01JE, as constructed in
`library/SchemeTheory/ChowHomologyAndChernClasses/FibreCycles.lean`. This is the model every
neighbouring
chapter-42 statement (Tags 02S4, 02S5, 02S6) is written against, and the one Tag 02RQ needs:
nothing in the chapter uses the `Proj` model of the projective line, and no comparison between
the two models is required for any statement here.

`Y` is the scheme-theoretic image `Scheme.Hom.image` of the graph morphism. For `X` integral
the graph is reduced, so its scheme-theoretic image is its closure, which is the `Y` of the
source.

The constructions are stated for an arbitrary section of an arbitrary open; the integrality of
`X`, the density of `U` and the invertibility of the section are needed only from part (3)
onwards. In particular part (1) holds at that generality.

Part (2) is proved here for `U ⟶ X` quasi-compact. Every statement identifying `Scheme.Hom.ker`
with the sectionwise kernel — `Scheme.Hom.ker_apply`, `Scheme.Hom.support_ker`,
`Scheme.Hom.toImage_app_injective`, `AlgebraicGeometry.ker_morphismRestrict_eq_comap` — assumes the
morphism is quasi-compact, and without it `Scheme.Hom.image` need not be the closure of the range.
In a Chow situation the hypothesis is automatic, `X` being locally of finite type over a locally
Noetherian base, so that every open of `X` has quasi-compact inclusion (Tag 01OX); the statements
of Tag 02RQ in that situation are in
`StacksFrontier.AlgebraicGeometry.Chow.UniversalPrincipalDivisorCycles.GraphConstruction`. From the
hypothesis, `DCAG.Chow.quasiCompact_sectionGraph` derives quasi-compactness of the graph morphism
itself.

Properness of `p` is *not* proved by exhibiting a valuative criterion: the projection
`X ×_S ℙ¹_S ⟶ X` is a base change of `ℙ¹_ℤ ⟶ Spec ℤ`, whose properness is
`AlgebraicGeometry.projectiveLine_isProper`, and `Y ⟶ X ×_S ℙ¹_S` is a closed immersion, hence
finite, hence proper.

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
