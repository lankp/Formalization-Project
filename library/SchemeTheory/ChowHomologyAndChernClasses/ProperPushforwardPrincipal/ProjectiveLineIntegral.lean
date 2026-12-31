/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Chow/ProperPushforwardPrincipal/ProjectiveLineIntegral.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.AlgebraicGeometry.AffineSpace
public import SchemeTheory.ChowHomologyAndChernClasses.ProperPushforwardPrincipal.Basic
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Mathlib.AlgebraicGeometry.Limits
public import Mathlib.AlgebraicGeometry.Morphisms.Preimmersion
public import Mathlib.AlgebraicGeometry.ResidueField
public import SchemeTheory.Schemes.BaseChange.Points
public import Preliminaries.Tags.StacksAttribute
public import SchemeTheory.Schemes.ResidueFieldMapFromSpec
public import Mathlib.FieldTheory.FinTrdeg
public import SchemeTheory.ChowHomologyAndChernClasses.Vocabulary
public import SchemeTheory.ChowHomologyAndChernClasses.RationalEquivalenceDefs
public import Mathlib.AlgebraicGeometry.Morphisms.Finite
public import Mathlib.AlgebraicGeometry.Morphisms.SchemeTheoreticallyDominant
public import Mathlib.AlgebraicGeometry.FunctionField
public import Mathlib.AlgebraicGeometry.IdealSheaf.Subscheme
public import Mathlib.Topology.LocallyFinite
public import SchemeTheory.ChowHomologyAndChernClasses.GysinConstruction.IntegralComponent
public import Preliminaries.Topology.Dimension.Codimension
public import Preliminaries.Topology.Dimension.SpecializingSurjection
public import SchemeTheory.MorphismsOfSchemes.Chow.RelativeDimension
public import SchemeTheory.Divisors.Chow.Vocabulary.PrincipalCycle
public import Mathlib.AlgebraicGeometry.Artinian
public import Mathlib.AlgebraicGeometry.ZariskisMainTheorem
public import SchemeTheory.MorphismsOfSchemes.Dominant.IntegralSchemes
public import SchemeTheory.ChowHomologyAndChernClasses.PrincipalDivisorPushforward.StalkTransport
public import Mathlib.AlgebraicGeometry.Birational.RationalMap
public import SchemeTheory.ChowHomologyAndChernClasses.UniversalPrincipalDivisor
public import SchemeTheory.Divisors.Chow.UniversalPrincipalDivisor.InfinityCartier
public import SchemeTheory.Divisors.DivisorFlatPullback.Basic
public import Mathlib.RingTheory.Polynomial.Ideal
public import SchemeTheory.Divisors.EffectiveCartierAffineLocal
public import SchemeTheory.Divisors.RegularImmersion.FibrePrincipalDictionary
public import Mathlib.Algebra.MvPolynomial.Equiv
public import SchemeTheory.Divisors.IdealSheafSections
public import SchemeTheory.Divisors.EffectiveCartierComplement
public import Mathlib.AlgebraicGeometry.IdealSheaf.Functorial
public import SchemeTheory.GroupoidSchemes.IdealSheafComap
import Preliminaries.Tags.EgaSgaAttribute

/-!
# The relative projective line is integral

Let `S` be an integral scheme. This file proves that the relative projective line `ℙ¹_S` of
`DCAG.Chow.relativeProjectiveLine` is again integral, together with the two statements it is
assembled from: that the affine line `𝔸¹_S` of
`DCAG.AlgebraicGeometry.GenericPointDecomposition.affineLineOver` is integral, and that the two
affine charts of `ℙ¹_S` cover it and overlap.

The affine line of this development is `S ×_{Spec ℤ} Spec ℤ[T]`, where Mathlib's affine space
`AlgebraicGeometry.AffineSpace` is `S ×_{Spec ℤ} Spec ℤ[n]` for an index type `n`. For a
one-element `n` the two bases are isomorphic, so the two schemes are, and Mathlib's instance for
the affine space of an integral base transports: that is
`DCAG.AlgebraicGeometry.GenericPointDecomposition.affineLineOverIsoAffineSpace` and
`DCAG.Chow.isIntegral_affineLineOver`. The isomorphism is over `S` and matches the two
projections, so the whole affine-space API — the identification of `𝔸¹_{Spec R}` with `Spec R[T]`
among it — becomes available for
`DCAG.AlgebraicGeometry.GenericPointDecomposition.affineLineOver`.

For `ℙ¹_S` itself, reducedness is local and so follows from the cover by the two charts
(`DCAG.Chow.chartCover`). Irreducibility does not: two disjoint irreducible opens cover a
reducible space. What is needed is that the two charts meet, and they do because the point
`T = 1` of `ℙ¹_ℤ` lies on both of them. That point is `DCAG.Chow.integralOneSection`,
constructed from evaluation at `1` of Laurent polynomials, which factors the inclusion of the
punctured line; and the inclusion of the punctured line into the first chart equals its
inclusion into the second up to inversion of the coordinate, by
`AlgebraicGeometry.isPullback_projectiveLineCharts`. Base-changing the point to `S` gives the
section `DCAG.Chow.lineOneSection` of `ℙ¹_S ⟶ S` whose image lies in both charts, so the
overlap is nonempty as soon as `S` is. A dense irreducible open then forces the whole space to
be irreducible.

## Main definitions

* `DCAG.AlgebraicGeometry.GenericPointDecomposition.affineLineOverIsoAffineSpace` — `𝔸¹_S` is
  Mathlib's affine space on a one-element index type over `S`.
* `DCAG.Chow.integralOneSection` — the point `T = 1` of `ℙ¹_ℤ`, which lies on both charts.
* `DCAG.Chow.lineOneSection` — the corresponding section of `ℙ¹_S ⟶ S`.
* `DCAG.Chow.chartCover` — the two affine charts as an open cover of `ℙ¹_S`.

## Main results

* `DCAG.Chow.isIntegral_affineLineOver` — `𝔸¹_S` is integral when `S` is.
* `DCAG.Chow.range_affineYChart` — the image of the second affine chart is the preimage of the
  second chart of `ℙ¹_ℤ`, the companion of `DCAG.Chow.range_affineChart`.
* `DCAG.Chow.range_affineChart_union_range_affineYChart` — the two affine charts cover `ℙ¹_S`.
* `DCAG.Chow.nonempty_inter_range_affineYChart_range_affineChart` — the two affine charts of
  `ℙ¹_S` meet when `S` is nonempty.
* `DCAG.Chow.isIntegral_relativeProjectiveLine` — **`ℙ¹_S` is integral when `S` is.**

## Implementation notes

### What this leaves open, and why no tag is placed

`DCAG.Chow.properPushforward_principalDivisorCycle_eq_zero_of_relativeProjectiveLine` of
`StacksFrontier.AlgebraicGeometry.Chow.ProperPushforwardPrincipal.Graph` carries four hypotheses
that Tag 02RU does not state: integrality of `ℙ¹_S`, the value `1` of its delta-dimension, the
statement itself for `ℙ¹_S`, and dominance of the second projection out of the graph closure.
This file discharges the first of the four; the remaining three are untouched, so the primed
form here is still a reduction and not the tag, and no declaration in this file bears a Stacks
attribute. See the implementation notes of that file for what each of the other three needs.

### The index type of the affine space

`AlgebraicGeometry.AffineSpace` takes its index type in `Type u`, the same universe as the
schemes, so the one-element type used here is `PUnit.{u + 1}`. The base change used to define
the affine line of this development is along `CategoryTheory.Limits.terminal.from`, exactly as
in Mathlib, so the isomorphism needs nothing beyond the isomorphism of the two polynomial rings
and the uniqueness of morphisms to a terminal object.

## References

* [Stacks Project, Tag 02RU](https://stacks.math.columbia.edu/tag/02RU)
* [Stacks Project, Tag 02RQ](https://stacks.math.columbia.edu/tag/02RQ)
* [Stacks Project, Tag 01JE](https://stacks.math.columbia.edu/tag/01JE)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace

universe u

namespace DCAG.Chow

/-! ### The affine line is Mathlib's affine space on one variable -/

/-- The spectra of the one-variable and of the one-element-indexed multivariate polynomial ring
over the integers are isomorphic. -/
def specPolynomialIsoSpecMvPolynomial :
    Spec (CommRingCat.of (Polynomial (ULift.{u} ℤ))) ≅
      Spec (CommRingCat.of (MvPolynomial PUnit.{u + 1} (ULift.{u} ℤ))) :=
  Scheme.Spec.mapIso
    ((MvPolynomial.uniqueAlgEquiv (ULift.{u} ℤ) PUnit.{u + 1}).toRingEquiv.toCommRingCatIso).op

/-- The comparison morphism from the affine line to the affine space on one variable. -/
def toAffineSpace (S : Scheme.{u}) : affineLineOver S ⟶
    pullback (terminal.from S)
      (terminal.from (Spec (CommRingCat.of (MvPolynomial PUnit.{u + 1} (ULift.{u} ℤ))))) :=
  pullback.lift (pullback.fst _ _)
    (pullback.snd _ _ ≫ specPolynomialIsoSpecMvPolynomial.hom) (terminal.hom_ext _ _)

/-- The comparison morphism from the affine space on one variable to the affine line. -/
def fromAffineSpace (S : Scheme.{u}) :
    pullback (terminal.from S)
        (terminal.from (Spec (CommRingCat.of (MvPolynomial PUnit.{u + 1} (ULift.{u} ℤ))))) ⟶
      affineLineOver S :=
  pullback.lift (pullback.fst _ _)
    (pullback.snd _ _ ≫ specPolynomialIsoSpecMvPolynomial.inv) (terminal.hom_ext _ _)

/-- The comparison morphism to the affine space commutes with the first projections. -/
theorem toAffineSpace_fst (S : Scheme.{u}) :
    toAffineSpace S ≫ pullback.fst _ _ = pullback.fst _ _ := pullback.lift_fst _ _ _

/-- The comparison morphism to the affine space intertwines the second projections with the
isomorphism of the polynomial spectra. -/
theorem toAffineSpace_snd (S : Scheme.{u}) :
    toAffineSpace S ≫ pullback.snd _ _ =
      pullback.snd _ _ ≫ specPolynomialIsoSpecMvPolynomial.hom := pullback.lift_snd _ _ _

/-- The comparison morphism from the affine space commutes with the first projections. -/
theorem fromAffineSpace_fst (S : Scheme.{u}) :
    fromAffineSpace S ≫ pullback.fst _ _ = pullback.fst _ _ := pullback.lift_fst _ _ _

/-- The comparison morphism from the affine space intertwines the second projections with the
inverse isomorphism of the polynomial spectra. -/
theorem fromAffineSpace_snd (S : Scheme.{u}) :
    fromAffineSpace S ≫ pullback.snd _ _ =
      pullback.snd _ _ ≫ specPolynomialIsoSpecMvPolynomial.inv := pullback.lift_snd _ _ _

/-- The affine line `𝔸¹_S` of this development is Mathlib's affine space `𝔸(n; S)` on a
one-element index type `n`, both being the base change of the spectrum of a polynomial ring on
one variable over the integers along the terminal morphism of `S`. The isomorphism commutes with
the two projections of the defining pullbacks, in particular with the structure morphism
to `S`. -/
def affineLineOverIsoAffineSpace (S : Scheme.{u}) :
    affineLineOver S ≅
      pullback (terminal.from S)
        (terminal.from (Spec (CommRingCat.of (MvPolynomial PUnit.{u + 1} (ULift.{u} ℤ))))) where
  hom := toAffineSpace S
  inv := fromAffineSpace S
  hom_inv_id := by
    refine pullback.hom_ext ?_ ?_
    · rw [Category.assoc, fromAffineSpace_fst, toAffineSpace_fst, Category.id_comp]
    · rw [Category.assoc, fromAffineSpace_snd, ← Category.assoc, toAffineSpace_snd,
        Category.assoc, Iso.hom_inv_id, Category.comp_id, Category.id_comp]
  inv_hom_id := by
    refine pullback.hom_ext ?_ ?_
    · rw [Category.assoc, toAffineSpace_fst, fromAffineSpace_fst, Category.id_comp]
    · rw [Category.assoc, toAffineSpace_snd, ← Category.assoc, fromAffineSpace_snd,
        Category.assoc, Iso.inv_hom_id, Category.comp_id, Category.id_comp]

/-- The affine line over an integral scheme is integral. -/
instance isIntegral_affineLineOver (S : Scheme.{u}) [IsIntegral S] :
    IsIntegral (affineLineOver S) :=
  @IsIntegral.of_isIso _ _ (inferInstanceAs (IsIntegral 𝔸(PUnit.{u + 1}; S)))
    (affineLineOverIsoAffineSpace S).inv inferInstance

/-! ### The two affine charts cover the relative projective line -/

/-- The image of the second affine chart of `ℙ¹_S` is the preimage of the second chart of
`ℙ¹_ℤ`, the companion of `DCAG.Chow.range_affineChart`. -/
theorem range_affineYChart (S : Scheme.{u}) :
    Set.range (affineYChart S) =
      pullback.snd (terminal.from S) (terminal.from (projectiveLine (ULift.{u} ℤ))) ⁻¹'
        Set.range (projectiveLineYChart (ULift.{u} ℤ)) := by
  have h := isPullback_affineYChart S
  rw [show affineYChart S = h.isoPullback.hom ≫
      pullback.fst (pullback.snd (terminal.from S)
        (terminal.from (projectiveLine (ULift.{u} ℤ))))
        (projectiveLineYChart (ULift.{u} ℤ)) from h.isoPullback_hom_fst.symm,
    range_comp_scheme, (surjective_of_isIso h.isoPullback.hom).range_eq, Set.image_univ,
    Scheme.Pullback.range_fst]

/-- The two charts of the two-chart gluing cover `ℙ¹_ℤ`. -/
theorem range_projectiveLineXChart_union_range_projectiveLineYChart
    (k : Type u) [CommRing k] :
    Set.range (projectiveLineXChart k) ∪ Set.range (projectiveLineYChart k) = Set.univ := by
  refine Set.eq_univ_iff_forall.mpr fun x ↦ ?_
  obtain ⟨i, y, hy⟩ := Scheme.GlueData.ι_jointly_surjective (projectiveLineGluingData k) x
  obtain ⟨b⟩ := i
  cases b
  · exact Set.mem_union_left _ ⟨y, hy⟩
  · exact Set.mem_union_right _ ⟨y, hy⟩

/-- The two affine charts cover `ℙ¹_S`, each being the preimage of a chart of `ℙ¹_ℤ`. -/
theorem range_affineChart_union_range_affineYChart (S : Scheme.{u}) :
    Set.range (affineChart S) ∪ Set.range (affineYChart S) = Set.univ := by
  rw [range_affineChart, range_affineYChart, ← Set.preimage_union,
    range_projectiveLineXChart_union_range_projectiveLineYChart, Set.preimage_univ]

/-- The two affine charts as an open cover of `ℙ¹_S`. -/
def chartCover (S : Scheme.{u}) : (relativeProjectiveLine S).OpenCover :=
  Scheme.Cover.mkOfCovers Bool (fun _ ↦ affineLineOver S)
    (fun b ↦ bif b then affineYChart S else affineChart S)
    (fun x ↦ by
      rcases Set.eq_univ_iff_forall.mp (range_affineChart_union_range_affineYChart S) x with
        ⟨y, hy⟩ | ⟨y, hy⟩
      · exact ⟨false, y, hy⟩
      · exact ⟨true, y, hy⟩)
    (fun b ↦ by
      cases b
      · exact isOpenImmersion_affineChart S
      · exact isOpenImmersion_affineYChart S)

/-! ### The two affine charts meet -/

/-- Evaluation of a Laurent polynomial over the integers at `1`. It is a retraction of the
constants, so its spectrum is a point of the punctured line. -/
def laurentEvalOne :
    CommRingCat.of (LaurentPolynomial (ULift.{u} ℤ)) ⟶ CommRingCat.of (ULift.{u} ℤ) :=
  CommRingCat.ofHom (LaurentPolynomial.eval₂ (RingHom.id (ULift.{u} ℤ)) 1)

/-- The point `T = 1` of `ℙ¹_ℤ`. Unlike `DCAG.Chow.integralZeroSection` and
`DCAG.Chow.integralInfinitySection`, which are the origins of the two charts, this point lies
on the punctured line and hence on both charts. -/
def integralOneSection : (⊤_ Scheme.{u}) ⟶ projectiveLine (ULift.{u} ℤ) :=
  specULiftZIsTerminal.from (⊤_ Scheme.{u}) ≫ Spec.map laurentEvalOne ≫
    projectiveLinePuncturedChart (ULift.{u} ℤ) ≫ projectiveLineXChart (ULift.{u} ℤ)

/-- The point `T = 1` lies on the first chart of `ℙ¹_ℤ`, being defined through it. -/
theorem range_integralOneSection_subset_range_projectiveLineXChart :
    Set.range (integralOneSection.{u}) ⊆
      Set.range (projectiveLineXChart (ULift.{u} ℤ)) := by
  rw [integralOneSection]
  rintro _ ⟨x, rfl⟩
  exact ⟨_, rfl⟩

/-- The point `T = 1` lies on the second chart of `ℙ¹_ℤ` as well: it factors through the
punctured line, whose inclusion into the first chart is its inclusion into the second composed
with inversion of the coordinate. -/
theorem range_integralOneSection_subset_range_projectiveLineYChart :
    Set.range (integralOneSection.{u}) ⊆
      Set.range (projectiveLineYChart (ULift.{u} ℤ)) := by
  rw [integralOneSection]
  rintro _ ⟨x, rfl⟩
  refine ⟨((Spec.map laurentEvalOne ≫
    Spec.map (CommRingCat.ofHom
      (projectiveLineOverlapInverseCoordinate (ULift.{u} ℤ)).toRingHom)) : _ ⟶ _)
      (specULiftZIsTerminal.from (⊤_ Scheme.{u}) x), ?_⟩
  have hfactor : specULiftZIsTerminal.from (⊤_ Scheme.{u}) ≫ Spec.map laurentEvalOne ≫
      projectiveLinePuncturedChart (ULift.{u} ℤ) ≫ projectiveLineXChart (ULift.{u} ℤ) =
    specULiftZIsTerminal.from (⊤_ Scheme.{u}) ≫ Spec.map laurentEvalOne ≫
      Spec.map (CommRingCat.ofHom
        (projectiveLineOverlapInverseCoordinate (ULift.{u} ℤ)).toRingHom) ≫
      projectiveLineYChart (ULift.{u} ℤ) := by
    rw [(isPullback_projectiveLineCharts (ULift.{u} ℤ)).w]
  exact congrArg
    (fun f : (⊤_ Scheme.{u}) ⟶ projectiveLine (ULift.{u} ℤ) => f.base x) hfactor.symm

/-- The section of `ℙ¹_S ⟶ S` through the point `T = 1`. -/
abbrev lineOneSection (S : Scheme.{u}) : S ⟶ relativeProjectiveLine S :=
  lineConstantSection S integralOneSection

/-- The image of the `1`-section lies on both affine charts of `ℙ¹_S`. -/
theorem range_lineOneSection_subset (S : Scheme.{u}) :
    Set.range (lineOneSection S) ⊆
      Set.range (affineYChart S) ∩ Set.range (affineChart S) := by
  rw [range_affineChart, range_affineYChart, lineOneSection, range_lineConstantSection]
  exact Set.subset_inter
    (Set.preimage_mono range_integralOneSection_subset_range_projectiveLineYChart)
    (Set.preimage_mono range_integralOneSection_subset_range_projectiveLineXChart)

/-- The two affine charts of `ℙ¹_S` meet, as soon as `S` is nonempty: the `1`-section lands in
both of them. -/
theorem nonempty_inter_range_affineYChart_range_affineChart (S : Scheme.{u}) [Nonempty S] :
    (Set.range (affineYChart S) ∩ Set.range (affineChart S)).Nonempty :=
  ⟨_, range_lineOneSection_subset S ⟨‹Nonempty S›.some, rfl⟩⟩

/-! ### The relative projective line over an integral base is integral -/

/-- `ℙ¹_S` is irreducible when `S` is integral. The first chart is irreducible, being a
homeomorphic image of `𝔸¹_S`; it is open; and it meets the second chart, which together with
irreducibility of the second chart makes the second chart lie in the closure of the first. The
two charts cover, so the first chart is dense, and a space with a dense irreducible subset is
irreducible. -/
theorem irreducibleSpace_relativeProjectiveLine (S : Scheme.{u}) [IsIntegral S] :
    IrreducibleSpace (relativeProjectiveLine S) := by
  have hirr : ∀ f : affineLineOver S ⟶ relativeProjectiveLine S, IsIrreducible (Set.range f) :=
    fun f ↦ by
      rw [← Set.image_univ]
      exact (IrreducibleSpace.isIrreducible_univ (affineLineOver S)).image _
        f.continuous.continuousOn
  have hU := hirr (affineChart S)
  have hV := hirr (affineYChart S)
  have hUopen : IsOpen (Set.range (affineChart S)) := IsOpenImmersion.isOpen_range _
  have hsub : Set.range (affineYChart S) ⊆ closure (Set.range (affineChart S)) := fun y hy ↦
    closure_mono Set.inter_subset_right
      (subset_closure_inter_of_isPreirreducible_of_isOpen hV.2 hUopen
        (nonempty_inter_range_affineYChart_range_affineChart S) hy)
  have huniv : closure (Set.range (affineChart S)) = Set.univ :=
    Set.eq_univ_of_univ_subset (by
      rw [← range_affineChart_union_range_affineYChart S]
      exact Set.union_subset subset_closure hsub)
  rw [irreducibleSpace_def, Set.top_eq_univ, ← huniv]
  exact hU.closure

/-- `ℙ¹_S` is reduced when `S` is integral: reducedness is local, and the two affine charts
cover `ℙ¹_S` by copies of the integral, hence reduced, `𝔸¹_S`. -/
theorem isReduced_relativeProjectiveLine (S : Scheme.{u}) [IsIntegral S] :
    IsReduced (relativeProjectiveLine S) := by
  have hred : ∀ i : (chartCover S).I₀, IsReduced ((chartCover S).X i) := fun _ ↦
    inferInstanceAs (IsReduced (affineLineOver S))
  exact IsReduced.of_openCover _ (chartCover S)

/-- **The relative projective line over an integral scheme is integral.** This is the first of
the four hypotheses that
`DCAG.Chow.properPushforward_principalDivisorCycle_eq_zero_of_relativeProjectiveLine` adds to
Tag 02RU. -/
@[ega "II 7.4.14" "more general"]
instance isIntegral_relativeProjectiveLine (S : Scheme.{u}) [IsIntegral S] :
    IsIntegral (relativeProjectiveLine S) := by
  have hirr := irreducibleSpace_relativeProjectiveLine S
  have hred := isReduced_relativeProjectiveLine S
  exact isIntegral_of_irreducibleSpace_of_isReduced _

end DCAG.Chow

end
