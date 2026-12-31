/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import SchemeTheory.MorphismsOfSchemes.Syntomic.Etale
public import SchemeTheory.MoreOnMorphisms.LocalCompleteIntersection.Syntomic
public import Preliminaries.MoreOnAlgebra.TorAmplitude.Local
public import Preliminaries.MoreOnAlgebra.TorAmplitude.ExtendScalars
public import Preliminaries.MoreOnAlgebra.CompleteLocalRing.PowerSeriesPresentation
public import Preliminaries.MoreOnAlgebra.CompleteLocalRing.PowerSeriesFormallySmooth
public import Preliminaries.DividedPowerAlgebra.TateResolution.TorComputation
public import Preliminaries.DividedPowerAlgebra.TateResolution.ResolutionOfAnyAlgebra
public import Preliminaries.DividedPowerAlgebra.CompleteIntersection.RegularSequenceQuotient
public import Preliminaries.CommutativeAlgebra.CompleteIntersection.Local
public import Preliminaries.CommutativeAlgebra.CompleteIntersection.FieldGlobalToRingMap
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.OpenSubspaceGeneralizations
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Open
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.Groupoids.GroupActionRelation
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.FiniteAffineProper
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.ProperBaseChange
public import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.Examples.EllipticFibration.Defs
public import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.Openness.Notions
import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.Examples.EllipticFibration.FibreField

/-!
# The fibre scheme of a proper morphism is proper

Guisado Villalgordo–Lank, *Relative Fourier–Mukai theory for algebraic spaces* (GL26), §11, proof
of Theorem 1.7 (`thm:elliptic_fibration_autoequivalence`).  Reminder 11.2
(`rem:elliptic_fibration`) presents the fibre `Y ×_X Spec k` of an elliptic fibration
`f : Y ⟶ X` as a scheme `W ⟶ Spec k` (`FibreIsScheme`).  This file shows that `W ⟶ Spec k` is a
proper morphism of schemes when `f` is proper.

## Main results

* `isProper_yoneda_map_iff`: a morphism `φ : U ⟶ V` of the site is proper as a morphism of algebraic
  spaces iff the morphism of schemes is proper.  AxiomMath proves this as
  `AlgebraicGeometry.Space.isProper_yoneda_map_iff` (`Spaces/ClopenLiftOverHenselianPair.lean`), in
  a module whose import closure contains `MilnorPatching.Relative`; the proof here is the same, from
  `presheaf_isProper_iff` and `AlgebraicGeometry.BigFppfOver.presheaf_inverseImage_yoneda_map_iff`.
* `isProper_of_fibre`: for `f` proper and a fibre `W ≅ Y ×_X Spec k` over `Spec k`, the morphism
  of schemes `W ⟶ Spec k` is proper (Stacks 04WP, properness is stable under base change).
* `IsEllipticFibration.exists_fibre`: every point of the base of an elliptic fibration has a
  representative `Spec k ⟶ X` whose fibre is a proper `k`-scheme `π : W ⟶ Spec k` with
  `IsGenusOneCurve π`.
* `isEllipticFibration_iff`: elliptic fibrations in the terms of AxiomMath and Mathlib, the fibre
  being given by a pullback square.

## References

* [GL26, Theorem 1.7 and Reminder 11.2]
* [Stacks, Tag 04WP]
-/

public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space

namespace DCAG.Examples.Elliptic

open DCAG.AlgebraicSpace

universe u

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

/-- **A morphism of the site is proper iff the morphism of schemes is** (AxiomMath's
`isProper_yoneda_map_iff`, proved here from modules of the import list). -/
theorem isProper_yoneda_map_iff {U V : BigFppfOver B S hS} (φ : U ⟶ V) :
    Space.IsProper B S hS (yoneda.map φ) ↔
      _root_.AlgebraicGeometry.IsProper ((BigFppfOver.toScheme B S hS).map φ) :=
  (presheaf_isProper_iff B S hS (yoneda.map φ) (isAlgebraicSpace_yoneda B S hS U)
    (isAlgebraicSpace_yoneda B S hS V) (Functor.relativelyRepresentable.map yoneda φ)).trans
    (AlgebraicGeometry.BigFppfOver.presheaf_inverseImage_yoneda_map_iff B S hS _ φ)

variable {X Y : AlgebraicSpaces B S hS} {f : Y ⟶ X}

/-- **The fibre scheme of a proper morphism is proper**: if `f : Y ⟶ X` is proper,
`x : Spec k ⟶ X` is a representative of a point and `e : W ≅ Y ×_X Spec k` identifies the
projection to `Spec k` with `π : W ⟶ Spec k`, then the morphism of schemes `π` is proper
(Stacks 04WP). -/
theorem isProper_of_fibre (hf : IsProperHom f) (x : Representative X) {W : BigFppfOver B S hS}
    (π : W ⟶ x.siteObject B S hS X.1) (e : yoneda.obj W ≅ (pullback f x.hom).1)
    (he : e.hom ≫ (pullback.snd f x.hom).hom = yoneda.map π) :
    _root_.AlgebraicGeometry.IsProper ((BigFppfOver.toScheme B S hS).map π) := by
  let e' : schemeSpace W ≅ pullback f x.hom := (ObjectProperty.fullyFaithfulι _).preimageIso e
  let π' : schemeSpace W ⟶ x.space := schemeSpaceMap π
  have he' : e'.hom ≫ pullback.snd f x.hom = π' := InducedCategory.hom_ext he
  have sq : IsPullback (e'.hom ≫ pullback.fst f x.hom) π' f x.hom :=
    IsPullback.of_iso_pullback
      ⟨by rw [Category.assoc, pullback.condition, reassoc_of% he']⟩ e' rfl he'
  exact (isProper_yoneda_map_iff π).1
    ((isProper_isStableUnderBaseChange B S hS).of_isPullback sq hf)

/-- **The fibres of an elliptic fibration** (GL26 Reminder 11.2): every point `p ∈ |X|` has a
representative `x : Spec k ⟶ X` and a `k`-scheme `π : W ⟶ Spec k`, identified with
`Y ×_X Spec k`, that is proper with `IsGenusOneCurve π`. -/
theorem IsEllipticFibration.exists_fibre
    (hf : IsEllipticFibration f) (p : Pts X) :
    ∃ x : Representative X, x.Represents p ∧
      ∃ (W : BigFppfOver B S hS) (π : W ⟶ x.siteObject B S hS X.1)
        (e : yoneda.obj W ≅ (pullback f x.hom).1),
        e.hom ≫ (pullback.snd f x.hom).hom = yoneda.map π ∧
          _root_.AlgebraicGeometry.IsProper ((BigFppfOver.toScheme B S hS).map π) ∧
            IsGenusOneCurve ((BigFppfOver.toScheme B S hS).map π) := by
  obtain ⟨x, hx, h⟩ := hf.fibre p
  obtain ⟨W, π, e, he, hπ⟩ := fibreIsScheme_iff.1 h
  exact ⟨x, hx, W, π, e, he, isProper_of_fibre hf.isProper x π e he, hπ⟩

/-- The fibre `Y ×_X Spec k` is a curve of genus one if and only if there is a pullback square of
algebraic spaces with a geometrically integral curve `W ⟶ Spec k` of genus one. -/
theorem fibreIsScheme_isGenusOneCurve_iff {X Y : AlgebraicSpaces B S hS} (f : Y ⟶ X)
    (x : Representative X) : FibreIsScheme IsGenusOneCurve f x ↔
      ∃ (W : BigFppfOver B S hS) (π : W ⟶ x.siteObject B S hS X.1)
        (g : yonedaSpace B S hS W ⟶ Y),
        IsPullback g (ObjectProperty.homMk (yoneda.map π)) f x.hom ∧
          IsGenusOneCurve (k := x.carrier) ((BigFppfOver.toScheme B S hS).map π) := by
  rw [fibreIsScheme_iff]
  constructor
  · rintro ⟨W, π, e, he, h⟩
    let e' : yonedaSpace B S hS W ≅ pullback f x.hom := ObjectProperty.isoMk _ e
    exact ⟨W, π, e'.hom ≫ pullback.fst f x.hom,
      .of_iso_pullback ⟨by
        rw [Category.assoc, pullback.condition, ← Category.assoc]
        congr 1
        exact ObjectProperty.hom_ext _ he⟩ e' rfl (ObjectProperty.hom_ext _ he), h⟩
  · rintro ⟨W, π, g, sq, h⟩
    exact ⟨W, π, (ObjectProperty.ι _).mapIso sq.isoPullback,
      congrArg (·.hom) sq.isoPullback_hom_snd, h⟩

/-- **Reminder 11.2** (`rem:elliptic_fibration`), in the terms of AxiomMath and Mathlib:
`f : Y ⟶ X` is an elliptic `X`-fibration if and only if `X` and `Y` are Noetherian, `f` is proper
and Gorenstein, and every point of `|X|` has a representative `Spec k ⟶ X` such that
`Y ×_X Spec k` is a geometrically integral `k`-scheme of dimension one and genus one. -/
@[paper GL26 "rem:elliptic_fibration" "characterization"]
theorem isEllipticFibration_iff {X Y : AlgebraicSpaces B S hS} (f : Y ⟶ X)
    :
    IsEllipticFibration f ↔
      Space.IsNoetherian B S hS X.1 ∧ Space.IsNoetherian B S hS Y.1 ∧
        Space.IsProper B S hS f.hom ∧ Space.IsGorenstein B S hS f.hom ∧
        ∀ p : points B S hS X.1, ∃ x : FieldValuedPoint B S hS X.1, x.class B S hS X.1 = p ∧
          ∃ (W : BigFppfOver B S hS) (π : W ⟶ x.siteObject B S hS X.1)
              (g : yonedaSpace B S hS W ⟶ Y),
            IsPullback g (ObjectProperty.homMk (yoneda.map π)) f
                (ObjectProperty.homMk (yonedaEquiv.symm x.value) :
                  yonedaSpace B S hS (x.siteObject B S hS X.1) ⟶ X) ∧
              GeometricallyIntegral (Y := Spec (.of x.carrier))
                ((BigFppfOver.toScheme B S hS).map π) ∧
              topologicalKrullDim ((BigFppfOver.toScheme B S hS).obj W) = 1 ∧
              genus (k := x.carrier) ((BigFppfOver.toScheme B S hS).map π) = 1 := by
  refine ⟨fun h ↦ ⟨h.1, h.2, h.3, h.4, fun p ↦ ?_⟩, fun ⟨h₁, h₂, h₃, h₄, h⟩ ↦
    ⟨h₁, h₂, h₃, h₄, fun p ↦ ?_⟩⟩
  · obtain ⟨x, hx, hf⟩ := h.5 p
    obtain ⟨W, π, g, sq, h⟩ := (fibreIsScheme_isGenusOneCurve_iff f x).1 hf
    exact ⟨x, hx, W, π, g, sq, isGenusOneCurve_iff.1 h⟩
  · obtain ⟨x, hx, W, π, g, sq, hπ⟩ := h p
    exact ⟨x, hx, (fibreIsScheme_isGenusOneCurve_iff f x).2
      ⟨W, π, g, sq, isGenusOneCurve_iff.2 hπ⟩⟩

end DCAG.Examples.Elliptic
