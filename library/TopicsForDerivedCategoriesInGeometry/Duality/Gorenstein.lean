/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import AlgebraicSpaceTheory.MoreOnMorphismsOfSpaces.Gorenstein.Charts
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Invertible
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.RepresentedDualityInvertible
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Spaces.C1764Prereq.RepresentedRightAdjointHomology
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.GorensteinInvertible
public import Preliminaries.Tags.Attribute
public import SchemeTheory.MoreOnFlatness.NagataCompactification.Basic
public import TopicsForDerivedCategoriesInGeometry.Duality.RepresentedShriek
public import TopicsForDerivedCategoriesInGeometry.Duality.ShriekCharts

/-!
# Gorenstein morphisms and invertibility of `f^!𝒪_X`

A proper flat morphism `f : Y ⟶ X` of Noetherian algebraic spaces is Gorenstein if and only if
`f^!𝒪_X` is an invertible object of `D(Y)` ([GL26b, Lemma 4.3]).

## Main results

* `DCAG.Duality.isInvertible_upperShriek_structureQcObj_iff_of_isAffine`: the case of
  affine schemes.
* `DCAG.Duality.isGorenstein_iff_isInvertible_upperShriek_structureQcObj`:
  **Lemma 4.3** (`lem:Gorenstein_morphism_iff_invertible`).

## Implementation notes

A Gorenstein morphism of algebraic spaces is AxiomMath's `AlgebraicGeometry.Space.IsGorenstein`
([Stacks, Tag 0E14]).  The definition in the Stacks Project assumes that the fibres of the morphism
are locally Noetherian; this holds for a morphism locally of finite type.  Invertibility is
AxiomMath's `CategoryTheory.MonoidalCategory.IsInvertible` ([Stacks, Tag 0FFN]) for the monoidal
structure `DCAG.Mates.monoidalD` of `D(Y)`.

## References

* [GL26] E. Guisado Villalgordo, P. Lank, *Relative Fourier–Mukai theory for algebraic spaces*.
* [GL26b] E. Guisado Villalgordo, P. Lank, *Remarks on Fourier–Mukai invariances*.
* [Stacks Project, Tag 0C08](https://stacks.math.columbia.edu/tag/0C08)
* [Stacks Project, Tag 0E14](https://stacks.math.columbia.edu/tag/0E14)
* [Stacks Project, Tag 0FPY](https://stacks.math.columbia.edu/tag/0FPY)
-/

public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory AlgebraicGeometry
open AlgebraicGeometry.Space hiding yonedaSpace

namespace DCAG.Duality

open DCAG.AlgebraicSpace

open DCAG.IntegralTransform
open DCAG.Duality (ftsHomToBase)

universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian
attribute [-instance] DCAG.Cohomology.SiteModules.moduleSheavesAbelian
  DCAG.Cohomology.SiteModules.moduleSheavesGrothendieck

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

/-- Let `g : V ⟶ U` be a flat morphism of finite type between affine schemes, `U` Noetherian.  For
every compactification of the morphism `h_g` of algebraic spaces, `h_g^!𝒪_U` is invertible if and
only if `g` is Gorenstein ([Stacks, Tags 0C08 and 0FPY]). -/
theorem isInvertible_upperShriek_structureQcObj_iff_of_isAffine {U V : BigFppfOver B S hS}
    (g : V ⟶ U) [IsAffine ((BigFppfOver.toScheme B S hS).obj V)]
    [IsAffine ((BigFppfOver.toScheme B S hS).obj U)]
    [AlgebraicGeometry.IsNoetherian ((BigFppfOver.toScheme B S hS).obj U)]
    [LocallyOfFiniteType ((BigFppfOver.toScheme B S hS).map g)]
    [Flat ((BigFppfOver.toScheme B S hS).map g)]
    (hUN : IsNoetherian B S hS B.contains_terminal (representedSpace U).1)
    (hc : ∀ y, IsLocallyNoetherian (((BigFppfOver.toScheme B S hS).map g).fiber y))
    (c : Compactification (representedSpaceMap B S hS g)) :
    @IsInvertible _ _ (Mates.monoidalD (representedSpace V))
        ((upperShriek c hUN.1 hUN.2.1).obj (structureQcObj (representedSpace U))).obj ↔
      ∀ x, Scheme.Hom.IsGorensteinAt ((BigFppfOver.toScheme B S hS).map g) hc x := by
  obtain ⟨j, -⟩ := hasCompactification_of_compactSpace_quasiSeparatedSpace
    ((BigFppfOver.toScheme B S hS).map g)
  obtain ⟨e⟩ := nonempty_representedShriek_iso g j c
  let M := DCAG.Duality.DerivedPushforward.derivedStructureSheaf
    ((BigFppfOver.toScheme B S hS).obj U)
  let e' := (ObjectProperty.ι _).mapIso (e.app M ≪≫ (upperShriek c hUN.1 hUN.2.1).mapIso
    (AlgebraicGeometry.C1764Prereq.representedDualityStructureSheafIso U))
  have : Flat (ftsHomToBase ((BigFppfOver.toScheme B S hS).map g)).left :=
    inferInstanceAs (Flat ((BigFppfOver.toScheme B S hS).map g))
  let _ := Mates.monoidalD (representedSpace V)
  refine Iff.trans ⟨isInvertible_of_iso e'.symm, isInvertible_of_iso e'⟩ ?_
  exact (isInvertible_representedDualityEquivalence_obj_iff V _).trans
    (DCAG.Duality.isInvertible_relativeDualizingComplexObj_iff
      (ftsHomToBase ((BigFppfOver.toScheme B S hS).map g)) j)

/-- **Lemma 4.3** (`lem:Gorenstein_morphism_iff_invertible`).  Let `f : Y ⟶ X` be a proper flat
morphism of Noetherian algebraic spaces.  Then `f` is Gorenstein if and only if `f^!𝒪_X` is
invertible, for every Nagata compactification of `f` defining `f^!`.  That `Y` is Noetherian follows
from `f` being proper and `X` Noetherian.

On affine étale charts `s : U ⟶ X` and `t : V ⟶ Y`, `t` surjective, with `g : V ⟶ U` over `f`, one
has `g^!𝒪_U ≅ Lt^*f^!𝒪_X` (`exists_affine_charts_nonempty_upperShriek_iso`), so `f^!𝒪_X` is
invertible if and only if `g^!𝒪_U` is ([GL26b, Lemma 3.1]), which means that `g` is Gorenstein
([Stacks, Tags 0C08 and 0FPY]), that is, that `f` is ([Stacks, Tags 0E14 and 04NC]).

Source statement: Let $f\colon Y \to X$ be a proper flat morphism of Noetherian algebraic spaces.
Then $f$ is Gorenstein if, and only if, $f^!\mathcal{O}_X$ is invertible. -/
@[paper GL26b "lem:Gorenstein_morphism_iff_invertible"]
theorem isGorenstein_iff_isInvertible_upperShriek_structureQcObj {Y X : AlgebraicSpaces B S hS}
    {f : Y ⟶ X} (hXN : IsNoetherian B S hS B.contains_terminal X.1) (hf : IsProper B S hS f.hom)
    (hfl : IsFlat B S hS f.hom) (c : Compactification f) :
    Space.IsGorenstein B S hS f.hom ↔ @IsInvertible _ _ (Mates.monoidalD Y)
      ((upperShriek c hXN.1 hXN.2.1).obj (structureQcObj X)).obj := by
  obtain ⟨U, V, s, t, g, hUN, hU, hV, hUN', hg, hs, ht, htsurj, comm, hiso⟩ :=
    exists_affine_charts_nonempty_upperShriek_iso hXN hf.1 hf.2.1 c
  have hcomm : t.hom ≫ f.hom = yoneda.map g ≫ s.hom := congrArg (·.hom) comm
  have : Flat ((BigFppfOver.toScheme B S hS).map g) :=
    hfl V U t.hom s.hom g (presheaf_etale_of_isEtale B S hS ht)
      (presheaf_etale_of_isEtale B S hS hs) hcomm.symm
  have hc (y) : IsLocallyNoetherian (((BigFppfOver.toScheme B S hS).map g).fiber y) :=
    LocallyOfFiniteType.isLocallyNoetherian
      (((BigFppfOver.toScheme B S hS).map g).fiberToSpecResidueField y)
  obtain ⟨c'⟩ := nonempty_compactification (representedSpaceMap B S hS g) hUN.1 hUN.2.1
    ((isSeparated_yoneda_map_iff B S hS g).2 inferInstance)
    ⟨(isLocallyOfFiniteType_yoneda_map_iff B S hS g).2 hg,
      isQuasiCompact_yoneda_map_of_isAffineHom B S hS g inferInstance⟩
  have hc' := isInvertible_upperShriek_structureQcObj_iff_of_isAffine g hUN hc c'
  obtain ⟨e⟩ := hiso c' (structureQcObj X) (dplusQc_structureQcObj X)
  let e' := (ObjectProperty.ι _).mapIso ((upperShriek c' hUN.1 hUN.2.1).mapIso
    (BaseChange.pullStructureQcIso s).symm ≪≫ e)
  let _ := Mates.monoidalD Y
  let _ := Mates.monoidalD (representedSpace V)
  rw [isGorenstein_iff_forall_isGorensteinAt_of_charts B S hS f.hom V U t.hom s.hom g ht htsurj hs
    hcomm hc, ← hc']
  exact ⟨fun h ↦ isInvertible_of_isInvertible_pull t ht htsurj (isInvertible_of_iso e' h),
    fun h ↦ isInvertible_of_iso e'.symm (isInvertible_pull t h)⟩

end DCAG.Duality
