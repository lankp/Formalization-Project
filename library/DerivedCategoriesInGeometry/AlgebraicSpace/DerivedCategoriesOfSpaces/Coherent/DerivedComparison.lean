/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.FittingClosedSubspaces
public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.FittingIdealChain
public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.FittingIdealGeometricStalk
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.ClosedSubspaceFromQuasicoherentIdeal
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.AffineDerivedPushforwardOfComplex
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Coherent.DerivedMinus
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.NoetherianDerivedCoheratorEquivalence
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Spaces.QuasicoherentDerivedDirectImage
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.SupportedLiftTransport
public import Preliminaries.CohomologyOnSites.DerivedLimit.TruncationConvergenceWeakSerre
public import Preliminaries.CommutativeAlgebra.AffineBlowup.ModelComparison
public import Preliminaries.DerivedCategories.DerivedCategory.BoundedCohomologicalDimensionPlus
public import Preliminaries.ModulesOnSites.ExtensionByZeroExactnessEssentiallySmall
public import Preliminaries.MoreOnAlgebra.ExtensionSquareMateUnit
public import Preliminaries.MoreOnAlgebra.PseudoCoherent.Relative.TorIndependentBaseChange
public import SchemeTheory.ConstructionsOfSchemes.Constructions.ProjectiveSpaceCoordinates

/-!
# Derived categories of coherent modules and complexes with coherent cohomology

For an algebraic space `X`, the inclusion of the coherent `𝒪_X`-modules into all `𝒪_X`-modules
induces a functor `D⁻(coh(X)) ⥤ D⁻_coh(X)` to the bounded above objects of `D(𝒪_X)` with
coherent cohomology, and likewise for bounded objects.  If `X` is Noetherian, both are
equivalences ([Lan26g, Lemma 4.7]).

## Main definitions

* `DCAG.AlgebraicSpace.cohDerivedMinus`: the functor `D⁻(coh(X)) ⥤ D⁻_coh(X)`.
* `DCAG.AlgebraicSpace.cohDerivedBounded`: the functor `Dᵇ(coh(X)) ⥤ Dᵇ_coh(X)`.

## Main results

* `DCAG.AlgebraicSpace.isEquivalence_cohDerivedMinus`: [Lan26g, Lemma 4.7], the bounded
  above case.
* `DCAG.AlgebraicSpace.isEquivalence_cohDerivedBounded`: [Lan26g, Lemma 4.7], the bounded
  case.

## References

* [Lan26g]
* [Stacks Project, Tag 08GJ](https://stacks.math.columbia.edu/tag/08GJ)
* [Stacks Project, Tag 09TN](https://stacks.math.columbia.edu/tag/09TN)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space

namespace DCAG.AlgebraicSpace

universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}
  (X : AlgebraicSpaces B S hS)

/-- The functor `D⁻(coh(X)) ⥤ D(𝒪_X)` induced by the inclusion of the coherent `𝒪_X`-modules
into all `𝒪_X`-modules: the restriction to `D⁻(coh(X))` of the functor underlying AxiomMath's
`Space.coherentDerivedComparison` (Stacks 08GJ). -/
def cohDerivedMinusι :
    DerivedCategory.Minus (CoherentModules.{u, u} B S hS X.1 X.2) ⥤
      DerivedCategory (Space.Modules.{u, u} B S hS X.1 X.2) :=
  DerivedCategory.Minus.ι ⋙ (isCoherent.{u, u} B S hS X.1 X.2).ι.mapDerivedCategory

/-- The functor `D⁻(coh(X)) ⥤ D(𝒪_X)` takes its values in `D⁻_coh(X)`: the image of a bounded above
complex of coherent modules is bounded above and has coherent cohomology. -/
theorem derivedCategoryBMinus_cohDerivedMinusι_obj
    (K : DerivedCategory.Minus (CoherentModules.{u, u} B S hS X.1 X.2)) :
    DerivedCategoryB.derivedCategoryBMinus (isCoherent.{u, u} B S hS X.1 X.2)
      ((cohDerivedMinusι X).obj K) :=
  ⟨(DerivedCategoryB.isBoundedAbove_mapDerivedCategory_obj_iff
      (isCoherent.{u, u} B S hS X.1 X.2).ι K.obj).2
      ((DerivedCategoryB.isBoundedAbove_iff_exists_isLE K.obj).2 K.property),
    coherentDerivedComparison_mem B S hS X.1 X.2 K.obj⟩

/-- The canonical functor `D⁻(coh(X)) ⥤ D⁻_coh(X)` from the bounded above derived category of
the coherent `𝒪_X`-modules to the bounded above objects of `D(𝒪_X)` with coherent cohomology. -/
def cohDerivedMinus :
    DerivedCategory.Minus (CoherentModules.{u, u} B S hS X.1 X.2) ⥤
      (DerivedCategoryB.derivedCategoryBMinus
        (isCoherent.{u, u} B S hS X.1 X.2)).FullSubcategory :=
  (DerivedCategoryB.derivedCategoryBMinus (isCoherent.{u, u} B S hS X.1 X.2)).lift
    (cohDerivedMinusι X) (derivedCategoryBMinus_cohDerivedMinusι_obj X)

/-- The functor `D⁻(coh(X)) ⥤ D(𝒪_X)` is the composite of `D⁻(coh(X)) ⥤ D(Qcoh(X))` and
`D(Qcoh(X)) ⥤ D(𝒪_X)`. -/
def cohDerivedMinusInclusionCompIso :
    cohDerivedMinusInclusion X ⋙ (quasicoherentSheavesι B S hS X).mapDerivedCategory ≅
      cohDerivedMinusι X :=
  Functor.isoWhiskerLeft DerivedCategory.Minus.ι
    (Dualizing.mapDerivedCategoryCompNatIso (F := cohToQcoh X)
      (G := quasicoherentSheavesι B S hS X) (H := (isCoherent.{u, u} B S hS X.1 X.2).ι)
      (Iso.refl _))

/-- The canonical functor `Dᵇ(coh(X)) ⥤ Dᵇ_coh(X)` from the bounded derived category of the
coherent `𝒪_X`-modules to the bounded objects of `D(𝒪_X)` with coherent cohomology. -/
def cohDerivedBounded :
    DerivedCategory.Bounded (CoherentModules.{u, u} B S hS X.1 X.2) ⥤
      (DerivedCategoryB.derivedCategoryBBounded
        (isCoherent.{u, u} B S hS X.1 X.2)).FullSubcategory :=
  (DerivedCategoryB.derivedCategoryBBounded (isCoherent.{u, u} B S hS X.1 X.2)).lift
    (DerivedCategory.Bounded.ι ⋙ (isCoherent.{u, u} B S hS X.1 X.2).ι.mapDerivedCategory)
    fun K ↦ ⟨⟨(DerivedCategoryB.isBoundedBelow_mapDerivedCategory_obj_iff
          (isCoherent.{u, u} B S hS X.1 X.2).ι K.obj).2
          ((DerivedCategoryB.isBoundedBelow_iff_exists_isGE K.obj).2 K.property.1),
        (DerivedCategoryB.isBoundedAbove_mapDerivedCategory_obj_iff
          (isCoherent.{u, u} B S hS X.1 X.2).ι K.obj).2
          ((DerivedCategoryB.isBoundedAbove_iff_exists_isLE K.obj).2 K.property.2)⟩,
      coherentDerivedComparison_mem B S hS X.1 X.2 K.obj⟩

/-- The inclusion `Dᵇ(coh(X)) ⥤ D⁻(coh(X))`. -/
def cohDerivedBoundedToMinus :
    DerivedCategory.Bounded (CoherentModules.{u, u} B S hS X.1 X.2) ⥤
      DerivedCategory.Minus (CoherentModules.{u, u} B S hS X.1 X.2) :=
  ObjectProperty.ιOfLE fun _ hK ↦ hK.2

instance : (cohDerivedBoundedToMinus X).Full :=
  inferInstanceAs (ObjectProperty.ιOfLE _).Full

instance : (cohDerivedBoundedToMinus X).Faithful :=
  inferInstanceAs (ObjectProperty.ιOfLE _).Faithful

section Noetherian

variable {X} (hX : Space.IsNoetherian B S hS X.1)

include hX

/-- Let `X` be a Noetherian algebraic space. The functor `D(Qcoh(X)) ⥤ D(𝒪_X)` induced by the
inclusion of the quasi-coherent modules is full. -/
theorem full_mapDerivedCategory_quasicoherentSheavesι :
    (quasicoherentSheavesι B S hS X).mapDerivedCategory.Full :=
  have := quasicoherentDerivedComparison_isEquivalence_of_isNoetherian B S hS X
    hX
  Functor.Full.of_iso (quasicoherentDerivedComparisonCompιIso B S hS X.1 X.2)

/-- Let `X` be a Noetherian algebraic space. The functor `D(Qcoh(X)) ⥤ D(𝒪_X)` induced by the
inclusion of the quasi-coherent modules is faithful. -/
theorem faithful_mapDerivedCategory_quasicoherentSheavesι :
    (quasicoherentSheavesι B S hS X).mapDerivedCategory.Faithful :=
  have := quasicoherentDerivedComparison_isEquivalence_of_isNoetherian B S hS X
    hX
  Functor.Faithful.of_iso (quasicoherentDerivedComparisonCompιIso B S hS X.1 X.2)

/-- Let `X` be a Noetherian algebraic space. The functor `D⁻(coh(X)) ⥤ D(𝒪_X)` is full. -/
theorem full_cohDerivedMinusι : (cohDerivedMinusι X).Full :=
  have : Fact (HasEtaleLocalProperty B S hS X.1 fun V : Scheme.{u} ↦ IsLocallyNoetherian V) :=
    ⟨hX.2.2⟩
  have := full_cohDerivedMinusInclusion hX.1 hX.2.1
  have := full_mapDerivedCategory_quasicoherentSheavesι hX
  Functor.Full.of_iso (cohDerivedMinusInclusionCompIso X)

/-- Let `X` be a Noetherian algebraic space. The functor `D⁻(coh(X)) ⥤ D(𝒪_X)` is faithful. -/
theorem faithful_cohDerivedMinusι : (cohDerivedMinusι X).Faithful :=
  have : Fact (HasEtaleLocalProperty B S hS X.1 fun V : Scheme.{u} ↦ IsLocallyNoetherian V) :=
    ⟨hX.2.2⟩
  have := faithful_cohDerivedMinusInclusion hX.1 hX.2.1
  have := faithful_mapDerivedCategory_quasicoherentSheavesι hX
  Functor.Faithful.of_iso (cohDerivedMinusInclusionCompIso X)

/-- On a Noetherian algebraic space, every bounded above object of `D(𝒪_X)` with coherent
cohomology is in the essential image of `D⁻(coh(X)) ⥤ D(𝒪_X)`. -/
theorem essImage_cohDerivedMinusι_of_derivedCategoryBMinus
    {E : DerivedCategory (Space.Modules.{u, u} B S hS X.1 X.2)}
    (hE : DerivedCategoryB.derivedCategoryBMinus (isCoherent.{u, u} B S hS X.1 X.2) E) :
    (cohDerivedMinusι X).essImage E := by
  have : Fact (HasEtaleLocalProperty B S hS X.1 fun V : Scheme.{u} ↦ IsLocallyNoetherian V) :=
    ⟨hX.2.2⟩
  have := quasicoherentDerivedComparison_isEquivalence_of_isNoetherian B S hS X
    hX
  obtain ⟨E', ⟨e'⟩⟩ := Functor.EssSurj.mem_essImage
    (F := quasicoherentDerivedComparison B S hS X.1 X.2)
    ⟨E, fun n ↦ (hE.2 n).toIsQuasicoherentOnSite⟩
  have e : (quasicoherentSheavesι B S hS X).mapDerivedCategory.obj E' ≅ E :=
    ((quasicoherentDerivedComparisonCompιIso B S hS X.1 X.2).app E').symm ≪≫
      (ObjectProperty.ι _).mapIso e'
  have hE' : DerivedCategoryB.derivedCategoryBMinus (cohInQcoh X) E' :=
    ⟨(DerivedCategoryB.isBoundedAbove_mapDerivedCategory_obj_iff
        (quasicoherentSheavesι B S hS X) E').1 (DerivedCategoryB.isBoundedAbove_of_iso e.symm hE.1),
      fun n ↦ (isCoherent.{u, u} B S hS X.1 X.2).prop_of_iso
        ((DerivedCategory.homologyFunctor _ n).mapIso e.symm ≪≫
          ((quasicoherentSheavesι B S hS X).mapDerivedCategoryHomologyIso n).app E') (hE.2 n)⟩
  obtain ⟨K, ⟨eK⟩⟩ := (essImage_cohDerivedMinusInclusion hX.1 hX.2.1 E').2 hE'
  exact ⟨K, ⟨((cohDerivedMinusInclusionCompIso X).app K).symm ≪≫
    (quasicoherentSheavesι B S hS X).mapDerivedCategory.mapIso eK ≪≫ e⟩⟩

/-- **Lemma 4.7** (`lem:enhanced_to_D_coh_equivalences`), the bounded above case: for a
Noetherian algebraic space `X`, the functor `D⁻(coh(X)) ⥤ D⁻_coh(X)` is an equivalence.

Source statement: Let $X$ be a Noetherian algebraic space.  Then the functors
$D^-(\operatorname{coh}(X)) \to D^-_{\operatorname{coh}}(X)$ and
$D^b(\operatorname{coh}(X)) \to D^b_{\operatorname{coh}}(X)$ are equivalences.

The functor is the composite of `D⁻(coh(X)) ⥤ D(Qcoh(X))`, fully faithful with essential image
`D⁻_{coh(X)}(Qcoh(X))` by Lemma 4.6 (`isEquivalence_cohToQcohDerivedMinus`), and of
`D(Qcoh(X)) ⥤ D(𝒪_X)`, fully faithful with essential image `D_qc(X)` by AxiomMath's
`Space.quasicoherentDerivedComparison_isEquivalence_of_isNoetherian` (Stacks 09TN). -/
@[paper Lan26g "lem:enhanced_to_D_coh_equivalences" "(bounded above)"]
theorem isEquivalence_cohDerivedMinus : (cohDerivedMinus X).IsEquivalence :=
  have := full_cohDerivedMinusι hX
  have := faithful_cohDerivedMinusι hX
  { full.map_surjective f :=
      (cohDerivedMinusι X).map_surjective f.hom |>.imp fun _ hg ↦ ObjectProperty.hom_ext _ hg
    faithful.map_injective h :=
      (cohDerivedMinusι X).map_injective (congrArg (fun q ↦ q.hom) h)
    essSurj.mem_essImage K :=
      have ⟨Y, ⟨e⟩⟩ := essImage_cohDerivedMinusι_of_derivedCategoryBMinus hX K.property
      ⟨Y, ⟨ObjectProperty.isoMk _ e⟩⟩ }

/-- **Lemma 4.7** (`lem:enhanced_to_D_coh_equivalences`), the bounded case: for a Noetherian
algebraic space `X`, the functor `Dᵇ(coh(X)) ⥤ Dᵇ_coh(X)` is an equivalence.

Source statement: Let $X$ be a Noetherian algebraic space.  Then the functors
$D^-(\operatorname{coh}(X)) \to D^-_{\operatorname{coh}}(X)$ and
$D^b(\operatorname{coh}(X)) \to D^b_{\operatorname{coh}}(X)$ are equivalences.

It follows from the bounded above case `isEquivalence_cohDerivedMinus`: the functor
`D⁻(coh(X)) ⥤ D(𝒪_X)` reflects boundedness below. -/
@[paper Lan26g "lem:enhanced_to_D_coh_equivalences" "(bounded)"]
theorem isEquivalence_cohDerivedBounded : (cohDerivedBounded X).IsEquivalence :=
  have := full_cohDerivedMinusι hX
  have := faithful_cohDerivedMinusι hX
  { full.map_surjective f :=
      (cohDerivedBoundedToMinus X ⋙ cohDerivedMinusι X).map_surjective f.hom |>.imp
        fun _ hg ↦ ObjectProperty.hom_ext _ hg
    faithful.map_injective h :=
      (cohDerivedBoundedToMinus X ⋙ cohDerivedMinusι X).map_injective
        (congrArg (fun q ↦ q.hom) h)
    essSurj.mem_essImage K :=
      have ⟨Y, ⟨e⟩⟩ := essImage_cohDerivedMinusι_of_derivedCategoryBMinus hX
        ⟨K.property.1.2, K.property.2⟩
      have hb : DerivedCategoryB.IsBoundedBelow Y.obj :=
        (DerivedCategoryB.isBoundedBelow_mapDerivedCategory_obj_iff
          (isCoherent.{u, u} B S hS X.1 X.2).ι Y.obj).1
          (DerivedCategoryB.isBoundedBelow_of_iso e.symm K.property.1.1)
      ⟨⟨Y.obj, (DerivedCategoryB.isBoundedBelow_iff_exists_isGE Y.obj).1 hb, Y.property⟩,
        ⟨ObjectProperty.isoMk _ e⟩⟩ }

end Noetherian

end DCAG.AlgebraicSpace
