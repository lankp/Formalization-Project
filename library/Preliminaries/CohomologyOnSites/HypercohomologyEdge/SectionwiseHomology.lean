/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/Cohomology/HypercohomologyEdge/SectionwiseHomology.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names, docstrings and proofs.
-/
module

public import Preliminaries.CohomologyOnSites.HypercohomologyEdge.AcyclicObject
public import Preliminaries.CohomologyOnSites.HypercohomologyEdge.HomologyComparisonCriteria
import Preliminaries.CohomologyOnSites.HypercohomologyEdge.KInjectiveSectionsComparison
public import Preliminaries.ModulesOnSites.Sheaf.ToSheafColimits

/-!
# The cohomology sheaves of a K-injective complex over an object without higher cohomology

Let `(C, O)` be a ringed site, `I` a K-injective complex of `O`-modules and `B` a class of objects
that covers the site, over whose members the cohomology sheaves of `I` have no higher cohomology.
Then `H^q(I(U)) ⟶ H^q(I)(U)` is an isomorphism for every `U` in `B`. Equivalently, the sequence
`I^{q-1}(U) ⟶ Z^q(I)(U) ⟶ H^q(I)(U) ⟶ 0` is exact.

## Main definitions

* `DCAG.Cohomology.HypercohomologyEdge.underlyingPresheaf`: the presheaf of abelian groups
  underlying a sheaf of `O`-modules.

## Main results

* `DCAG.Cohomology.HypercohomologyEdge.isIso_homologyComparison_app_of_acyclic_cover`: the map
  `H^q(I(U)) ⟶ H^q(I)(U)` is an isomorphism.
* `DCAG.Cohomology.HypercohomologyEdge.exact_and_epi_sections_of_acyclic_cover`: the sequence is
  exact.

## References

* [Stacks Project, Tag 0BKZ](https://stacks.math.columbia.edu/tag/0BKZ)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite
open DCAG.Cohomology.HypercohomologyEdge.HomologyComparison

namespace DCAG.Cohomology.HypercohomologyEdge

universe u v w g

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  (O : Sheaf J RingCat.{w})
  [HasSheafify J AddCommGrpCat.{w}]
  [J.WEqualsLocallyBijective AddCommGrpCat.{w}]

/-- The functor that takes a sheaf of `O`-modules to the underlying presheaf of abelian groups. -/
abbrev underlyingPresheaf : SheafOfModules.{w} O ⥤ Cᵒᵖ ⥤ AddCommGrpCat.{w} :=
  SheafOfModules.toSheaf O ⋙ sheafToPresheaf J AddCommGrpCat.{w}

/-- The functor that takes a sheaf of `O`-modules to the underlying sheaf of abelian groups
preserves finite colimits. -/
lemma preservesFiniteColimits_toSheaf :
    PreservesFiniteColimits (SheafOfModules.toSheaf.{w} O) :=
  ⟨fun _ _ _ ↦ SheafOfModules.preservesColimitsOfShape_toSheaf O⟩

section Acyclic

variable [IsGrothendieckAbelian.{g} (SheafOfModules.{w} O)]
  [EnoughInjectives (SheafOfModules.{w} O)]

/-- Let `I` be a K-injective complex whose cohomology sheaves have no higher cohomology over the
members of a class `B` of objects that covers the site. Then `H^q(I(U)) ⟶ H^q(I)(U)` is an
isomorphism for every `U` in `B`. This is [Stacks, Tag 0BKZ] for the complex `I`. -/
theorem isIso_homologyComparison_app_of_acyclic_cover
    (I : CochainComplex (SheafOfModules.{w} O) ℤ) (hI : I.IsKInjective)
    (B : ObjectProperty C) (hB : J.HasEnoughObjects B)
    (hvan : ∀ V : C, B V → ∀ p : ℕ, 0 < p → ∀ m : ℤ,
      IsZero (((SheafOfModules.evaluation O (.op V)).rightDerived p).obj (I.homology m)))
    {U : C} (hU : B U) (q : ℤ) :
    IsIso ((homologyComparison (underlyingPresheaf O) I q).app (op U)) := by
  let _ := HasDerivedCategory.standard (SheafOfModules.{w} O)
  have h := isIso_evaluation_map_homologyComparison_forget O U q I hI
    (isIso_hypercohomologyEdge_app_of_acyclic_cover O U _ B hB
      (fun V hV p hp m ↦ (hvan V hV p hp m).of_iso
        (((SheafOfModules.evaluation O (.op V)).rightDerived p).mapIso
          ((DerivedCategory.homologyFunctorFactorsh _ m).app _ ≪≫
            (HomotopyCategory.homologyFunctorFactors _ _ m).app I))) hU q)
  have := isIso_homologyComparison_of_exact ((evaluation Cᵒᵖ AddCommGrpCat.{w}).obj (op U))
    (((underlyingPresheaf O).mapHomologicalComplex (ComplexShape.up ℤ)).obj I) q
  exact (isIso_map_homologyComparison_iff_leftExactHomologyComparison (underlyingPresheaf O)
    ((evaluation Cᵒᵖ AddCommGrpCat.{w}).obj (op U))
    (SheafOfModules.evaluation O (op U) ⋙ forget₂ _ AddCommGrpCat.{w}) (Iso.refl _) I q).2
      ((isIso_evaluation_map_homologyComparison_forget_iff I q U).1 h)

/-- Let `I` be a K-injective complex whose cohomology sheaves have no higher cohomology over the
members of a class `B` of objects that covers the site. Then the sequence
`I^{q-1}(U) ⟶ Z^q(I)(U) ⟶ H^q(I)(U) ⟶ 0` of abelian groups is exact for every `U` in `B`. -/
theorem exact_and_epi_sections_of_acyclic_cover
    (I : CochainComplex (SheafOfModules.{w} O) ℤ) (hI : I.IsKInjective)
    (B : ObjectProperty C) (hB : J.HasEnoughObjects B)
    (hvan : ∀ V : C, B V → ∀ p : ℕ, 0 < p → ∀ m : ℤ,
      IsZero (((SheafOfModules.evaluation O (.op V)).rightDerived p).obj (I.homology m)))
    {U : C} (hU : B U) (q : ℤ) :
    ((cyclesHomologyShortComplex (underlyingPresheaf O) I q).map
        ((evaluation Cᵒᵖ AddCommGrpCat.{w}).obj (op U))).Exact ∧
      Epi ((cyclesHomologyShortComplex (underlyingPresheaf O) I q).map
        ((evaluation Cᵒᵖ AddCommGrpCat.{w}).obj (op U))).g := by
  let E := (evaluation Cᵒᵖ AddCommGrpCat.{w}).obj (op U)
  let ψ := E.mapShortComplex.map (cyclesHomologyShortComplexHom (underlyingPresheaf O) I q)
  have : IsIso ψ := by
    rw [ShortComplex.isIso_iff]
    exact ⟨inferInstanceAs (IsIso (E.map (𝟙 _))),
      Functor.map_isIso E (cyclesComparison (underlyingPresheaf O) I q),
      isIso_homologyComparison_app_of_acyclic_cover O I hI B hB hvan hU q⟩
  obtain ⟨hex, _⟩ := exact_and_epi_cyclesHomologyShortComplexOfMap (underlyingPresheaf O) I q
  exact (ShortComplex.exact_and_epi_g_iff_of_iso (asIso ψ)).1 ⟨hex.map E,
    inferInstanceAs (Epi (E.map (cyclesHomologyShortComplexOfMap (underlyingPresheaf O) I q).g))⟩

end Acyclic

end DCAG.Cohomology.HypercohomologyEdge

end
