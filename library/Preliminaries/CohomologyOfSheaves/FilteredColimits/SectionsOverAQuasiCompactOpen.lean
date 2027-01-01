/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Topology/Sheaves/Cohomology/FilteredColimits/SectionsOverAQuasiCompactOpen.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names, docstrings and proofs.
-/
module

import Mathlib.Topology.Constructible
public import Mathlib.Topology.Spectral.Prespectral
public import Preliminaries.CohomologyOfSheaves.Locality.CohomologyVanishesLocally
import Preliminaries.ModulesOnSites.Sheaf.ToSheafColimits
import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.QuasiCompactCoproductSections
import Preliminaries.SitesAndSheaves.SheafComposeColimits
import Preliminaries.Topology.Bases.QuasiCompactOpens

/-!
# Sections over a quasi-compact open commute with filtered colimits

Let `X` be a space with a basis of quasi-compact opens, in which the intersection of two
quasi-compact opens is quasi-compact, and let `U` be a quasi-compact open of `X`.

## Main results

* `DCAG.Cohomology.Sections.preservesColimitsOfShape_sheafSections_of_isCompact`: `Γ(U, -)` commutes
  with filtered colimits of abelian sheaves.
* `DCAG.Cohomology.Sections.preservesColimitsOfShape_secF_of_isCompact`: the same for sheaves of
  modules.

## References

* [Stacks Project, Tag 009F](https://stacks.math.columbia.edu/tag/009F)
-/

public section

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace

universe u

namespace DCAG.Cohomology.Sections

variable {X : Type u} [TopologicalSpace X] [PrespectralSpace X] [QuasiSeparatedSpace X]
  {I : Type u} [SmallCategory I] [IsFiltered I]

omit [SmallCategory I] [IsFiltered I] in
/-- Every covering sieve of a quasi-compact open contains a finite covering by quasi-compact opens
with quasi-compact intersections. -/
private theorem exists_finite_quasiCompact_refinement (U : Opens X) (hU : IsCompact (U : Set X))
    (S : Sieve U) (hS : S ∈ Opens.grothendieckTopology X U) :
    ∃ 𝒱 : PreZeroHypercover.{u} U,
      Finite 𝒱.I₀ ∧ 𝒱.sieve₀ ∈ Opens.grothendieckTopology X U ∧ 𝒱.sieve₀ ≤ S ∧
        ∀ j j' : 𝒱.I₀, ∃ (W : Opens X) (p : W ⟶ 𝒱.X j) (q : W ⟶ 𝒱.X j'),
          IsPullback p q (𝒱.f j) (𝒱.f j') ∧
            (Opens.grothendieckTopology X).IsQuasiCompactObject W := by
  obtain ⟨ι, J, W, hWo, -, hW, hWW, hWS⟩ :=
    hasCofinalCompactRefinements_of_isCompact_isOpen ‹_› ‹_› U.isOpen hU
      (K := { V : Opens X // ∃ h : V ≤ U, S (homOfLE h) }) (fun V ↦ (V.1 : Set X))
      (fun V ↦ V.1.isOpen) fun x hx ↦
        let ⟨V, g, hg, hxV⟩ := hS x hx
        Set.mem_iUnion.2 ⟨⟨V, g.le, hg⟩, hxV⟩
  have hWU (j) (hj : j ∈ J) : W j ⊆ (U : Set X) := hW ▸ Set.subset_biUnion_of_mem hj
  refine ⟨⟨ULift.{u, 0} J, fun j ↦ ⟨W j.down, hWo _ j.down.2⟩, fun j ↦ homOfLE (hWU _ j.down.2)⟩,
    Finite.of_equiv _ Equiv.ulift.symm, fun x hx ↦ ?_, fun V g hg ↦ ?_, fun j j' ↦ ?_⟩
  · obtain ⟨j, hj, hxj⟩ := Set.mem_iUnion₂.1 (hW ▸ hx : x ∈ ⋃ j ∈ J, W j)
    exact ⟨_, _, Sieve.ofArrows_mk _ _ (ULift.up ⟨j, hj⟩), hxj⟩
  · obtain ⟨j, a, rfl⟩ := (Sieve.mem_ofArrows_iff _ _ _).1 hg
    obtain ⟨V, hV⟩ := hWS _ j.down.2
    exact S.downward_closed (S.downward_closed V.2.2 (homOfLE hV : _ ⟶ V.1)) a
  · refine ⟨_, pullback.fst _ _, pullback.snd _ _, IsPullback.of_hasPullback _ _,
      DCAG.SheafOfModules.isQuasiCompactObject_of_isCompact (X := TopCat.of X) _ ?_⟩
    rw [CompleteLattice.pullback_eq_inf, Opens.coe_inf]
    exact hWW _ j.down.2 _ j'.down.2

/-- Sections of sheaves of sets over a quasi-compact open commute with filtered colimits. -/
@[stacks 009F "(4), for a quasi-separated space with a basis of quasi-compact opens"]
theorem preservesColimitsOfShape_sheafSections_type_of_isCompact (U : Opens X)
    (hU : IsCompact (U : Set X)) :
    PreservesColimitsOfShape I
      ((sheafSections (Opens.grothendieckTopology X) (Type u)).obj (op U)) where
  preservesColimit {F} :=
    have := (isIso_iff_bijective _).2
      ((CategoryTheory.Sheaf.injective_and_bijective_colimit_post_sheafSections
        (Opens.grothendieckTopology X) F U).2.2.2 (exists_finite_quasiCompact_refinement U hU))
    preservesColimit_of_isIso_post _ _

/-- Sections of abelian sheaves over a quasi-compact open commute with filtered colimits. -/
theorem preservesColimitsOfShape_sheafSections_of_isCompact
    [HasSheafify (Opens.grothendieckTopology X) AddCommGrpCat.{u}] (U : Opens X)
    (hU : IsCompact (U : Set X)) :
    PreservesColimitsOfShape I
      ((sheafSections (Opens.grothendieckTopology X) AddCommGrpCat.{u}).obj (op U)) := by
  have := preservesColimitsOfShape_sheafSections_type_of_isCompact (I := I) U hU
  have : PreservesColimitsOfShape I
      (sheafCompose (Opens.grothendieckTopology X) (forget AddCommGrpCat.{u})) :=
    CategoryTheory.preservesColimitsOfShape_sheafCompose _ _ _
  have : PreservesColimitsOfShape I
      ((sheafSections (Opens.grothendieckTopology X) AddCommGrpCat.{u}).obj (op U) ⋙
        forget AddCommGrpCat.{u}) :=
    inferInstanceAs (PreservesColimitsOfShape I
      (sheafCompose (Opens.grothendieckTopology X) (forget AddCommGrpCat.{u}) ⋙
        (sheafSections (Opens.grothendieckTopology X) (Type u)).obj (op U)))
  have : ReflectsColimitsOfShape I (forget AddCommGrpCat.{u}) :=
    reflectsColimitsOfShape_of_reflectsIsomorphisms
  exact preservesColimitsOfShape_of_reflects_of_preserves _ (forget AddCommGrpCat.{u})

/-- Sections of sheaves of modules over a quasi-compact open commute with filtered colimits. -/
theorem preservesColimitsOfShape_secF_of_isCompact
    (R : Sheaf (Opens.grothendieckTopology X) RingCat.{u})
    [HasSheafify (Opens.grothendieckTopology X) AddCommGrpCat.{u}]
    [(Opens.grothendieckTopology X).WEqualsLocallyBijective AddCommGrpCat.{u}]
    (U : Opens X) (hU : IsCompact (U : Set X)) :
    PreservesColimitsOfShape I (secF R U : SheafOfModules.{u} R ⥤ AddCommGrpCat.{u}) :=
  have := SheafOfModules.preservesColimitsOfShape_toSheaf (J := I) R
  have := preservesColimitsOfShape_sheafSections_of_isCompact (I := I) U hU
  inferInstanceAs (PreservesColimitsOfShape I (SheafOfModules.toSheaf.{u} R ⋙
    (sheafSections (Opens.grothendieckTopology X) AddCommGrpCat.{u}).obj (op U)))

end DCAG.Cohomology.Sections

end
