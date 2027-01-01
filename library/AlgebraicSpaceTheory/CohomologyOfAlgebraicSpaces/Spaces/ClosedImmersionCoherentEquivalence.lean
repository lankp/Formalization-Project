/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/ClosedImmersionCoherentEquivalence.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library.
-/
module

public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.CoherentIrreducibleIdealInjection
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.CoherentSupportSeparation
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.ClosedImmersionModuleEssentialImage
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.ClosedImmersionQuasicoherentPushforward
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.FinitePushforwardQuasicoherent
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.CoherentModulePullback
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.InjectiveQuasicoherentPushforward
public import Preliminaries.ModulesOnSites.Sheaf.ModuleTypesUnderEquivalence
public import Preliminaries.ModulesOnSites.Sheaf.RingedToposPullbackModulesComp

/-!
# Coherent modules on a closed subspace

Let `i : Z ⟶ X` be a closed immersion of locally Noetherian algebraic spaces, given by the sheaf of
ideals `ℐ` of `𝒪_X`.

## Main results

* `AlgebraicGeometry.Space.isCoherent_modulePushforward_of_isClosedImmersion`: the direct image of a
  coherent module on `Z` is coherent.
* `AlgebraicGeometry.Space.exists_isCoherent_modulePushforward_iso_of_annihilatedByKerIdeal`: a
  coherent module on `X` that is annihilated by `ℐ` is the direct image of a coherent module on `Z`.

## References

* [Stacks Project, Tag 08AM](https://stacks.math.columbia.edu/tag/08AM)
* [Stacks Project, Tag 060Z](https://stacks.math.columbia.edu/tag/060Z)
* [Stacks Project, Tag 03M9](https://stacks.math.columbia.edu/tag/03M9)
* [Stacks Project, Tag 07UB](https://stacks.math.columbia.edu/tag/07UB)
-/

@[expose] public noncomputable section

open CategoryTheory Opposite

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    {Z X : AlgebraicSpaces B S hS}

/-! ### Direct image preserves coherence -/

/-- Let `i : Z ⟶ X` be a closed immersion of algebraic spaces with `X` locally Noetherian. The
direct image of a coherent module on `Z` is coherent. -/
theorem isCoherent_modulePushforward_of_isClosedImmersion
    (hX : HasEtaleLocalProperty B S hS X.1 (fun T : Scheme.{u} ↦ IsLocallyNoetherian T))
    (i : Z ⟶ X) (hi : IsClosedImmersion B S hS i.hom)
    (G : Modules.{u, u} B S hS Z.1 Z.2) (hG : IsCoherent B S hS Z.1 Z.2 G) :
    IsCoherent B S hS X.1 X.2 ((modulePushforward B S hS i).obj G) := by
  have hfin : IsFinite B S hS i.hom := isFinite_of_isClosedImmersion B S hS i.hom hi
  have hrep := relativelyRepresentable_hom_of_isFinite B S hS i hfin
  have _ : SheafOfModules.IsCoherentOnSite G := hG.toIsCoherentOnSite
  have hbc : ((smallBaseChangeModulePushforward.{u, u} B S hS i hrep).obj G).IsFiniteType :=
    (isFiniteType_iff_smallBaseChangePushforward_of_isQuasicoherentOnSite B S hS i hfin G
      hG.toIsQuasicoherentOnSite).1 inferInstance
  have hft : ((modulePushforward B S hS i).obj G).IsFiniteType :=
    DCAG.SheafOfModules.Intrinsic.isFiniteType_of_iso
      ((modulePushforwardChartIso B S hS i hrep).app G).symm hbc
  have _ : Fact (HasEtaleLocalProperty B S hS X.1
    (fun V : Scheme.{u} ↦ IsLocallyNoetherian V)) := ⟨hX⟩
  refine (isCoherent_iff_isQuasicoherentOnSite_and_isFiniteType B S hS X.1 X.2
    ((modulePushforward B S hS i).obj G)).2 ⟨?_, ?_⟩
  · exact isQuasicoherentOnSite_modulePushforward_of_isClosedImmersion B S hS i hi G
      hG.toIsQuasicoherentOnSite
  · exact DCAG.SheafOfModules.presheaf_isFiniteType_of_isFiniteType _ hft

/-! ### Essential surjectivity -/

/-- Let `i : Z ⟶ X` be a closed immersion with `Z` locally Noetherian. A coherent module on `X` that
is annihilated by the sheaf of ideals of `Z` is the direct image of a coherent module on `Z`. -/
@[stacks 08AM "essential surjectivity"]
theorem exists_isCoherent_modulePushforward_iso_of_annihilatedByKerIdeal
    (hZ : HasEtaleLocalProperty B S hS Z.1 (fun T : Scheme.{u} ↦ IsLocallyNoetherian T))
    (i : Z ⟶ X) (hi : IsClosedImmersion B S hS i.hom)
    (F : Modules.{u, u} B S hS X.1 X.2) (hF : IsCoherent B S hS X.1 X.2 F)
    (hann : AnnihilatedByKerIdeal B S hS i F) :
    ∃ G : Modules.{u, u} B S hS Z.1 Z.2, IsCoherent B S hS Z.1 Z.2 G ∧
      Nonempty ((modulePushforward B S hS i).obj G ≅ F) := by
  have _ : Fact (HasEtaleLocalProperty B S hS Z.1
    (fun V : Scheme.{u} ↦ IsLocallyNoetherian V)) := ⟨hZ⟩
  have _ : IsIso ((modulePullbackAdjunction B S hS i).unit.app F) :=
    (essImage_modulePushforward_iff_isIso_modulePullbackAdjunction_unit B S hS i hi F).1
      (essImage_modulePushforward_of_annihilatedByKerIdeal B S hS i hi F hann)
  exact ⟨(modulePullback B S hS i).obj F, isCoherent_modulePullback B S hS i F hF,
    ⟨(asIso ((modulePullbackAdjunction B S hS i).unit.app F)).symm⟩⟩

end AlgebraicGeometry.Space

end
