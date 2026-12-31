/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Variety/EulerChar/ProperVanishing.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules; proofs, docstrings.
-/
module

public import Preliminaries.ModulesOnSites.Topologies.ModuleTypesOnSite
public import Mathlib.Algebra.Homology.DerivedCategory.Ext.EnoughProjectives
public import Mathlib.CategoryTheory.Sites.SheafCohomology.MayerVietoris
public import Mathlib.Topology.Sheaves.MayerVietoris
public import Preliminaries.CohomologyOfSheaves.ModuleComparison.SectionsOverAnOpen
public import SchemeTheory.CohomologyOfSchemes.AlgebraicGeometry.Cohomology.UniformVanishing.Basic
public import SchemeTheory.Varieties.EulerChar.CohomologyComparison
public import SchemeTheory.Varieties.EulerCharAdditivity.TwoOutOfThree

/-!
# Vanishing of the cohomology of a proper scheme over a field in high degrees

On a scheme proper over a field, the cohomology of every quasi-coherent module vanishes in the
degrees at least the affine covering number of the scheme.

## Main results

* `AlgebraicGeometry.isZero_cohomologyOverField_of_affineCoverNum_le`: the vanishing in degrees at
  least the affine covering number.

## References

* [Stacks Project, Tag 01XI](https://stacks.math.columbia.edu/tag/01XI)
* [Stacks Project, Tag 01XJ](https://stacks.math.columbia.edu/tag/01XJ)
-/

@[expose] public noncomputable section

open CategoryTheory Limits Opposite TopologicalSpace

namespace AlgebraicGeometry

universe u

variable (k : Type u) [Field k] {X : Scheme.{u}} (f : X ⟶ Spec (.of k))

/-- **Vanishing of cohomology in high degrees.** On a scheme proper over a field, the cohomology of
a quasi-coherent module vanishes in every degree at least the affine covering number of the
scheme. -/
theorem isZero_cohomologyOverField_of_affineCoverNum_le [IsProper f] (F : X.Modules)
    [F.IsQuasicoherent] (n : ℕ) (hn : minimalAffineCoverCardinality (⊤ : X.Opens) ≤ n) :
    IsZero (cohomologyOverField k f F n) := by
  have : CompactSpace X := (quasiCompact_iff_compactSpace f).mp inferInstance
  have : IsSeparated (terminal.from X) := by
    have : IsSeparated (f ≫ terminal.from (Spec (.of k))) := inferInstance
    simpa using this
  have : IsAffineHom (pullback.diagonal (terminal.from X)) := inferInstance
  have hforget : IsZero
      (((SheafOfModules.evaluation X.ringCatSheaf (op (⊤ : X.Opens))).rightDerived n ⋙
        forget₂ (ModuleCat.{u} (X.ringCatSheaf.obj.obj (op (⊤ : X.Opens))))
          AddCommGrpCat.{u}).obj F) :=
    (isZero_cohomology_of_affineCoverNum_le X F n hn).of_iso
      ((DCAG.Cohomology.ModuleComparison.rightDerivedEvaluationForgetIso
        X.ringCatSheaf ⊤ n).app F)
  exact (ModuleCat.restrictScalars _).map_isZero
    (ModuleCat.isZero_iff_subsingleton.mpr (AddCommGrpCat.subsingleton_of_isZero hforget))

/-- **Additivity of the Euler characteristic on a proper scheme over a field.** For a short exact
sequence `0 ⟶ ℱ₁ ⟶ ℱ₂ ⟶ ℱ₃ ⟶ 0` of coherent modules on a scheme proper over a field,
`χ(X, ℱ₂) = χ(X, ℱ₁) + χ(X, ℱ₃)` as soon as the cohomology of `ℱ₁` and of `ℱ₃` is
finite-dimensional in the degrees below the affine covering number. -/
public theorem eulerCharacteristic_add_of_shortExact_of_finiteDimensional' [IsProper f]
    {S : ShortComplex X.Modules} (hS : S.ShortExact)
    [S.X₁.IsCoherent] [S.X₂.IsCoherent] [S.X₃.IsCoherent]
    (hfin₁ : ∀ n < minimalAffineCoverCardinality (⊤ : X.Opens),
      FiniteDimensional k (cohomologyOverField k f S.X₁ n))
    (hfin₃ : ∀ n < minimalAffineCoverCardinality (⊤ : X.Opens),
      FiniteDimensional k (cohomologyOverField k f S.X₃ n)) :
    eulerCharacteristic k f S.X₂ =
      eulerCharacteristic k f S.X₁ + eulerCharacteristic k f S.X₃ :=
  have : S.X₁.IsQuasicoherent := SheafOfModules.isQuasicoherent_of_isCoherent S.X₁
  have : S.X₃.IsQuasicoherent := SheafOfModules.isQuasicoherent_of_isCoherent S.X₃
  eulerCharacteristic_add_of_shortExact_of_outer k f hS _ hfin₁ hfin₃
    (fun n hn => isZero_cohomologyOverField_of_affineCoverNum_le k f S.X₁ n hn)
    fun n hn => isZero_cohomologyOverField_of_affineCoverNum_le k f S.X₃ n hn

end AlgebraicGeometry

end
