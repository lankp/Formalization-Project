/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Blowup/Transform/TwoTermResolution.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to what this library needs;
names, docstrings and proofs.
-/
module

public import Preliminaries.CohomologyOfSheaves.HomComplexAndStrictPerfection.InternalHomComplex
public import Preliminaries.CohomologyOfSheaves.PerfectComplexes.FiniteFreeRepresentation
public import Preliminaries.CohomologyOfSheaves.PerfectComplexes.TensorProduct
public import Preliminaries.CohomologyOfSheaves.PerfectComplexes.TriangulatedSubcategory
public import Preliminaries.CohomologyOfSheaves.PseudoCoherence.FiniteType
public import Preliminaries.CohomologyOfSheaves.PseudoCoherence.LocalApproximation
public import Preliminaries.CohomologyOfSheaves.PushforwardClosedImmersion
public import Preliminaries.CohomologyOfSheaves.TorAmplitude.FlatRepresentative
public import Preliminaries.CohomologyOfSheaves.TorAmplitude.Triangles
public import Preliminaries.CohomologyOnSites.TorAmplitude.FlatRepresentatives
public import Preliminaries.DerivedCategories.DerivableOfInverts
public import Preliminaries.DerivedCategories.HomotopyCategory.Triangulated
public import Preliminaries.DerivedCategories.KGroup.Ring
public import Preliminaries.DerivedCategories.MappingConeDegreewiseIso
public import Preliminaries.HomologicalAlgebra.Abelian.GrothendieckGroup
public import Preliminaries.ModulesOnSites.FlatTensorProduct
public import Preliminaries.ModulesOnSites.Sheaf.RingedPoint
public import Preliminaries.ModulesOnSites.Sheaf.RingedToposModules
public import Preliminaries.ModulesOnSites.Sheaf.TensorExactness
public import Preliminaries.ModulesOnSites.Sheaf.UnitFinitePresentationSite
public import Preliminaries.MoreOnAlgebra.TensorComplex.SingleBifunctorTensor
public import Preliminaries.SheavesOfModules.ExtensionByZero.Flat
public import SchemeTheory.MoreOnMorphisms.PseudoCoherent.PseudoCoherentTfae
public import SchemeTheory.MorphismsOfSchemes.PseudoCoherentFrom
public import SchemeTheory.PropertiesOfSchemes.FiberRank.Basic
public import SchemeTheory.PropertiesOfSchemes.FiberRank.LocallyFree
public import SchemeTheory.PropertiesOfSchemes.FiniteLocallyFreeDescent.FlatFinitePresentation
public import SchemeTheory.PropertiesOfSchemes.RestrictFree
public import SchemeTheory.PropertiesOfSchemes.TensorFinitePresentation.Basic
import Preliminaries.Tags.EgaSgaAttribute

/-!
# The kernel of a surjection onto a module of Tor dimension at most one

Let `0 ⟶ 𝒜 ⟶ ℬ ⟶ 𝒞 ⟶ 0` be a short exact sequence of modules on a scheme, and let `𝒞` have Tor
dimension at most one. If `ℬ` is flat, then so is `𝒜`. If `ℬ` is finite locally free and `𝒜` is
finitely presented, then `𝒜` is finite locally free.

## Main results

* `AlgebraicGeometry.hasTorAmplitude_singleFunctor_of_isFlat`
* `AlgebraicGeometry.isFlat_of_shortExact_hasTorAmplitude`
* `AlgebraicGeometry.isFiniteLocallyFree_of_shortExact_hasTorAmplitude`

## References

* [Stacks Project, Tag 0ESQ](https://stacks.math.columbia.edu/tag/0ESQ)
* [Stacks Project, Tag 08CJ](https://stacks.math.columbia.edu/tag/08CJ)
* [Stacks Project, Tag 08CI](https://stacks.math.columbia.edu/tag/08CI)
* [Stacks Project, Tag 05P2](https://stacks.math.columbia.edu/tag/05P2)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open AlgebraicGeometry TopologicalSpace StrictlyPerfect
open AlgebraicGeometry.RingedSpace.KFlatDerivedPullback
open DCAG.Cohomology.PerfectComplexes DCAG.Cohomology.TorAmplitude

universe u d

namespace AlgebraicGeometry

attribute [local instance] HasDerivedCategory.standard

/-- A finite locally free module, in the sense of the class, has local trivializations. -/
theorem isFiniteLocallyFree_of_isFiniteLocallyFreeClass {Y : Scheme.{u}} (M : Y.Modules)
    [SheafOfModules.IsFiniteLocallyFree.{u, u, u} M] :
    DCAG.FiniteLocallyFree.IsFiniteLocallyFree.{u, u, u} (R := Y.ringCatSheaf) M :=
  ⟨SheafOfModules.IsFiniteLocallyFree.exists_isFiniteLocallyFreeData⟩

/-- A flat module in degree zero has Tor amplitude in `[0, 0]`. -/
@[sga "6 I 5.4" "Case n = 0"]
theorem hasTorAmplitude_singleFunctor_of_isFlat (Y : Scheme.{u}) (M : Y.Modules)
    (hM : AlgebraicGeometry.SheafOfModules.IsFlat.{u, u, u, u} (O := Y.sheaf) M) :
    HasTorAmplitude Y.toRingedSpace
      ((DerivedCategory.singleFunctor Y.Modules 0).obj M) 0 0 := by
  classical
  set K := (HomologicalComplex.single Y.Modules (ComplexShape.up ℤ) 0).obj M with hK
  have hflat (i : ℤ) : AlgebraicGeometry.SheafOfModules.IsFlat.{u, u, u, u}
      (O := Y.sheaf) (K.X i) := by
    by_cases hi : i = 0
    · subst hi
      rw [hK, show ((HomologicalComplex.single Y.Modules (ComplexShape.up ℤ) 0).obj M).X 0 = M from
        HomologicalComplex.single_obj_X_self _ _ _]
      exact hM
    · exact DCAG.SheafOfModules.isFlat_of_isZero Y.sheaf
        (HomologicalComplex.isZero_single_obj_X (ComplexShape.up ℤ) 0 M i hi)
  have hterms (i : ℤ) (hi : i ∉ Set.Icc (0 : ℤ) 0) : IsZero (K.X i) := by
    have hi0 : i ≠ 0 := by simp only [Set.mem_Icc] at hi; lia
    exact HomologicalComplex.isZero_single_obj_X (ComplexShape.up ℤ) 0 M i hi0
  exact DCAG.Cohomology.TorAmplitude.hasTorAmplitude_of_flat_representative
    (X := Y.toRingedSpace) _ 0 0 K hflat hterms (Iso.refl _)

/-- A finite locally free module in degree zero has Tor amplitude in `[0, 0]`. -/
theorem hasTorAmplitude_singleFunctor_of_isFiniteLocallyFree (Y : Scheme.{u}) (M : Y.Modules)
    (hM : DCAG.FiniteLocallyFree.IsFiniteLocallyFree.{u, u, u} (R := Y.ringCatSheaf) M) :
    HasTorAmplitude Y.toRingedSpace
      ((DerivedCategory.singleFunctor Y.Modules 0).obj M) 0 0 :=
  hasTorAmplitude_singleFunctor_of_isFlat Y M
    (@Scheme.Modules.isFlat_of_isFiniteLocallyFree Y M hM)

/-- Tor amplitude in `[0, 0]` implies Tor amplitude in `[-1 + 1, 0 + 1]`. -/
private theorem hasTorAmplitude_shift_of_hasTorAmplitude_zero {Y : Scheme.{u}}
    {K : DerivedCategory Y.Modules} (h : HasTorAmplitude Y.toRingedSpace K 0 0) :
    HasTorAmplitude Y.toRingedSpace K (-1 + 1) (0 + 1) :=
  DCAG.Cohomology.TorAmplitude.HasTorAmplitude.mono.{u, u + 1} h
    (show (-1 : ℤ) + 1 ≤ 0 by lia) (show (0 : ℤ) ≤ 0 + 1 by lia)

/-- Let `0 ⟶ 𝒜 ⟶ ℬ ⟶ 𝒞 ⟶ 0` be a short exact sequence of `𝒪_Y`-modules. If `ℬ` is flat and `𝒞` has
Tor amplitude in `[-1, 0]`, then `𝒜` is flat. -/
theorem isFlat_of_shortExact_hasTorAmplitude {Y : Scheme.{u}} (S : ShortComplex Y.Modules)
    (hS : S.ShortExact)
    (h₂ : AlgebraicGeometry.SheafOfModules.IsFlat.{u, u, u, u} (O := Y.sheaf) S.X₂)
    (h₃ : HasTorAmplitude Y.toRingedSpace
      ((DerivedCategory.singleFunctor Y.Modules 0).obj S.X₃) (-1) 0) :
    AlgebraicGeometry.SheafOfModules.IsFlat.{u, u, u, u} (O := Y.sheaf) S.X₁ := by
  have hB := hasTorAmplitude_shift_of_hasTorAmplitude_zero
    (hasTorAmplitude_singleFunctor_of_isFlat Y S.X₂ h₂)
  have hA : HasTorAmplitude Y.toRingedSpace
      ((DerivedCategory.singleFunctor Y.Modules 0).obj S.X₁) 0 1 :=
    DCAG.Cohomology.TorAmplitude.HasTorAmplitude.mono.{u, u + 1}
      (DCAG.Cohomology.TorAmplitude.hasTorAmplitude_obj₁
        hS.singleTriangle hS.singleTriangle_distinguished (-1) 0 hB h₃)
      (show (0 : ℤ) ≤ -1 + 1 by lia) (show (0 : ℤ) + 1 ≤ 1 by lia)
  exact DCAG.Cohomology.TorAmplitude.isFlat_of_hasTorAmplitude_single
    S.X₁ 0 1 hA

/-- Let `0 ⟶ 𝒜 ⟶ ℬ ⟶ 𝒞 ⟶ 0` be a short exact sequence of `𝒪_Y`-modules. If `ℬ` is finite locally
free, `𝒞` has Tor amplitude in `[-1, 0]` and `𝒜` is finitely presented, then `𝒜` is finite locally
free. It serves for blowups that make the cohomology sheaves of a perfect complex perfect
([Stacks, Tag 0ESQ]). -/
theorem isFiniteLocallyFree_of_shortExact_hasTorAmplitude {Y : Scheme.{u}}
    (S : ShortComplex Y.Modules) (hS : S.ShortExact)
    (h₂ : DCAG.FiniteLocallyFree.IsFiniteLocallyFree.{u, u, u} (R := Y.ringCatSheaf) S.X₂)
    (h₃ : HasTorAmplitude Y.toRingedSpace
      ((DerivedCategory.singleFunctor Y.Modules 0).obj S.X₃) (-1) 0)
    (hfp : SheafOfModules.IsFinitePresentation.{u, u, u} S.X₁) :
    DCAG.FiniteLocallyFree.IsFiniteLocallyFree.{u, u, u} (R := Y.ringCatSheaf) S.X₁ := by
  have hflat : AlgebraicGeometry.SheafOfModules.IsFlat.{u, u, u, u} (O := Y.sheaf) S.X₁ :=
    isFlat_of_shortExact_hasTorAmplitude S hS
      (@Scheme.Modules.isFlat_of_isFiniteLocallyFree Y S.X₂ h₂) h₃
  have hclass : SheafOfModules.IsFiniteLocallyFree.{u, u, u} S.X₁ :=
    (SheafOfModules.isFiniteLocallyFree_iff_isFlat_and_isFinitePresentation S.X₁).mpr
      ⟨hflat, hfp⟩
  exact isFiniteLocallyFree_of_isFiniteLocallyFreeClass S.X₁

end AlgebraicGeometry

end
