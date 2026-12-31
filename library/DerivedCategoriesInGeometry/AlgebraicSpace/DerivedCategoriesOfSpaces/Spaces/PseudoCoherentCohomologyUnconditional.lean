/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/PseudoCoherentCohomologyUnconditional.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules, docstrings and
proofs.
-/
module

public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.SmallEtaleKernelQuasicoherent
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ChartRestrictionQuasicoherent
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.QuasiCoherentExactSequences
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.QuasicoherentCokernelsUnconditional
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleBinaryProducts
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleRestrictionInverseImage
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Spaces.PseudoCoherentCohomology
public import Preliminaries.DerivedCategories.DerivedCategory.SerreSubcategory

/-!
# Pseudo-coherent complexes on an algebraic space have quasi-coherent cohomology

Let `F` be an algebraic space over a scheme `S` and let `E` be an object of `D(𝒪_F)`.  If `E` is
`n`-pseudo-coherent, then `Hⁱ(E)` is quasi-coherent for `i > n`.  If `E` is pseudo-coherent, then it
lies in `D_QCoh(𝒪_F)`.

## Main results

* `AlgebraicGeometry.Space.isQuasicoherentOnSite_homology_of_isPseudoCoherentFrom`
* `AlgebraicGeometry.Space.derivedCategoryB_of_isPseudoCoherent`
* `AlgebraicGeometry.Space.isClosedUnderKernels_over`,
  `AlgebraicGeometry.Space.isClosedUnderCokernels_over`: on the slices of the small étale site,
  quasi-coherence is closed under kernels and cokernels
* `DCAG.SheafOfModules.isClosedUnderKernels_of_reindex`,
  `DCAG.SheafOfModules.isClosedUnderCokernels_of_reindex`

## References

* [Stacks Project, Tag 08JL](https://stacks.math.columbia.edu/tag/08JL)
* [Stacks Project, Tag 03M1](https://stacks.math.columbia.edu/tag/03M1)
* [Stacks Project, Tag 04M0](https://stacks.math.columbia.edu/tag/04M0)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

namespace DCAG.SheafOfModules

universe u v w

variable {C : Type u} [Category.{v} C] {C' : Type u} [Category.{v} C']
  {J : GrothendieckTopology C} {J' : GrothendieckTopology C'}

variable (e : C' ≌ C) [e.functor.IsContinuous J' J] [e.inverse.IsContinuous J J']
  (R : Sheaf J RingCat.{w}) [e.inverse.IsDenseSubsite J J']

/-- Closure of quasi-coherence under kernels passes along an equivalence of ringed sites. -/
theorem isClosedUnderKernels_of_reindex
    (h : (SheafOfModules.isQuasicoherentOnSite.{u, v, w, w}
      (reindexRing J' e R)).IsClosedUnderKernels) :
    (SheafOfModules.isQuasicoherentOnSite.{u, v, w, w} R).IsClosedUnderKernels where
  kernels_le := by
    have := h
    have : (SheafOfModules.pushforward.{w}
        (𝟙 (reindexRing J' e R))).PreservesZeroMorphisms := ⟨fun _ _ ↦ rfl⟩
    have : (SheafOfModules.pushforward.{w} (𝟙 (reindexRing J' e R))).IsEquivalence :=
      (reindexEquivalence.{w, w, u, v, u, v} e R).isEquivalence_functor
    have hq := isQuasicoherentOnSite_reindex_iff (J' := J') e R
    rintro _ ⟨f, k, hk, hM, hN⟩
    refine (hq k.pt).1 ?_
    exact (SheafOfModules.isQuasicoherentOnSite.{u, v, w, w}
      (reindexRing J' e R)).prop_of_isLimit_kernelFork
      (k.mapIsLimit hk (SheafOfModules.pushforward.{w} (𝟙 (reindexRing J' e R))))
      ((hq _).2 hM) ((hq _).2 hN)

/-- Closure of quasi-coherence under cokernels passes along an equivalence of ringed sites. -/
theorem isClosedUnderCokernels_of_reindex
    (h : (SheafOfModules.isQuasicoherentOnSite.{u, v, w, w}
      (reindexRing J' e R)).IsClosedUnderCokernels) :
    (SheafOfModules.isQuasicoherentOnSite.{u, v, w, w} R).IsClosedUnderCokernels where
  cokernels_le := by
    have := h
    have : (SheafOfModules.pushforward.{w}
        (𝟙 (reindexRing J' e R))).PreservesZeroMorphisms := ⟨fun _ _ ↦ rfl⟩
    have : PreservesColimitsOfSize.{0, 0}
        (SheafOfModules.pushforward.{w} (𝟙 (reindexRing J' e R))) :=
      (reindexEquivalence.{w, w, u, v, u, v} e R).toAdjunction.leftAdjoint_preservesColimits
    have hq := isQuasicoherentOnSite_reindex_iff (J' := J') e R
    rintro _ ⟨f, k, hk, hM, hN⟩
    refine (hq k.pt).1 ?_
    exact h.cokernels_le _ (MorphismProperty.cokernels.of_isColimit _ _
      (k.mapIsColimit hk (SheafOfModules.pushforward.{w} (𝟙 (reindexRing J' e R))))
      ⟨(hq _).2 hM, (hq _).2 hN⟩)

end DCAG.SheafOfModules

namespace AlgebraicGeometry.Space

universe u

section Slices

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    (X : AlgebraicSpaces B S hS)

/-- On a slice of the small étale site of an algebraic space, the kernel of a map of quasi-coherent
modules is quasi-coherent. -/
theorem isClosedUnderKernels_over (U : SmallEtale B S hS X.1) :
    (SheafOfModules.isQuasicoherentOnSite.{u + 1, u, u, u}
      ((structureRingSheaf B S hS X).over U)).IsClosedUnderKernels := by
  have hchart : (SheafOfModules.isQuasicoherentOnSite.{u + 1, u, u, u}
      (chartStructureRingSheaf B S hS X U)).IsClosedUnderKernels :=
    SheafOfModules.isClosedUnderKernels_isQuasicoherentOnSite_of_ulift.{u + 1, u, u, u}
      (isClosedUnderKernels.{u, u} B S hS (chartSpace B S hS X U).1
        (chartSpace B S hS X U).2)
  exact @DCAG.SheafOfModules.isClosedUnderKernels_of_reindex _ _ _ _ _ _
    (SmallEtale.chartLocalizationEquivalence B S hS X.1 U)
    (isContinuous_chartLocalization_chartSpace B S hS X U)
    (@Functor.IsDenseSubsite.instIsContinuous _ _ _ _ _ _ _
      (isDenseSubsite_chartLocalizationEquivalence_inverse B S hS X U))
    ((structureRingSheaf B S hS X).over U)
    (isDenseSubsite_chartLocalizationEquivalence_inverse B S hS X U) hchart

/-- On a slice of the small étale site of an algebraic space, the cokernel of a map of
quasi-coherent modules is quasi-coherent. -/
theorem isClosedUnderCokernels_over (U : SmallEtale B S hS X.1) :
    (SheafOfModules.isQuasicoherentOnSite.{u + 1, u, u, u}
      ((structureRingSheaf B S hS X).over U)).IsClosedUnderCokernels := by
  have hchart : (SheafOfModules.isQuasicoherentOnSite.{u + 1, u, u, u}
      (chartStructureRingSheaf B S hS X U)).IsClosedUnderCokernels :=
    isClosedUnderCokernels_quasicoherentSheaves B S hS (chartSpace B S hS X U).1
      (chartSpace B S hS X U).2
  exact @DCAG.SheafOfModules.isClosedUnderCokernels_of_reindex _ _ _ _ _ _
    (SmallEtale.chartLocalizationEquivalence B S hS X.1 U)
    (isContinuous_chartLocalization_chartSpace B S hS X U)
    (@Functor.IsDenseSubsite.instIsContinuous _ _ _ _ _ _ _
      (isDenseSubsite_chartLocalizationEquivalence_inverse B S hS X U))
    ((structureRingSheaf B S hS X).over U)
    (isDenseSubsite_chartLocalizationEquivalence_inverse B S hS X U) hchart

end Slices

section PseudoCoherent

attribute [local instance] HasDerivedCategory.standard

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    (F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u) (hF : IsAlgebraicSpace B S hS F)

/-- The `𝒪_F`-modules form an abelian category.  The priority is high because the instance
`SheafOfModules.instAbelian` applies to the same goal with modules in a larger
universe. -/
noncomputable instance (priority := high) modules_abelian :
    Abelian (Modules.{u, u} B S hS F hF) :=
  SheafOfModules.instAbelian
    ((DCAG.SheafOfModules.Tensor.ringSheaf (smallEtaleRingedSite B S hS F hF).O))

/-- On the slices of the small étale site of an algebraic space, the forgetful functor from rings to
abelian groups preserves sheaves. -/
instance smallEtaleRingedSite_hasSheafCompose_over :
    ∀ V : (smallEtaleRingedSite B S hS F hF).C,
      ((smallEtaleRingedSite B S hS F hF).J.over V).HasSheafCompose
        (forget₂ RingCat.{u} AddCommGrpCat.{u}) := by
  change ∀ V : SmallEtale B S hS F,
    ((SmallEtale.topology B S hS F).over V).HasSheafCompose
      (forget₂ RingCat.{u} AddCommGrpCat.{u})
  infer_instance

/-- Let `F` be an algebraic space over a scheme `S`.  If an object `E` of `D(𝒪_F)` is
`n`-pseudo-coherent, then `Hⁱ(E)` is quasi-coherent for every `i > n`. -/
@[stacks 08JL "first assertion"]
theorem isQuasicoherentOnSite_homology_of_isPseudoCoherentFrom
    (E : DerivedCategory (Modules.{u, u} B S hS F hF)) (n i : ℤ)
    (hE : (smallEtaleRingedSite B S hS F hF).IsPseudoCoherentFrom E n) (hi : n < i) :
    ((DerivedCategory.homologyFunctor
      (Modules.{u, u} B S hS F hF) i).obj E).IsQuasicoherentOnSite := by
  have hker : ∀ V : (smallEtaleRingedSite B S hS F hF).C,
      (SheafOfModules.isQuasicoherentOnSite.{u + 1, u, u, u}
        (((DCAG.SheafOfModules.Tensor.ringSheaf
          (smallEtaleRingedSite B S hS F hF).O)).over V)).IsClosedUnderKernels :=
    fun V ↦ isClosedUnderKernels_over B S hS ⟨F, hF⟩ V
  have hcok : ∀ V : (smallEtaleRingedSite B S hS F hF).C,
      (SheafOfModules.isQuasicoherentOnSite.{u + 1, u, u, u}
        (((DCAG.SheafOfModules.Tensor.ringSheaf
          (smallEtaleRingedSite B S hS F hF).O)).over V)).IsClosedUnderCokernels :=
    fun V ↦ isClosedUnderCokernels_over B S hS ⟨F, hF⟩ V
  exact isQuasicoherentOnSite_homology_of_isPseudoCoherentFrom_of_isClosedUnder B S hS F hF E n i hE
    hi

/-- Let `F` be an algebraic space over a scheme `S`.  A pseudo-coherent object of `D(𝒪_F)` lies in
`D_QCoh(𝒪_F)`. -/
@[stacks 08JL "second assertion"]
theorem derivedCategoryB_of_isPseudoCoherent
    (E : DerivedCategory (Modules.{u, u} B S hS F hF))
    (hE : (smallEtaleRingedSite B S hS F hF).IsPseudoCoherent E) :
    DerivedCategoryB.derivedCategoryB
      (SheafOfModules.isQuasicoherentOnSite.{u + 1, u, u, u}
        ((DCAG.SheafOfModules.Tensor.ringSheaf (smallEtaleRingedSite B S hS F hF).O))) E := by
  obtain ⟨K, hK, ⟨e⟩⟩ := hE
  intro i
  exact isQuasicoherentOnSite_homology_of_isPseudoCoherentFrom B S hS F hF E
    (i - 1) i ⟨K, hK (i - 1), ⟨e⟩⟩ (by lia)

end PseudoCoherent

end AlgebraicGeometry.Space
