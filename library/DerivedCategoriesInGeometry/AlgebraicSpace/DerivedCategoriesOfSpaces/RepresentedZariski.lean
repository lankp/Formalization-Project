/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/PseudoCoherent/RepresentedZariski.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules; notation.
-/
module

public import AlgebraicSpaceTheory.MoreOnMorphismsOfSpaces.RepresentedModules
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ModulesMonoidal
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.RepresentedAssociatedModuleEtalePullback
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleBinaryProducts
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Descent.AssociatedModule.SmallEtalePseudoCoherentDescent
public import Preliminaries.CohomologyOfSheaves.KFlatAndDerivedPullback.PullbackOfApproximations
public import Preliminaries.CohomologyOfSheaves.KFlatAndDerivedPullback.PullbackOfQuasiIsomorphisms
public import Preliminaries.CohomologyOfSheaves.KFlatAndDerivedPullback.RestrictionIsPullback
public import Preliminaries.CohomologyOfSheaves.PseudoCoherence.RingedSiteComparison
public import Preliminaries.CohomologyOfSheaves.StrictlyPerfectRestriction.PullbackOnRingedSpaces
public import Preliminaries.CohomologyOfSheaves.TorAmplitude.FlatRepresentative
public import Preliminaries.CohomologyOnSites.PseudoCoherent.SiteEquivalence
public import Preliminaries.DerivedCategories.DerivedCategory.ExistsKInjectiveResolution
public import Preliminaries.MoreOnAlgebra.ExtensionSquareMateUnit
public import Preliminaries.MoreOnAlgebra.TensorComplex.SingleBifunctorTensor
public import Preliminaries.SheavesOnSpaces.RingedSpace.PushforwardStructureSheaf
public import SchemeTheory.Divisors.Meromorphic.RegularSections
public import SchemeTheory.EtaleCohomology.PullbackStalk.ElementsColimit
public import SchemeTheory.Varieties.Geometrically.Reduced

/-!
# Pseudo-coherence on a represented algebraic space and on its scheme

Let `T` be an object of the big fppf site over `S`, with underlying scheme `T`, and let `h_T` be the
algebraic space it represents. The small étale site of `h_T` is the small étale site of the scheme
`T`, and `AlgebraicGeometry.Space.representedAssociatedModule` is the functor `ε^* : Mod(𝒪_T) ⥤
Mod(𝒪_{h_T})` that associates to a module its module on the étale site ([Stacks, Tag 03DU]). A
complex `K` of `𝒪_T`-modules is `m`-pseudo-coherent on the scheme `T` if and only if `ε^*K` is on
the small étale site of `h_T`: in both cases the complex is locally the target of a morphism from a
strictly perfect complex that is an isomorphism on cohomology in the degrees `> m` and surjective in
the degree `m` ([Stacks, Tag 08CB], [Stacks, Tag 08FT]).

## Main results

* `AlgebraicGeometry.Space.isPseudoCoherentComplexFrom_representedAssociatedModule_iff`: the
  complex-level equivalence.

## References

* [Stacks Project, Tag 08HE](https://stacks.math.columbia.edu/tag/08HE)
* [Stacks Project, Tag 08FT](https://stacks.math.columbia.edu/tag/08FT)
* [Stacks Project, Tag 08CB](https://stacks.math.columbia.edu/tag/08CB)
* [Stacks Project, Tag 08FU](https://stacks.math.columbia.edu/tag/08FU)
* [Stacks Project, Tag 03DU](https://stacks.math.columbia.edu/tag/03DU)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.SmallEtale

variable (B : BigEtaleSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- **Stacks 08HE on complexes.** A complex `K` of `𝒪_S`-modules is `m`-pseudo-coherent on the
small Zariski site of `S` exactly when `ε^*K` is `m`-pseudo-coherent on the small étale site of
`S`. -/
theorem isPseudoCoherentComplexFrom_associatedModule_iff
    (K : CochainComplex (SheafOfModules.{u} S.ringCatSheaf) ℤ) (m : ℤ) :
    (smallEtaleRingedSite B S hS).IsPseudoCoherentComplexFrom
        (((associatedModuleOfSheaf B S hS).mapHomologicalComplex (ComplexShape.up ℤ)).obj K) m ↔
      S.zariskiRingedSite.IsPseudoCoherentComplexFrom K m := by
  -- The statement involves no derived category; Stacks 08HE is applied at the standard models.
  let iZ : HasDerivedCategory.{u + 1} (SheafOfModules.{u} S.ringCatSheaf) :=
    HasDerivedCategory.standard _
  let : HasDerivedCategory.{u + 1} (SheafOfModules.{u}
      (DCAG.SheafOfModules.Tensor.ringSheaf S.zariskiRingedSite.O)) := iZ
  let iE : HasDerivedCategory.{u + 1} (SheafOfModules.{u} (structureSheaf B S hS)) :=
    HasDerivedCategory.standard _
  let : HasDerivedCategory.{u + 1} (SheafOfModules.{u}
      (DCAG.SheafOfModules.Tensor.ringSheaf (smallEtaleRingedSite B S hS).O)) := iE
  have h08HE := isPseudoCoherentFromZariski_iff B S hS (DerivedCategory.Q.obj K) m
  refine ⟨fun hK ↦ ?_, fun hK ↦ ?_⟩
  · exact RingedSite.isPseudoCoherentComplexFrom_of_iso.{u, u, u, u + 1}
      S.zariskiRingedSite (DerivedCategory.Q.obj K) m
      (h08HE.2 ⟨_, hK, ⟨((associatedModuleOfSheaf B S hS).mapDerivedCategoryFactors.app K).symm⟩⟩)
      K (Iso.refl (DerivedCategory.Q.obj K))
  · have hE : IsPseudoCoherentFromZariski S (DerivedCategory.Q.obj K) m := ⟨K, hK, ⟨Iso.refl _⟩⟩
    exact RingedSite.isPseudoCoherentComplexFrom_of_iso.{u + 1, u, u, u + 1}
      (smallEtaleRingedSite B S hS) _ m (h08HE.1 hE) _
      ((associatedModuleOfSheaf B S hS).mapDerivedCategoryFactors.app K).symm

end AlgebraicGeometry.SmallEtale

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- **Pseudo-coherence on a represented algebraic space is pseudo-coherence on its scheme.** For
an object `T` of the big fppf site over `S` and a complex `K` of `𝒪_T`-modules, `ε^*K` is
`m`-pseudo-coherent on the small étale site of the algebraic space `h_T` exactly when `K` is
`m`-pseudo-coherent on the scheme `T`. -/
theorem isPseudoCoherentComplexFrom_representedAssociatedModule_iff (T : BigFppfOver B S hS)
    (K : CochainComplex ((BigFppfOver.toScheme B S hS).obj T).Modules ℤ) (m : ℤ) :
    RingedSite.IsPseudoCoherentComplexFrom.{u + 1, u, u, u}
        (smallEtaleRingedSite B S hS (yoneda.obj T) (isAlgebraicSpace_yoneda B S hS T))
        (((representedAssociatedModule B S hS T
          (isAlgebraicSpace_yoneda B S hS T)).mapHomologicalComplex (ComplexShape.up ℤ)).obj K) m ↔
      RingedSpace.IsPseudoCoherentComplexFrom
        (X := ((BigFppfOver.toScheme B S hS).obj T).toRingedSpace) K m :=
  (RingedSite.isPseudoCoherentComplexFrom_reindex_iff
    (_root_.AlgebraicGeometry.smallEtaleRingedSite (associatedBigEtaleSite B)
      ((BigFppfOver.toScheme B S hS).obj T) T.left.property)
    (SmallEtale.topology B S hS (yoneda.obj T)) (representedSmallEtaleEquivalence B S hS T)
    (((_root_.AlgebraicGeometry.SmallEtale.associatedModuleOfSheaf (associatedBigEtaleSite B)
      ((BigFppfOver.toScheme B S hS).obj T) T.left.property).mapHomologicalComplex
        (ComplexShape.up ℤ)).obj K) m).trans
    ((_root_.AlgebraicGeometry.SmallEtale.isPseudoCoherentComplexFrom_associatedModule_iff
      (associatedBigEtaleSite B) ((BigFppfOver.toScheme B S hS).obj T) T.left.property K m).trans
      (RingedSpace.isPseudoCoherentComplexFrom_ringedSite_iff
        ((BigFppfOver.toScheme B S hS).obj T).toRingedSpace K m))

end AlgebraicGeometry.Space
