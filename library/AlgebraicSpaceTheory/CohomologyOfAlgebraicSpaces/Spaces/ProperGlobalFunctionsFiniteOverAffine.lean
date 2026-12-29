/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/ProperGlobalFunctionsFiniteOverAffine.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Homology.ShortComplex.ExactFunctor
public import Mathlib.CategoryTheory.Abelian.FunctorCategory
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import Preliminaries.ModulesOnSites.Sheaf.EpiLocallySurjective
public import Preliminaries.DifferentialGradedSheaves.Category.ModuleCat.Sheaf.FreeGradedModule
public import Preliminaries.DifferentialGradedSheaves.Category.ModuleCat.Sheaf.LeftGradedModule
public import Preliminaries.ModulesOnSites.Sheaf.SheafificationTensor
public import Mathlib.CategoryTheory.GradedObject
public import Preliminaries.DifferentialGradedSheaves.Category.ModuleCat.Sheaf.GradedForgetColimits
public import Mathlib.Algebra.Homology.Homotopy
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Abelian
public import Preliminaries.Tags.StacksAttribute
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.CoherentDevissageInduction
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.CoherentStructureSheaf
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.DirectImageChartProjection
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.EtaleCharts
public import SchemeTheory.CohomologyOfSchemes.CoherenceCriteria.Basic
public import SchemeTheory.PropertiesOfSchemes.CoherentFinite.Basic
public import SchemeTheory.CohomologyOfSchemes.ProperCoherenceWitness.ChowStalk
public import SchemeTheory.CohomologyOfSchemes.ProperCoherentImage.Devissage
public import Mathlib.AlgebraicGeometry.Morphisms.Finite
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.FiniteAffineProper
public import Mathlib.RingTheory.Flat.Equalizer
public import Mathlib.Algebra.Category.Ring.Constructions
public import Mathlib.AlgebraicGeometry.Morphisms.Affine
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.EtaleMorphisms
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleSite
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.AffineDiagonal
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.MorphismToAffineScheme
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.QuasicoherentEtaleChart
public import Mathlib.CategoryTheory.Sites.CoversTop.Basic
public import Preliminaries.SitesAndSheaves.GlobalSections
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.SmallEtaleModelCoveringSet
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.GlobalSectionsAlgebra
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Proper
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Surjective
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ReducedGlobalFunctions
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.SurjectiveFpqcLocalAtTarget
public import AlgebraicSpaceTheory.TopologiesOnAlgebraicSpaces.Spaces.Topologies.GlobalFunctionsAtlas
public import AlgebraicSpaceTheory.TopologiesOnAlgebraicSpaces.Spaces.Topologies.PhCoveringProperSurjective
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleChartCorrespondence
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleModuleImageData
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleModulePullback
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.StructureSheafPullbackUnitSections
public import Preliminaries.CohomologyOnSites.Modules.GlobalSectionsAndPushforward
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.FinitePresentation
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.SchemeAsSpace
public import AlgebraicSpaceTheory.DescentAndAlgebraicSpaces.Spaces.QuasiCompactFpqcLocalAtTarget
public import Preliminaries.CohomologyOnSites.Modules.CohomologyOfModules
import Preliminaries.Tags.EgaSgaAttribute

/-!
# Global functions of an algebraic space proper over a Noetherian affine object of the site

Let `T` be an object of the big fppf site of `S` whose scheme is affine with Noetherian ring of
functions `R = Γ(T, 𝒪_T)`, and let `q : W ⟶ T` be a proper morphism of algebraic spaces.  Then
`Γ(W, 𝒪_W)` is a Noetherian, that is finite, `R`-module.  This is the degree-zero case of
Stacks 08AR for the structure sheaf of `W` over an affine base, proved without cohomology.

The proof is the coherent dévissage of Stacks 07US
(`AlgebraicGeometry.Space.property_of_ideal_pushforward_and_extensions`) on the Noetherian
algebraic space `W`, applied to the property of an `𝒪_W`-module that its global sections form a
Noetherian `R`-module:

* the property is closed under extensions because global sections are left exact and `R` is
  Noetherian;
* it holds for zero modules;
* for a reduced closed subspace `i : Z ⟶ W` and a quasi-coherent sheaf of ideals `I ⊆ 𝒪_Z`, the
  global sections of `i_* I` are those of `I` (Stacks 0732 in degree zero,
  `DCAG.Cohomology.SiteModules.globalSectionsPushforwardEquiv`), which embed into
  `Γ(Z, 𝒪_Z)`, a Noetherian `R`-module because `Z` is reduced and proper over `T`
  (`AlgebraicGeometry.Space.isNoetherian_globalFunctions_of_isProper_of_isReduced`).

The ring map along which global sections of `i_* I` and of `I` are compared is identified with
the pullback of global functions by
`AlgebraicGeometry.Space.globalSectionsRingHom_eq_globalFunctionsMap`, which is what makes the
comparison `R`-linear.

## References

* [Stacks Project, Tag 07US](https://stacks.math.columbia.edu/tag/07US)
* [Stacks Project, Tag 08AR](https://stacks.math.columbia.edu/tag/08AR)
* [Stacks Project, Tag 0732](https://stacks.math.columbia.edu/tag/0732)
* [Stacks Project, Tag 04ZL](https://stacks.math.columbia.edu/tag/04ZL)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
variable {W : AlgebraicSpaces B S hS} {T : BigFppfOver B S hS} (q : W ⟶ schemeSpace T)

variable [IsNoetherianRing Γ((BigFppfOver.toScheme B S hS).obj T, ⊤)]

/-- A Noetherian affine scheme of the site is a Noetherian algebraic space. -/
theorem isNoetherian_yoneda_of_isAffine (hZ : B.Contains (⊤_ Scheme.{u}))
    [IsAffine ((BigFppfOver.toScheme B S hS).obj T)] :
    IsNoetherian B S hS hZ (yoneda.obj T) :=
  ⟨isQuasiCompactSpace_yoneda_of_isAffine B S hS T inferInstance,
    isAbsolutelyQuasiSeparated_of_isQuasiSeparatedScheme B S hS (yoneda.obj T) hZ
      ⟨T, inferInstance, ⟨Functor.RepresentableBy.yoneda T⟩⟩,
    (exists_atlas_iff_of_representable B S hS (yoneda.obj T)
      (fun X : Scheme.{u} => IsLocallyNoetherian X) T (Iso.refl _)).2
      (isLocallyNoetherian_of_affine_cover
        (S := fun _ : Unit ↦ ⟨⊤, isAffineOpen_top ((BigFppfOver.toScheme B S hS).obj T)⟩)
        (by simp) fun _ ↦ inferInstance)⟩

end AlgebraicGeometry.Space

end
