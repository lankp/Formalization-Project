/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/FunctorsAndMorphisms/CoherentModuleFunctors/
EquivalenceOverBase.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import Preliminaries.CohomologyOnSites.Modules.GlobalSectionsCorepresentable
public import Preliminaries.CommutativeAlgebra.Algebra.DirectLimit.Descent.Finite
public import Preliminaries.CommutativeAlgebra.Coherent.Basic
public import Preliminaries.CommutativeAlgebra.ColimitPresentation.FinitePresentation
public import Preliminaries.ModulesOnSites.InternalHomAndFlatness.InternalHomFilteredColimitsSections
public import Preliminaries.ModulesOnSites.Sheaf.SheafHomPostcomposition
public import Preliminaries.SheavesOfModules.Duality.ProjectionFormulaUnit
public import Preliminaries.SheavesOnSpaces.ModuleHomGlue.Restrict
public import Preliminaries.Topology.Spectral.ConstructibleProfinite
public import Preliminaries.Topology.Spectral.InverseLimits
public import SchemeTheory.CohomologyOfSchemes.FiniteSurjectiveCoherentSupport.Basic
public import SchemeTheory.ConstructionsOfSchemes.LimitDescentGlueing.GlueingAux1
public import SchemeTheory.ConstructionsOfSchemes.LimitDescentGlueing.GlueingAux4
public import SchemeTheory.Divisors.FinitePresentationWitness.Basic
public import SchemeTheory.Divisors.ReflexiveStalk.Basic
public import SchemeTheory.FunctorsAndMorphisms.IntegralTransformQcoh.Basic
public import SchemeTheory.FunctorsAndMorphisms.QuasiCoherent.AffineOfModuleCategory
public import SchemeTheory.FunctorsAndMorphisms.QuasiCoherent.AffineReconstruction
public import SchemeTheory.LimitsOfSchemes.AffineNoetherianApproximation
public import SchemeTheory.LimitsOfSchemes.DescendingMorphisms.Flat
public import SchemeTheory.LimitsOfSchemes.DescendingMorphisms.Isomorphism
public import SchemeTheory.LimitsOfSchemes.FlatImageSystem
public import SchemeTheory.LimitsOfSchemes.ImageSystemComparison
public import SchemeTheory.LimitsOfSchemes.KerDetected.RingColimit
public import SchemeTheory.LimitsOfSchemes.MorphismDescentGlue
public import SchemeTheory.LimitsOfSchemes.ObjectDescent.Basic
public import SchemeTheory.MoreOnFlatness.BlowingUp.FiniteTypeIdealSheaf
public import SchemeTheory.MorphismsOfSchemes.Flat.SchemeTheoreticImage
public import SchemeTheory.MorphismsOfSchemes.RelativeSpecFinish.AlgebraStalk
public import SchemeTheory.MorphismsOfSchemes.Support.PullbackSkyscraper
public import SchemeTheory.PropertiesOfSchemes.ExtendFiniteType.QuasiCompactOpenIdeal
public import SchemeTheory.PropertiesOfSchemes.FiniteTypeIdealSheafDirected.Dictionary
public import SchemeTheory.PropertiesOfSchemes.FiniteTypeIdealSheafDirected.Operations
public import SchemeTheory.PropertiesOfSchemes.ReconstructionGluedModule
public import SchemeTheory.PropertiesOfSchemes.ResolutionsAndBounds.FiniteTypeSubobjectColimit
public import SchemeTheory.Schemes.QuasiCoherent.Coherator.FlatPullback
public import SchemeTheory.Schemes.QuasiCoherent.FiniteTypeIdealSheaf
public import SchemeTheory.Schemes.Schemes.ZariskiAndSeparation.AffineTensor

/-!
# Equivalences of categories of coherent modules over a base ring

## Main results

* `AlgebraicGeometry.CoherentModuleFunctors.tensorRightFunctor_isEquivalence`: the functor `- ⊗ L`
  for an invertible module `L` is an equivalence.
* `AlgebraicGeometry.CoherentModuleFunctors.baseRingToSections_top`: the image of a scalar of the
  base ring in the global sections is its image under the ring map of the structure morphism.

## References

* [Stacks Project, Tag 0GPK](https://stacks.math.columbia.edu/tag/0GPK)
* [Stacks Project, Tag 0GPL](https://stacks.math.columbia.edu/tag/0GPL)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace
open AlgebraicGeometry.SheafOfModules (CoherentModules)

universe u

namespace AlgebraicGeometry.CoherentModuleFunctors

variable (R : Type u) [CommRing R]

/-- The functor `- ⊗ L` for an invertible module `L` is an equivalence. -/
instance tensorRightFunctor_isEquivalence {Y : Scheme.{u}} (L : Y.Modules)
    [DCAG.SheafOfModules.IsInvertible Y.presheaf Y.ringCatSheaf.2 L] :
    (((DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u} Y.sheaf).flip.obj
      (L))).IsEquivalence :=
  (DCAG.SheafOfModules.TensorPower.isEquivalence_tensorRightFunctor_iff Y.presheaf
    Y.ringCatSheaf.2 L).mpr
      (DCAG.SheafOfModules.tensorLeftFunctor_isEquivalence Y.presheaf Y.ringCatSheaf.2 L)

/-- The restriction of the structure sheaf from the whole space to itself is the identity. -/
lemma ringCatSheaf_map_leTop (X : Scheme.{u}) :
    X.ringCatSheaf.obj.map (Opens.leTop (⊤ : X.Opens)).op = 𝟙 _ := by
  rw [show Opens.leTop (⊤ : X.Opens) = 𝟙 _ from Subsingleton.elim _ _]
  simp

/-- The image of a scalar of the base ring in the global sections is its image under the ring map of
the structure morphism. -/
lemma baseRingToSections_top (X : Over (Spec (.of R))) (r : R) :
    baseRingToSections R X (Opposite.op (⊤ : X.left.Opens)) r =
      (X.hom.appTop).hom ((Scheme.ΓSpecIso (.of R)).inv.hom r) := by
  rw [baseRingToSections]
  exact ConcreteCategory.congr_hom (ringCatSheaf_map_leTop X.left)
    ((X.hom.appTop).hom ((Scheme.ΓSpecIso (.of R)).inv.hom r))

end AlgebraicGeometry.CoherentModuleFunctors
