/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/FunctorsAndMorphisms/CoherentModuleFunctors/EquivalenceOverBase.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Sheaf.PullbackFree
public import Mathlib.CategoryTheory.Linear.LinearFunctor
public import Preliminaries.Tags.StacksAttribute
public import SchemeTheory.CohomologyOfSchemes.CoherenceCriteria.Basic
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.TensorInvertible
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.TensorPower
public import Preliminaries.ModulesOnSites.Sheaf.TensorRaisedSymmetry
public import Mathlib.CategoryTheory.Limits.Preserves.Filtered
public import Mathlib.CategoryTheory.ObjectProperty.Ind
public import Mathlib.CategoryTheory.Presentable.Finite
public import SchemeTheory.PropertiesOfSchemes.Category.ModuleCat.Sheaf.FiniteTypeEssentiallySmall
public import Preliminaries.ModulesOnSites.Sheaf.SheafHomPostcomposition
public import Preliminaries.ModulesOnSites.InternalHomAndFlatness.InternalHomFilteredColimits
public import Preliminaries.ModulesOnSites.InternalHomAndFlatness.InternalHomFilteredColimitsSections
public import Mathlib.CategoryTheory.Sites.GlobalSections
public import Mathlib.CategoryTheory.Sites.Limits
public import Mathlib.CategoryTheory.Filtered.Final
public import Mathlib.Topology.Sheaves.Limits
public import Mathlib.Topology.Sheaves.Sheafify
public import Mathlib.Algebra.Order.Floor.Extended
public import Mathlib.Algebra.Order.Interval.Basic
public import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
public import Mathlib.Analysis.SpecialFunctions.Bernstein
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Combinatorics.Enumerative.DyckWord
public import Mathlib.Combinatorics.SimpleGraph.Triangle.Removal
public import Mathlib.Data.NNRat.Floor
public import Mathlib.Data.Nat.Choose.Multinomial
public import Mathlib.Geometry.Euclidean.Altitude
public import Mathlib.NumberTheory.Chebyshev
public import Mathlib.NumberTheory.Height.NumberField
public import Mathlib.NumberTheory.Height.Projectivization
public import Mathlib.NumberTheory.LucasLehmer
public import Mathlib.NumberTheory.SelbergSieve
public import Mathlib.RingTheory.Radical.NatInt
public import Mathlib.Tactic.Echelon.Zsqrtd
public import Mathlib.Tactic.NormNum.Irrational
public import Mathlib.Tactic.NormNum.IsCoprime
public import Mathlib.Tactic.NormNum.IsSquare
public import Mathlib.Tactic.NormNum.LegendreSymbol
public import Mathlib.Tactic.NormNum.ModEq
public import Mathlib.Tactic.NormNum.NatFib
public import Mathlib.Tactic.NormNum.NatLog
public import Mathlib.Tactic.NormNum.NatSqrt
public import Mathlib.Tactic.NormNum.Ordinal
public import Mathlib.Tactic.NormNum.Parity
public import Mathlib.Tactic.NormNum.Prime
public import Mathlib.Tactic.NormNum.RealSqrt
public import SchemeTheory.Schemes.AffineQcohPushforward.Colimits
public import SchemeTheory.CohomologyOfSchemes.LocallyNoetherian.Coherent
public import SchemeTheory.PropertiesOfSchemes.QuasiCoherent.Coherator.Basic
public import SchemeTheory.PropertiesOfSchemes.ResolutionsAndBounds.FiniteTypeSubobjectColimit
public import Mathlib.CategoryTheory.Filtered.FinallySmall
public import Preliminaries.Topology.Spectral.InverseLimits
public import Preliminaries.SheavesOfModules.Coherent
public import SchemeTheory.PropertiesOfSchemes.PullbackInvertible.Basic
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.TensorPowerCoherence
public import Preliminaries.SheavesOfModules.AffineBaseChange.Basic
public import Preliminaries.SheavesOnSpaces.ModuleHomGlue.Basic
public import SchemeTheory.LimitsOfSchemes.EventualMapEq
public import Preliminaries.SheavesOnSpaces.ModuleHomGlue.Restrict
public import SchemeTheory.LimitsOfSchemes.HomGlue
public import SchemeTheory.LimitsOfSchemes.MapDescentStage
public import Mathlib.Algebra.Module.Torsion.Basic
public import Mathlib.CategoryTheory.Center.Linear
public import Mathlib.CategoryTheory.Center.Localization
public import Mathlib.RingTheory.PicardGroup
public import Mathlib.Algebra.Category.ModuleCat.Adjunctions
public import Mathlib.Algebra.Category.ModuleCat.Subobject
public import Mathlib.CategoryTheory.Abelian.Subobject
public import Mathlib.CategoryTheory.Adjunction.AdjointFunctorTheorems
public import Mathlib.CategoryTheory.Limits.Shapes.NormalMono.Equalizers
public import Mathlib.Algebra.Category.ModuleCat.AB
public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Closed
public import Mathlib.CategoryTheory.Adjunction.Limits
public import Mathlib.CategoryTheory.Limits.Constructions.LimitsOfProductsAndEqualizers
public import Mathlib.CategoryTheory.Monoidal.Closed.Braided
public import Mathlib.RingTheory.TensorProduct.Basic
public import Mathlib.Algebra.Category.ModuleCat.Biproducts
public import Mathlib.CategoryTheory.Limits.Constructions.Filtered
public import Mathlib.CategoryTheory.Preadditive.SingleObj
public import Mathlib.Algebra.Category.ModuleCat.Products
public import Mathlib.CategoryTheory.Limits.FunctorCategory.Shapes.Kernels
public import Mathlib.CategoryTheory.Limits.Indization.ParallelPair
public import Mathlib.CategoryTheory.Limits.Preserves.FunctorCategory
public import Mathlib.CategoryTheory.ObjectProperty.FiniteProducts
public import Mathlib.CategoryTheory.ObjectProperty.Kernels
public import Mathlib.CategoryTheory.Preadditive.LeftExact
public import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor
public import Mathlib.CategoryTheory.Preadditive.LiftToFinset
public import Mathlib.CategoryTheory.Limits.Filtered
public import Mathlib.Algebra.Category.ModuleCat.Basic
public import Mathlib.Algebra.Category.ModuleCat.Limits
public import Mathlib.Algebra.Category.FGModuleCat.EssentiallySmall
public import Mathlib.Algebra.Module.FinitePresentation
public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
public import Mathlib.Algebra.Category.ModuleCat.FilteredColimits
public import Mathlib.Algebra.Category.ModuleCat.Kernels
public import Mathlib.CategoryTheory.Presentable.Adjunction
public import Mathlib.CategoryTheory.Presentable.Limits
public import Mathlib.CategoryTheory.Presentable.Type
public import Mathlib.LinearAlgebra.Finsupp.LSum
public import Preliminaries.CommutativeAlgebra.Coherent.Basic
public import Mathlib.Algebra.Category.ModuleCat.Ulift
public import Mathlib.CategoryTheory.Adjunction.PartialAdjoint
public import Mathlib.CategoryTheory.Preadditive.Yoneda.Basic
public import Mathlib.Algebra.Category.ModuleCat.Colimits
public import Mathlib.CategoryTheory.Limits.ExactFunctor
public import Mathlib.CategoryTheory.Limits.Shapes.Biproducts
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Terminal
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Zero
public import Mathlib.CategoryTheory.Monoidal.Linear
public import SchemeTheory.FunctorsAndMorphisms.QuasiCoherent.AffineReconstruction
public import Mathlib.Algebra.Algebra.Equiv
public import SchemeTheory.MorphismsOfSchemes.Support.PullbackSkyscraper
public import SchemeTheory.PropertiesOfSchemes.ExtendFiniteType.QuasiCompactOpenIdeal
public import SchemeTheory.MorphismsOfSchemes.DevissageNoetherian.Support
public import SchemeTheory.CohomologyOfSchemes.FiniteSurjectiveCoherentSupport.Basic
public import Mathlib.Algebra.Category.Grp.Zero
public import Mathlib.AlgebraicGeometry.Morphisms.QuasiSeparated
public import Mathlib.CategoryTheory.Abelian.SerreClass.Bousfield
public import Mathlib.CategoryTheory.Abelian.SerreClass.Localization
public import Preliminaries.HomologicalAlgebra.Abelian.SerreClass.Weak
public import SchemeTheory.CohomologyOfSchemes.Duality.DerivedPushforward.QuasicoherentWeakSerre
public import SchemeTheory.PropertiesOfSchemes.GabberResult.Abelian
public import Preliminaries.CohomologyOfSheaves.RestrictExact
public import SchemeTheory.Schemes.QcohPushforwardOpen.Basic
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Colimits
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Quasicoherent
public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import Mathlib.AlgebraicGeometry.Modules.Tilde
public import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.Basic
public import Mathlib.CategoryTheory.Abelian.Subcategory
public import Mathlib.CategoryTheory.Limits.FullSubcategory
public import Mathlib.CategoryTheory.ObjectProperty.ColimitsOfShape
public import Mathlib.CategoryTheory.ObjectProperty.ContainsZero
public import Mathlib.CategoryTheory.Subobject.Limits
public import Mathlib.Topology.Sheaves.Module
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.FinitePresentationPullback
public import SchemeTheory.Schemes.QcohLimits.Basic
public import SchemeTheory.PropertiesOfSchemes.QuasiCoherent.Coherator.Grothendieck
public import Mathlib.AlgebraicGeometry.AffineScheme
public import Mathlib.CategoryTheory.Limits.Shapes.ZeroObjects
public import Mathlib.LinearAlgebra.Matrix.Dual
public import SchemeTheory.PropertiesOfSchemes.TildeFiniteness
public import Preliminaries.SheavesOfModules.Morphisms.Support.Defs
public import Preliminaries.CommutativeAlgebra.Matrix.DeterminantalRank.ExteriorRank
public import Preliminaries.CommutativeAlgebra.Matrix.DeterminantalRank.ComplexRank
public import Mathlib.Algebra.Lie.OfAssociative
public import Mathlib.AlgebraicTopology.SimplexCategory.Basic
public import Mathlib.LinearAlgebra.ExteriorPower.Basis
public import Mathlib.Algebra.Order.Ring.Star
public import Mathlib.Algebra.Order.Star.Int
public import Mathlib.RingTheory.PiTensorProduct
public import Mathlib.RingTheory.WittVector.IsPoly
public import Mathlib.Tactic.ENatToNat
public import Mathlib.Tactic.Polynomial.Basic
public import Mathlib.Tactic.ReduceModChar
public import Mathlib.Topology.Sheaves.Init
public import Preliminaries.MoreOnAlgebra.Matrix.MinorIdeal
public import Preliminaries.MoreOnAlgebra.Fitting.Basic
public import Preliminaries.SheavesOfModules.Colimits
public import Preliminaries.SheavesOfModules.Exactness
public import SchemeTheory.Schemes.QcohLimits.ClosedUnderKernels
public import SchemeTheory.Schemes.QcohLimits.ClosedUnderCokernels
public import SchemeTheory.FunctorsAndMorphisms.QuasiCoherent.AffineOfModuleCategory
public import Preliminaries.SheavesOfModules.Divisors.AssociatedPoints.Support
public import Preliminaries.SheavesOfModules.ClosedPushforward.Basic
public import SchemeTheory.Divisors.Meromorphic.FittingIdeals
public import Mathlib.AlgebraicGeometry.IdealSheaf.Subscheme
public import SchemeTheory.PropertiesOfSchemes.CoherentFinite.Basic
public import SchemeTheory.MorphismsOfSchemes.Support.AffineOpen
public import SchemeTheory.PropertiesOfSchemes.PrincipalOpens.Sections
public import Preliminaries.SheavesOfModules.Support
public import Preliminaries.CommutativeAlgebra.Ideal.Annihilator.FlatBaseChange
public import SchemeTheory.PropertiesOfSchemes.ResolutionsAndBounds.FiniteTypeSubobjectExtension
public import Mathlib.CategoryTheory.Retract
public import Mathlib.CategoryTheory.Abelian.SerreClass.MorphismProperty
public import Mathlib.CategoryTheory.Localization.LocalizerMorphism
public import Preliminaries.ModulesOnSites.Sheaf.StalkwiseExactness
public import SchemeTheory.PropertiesOfSchemes.IdealSheafDataSubmodule
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Abelian
public import Mathlib.Topology.Sheaves.Abelian
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.FinitePresentationCokernel
public import Preliminaries.SheavesOfModules.FinitePresentationWitness.Basic
public import SchemeTheory.PropertiesOfSchemes.FiniteTypeIdealSheafDirected.Dictionary
public import Preliminaries.SheavesOfModules.StalkExactness
public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Adjunction
public import SchemeTheory.Schemes.QuasiCoherent.Coherator.FlatPullback
public import Preliminaries.Categories.Monoidal.InvertibleObject
public import SchemeTheory.Descent.PullbackSectionsSheaf.UnitComparison
public import Mathlib.AlgebraicGeometry.Gluing
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.PullbackInvertible.Basic
public import Preliminaries.ModulesOnSites.Sheaf.PullbackTensorComparison
public import Preliminaries.MoreOnAlgebra.Projective.Invertible
public import Preliminaries.CommutativeAlgebra.Module.LocallyFree.FiniteProjective
public import Preliminaries.CommutativeAlgebra.Module.LocallyFree.SheafBridge
public import Preliminaries.SheavesOfModules.InvertibleTrivialization.Sheaf
public import Preliminaries.MoreOnAlgebra.PicardUFD.Affine
public import SchemeTheory.PropertiesOfSchemes.ReconstructionGluedModule
public import Preliminaries.SheavesOfModules.Duality.ProjectionFormulaUnit
public import SchemeTheory.FunctorsAndMorphisms.IntegralTransformQcoh.Basic

/-!
# Equivalences of categories of coherent modules over a common base ring

Let `R` be a commutative ring and let `X` and `Y` be Noetherian schemes over `R`. Tag 0GPK
describes an equivalence `F : Coh(𝒪_X) ⥤ Coh(𝒪_Y)` as `𝓕 ↦ f^*𝓕 ⊗ ℒ` for an isomorphism of
schemes `f : Y ⟶ X` and an invertible `𝒪_Y`-module `ℒ`. This file refines that description:
when `F` is linear over `R`, the isomorphism `f` can be taken to be a morphism over `R`, that
is `f ≫ (X → Spec R) = (Y → Spec R)`.

## The recovered setup of Tag 0GPK

Tag 0GPK, available here as
`AlgebraicGeometry.CoherentModuleFunctors.exists_iso_pullbackTensor`, takes two Noetherian
schemes `X` and `Y` and an equivalence of categories `F : Coh(𝒪_X) ⥤ Coh(𝒪_Y)`, and produces
an isomorphism of schemes `f : Y ≅ X` together with an invertible `𝒪_Y`-module `ℒ` and a
natural isomorphism `f^*𝓕 ⊗ ℒ ≅ F(𝓕)`, read after the fully faithful inclusions of the
coherent modules into all `𝒪`-modules.

## The argument

The scalar action of `R` on `𝒪_X`-modules is `AlgebraicGeometry.baseScalar`: an element `r`
of `R` acts on a module by multiplication by the image of `r` in the sections of the structure
sheaf, pulled back along the structure morphism `X → Spec R`. The linear structure it induces
is `AlgebraicGeometry.modulesLinear`.

The inclusion of the coherent modules is `R`-linear, so `R`-linearity of `F` transports along
the natural isomorphism of Tag 0GPK to the composite `𝓕 ↦ f^*𝓕 ⊗ ℒ`. Tensoring by `ℒ` is
itself `R`-linear, and invertibility of `ℒ` makes it an equivalence, hence faithful; so
cancelling it leaves `R`-linearity of `f^*` on the coherent modules. Evaluating that at the
structure sheaf `𝒪_X`, which is coherent because `X` is Noetherian, gives
`f^*(r · 1_{𝒪_X}) = r · 1_{f^*𝒪_X}`.

Transposing this equality along the adjunction between `f^*` and `f_*`, and using that the
comparison `𝒪_X ⟶ f_*𝒪_Y` is the map of structure sheaves underlying `f`, evaluation on the
global section `1` says that the ring map `Γ(X, 𝒪_X) → Γ(Y, 𝒪_Y)` induced by `f` carries the
image of `r` to the image of `r`. Two morphisms to an affine scheme agreeing on global
sections are equal, so `f ≫ (X → Spec R) = (Y → Spec R)`.

## Nothing is carried

Tag 0GPJ, which the proof of Tag 0GPK uses, is proved —
`AlgebraicGeometry.exists_natIso_pullbackTensorFunctor_of_quasicoherentEquivalence`, restated
for this chain as
`AlgebraicGeometry.CoherentModuleFunctors.exists_iso_pullbackTensor_quasicoherent` — so it is not a
hypothesis here and the result below is unconditional.

## References

* [Stacks Project, Tag 0GPL](https://stacks.math.columbia.edu/tag/0GPL)
* [Stacks Project, Tag 0GPK](https://stacks.math.columbia.edu/tag/0GPK)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace
open AlgebraicGeometry.SheafOfModules (CoherentModules)

universe u

namespace AlgebraicGeometry.CoherentModuleFunctors

variable (R : Type u) [CommRing R]

/-- Tensoring on the right by an invertible module sheaf is an equivalence, hence faithful. -/
instance tensorRightFunctor_isEquivalence {Y : Scheme.{u}} (L : Y.Modules)
    [DCAG.SheafOfModules.IsInvertible Y.presheaf Y.ringCatSheaf.2 L] :
    (((DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u} Y.sheaf).flip.obj
      (L))).IsEquivalence :=
  (DCAG.SheafOfModules.TensorPower.isEquivalence_tensorRightFunctor_iff Y.presheaf
    Y.ringCatSheaf.2 L).mpr
      (DCAG.SheafOfModules.tensorLeftFunctor_isEquivalence Y.presheaf Y.ringCatSheaf.2 L)

/-- Restriction along `⊤ ≤ ⊤` acts as the identity on the sections of the structure sheaf of a
scheme over the whole space. -/
lemma ringCatSheaf_map_leTop (X : Scheme.{u}) :
    X.ringCatSheaf.obj.map (Opens.leTop (⊤ : X.Opens)).op = 𝟙 _ := by
  rw [show Opens.leTop (⊤ : X.Opens) = 𝟙 _ from Subsingleton.elim _ _]
  simp

/-- The image of a base scalar in the global sections of the structure sheaf is the image of
that scalar under the ring map induced by the structure morphism. -/
lemma baseRingToSections_top (X : Over (Spec (.of R))) (r : R) :
    baseRingToSections R X (Opposite.op (⊤ : X.left.Opens)) r =
      (X.hom.appTop).hom ((Scheme.ΓSpecIso (.of R)).inv.hom r) := by
  simp [baseRingToSections, ringCatSheaf_map_leTop X.left]
  rfl

end AlgebraicGeometry.CoherentModuleFunctors

end
