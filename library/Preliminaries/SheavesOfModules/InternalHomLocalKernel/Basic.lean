/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/InternalHomLocalKernel/Basic.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.Topology.Dimension.CatenaryOfDimensionFunction
public import Preliminaries.MoreOnAlgebra.WeaklyEtale.Flat
public import SchemeTheory.MorphismsOfSchemes.Affine.Over
public import SchemeTheory.ConstructionsOfSchemes.RelativeSpec.QuasicoherentSquare
public import Preliminaries.SitesAndSheaves.SmallSiteSheafification
public import Preliminaries.SheavesOfModules.PullbackTensorIso.StalkRingComparison
public import Preliminaries.SheavesOfModules.AffineBaseChange.Basic
public import Preliminaries.ModulesOnSites.Topologies.ModuleTypesOnSite
public import Preliminaries.ModulesOnSites.Sheaf.ToposPushforward
public import Mathlib.CategoryTheory.Sites.CartesianMonoidal
public import Mathlib.CategoryTheory.Preadditive.Yoneda.Limits
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Ring
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Mod
public import SchemeTheory.Divisors.AssociatedPoints
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Quasicoherent
public import Mathlib.Algebra.Lie.OfAssociative
public import Mathlib.Algebra.Module.FinitePresentation
public import Mathlib.Algebra.Module.LocalizedModule.AtPrime
public import Mathlib.Algebra.Module.LocalizedModule.Exact
public import Mathlib.Algebra.Module.Torsion.Basic
public import Mathlib.Algebra.MvPolynomial.Division
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.Algebra.Order.Floor.Extended
public import Mathlib.Algebra.Order.Interval.Basic
public import Mathlib.AlgebraicGeometry.FunctionField
public import Mathlib.AlgebraicGeometry.Noetherian
public import Mathlib.AlgebraicGeometry.Properties
public import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
public import Mathlib.Analysis.SpecialFunctions.Bernstein
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.CategoryTheory.Adjunction.Basic
public import Mathlib.CategoryTheory.Limits.Shapes.Opposites.Products
public import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory
public import Mathlib.Combinatorics.Enumerative.DyckWord
public import Mathlib.Combinatorics.SimpleGraph.Triangle.Removal
public import Mathlib.Data.List.TFAE
public import Mathlib.Data.NNRat.Floor
public import Mathlib.Data.Nat.Choose.Multinomial
public import Mathlib.Geometry.Euclidean.Altitude
public import Mathlib.GroupTheory.GroupAction.Ring
public import Mathlib.LinearAlgebra.Dual.Basis
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.LinearAlgebra.FreeModule.PID
public import Mathlib.LinearAlgebra.TensorProduct.Free
public import Mathlib.LinearAlgebra.TensorProduct.RightExactness
public import Mathlib.NumberTheory.Chebyshev
public import Mathlib.NumberTheory.Height.NumberField
public import Mathlib.NumberTheory.Height.Projectivization
public import Mathlib.NumberTheory.LucasLehmer
public import Mathlib.NumberTheory.SelbergSieve
public import Mathlib.Order.CompletePartialOrder
public import Mathlib.RingTheory.Adjoin.FG
public import Mathlib.RingTheory.DedekindDomain.Basic
public import Mathlib.RingTheory.Ideal.AssociatedPrime.Basic
public import Mathlib.RingTheory.Ideal.AssociatedPrime.Finiteness
public import Mathlib.RingTheory.Ideal.AssociatedPrime.Localization
public import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
public import Mathlib.RingTheory.IntegralClosure.IsIntegral.Basic
public import Mathlib.RingTheory.LocalProperties.Exactness
public import Mathlib.RingTheory.LocalRing.Module
public import Mathlib.RingTheory.Localization.AtPrime.Basic
public import Mathlib.RingTheory.Localization.BaseChange
public import Mathlib.RingTheory.Localization.Finiteness
public import Mathlib.RingTheory.Localization.FractionRing
public import Mathlib.RingTheory.Localization.Module
public import Mathlib.RingTheory.Noetherian.Basic
public import Mathlib.RingTheory.Polynomial.UniqueFactorization
public import Mathlib.RingTheory.Radical.NatInt
public import Mathlib.RingTheory.Regular.Flat
public import Mathlib.RingTheory.Regular.RegularSequence
public import Mathlib.RingTheory.TensorProduct.Basic
public import Mathlib.RingTheory.TensorProduct.IsBaseChangePi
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
public import Mathlib.Topology.Sheaves.Init
public import Preliminaries.SheavesOfModules.Flat.TensorPreservesMono
public import Preliminaries.CommutativeAlgebra.Depth.Criteria
public import Preliminaries.CommutativeAlgebra.Depth.Defs.Defs
public import Preliminaries.CommutativeAlgebra.Depth.Localization
public import Preliminaries.CommutativeAlgebra.Depth.Nakayama
public import Preliminaries.CommutativeAlgebra.Depth.ShortExact
public import Preliminaries.CommutativeAlgebra.Ideal.AssociatedPrime.Basic
public import Preliminaries.CommutativeAlgebra.Serre.Criterion
public import Preliminaries.CommutativeAlgebra.Serre.Defs
public import Preliminaries.ModulesOnSites.InternalHomSiteVariance.FirstVariable
public import Preliminaries.ModulesOnSites.Sheaf.CoherenceClosure
public import Preliminaries.ModulesOnSites.Sheaf.InternalHomRestriction
public import Preliminaries.ModulesOnSites.Sheaf.TensorHomAdjunction
public import Preliminaries.MoreOnAlgebra.LocalizedEquiv
public import Preliminaries.MoreOnAlgebra.TorsionFree
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.CoherentFinitePresentation
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.SheafHom
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.TensorStalkRingedSpace
public import Preliminaries.SheavesOfModules.Flat.Stalk
public import Preliminaries.SheavesOfModules.StalkFiniteType.RingCatStalk
public import Preliminaries.SheavesOfModules.StalkFreeBridge.StalkFree
public import Preliminaries.Tags.StacksAttribute
public import Preliminaries.Topology.Dimension.Krull
public import SchemeTheory.CohomologyOfSchemes.CoherenceCriteria.Basic
public import SchemeTheory.CohomologyOfSchemes.Coherent.LocalHom
public import SchemeTheory.CohomologyOfSchemes.CoherentTFAE.Basic
public import SchemeTheory.Divisors.AssociatedPoints.StructureSheafStalk
public import SchemeTheory.Divisors.Reflexive.DoubleDual
public import SchemeTheory.Divisors.Reflexive.DualMap
public import SchemeTheory.Divisors.Reflexive.ExtensionChain.StalkCriterion
public import Preliminaries.SheavesOfModules.PresheafUnitStalk
public import SchemeTheory.MorphismsOfSchemes.NormalizationQuotient.Defs
public import SchemeTheory.MorphismsOfSchemes.Support.FiniteType

/-!
# Internal Hom out of a finitely presented module is locally a kernel

## Main definitions

* `DCAG.AlgebraicGeometry.InternalHomLocalKernel.unitSheafInternalHomNatIso`: Internal Hom out of
  the unit sheaf of modules is the identity functor.
* `DCAG.AlgebraicGeometry.InternalHomLocalKernel.unitSheafInternalHomIso`: `Hom(𝒪, G) ≅ G`: internal
  Hom out of the unit sheaf of modules, at an object.
* `DCAG.AlgebraicGeometry.InternalHomLocalKernel.freeSheafInternalHomIso`: `Hom(𝒪^{⊕I}, G) ≅ G^{⊕I}`
  for a finite index type.
* `DCAG.AlgebraicGeometry.InternalHomLocalKernel.sheafInternalHomOverIso`: `Hom(F, G)|_U ≅ Hom(F|_U,
  G|_U)`.

## Main results

* `DCAG.AlgebraicGeometry.InternalHomLocalKernel.preservesColimitsOfShape_sheafInternalHomFunctor`:
  for a fixed target `G`, the internal Hom of sheaves of modules over a ringed site takes colimits
  in the first variable to limits.

## References

* [Stacks Project, Tag 01CQ](https://stacks.math.columbia.edu/tag/01CQ)
* [Stacks Project, Tag 03EM](https://stacks.math.columbia.edu/tag/03EM)
* [Stacks Project, Tag 03EN](https://stacks.math.columbia.edu/tag/03EN)
* [Stacks Project, Tag 03EO](https://stacks.math.columbia.edu/tag/03EO)
* [Stacks Project, Tag 0E8H](https://stacks.math.columbia.edu/tag/0E8H)
* [Stacks Project, Tag 0EBH](https://stacks.math.columbia.edu/tag/0EBH)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits MonoidalCategory Opposite TopologicalSpace
open AlgebraicGeometry
open DCAG.SheafOfModules.InternalHom

namespace DCAG.AlgebraicGeometry.InternalHomLocalKernel

universe u

/-! ### Internal Hom out of the unit -/

section Unit

variable {C : Type u} [Category.{u} C] {J : GrothendieckTopology C}
variable (O : Sheaf J CommRingCat.{u})
  [HasWeakSheafify J AddCommGrpCat.{u}]
  [J.WEqualsLocallyBijective AddCommGrpCat.{u}]

attribute [local instance] _root_.SheafOfModules.monoidalCategorySheafTensor

/-- Internal Hom out of the unit sheaf of modules is the identity functor. -/
noncomputable def unitSheafInternalHomNatIso :
    internalHomSecondFunctor.{u, u, u, u} J O (𝟙_ _) ≅ 𝟭 _ :=
  (reseatedTensorLeftAdjunction O (𝟙_ _)).rightAdjointUniq
    (Adjunction.id.ofNatIsoLeft (MonoidalCategory.leftUnitorNatIso _).symm)

/-- `Hom(𝒪, G) ≅ G`: internal Hom out of the unit sheaf of modules, at an object. -/
noncomputable def unitSheafInternalHomIso
    (G : _root_.SheafOfModules.{u} (SheafOfModules.Tensor.ringSheaf O)) :
    sheafInternalHomObj J O (_root_.SheafOfModules.unit _) G ≅ G :=
  eqToIso (congrArg (fun F ↦ sheafInternalHomObj J O F G)
      (_root_.SheafOfModules.tensorUnit_sheafTensor O).symm) ≪≫
    (unitSheafInternalHomNatIso O).app G

end Unit

/-! ### Internal Hom out of a finite free module, and out of a finite presentation -/

section Presentation

variable {C : Type u} [Category.{u} C] {J : GrothendieckTopology C}
variable (O : Sheaf J CommRingCat.{u})
  [HasSheafify J AddCommGrpCat.{u}]
  [J.WEqualsLocallyBijective AddCommGrpCat.{u}]
  [J.HasSheafCompose (forget₂ CommRingCat.{u} RingCat.{u})]
variable (G : _root_.SheafOfModules.{u} (SheafOfModules.Tensor.ringSheaf O))

/-- `Hom(𝒪^{⊕I}, G) ≅ G^{⊕I}` for a finite index type. -/
noncomputable def freeSheafInternalHomIso (I : Type u) [Finite I] :
    sheafInternalHomObj J O (_root_.SheafOfModules.free I) G ≅ ∐ (fun _ : I ↦ G) := by
  classical
  letI := Fintype.ofFinite I
  letI : HasBiproduct (fun _ : I ↦ G) := HasBiproduct.of_hasProduct _
  let H := sheafInternalHomFunctor J O G
  exact (PreservesCoproduct.iso H (fun _ : I ↦ _root_.SheafOfModules.unit _)).unop.symm ≪≫
    (opProductIsoCoproduct (fun _ : I ↦
      sheafInternalHomObj J O (_root_.SheafOfModules.unit _) G)).unop ≪≫
    Pi.mapIso (fun _ ↦ unitSheafInternalHomIso O G) ≪≫
    (biproduct.isoProduct (fun _ : I ↦ G)).symm ≪≫
    biproduct.isoCoproduct (fun _ : I ↦ G)

end Presentation

/-! ### Restriction to a localized site, and the colimit preservation without hypotheses -/

section RingedSite

variable (X : RingedSite.{u, u, u})
  [HasSheafify X.J AddCommGrpCat.{u}]
  [X.J.WEqualsLocallyBijective AddCommGrpCat.{u}]

/-- For a fixed target `G`, the internal Hom of sheaves of modules over a ringed site takes colimits
in the first variable to limits. -/
@[sga "4 IV 12.2" "partial, special case"]
noncomputable instance preservesColimitsOfShape_sheafInternalHomFunctor
    (G : _root_.SheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf X.O))
    (I : Type*) [Category I] :
    PreservesColimitsOfShape I (sheafInternalHomFunctor X.J X.O G) :=
  letI := X.hasSheafCompose_forget₂_ringCat
  sheafInternalHomFunctor_preservesColimitsOfShape X.J X.O G I

/-- `Hom(F, G)|_U ≅ Hom(F|_U, G|_U)`. -/
noncomputable def sheafInternalHomOverIso (U : X.C)
    (F G : _root_.SheafOfModules.{u} (SheafOfModules.Tensor.ringSheaf X.O)) :
    (sheafInternalHomObj X.J X.O F G).over U ≅
      sheafInternalHomObj (X.J.over U) (X.O.over U) (F.over U) (G.over U) :=
  (_root_.SheafOfModules.fullyFaithfulForget _).preimageIso (internalHomOverIso X U F G)

end RingedSite

end DCAG.AlgebraicGeometry.InternalHomLocalKernel

end
