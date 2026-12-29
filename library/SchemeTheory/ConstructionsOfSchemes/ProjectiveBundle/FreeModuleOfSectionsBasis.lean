/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/ProjectiveBundle/FreeModuleOfSectionsBasis.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import SchemeTheory.ConstructionsOfSchemes.ProjectiveBundle.SplitQuotientComplementAffineSpace
public import SchemeTheory.Schemes.QuasiCoherent.AffineIsoCriterion
public import Preliminaries.ModulesOnSites.Sheaf.GlobalTypesUnderComparison
public import SchemeTheory.Descent.AssociatedModule.UnitQuasicoherent
public import SchemeTheory.Descent.FpqcHomSheafRefinement
public import SchemeTheory.Descent.AssociatedModule.SmallEtaleLocalBijectivity
public import SchemeTheory.MorphismsOfSchemes.AffineQcohEquivalence.Basic
public import Mathlib.CategoryTheory.Sites.CoversTop.Over
public import Preliminaries.ModulesOnSites.Sheaf.OverFiniteFree
public import Preliminaries.ModulesOnSites.Topologies.ModuleTypesOnSite
public import Preliminaries.ModulesOnSites.RingedSite
public import Preliminaries.SitesAndSheaves.Localization.RingedSiteLocalization
public import Preliminaries.ModulesOnSites.Sheaf.SliceRestrictionColimits
public import Preliminaries.SheavesOfModules.LocallyFree
public import SchemeTheory.Descent.AssociatedModule.SmallEtaleCounit
public import SchemeTheory.Descent.AssociatedModule.SmallEtaleCoveringFpqc
public import SchemeTheory.Descent.AssociatedModule.SmallEtaleOpenCoverQuasicoherence
public import SchemeTheory.Descent.AssociatedModule.SmallEtaleRingedObjectRestriction
public import Preliminaries.SheavesOfModules.FiniteLocallyFree.Sheaf
public import SchemeTheory.EtaleCohomology.SmallEtaleRingedSite
public import SchemeTheory.Descent.Modules.FiniteLocallyFreeDescent.Fpqc
public import Preliminaries.ModulesOnSites.Spaces.FiniteLocallyFreeSiteComparison
public import Mathlib.CategoryTheory.Sites.DenseSubsite.InducedTopology
public import Mathlib.CategoryTheory.Sites.Equivalence
public import Preliminaries.Tags.StacksAttribute
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.Basic
public import Preliminaries.Categories.FiberedCategory.OfPresheaf
public import Preliminaries.Categories.FiberedInGroupoids.Representability.Criterion
public import Preliminaries.Categories.FiberedInGroupoids.TwoCategory
public import Preliminaries.Categories.TwoFibreProductOver
public import Preliminaries.Categories.FiberedInGroupoidsEquiv
public import Mathlib.CategoryTheory.Adjunction.Basic
public import Mathlib.CategoryTheory.FiberedCategory.HomLift
public import Mathlib.CategoryTheory.Category.ULift
public import Mathlib.CategoryTheory.FiberedCategory.Fibered
public import Preliminaries.Categories.FibredOneMorphism
public import Mathlib.CategoryTheory.FiberedCategory.Cartesian
public import Mathlib.Algebra.Order.Floor.Extended
public import Mathlib.Algebra.Order.Interval.Basic
public import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
public import Mathlib.Analysis.SpecialFunctions.Bernstein
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.CategoryTheory.EffectiveEpi.Comp
public import Mathlib.CategoryTheory.ExtremalEpi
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
public import Mathlib.Topology.Sheaves.Init
public import Mathlib.CategoryTheory.Comma.Over.Basic
public import Preliminaries.Categories.FiberedInGroupoids
public import Preliminaries.SitesAndSheaves.Descent.IsStack.PullbackFiberComp
public import Preliminaries.Stacks.Sites.Stack.InheritedSite
public import Mathlib.CategoryTheory.FiberedCategory.BasedCategory
public import Mathlib.CategoryTheory.Sites.Over
public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import Mathlib.CategoryTheory.Sites.Grothendieck
public import Preliminaries.SetTheory.Cutoff
public import SchemeTheory.TopologiesOnSchemes.Fppf.FibreProducts
public import SchemeTheory.TopologiesOnSchemes.Smooth.BigSite
public import Preliminaries.Stacks.Quasicoherent.Descent.Smallness
public import SchemeTheory.Descent.BigFppfStructureSheaf
public import Preliminaries.Stacks.FiberedCategory.Inertia
public import Preliminaries.SitesAndSheaves.Gerbe.Equivalence
public import Preliminaries.SitesAndSheaves.InheritedTopology.Functoriality
public import Preliminaries.ModulesOnSites.Topologies.QuasicoherentOnSite
public import Mathlib.Algebra.Category.ModuleCat.Products
public import Preliminaries.ModulesOnSites.Topologies.QuasicoherentCokernels
public import Preliminaries.CohomologyOnSites.InternalHom.HomComplex
public import Preliminaries.ModulesOnSites.GrothendieckAbelian
public import Preliminaries.ModulesOnSites.Sheaf.LocalOnCover.Quasicoherence
public import Mathlib.CategoryTheory.Limits.FullSubcategory
public import Mathlib.Algebra.Category.Grp.Colimits
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Colimits
public import Mathlib.CategoryTheory.Limits.Shapes.Products
public import Mathlib.Logic.Small.Basic
public import SchemeTheory.TopologiesOnSchemes.Fppf.StandardCoverings

/-!
# A basis of global sections of a quasi-coherent module on an affine scheme

Let `T` be an affine scheme and `G` a quasi-coherent `𝒪_T`-module. A basis `b` of the
`Γ(T, 𝒪_T)`-module `Γ(T, G)`, indexed by a finite type `ι`, gives an isomorphism `𝒪_T^{⊕ ι} ≅ G`
carrying the `j`-th basis vector to `b j`: the morphism it defines is bijective on global sections,
hence an isomorphism (`DCAG.AlgebraicGeometry.AffineBaseChange.isIso_of_isIso_app_top`).

## Main definitions

* `DCAG.RelativeProj.freeHomOfBasis`: the morphism `𝒪_T^{⊕ ι} ⟶ G` of a family of sections.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry

universe u

namespace DCAG.RelativeProj

variable {T : Scheme.{u}} (G : T.Modules) {ι : Type u}

/-- `𝒪_T^{⊕ ι}` as a module on the scheme `T`. -/
abbrev freeModule (ι : Type u) : T.Modules := SheafOfModules.free (R := T.ringCatSheaf) ι

/-- The morphism `𝒪_T^{⊕ ι} ⟶ G` sending the `j`-th basis vector to `b j`. -/
def freeHomOfBasis (b : ι → Γ(G, ⊤)) : freeModule (T := T) ι ⟶ G :=
  Cofan.IsColimit.desc (SheafOfModules.isColimitFreeCofan ι) fun j =>
    Scheme.Modules.unitHomEquivTop G (b j)

/-- The composite of the `j`-th coprojection into `𝒪_T^{⊕ ι}` with `freeHomOfBasis G b` is the
morphism `𝒪_T ⟶ G` of the section `b j`. -/
theorem ιFree_freeHomOfBasis (b : ι → Γ(G, ⊤)) (j : ι) :
    SheafOfModules.ιFree j ≫ freeHomOfBasis G b = Scheme.Modules.unitHomEquivTop G (b j) :=
  Cofan.IsColimit.fac (SheafOfModules.isColimitFreeCofan ι) _ j

/-- The `j`-th basis vector of `𝒪_T^{⊕ ι}` as a global section. -/
abbrev freeBasisSection (j : ι) : Γ(freeModule (T := T) ι, ⊤) :=
  Scheme.Modules.Hom.app (SheafOfModules.ιFree (R := T.ringCatSheaf) j) ⊤ (1 : Γ(T, ⊤))

/-- On global sections, `freeHomOfBasis G b` sends the `j`-th basis vector to `b j`. -/
theorem freeHomOfBasis_app_freeBasisSection (b : ι → Γ(G, ⊤)) (j : ι) :
    Scheme.Modules.Hom.app (freeHomOfBasis G b) ⊤ (freeBasisSection j) = b j :=
  (congrArg (fun φ : (SheafOfModules.unit T.ringCatSheaf : T.Modules) ⟶ G =>
    Scheme.Modules.Hom.app φ ⊤ (1 : Γ(T, ⊤))) (ιFree_freeHomOfBasis G b j)).trans
    (UnitSplitting.unitHomEquivTop_app_top_of_eq_one G (b j) 1 rfl)

variable [Fintype ι]

/-- Every global section of `𝒪_T^{⊕ ι}` is a combination of the basis vectors. -/
theorem exists_eq_sum_freeBasisSection
    (s : Γ(freeModule (T := T) ι, ⊤)) :
    ∃ c : ι → Γ(T, ⊤), s = ∑ j, c j • freeBasisSection j := by
  classical
  let π : ι → (SheafOfModules.free (R := T.ringCatSheaf) ι ⟶
      SheafOfModules.unit T.ringCatSheaf) :=
    fun i => Cofan.IsColimit.desc (SheafOfModules.isColimitFreeCofan ι) fun j =>
      if i = j then 𝟙 _ else 0
  have hf : ∀ i j, SheafOfModules.ιFree j ≫ π i = if i = j then 𝟙 _ else 0 := fun i j =>
    Cofan.IsColimit.fac (SheafOfModules.isColimitFreeCofan ι) _ j
  have hsum : ∑ i, π i ≫ SheafOfModules.ιFree i = 𝟙 _ := by
    refine Cofan.IsColimit.hom_ext (SheafOfModules.isColimitFreeCofan ι) _ _ fun j => ?_
    change SheafOfModules.ιFree j ≫ _ = SheafOfModules.ιFree j ≫ _
    rw [Preadditive.comp_sum, Category.comp_id, Finset.sum_eq_single j]
    · rw [← Category.assoc, hf, ite_eq_left rfl, Category.id_comp]
    · intro i _ hij
      rw [← Category.assoc, hf, ite_eq_right hij, zero_comp]
    · simp
  refine ⟨fun i => Scheme.Modules.Hom.app (π i) ⊤ s, ?_⟩
  refine (congrArg (fun φ : freeModule (T := T) ι ⟶ freeModule (T := T) ι =>
      Scheme.Modules.Hom.app φ ⊤ s) hsum).symm.trans ?_
  let ev : (freeModule (T := T) ι ⟶ freeModule (T := T) ι) →+ Γ(freeModule (T := T) ι, ⊤) :=
    { toFun := fun φ => Scheme.Modules.Hom.app φ ⊤ s
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  refine (map_sum ev _ _).trans (Finset.sum_congr rfl fun i _ => ?_)
  change Scheme.Modules.Hom.app (SheafOfModules.ιFree (R := T.ringCatSheaf) i) ⊤
      (Scheme.Modules.Hom.app (π i) ⊤ s) = _
  have h2 : ∀ c : Γ(T, ⊤), c = c • (1 : Γ(T, ⊤)) := fun c => (mul_one c).symm
  exact (congrArg (Scheme.Modules.Hom.app (SheafOfModules.ιFree (R := T.ringCatSheaf) i) ⊤)
    (h2 (Scheme.Modules.Hom.app (π i) ⊤ s))).trans (Scheme.Modules.Hom.app_smul _ _ _)

variable [IsAffine T] [G.IsQuasicoherent] (b : Module.Basis ι Γ(T, ⊤) Γ(G, ⊤))

omit [IsAffine T] [G.IsQuasicoherent] in
/-- The image of a combination of the basis vectors of `𝒪_T^{⊕ ι}`. -/
theorem freeHomOfBasis_app_sum (c : ι → Γ(T, ⊤)) :
    Scheme.Modules.Hom.app (freeHomOfBasis G b) ⊤ (∑ j, c j • freeBasisSection j) =
      ∑ j, c j • b j := by
  rw [map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Scheme.Modules.Hom.app_smul, freeHomOfBasis_app_freeBasisSection]

omit [Fintype ι] in
/-- **A basis of the global sections of a quasi-coherent module on an affine scheme makes it
free**: the morphism `𝒪_T^{⊕ ι} ⟶ G` of the basis is an isomorphism. -/
instance isIso_freeHomOfBasis [Finite ι] : IsIso (freeHomOfBasis G b) := by
  have := Fintype.ofFinite ι
  have : (freeModule (T := T) ι).IsQuasicoherent :=
    DCAG.AlgebraicGeometry.AffineQcohEquivalence.isQuasicoherent_free ι
  refine DCAG.AlgebraicGeometry.AffineBaseChange.isIso_of_isIso_app_top _ ?_
  refine (ConcreteCategory.isIso_iff_bijective _).2 ⟨fun s t hst => ?_, fun y => ?_⟩
  · obtain ⟨c, rfl⟩ := exists_eq_sum_freeBasisSection s
    obtain ⟨c', rfl⟩ := exists_eq_sum_freeBasisSection t
    have h : ∑ j, c j • b j = ∑ j, c' j • b j :=
      (freeHomOfBasis_app_sum G b c).symm.trans (hst.trans (freeHomOfBasis_app_sum G b c'))
    obtain rfl : c = c' := funext fun j => by
      simpa only [Module.Basis.repr_sum_self] using congrArg (fun y => b.repr y j) h
    rfl
  · exact ⟨∑ j, b.repr y j • freeBasisSection j,
      (freeHomOfBasis_app_sum G b _).trans (b.sum_repr y)⟩

end DCAG.RelativeProj

end
