/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Duality/ProjectiveSpace/TwistGeneration.lean
Changed: reduced to the declarations that this library needs, and revised to its conventions.
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.AffineDiagonalEquivalence
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.BoundedLocallyFreeComplexes.Defs
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.BoundedLocallyFreeComplexes.FiniteLocallyFreeBiproduct
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.ComparisonAffine
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.ProjectiveSpace.ExampleGenerator.Koszul
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.PseudoCoherent.QuasicoherentCohomology
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.PseudoCoherentComplex.LocallyFiniteCohomology
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.PseudoCoherentFrom.Affine
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.PullbackPushforwardTensor
public import Preliminaries.Categories.FiberedCategory.IdentityFunctor
public import Preliminaries.Categories.FiberedCategory.OfPresheaf
public import Preliminaries.Categories.FiberedInGroupoids.Representability.Criterion
public import Preliminaries.Categories.FiberedInGroupoids.TwoCategory
public import Preliminaries.Categories.TwoFibreProductOver
public import Preliminaries.CohomologyOfSheaves.DerivedPullback.PullbackTensorComparison
public import Preliminaries.CohomologyOfSheaves.PerfectComplexes.PseudoCoherentAndFiniteTorDimension
public import Preliminaries.CohomologyOfSheaves.PerfectComplexes.TensorProduct
public import Preliminaries.CohomologyOfSheaves.SupportedComplexes.RestrictionToComplement
public import Preliminaries.DerivedCategories.HomotopyCategory.Triangulated
public import Preliminaries.ModulesOnSites.Sheaf.FreePowerSheafify
public import Preliminaries.ModulesOnSites.Sheaf.FreeTensorFree
public import Preliminaries.ModulesOnSites.Sheaf.GeneratedByGlobalSections
public import Preliminaries.ModulesOnSites.Sheaf.InvertibleRankOne.Characterization
public import Preliminaries.ModulesOnSites.Sheaf.InvertibleRankOne.Unconditional
public import Preliminaries.ModulesOnSites.Sheaf.RingedPoint
public import Preliminaries.ModulesOnSites.Sheaf.TensorFiniteness
public import Preliminaries.MoreOnAlgebra.DerivedCategory.IsZero
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.ExteriorPowerStalk
public import Preliminaries.SheavesOfModules.Perfect.ResolutionProperty
public import Preliminaries.SitesAndSheaves.Gerbe.Equivalence
public import Preliminaries.SitesAndSheaves.InheritedTopology.Functoriality
public import Preliminaries.Stacks.Quasicoherent.Descent.Smallness
public import Preliminaries.Topology.Dimension.DimensionFunction
public import SchemeTheory.ChowHomologyAndChernClasses.ChowSituation
public import SchemeTheory.ChowHomologyAndChernClasses.Modules.DerivedTwist
public import SchemeTheory.CohomologyOfSchemes.ProjKoszulComplex.LocallyFree
public import SchemeTheory.CohomologyOfSchemes.ProjectiveSpace.CoherentQuotientOfTwists
public import SchemeTheory.ConstructionsOfSchemes.Constructions.ProjTwistTensorPow
public import SchemeTheory.ConstructionsOfSchemes.Constructions.ProjectiveSpaceProper
public import SchemeTheory.ConstructionsOfSchemes.ProjRepresentsF1.Basic
public import SchemeTheory.ConstructionsOfSchemes.TwistMapsInvertible.Basic
public import SchemeTheory.Descent.BigFppfStructureSheaf
public import SchemeTheory.Descent.Topologies.BigFppfStructureSheaf
public import SchemeTheory.Descent.Topologies.SmallEtaleStructureSheaf
public import SchemeTheory.MoreOnMorphisms.PseudoCoherent.KoszulPushforward
public import SchemeTheory.MorphismsOfSchemes.FiniteLocallyFree.FreeOnAffineOpen
public import SchemeTheory.MorphismsOfSchemes.QuasiProjectiveCompactification.AmpleRoute
public import SchemeTheory.PropertiesOfSchemes.ColimitClose.Basic
public import SchemeTheory.PropertiesOfSchemes.FiniteLocallyFreeTFAE
public import SchemeTheory.PropertiesOfSchemes.ResolutionsAndBounds.FiniteTypeSubobjectColimit
public import SchemeTheory.PropertiesOfSchemes.RestrictFree
public import SchemeTheory.Schemes.BaseChange.Points
public import SchemeTheory.TopologiesOnSchemes.ChangeOfSites.CoverPreserving
public import SchemeTheory.TopologiesOnSchemes.Fpqc.Coverings

/-!
# The twists `𝒪(-m)` generate `D^+_QCoh` of projective space over an affine base

Let `S` be an affine scheme. A bounded-below object of `D(𝒪_{ℙⁿ_S})` with quasi-coherent cohomology
and without nonzero morphisms from the shifts of `𝒪, 𝒪(-1), …, 𝒪(-n)` is zero. This is the case of
bounded-below complexes of [Stacks, Tag 0A9V].

## Main results

* `DCAG.Duality.ProjectiveSpace.exists_twistOver_hom_ne_zero`: a nonzero quasi-coherent module on
  `ℙⁿ_S`, `S` affine, receives a nonzero morphism from some `𝒪(-m)`, `m ≥ 0`.
* `DCAG.Duality.ProjectiveSpace.subsingleton_twistOver_shift_hom`: vanishing against `𝒪, …, 𝒪(-n)`
  gives vanishing against every `𝒪(-m)`, `m ≥ 0`.
* `DCAG.Duality.ProjectiveSpace.isZero_of_subsingleton_twistOver_shift_hom`: the twists `𝒪(-m)`
  detect bounded-below objects with quasi-coherent cohomology, `S` affine.

## References

* [Stacks Project, Tag 01PG](https://stacks.math.columbia.edu/tag/01PG)
* [Stacks Project, Tag 01YS](https://stacks.math.columbia.edu/tag/01YS)
* [Stacks Project, Tag 09SK](https://stacks.math.columbia.edu/tag/09SK)
* [Stacks Project, Tag 0A9V](https://stacks.math.columbia.edu/tag/0A9V)
* [Stacks Project, Tag 0A9W](https://stacks.math.columbia.edu/tag/0A9W)
* [Stacks Project, Tag 0BQR](https://stacks.math.columbia.edu/tag/0BQR)
-/

@[expose] public noncomputable section

attribute [local instance] SheafOfModules.hasDerivedCategory
attribute [local instance] AlgebraicGeometry.Scheme.Modules.hasDerivedCategory

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open DCAG.AlgebraicGeometry.ProjTwistTensorPow (twistOver)

universe u

namespace DCAG.Duality.ProjectiveSpace

variable (n : ℕ) (S : Scheme.{u})

/-- Projective space over a quasi-compact scheme is quasi-compact: its structure morphism is
proper. -/
instance compactSpace_projectiveSpaceOver [CompactSpace S] :
    CompactSpace (projectiveSpaceOver n S) :=
  QuasiCompact.compactSpace_of_compactSpace (projectiveSpaceOver n S ↘ S)

/-- Projective space over a quasi-separated scheme is quasi-separated: its structure morphism is
proper. -/
instance quasiSeparatedSpace_projectiveSpaceOver [QuasiSeparatedSpace S] :
    QuasiSeparatedSpace (projectiveSpaceOver n S) :=
  quasiSeparatedSpace_of_quasiSeparated (projectiveSpaceOver n S ↘ S)

/-- A nonzero quasi-coherent module on a quasi-compact quasi-separated scheme has a nonzero
quasi-coherent submodule of finite type. -/
theorem exists_finiteType_subobject_arrow_ne_zero {X : Scheme.{u}} [CompactSpace X]
    [QuasiSeparatedSpace X] (F : X.Modules) [F.IsQuasicoherent] (hF : ¬ IsZero F) :
    ∃ G : FiniteTypeQuasicoherentSubobject F, G.obj.arrow ≠ 0 := by
  by_contra h
  push Not at h
  refine hF ((IsZero.iff_id_eq_zero F).2 ?_)
  exact (isColimitFiniteTypeQuasicoherentSubobjectCocone F).hom_ext fun G ↦ by
    change G.obj.arrow ≫ 𝟙 F = G.obj.arrow ≫ 0
    rw [h G, zero_comp, zero_comp]

/-- [Stacks, Tag 0BQR] at a module, on projective space over an affine base, in the twist
vocabulary. A nonzero quasi-coherent module `F` on `ℙⁿ_S`, `S` affine, receives a nonzero morphism
from some twist `𝒪(-m)`, `m ≥ 0`. -/
theorem exists_twistOver_hom_ne_zero [IsAffine S] (F : (projectiveSpaceOver n S).Modules)
    [F.IsQuasicoherent] (hF : ¬ IsZero F) :
    ∃ (m : ℕ) (φ : twistOver n S (-(m : ℤ)) ⟶ F), φ ≠ 0 := by
  obtain ⟨G, hG⟩ := exists_finiteType_subobject_arrow_ne_zero F hF
  let : (G.obj : (projectiveSpaceOver n S).Modules).IsQuasicoherent := G.property.1
  obtain ⟨r, d, b, hb, p, hp, hd⟩ :=
    DCAG.ProjectiveSpace.exists_epi_biproduct_tensorPowModule n S 0 G.obj
      G.property.1 G.property.2
  have hpG : p ≫ G.obj.arrow ≠ 0 := fun h ↦ hG ((cancel_epi p).1 (h.trans (comp_zero).symm))
  obtain ⟨j, hj⟩ : ∃ j, b.ι j ≫ p ≫ G.obj.arrow ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hpG (hb.isColimit.hom_ext fun ⟨j⟩ ↦ by simpa using hall j)
  obtain ⟨m, hm⟩ : ∃ m : ℕ, d j = -(m : ℤ) := ⟨(-d j).toNat, by have := hd j; lia⟩
  let e := DCAG.AlgebraicGeometry.ProjTwistTensorPow.tensorPowModuleProjectiveTwistIso n S (d j)
  refine ⟨m, eqToHom (congrArg (twistOver n S) hm.symm) ≫ e.inv ≫ b.ι j ≫ p ≫ G.obj.arrow,
    fun h ↦ hj ?_⟩
  simpa using congrArg (fun φ ↦ e.hom ≫ eqToHom (congrArg (twistOver n S) hm) ≫ φ) h

/-! ### Vanishing of morphisms, read through equivalences of morphism types -/

section Vanishing

variable {C : Type*} [Category C] [HasShift C ℤ]

/-- The vanishing of every morphism `E⟦q⟧ ⟶ K`, for all `q`, is the vanishing of every morphism
`E ⟶ K⟦q⟧`, for all `q`: the shift by `q` is an equivalence with inverse the shift by `-q`. -/
theorem forall_subsingleton_shift_hom_iff (E K : C) :
    (∀ q : ℤ, Subsingleton ((shiftFunctor C q).obj E ⟶ K)) ↔
      ∀ q : ℤ, Subsingleton (E ⟶ (shiftFunctor C q).obj K) := by
  refine ⟨fun h q ↦ ?_, fun h q ↦
    ((shiftEquiv C q).toAdjunction.homEquiv E K).subsingleton_congr.2 (h (-q))⟩
  have h' := ((shiftEquiv C (-q)).toAdjunction.homEquiv E K).subsingleton_congr.1 (h (-q))
  change Subsingleton (E ⟶ (shiftFunctor C (-(-q))).obj K) at h'
  rwa [neg_neg] at h'

end Vanishing

/-! ### The Koszul step, pulled back from the integral model -/

section Koszul

open DCAG.AlgebraicGeometry.ExampleGenerator DCAG.TriangulatedGenerators

/-- The projection of `ℙⁿ_S` to the integral model `ℙⁿ_ℤ`. -/
abbrev toIntegral : projectiveSpaceOver n S ⟶ projectiveSpaceAtUniverse.{u} n :=
  projectiveSpaceOver.toIntegralAtUniverse n S

/-- `L g^*` of the twist `𝒪(d)` of the integral model, placed in degree zero, is the twist
`𝒪(d)` of `ℙⁿ_S` placed in degree zero: the twists of the integral model are invertible, hence
flat, and a flat module in a single degree is K-flat. -/
def derivedPullbackTwistIso (d : ℤ) :
    (DCAG.Duality.derivedPullback (toIntegral n S)).obj (twist (ULift.{u} ℤ) n d) ≅
      (DerivedCategory.singleFunctor (projectiveSpaceOver n S).Modules 0).obj
        (twistOver n S d) :=
  DCAG.AlgebraicGeometry.DerivedAffinePushforward.derivedPullbackSingleIsoOfFlat _ _
    (DCAG.Chow.isFlat_of_isInvertible (h :=
      DCAG.AlgebraicGeometry.ProjTwistTensorPow.isInvertibleModule_twistingSheaf_integralModel
        n d) _)

/-- Morphisms from the twist `𝒪(d)` of `ℙⁿ_S` into a shift of `K` are morphisms from the twist
`𝒪(d)` of the integral model into the same shift of `R g_* K`, by the adjunction `L g^* ⊣ R g_*`
and the compatibility of `R g_*` with the shift. -/
def twistHomEquiv (K : DerivedCategory (projectiveSpaceOver n S).Modules) (d q : ℤ) :
    ((DerivedCategory.singleFunctor (projectiveSpaceOver n S).Modules 0).obj (twistOver n S d) ⟶
        (shiftFunctor _ q).obj K) ≃
      (twist (ULift.{u} ℤ) n d ⟶ (shiftFunctor _ q).obj
        ((DCAG.Duality.derivedPushforward (toIntegral n S)).obj K)) :=
  ((derivedPullbackTwistIso n S d).homFromEquiv).symm.trans
    (((DCAG.Duality.derivedAdjunction (toIntegral n S)).homEquiv _ _).trans
      (((DCAG.Duality.derivedPushforward (toIntegral n S)).commShiftIso q).app K).homToEquiv)

/-- Let `S` be a scheme. If an object `K` of `D(𝒪_{ℙⁿ_S})` receives only zero morphisms from the
shifts of `𝒪, 𝒪(-1), …, 𝒪(-n)`, then it receives only zero morphisms from the shifts of `𝒪(-m)` for
every `m ≥ 0`. -/
theorem subsingleton_twistOver_shift_hom (K : DerivedCategory (projectiveSpaceOver n S).Modules)
    (h : ∀ i : ℕ, i ≤ n → ∀ q : ℤ, Subsingleton ((shiftFunctor _ q).obj
      ((DerivedCategory.singleFunctor (projectiveSpaceOver n S).Modules 0).obj
        (twistOver n S (-(i : ℤ)))) ⟶ K)) (m : ℕ) (q : ℤ) :
    Subsingleton ((shiftFunctor _ q).obj
      ((DerivedCategory.singleFunctor (projectiveSpaceOver n S).Modules 0).obj
        (twistOver n S (-(m : ℤ)))) ⟶ K) := by
  let RK : DerivedCategory (Mods (ULift.{u} ℤ) n) :=
    (DCAG.Duality.derivedPushforward (toIntegral n S)).obj K
  have h₁ : ∀ (i : Fin (n + 1)) (p : ℤ), Subsingleton (twist (ULift.{u} ℤ) n (-(i : ℤ)) ⟶
      (shiftFunctor (DerivedCategory (Mods (ULift.{u} ℤ) n)) p).obj RK) := fun i p ↦
    (twistHomEquiv n S K _ p).subsingleton_congr.1
      ((forall_subsingleton_shift_hom_iff _ K).1 (h i (Nat.lt_succ_iff.1 i.2)) p)
  have h₂ : ∀ (p : ℤ) (f : twistSum (ULift.{u} ℤ) n ⟶
      (shiftFunctor (DerivedCategory (Mods (ULift.{u} ℤ) n)) p).obj RK), f = 0 :=
    fun p f ↦ biproduct.hom_ext' _ _ fun i ↦ (h₁ i p).elim _ _
  have h₃ := (hom_vanishing_iff_gen (twistSum (ULift.{u} ℤ) n) RK).1 h₂
  have h₄ : ∀ p : ℤ, Subsingleton ((shiftFunctor (DerivedCategory (Mods (ULift.{u} ℤ) n)) p).obj
      (twist (ULift.{u} ℤ) n (-(m : ℤ))) ⟶ RK) := fun p ↦
    subsingleton_of_forall_eq 0
      (h₃ _ (shift_mem_gen_of_mem p (twist_neg_mem_gen (ULift.{u} ℤ) n m)))
  exact (forall_subsingleton_shift_hom_iff _ K).2 (fun p ↦
    (twistHomEquiv n S K _ p).subsingleton_congr.2
      ((forall_subsingleton_shift_hom_iff _ RK).1 h₄ p)) q

end Koszul

/-! ### Detection by the twists, over an affine base -/

section Detection

variable [IsAffine S]

/-- Let `S` be affine and `K` a bounded-below object of `D(𝒪_{ℙⁿ_S})` with quasi-coherent cohomology
sheaves. If every morphism from a shift of a twist `𝒪(-m)`, `m ≥ 0`, to `K` vanishes, then `K = 0`.
-/
theorem isZero_of_subsingleton_twistOver_shift_hom
    (K : DerivedCategory (projectiveSpaceOver n S).Modules) (q₀ : ℤ) (hK : K.IsGE q₀)
    (hqc : ∀ j : ℤ, ((DerivedCategory.homologyFunctor _ j).obj K).IsQuasicoherent)
    (h : ∀ (m : ℕ) (q : ℤ), Subsingleton ((shiftFunctor _ q).obj
      ((DerivedCategory.singleFunctor (projectiveSpaceOver n S).Modules 0).obj
        (twistOver n S (-(m : ℤ)))) ⟶ K)) :
    IsZero K := by
  by_contra hK0
  have hex : ∃ j : ℤ, ¬ IsZero ((DerivedCategory.homologyFunctor _ j).obj K) := by
    by_contra hall
    push Not at hall
    exact hK0 ((DerivedCategory.isZero_iff_forall_isZero_homology K).2 hall)
  obtain ⟨j, hj, hjmin⟩ := Int.exists_least_of_bdd ⟨q₀, fun z hz ↦ by
    by_contra hlt
    exact hz (DerivedCategory.isZero_of_isGE K q₀ z (by lia))⟩ hex
  have hKj : K.IsGE j := (DerivedCategory.isGE_iff K j).2 fun i hi ↦ by
    by_contra hi'
    exact absurd (hjmin i hi') (by lia)
  let := hqc j
  obtain ⟨m, φ, hφ⟩ := exists_twistOver_hom_ne_zero n S _ hj
  obtain ⟨u, hu⟩ := (DerivedCategory.bijective_homologyFromSingle_of_isGE _ K j).2 φ
  let e := ((DerivedCategory.singleFunctors (projectiveSpaceOver n S).Modules).shiftIso
    (-j) j 0 (by lia)).app (twistOver n S (-(m : ℤ)))
  have hu0 : u = 0 := by
    simpa using congrArg (e.inv ≫ ·) ((h m (-j)).elim (e.hom ≫ u) 0)
  exact hφ (by rw [← hu, hu0, map_zero])

end Detection

end DCAG.Duality.ProjectiveSpace
