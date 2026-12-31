/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Curves/LargeDegreeVanishing.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.ModulesOnSites.GrothendieckAbelian
public import Preliminaries.ModulesOnSites.Sheaf.TensorSheafUnitSections
public import Preliminaries.Tags.StacksAttribute
public import SchemeTheory.AlgebraicCurves.GenusCurve.CohomologyComparison
public import SchemeTheory.AlgebraicCurves.PointTwistDown
public import SchemeTheory.CohomologyOfSchemes.AmpleDegreeCriterion.CohomologicalCriterion
public import SchemeTheory.Divisors.ZeroSchemeExactSequenceTwist
public import SchemeTheory.LimitsOfSchemes.SeparatedStage
public import SchemeTheory.Varieties.Cohomology.ZeroDimensionalSupport.Vanishing
public import SchemeTheory.Varieties.Curve.SectionDegree
public import SchemeTheory.Varieties.Curves.PrescribedLowCohomology
public import SchemeTheory.Varieties.EulerCharTruncation.Basic
public import SchemeTheory.Varieties.HQuasiProjectiveDimensionOne.Basic
public import SchemeTheory.Varieties.ProperSectionsGeom.Basic

/-!
# Vanishing of the first cohomology of invertible modules on a proper curve

Let `X` be a proper curve over a field `k`, and let `g = dim_k H¹(X, 𝒪_X)`. This module proves the
steps by which [Stacks, Tag 0B90] shows that invertible modules of large degree have no first
cohomology: there is an invertible module with vanishing `H¹`, the degree of an invertible module
determines the difference of the dimensions of `H⁰` and `H¹`, and `H¹(X, ℒ) = 0` if there is an
invertible module `𝒩` with `H¹(X, 𝒩) = 0` and `H⁰(X, ℒ ⊗ 𝒩^{⊗ -1}) ≠ 0`.

## Main definitions

* `AlgebraicGeometry.tensorInverseIso`: the isomorphism `𝒩 ⊗ (ℒ ⊗ 𝒩^{⊗ -1}) ≅ ℒ`.

## Main results

* `AlgebraicGeometry.exists_section_of_finrank_pos`: a module with `H⁰ ≠ 0` has a nonzero global
  section.
* `AlgebraicGeometry.exists_invertible_isZero_cohomologyOverField_one`: on a proper curve there is
  an invertible module with vanishing `H¹`.
* `AlgebraicGeometry.finrank_cohomologyOverField_zero_sub_one_eq`:
  `dim_k H⁰(X, ℒ) - dim_k H¹(X, ℒ) = deg(ℒ) + dim_k H⁰(X, 𝒪_X) - g` for `ℒ` invertible.
* `AlgebraicGeometry.isZero_cohomologyOverField_one_of_tensorInverse_section`: `H¹(X, ℒ) = 0` if
  `H¹(X, 𝒩) = 0` and `H⁰(X, ℒ ⊗ 𝒩^{⊗ -1}) ≠ 0`.
* `AlgebraicGeometry.finrank_globalSections_eq_one`: the global functions of an integral scheme
  proper over an algebraically closed field are the constants.

## References

* [Stacks Project, Tag 0B90](https://stacks.math.columbia.edu/tag/0B90)
* [Stacks Project, Tag 09ND](https://stacks.math.columbia.edu/tag/09ND)
* [Stacks Project, Tag 0B5U](https://stacks.math.columbia.edu/tag/0B5U)
* [Stacks Project, Tag 0C6K](https://stacks.math.columbia.edu/tag/0C6K)
* [Stacks Project, Tag 02UZ](https://stacks.math.columbia.edu/tag/02UZ)
* [Stacks Project, Tag 01XB](https://stacks.math.columbia.edu/tag/01XB)
* [Stacks Project, Tag 04L2](https://stacks.math.columbia.edu/tag/04L2)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits MonoidalCategory Opposite

universe u

namespace AlgebraicGeometry

open DCAG.SheafOfModules (sheafTensorMonoidal sheafTensorSymmetric)
open DCAG.SheafOfModules.Invertible (tensorPowerModule mulNegOneIso)
open DCAG.AlgebraicGeometry.ComponentDegrees
  (discreteTopology_of_isProper_of_topologicalKrullDim_le_zero)

-- The tensor product sheaf of [Stacks, Tag 01CA] as a monoidal structure on the `𝒪_X`-modules
-- of a scheme, with the symmetry of [Stacks, Tag 01CU]; both are re-activated from
-- `library/SchemeTheory/Divisors/ZeroSchemeExactSequenceTwist.lean`.
attribute [local instance] schemeModulesMonoidal schemeModulesSymmetric

variable (k : Type u) [Field k] {X : Scheme.{u}} (f : X ⟶ Spec (.of k))

/-! ### Cancelling an invertible factor against its inverse -/

/-- The isomorphism `𝒩 ⊗ (ℒ ⊗ 𝒩^{⊗ -1}) ≅ ℒ` for modules `𝒩` and `ℒ` on a scheme with `𝒩`
invertible. It is composed of the symmetry of the tensor product, the associativity and the
isomorphism `𝒩 ⊗ 𝒩^{⊗ -1} ≅ 𝒪_X`. -/
def tensorInverseIso (N L : X.Modules)
    [DCAG.SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.property N] :
    (N ⊗ (L ⊗ tensorPowerModule N (-1)) : X.Modules) ≅ L :=
  (α_ N L (tensorPowerModule N (-1))).symm ≪≫
    whiskerRightIso (β_ N L) (tensorPowerModule N (-1)) ≪≫
      α_ L N (tensorPowerModule N (-1)) ≪≫
        whiskerLeftIso L (mulNegOneIso X.presheaf X.ringCatSheaf.property N) ≪≫ ρ_ L

/-! ### Reading off a nonzero global section -/

/-- A module `ℳ` on a scheme over a field `k` with `dim_k H⁰(X, ℳ) > 0` has a nonzero global
section. -/
theorem exists_section_of_finrank_pos (M : X.Modules)
    (h : 0 < Module.finrank k (cohomologyOverField k f M 0)) :
    ∃ s : M.sections, s.eval (op ⊤) ≠ 0 := by
  have := Module.nontrivial_of_finrank_pos h
  have : Nontrivial Γ(M, ⊤) := (cohomologyOverFieldZeroEquivSections k f M).symm.nontrivial
  obtain ⟨a, ha⟩ := exists_ne (0 : Γ(M, ⊤))
  exact ⟨DCAG.SheafOfModules.sectionsOfTop (X := X.toRingedSpace) M a, fun hc ↦
    ha ((DCAG.SheafOfModules.sectionsOfTop_eval_top (X := X.toRingedSpace) M a).symm.trans hc)⟩

/-! ### An invertible module with no first cohomology -/

/-- Let `𝒢` be a module on a scheme `X` over a field `k`. If the `p`-th right derived functor of the
global sections functor, with values in `Γ(X, 𝒪_X)`-modules, vanishes on `𝒢`, then the `k`-vector
space `Hᵖ(X, 𝒢)` vanishes. -/
theorem isZero_cohomologyOverField_of_isZero_rightDerived (G : X.Modules) (p : ℕ)
    (h : IsZero (((moduleGlobalSections X).rightDerived p).obj G)) :
    IsZero (cohomologyOverField k f G p) := by
  have hs : Subsingleton (((moduleGlobalSections X).rightDerived p).obj G) :=
    ModuleCat.subsingleton_of_isZero h
  exact ModuleCat.isZero_iff_subsingleton.mpr hs

/-- On a proper curve `X` over a field there is an invertible module `ℒ` with `H¹(X, ℒ) = 0`. -/
theorem exists_invertible_isZero_cohomologyOverField_one [IsProper f] [IsCurve k f] :
    ∃ L₀ : X.Modules,
      DCAG.SheafOfModules.IsInvertible X.sheaf.obj X.ringCatSheaf.property L₀ ∧
        IsZero (cohomologyOverField k f L₀ 1) := by
  have _ : IsNoetherian X :=
    isNoetherian_of_locallyOfFiniteType f
  have _ : X.IsSeparated :=
    Scheme.IsSeparated.of_isSeparated f
  obtain ⟨A, hA, hample⟩ :=
    AlgebraicGeometry.Scheme.Modules.exists_isAmple_of_topologicalKrullDim_one X
      (IsCurve.topologicalKrullDim_eq_one (k := k) (f := f))
  have hOcoh : SheafOfModules.IsCoherent (SheafOfModules.unit X.ringCatSheaf) :=
    SheafOfModules.isCoherent_of_isFiniteLocallyFreeOfRank_of_isCurve k f _ 1
  obtain ⟨n₀, hn₀⟩ :=
    AlgebraicGeometry.Scheme.Modules.hasEventualTwistCohomologyVanishing_of_isAmple A f hample
      (SheafOfModules.unit X.ringCatSheaf) hOcoh
  have hAs : DCAG.SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.property A := hA
  refine ⟨tensorPowerModule A (n₀ : ℤ), ?_, ?_⟩
  · exact DCAG.SheafOfModules.TensorPower.isInvertible_tensorPower X.presheaf
      X.ringCatSheaf.property A (n₀ : ℤ)
  · exact (isZero_cohomologyOverField_of_isZero_rightDerived k f _ 1
      (hn₀ n₀ 1 le_rfl Nat.one_pos)).of_iso
      (cohomologyOverFieldIso k f (λ_ (tensorPowerModule A (n₀ : ℤ))).symm 1)

/-! ### The Euler characteristic of an invertible module -/

/-- Let `ℒ` be an invertible module on a scheme `X` proper of dimension at most one over a field
`k`, and let `g = dim_k H¹(X, 𝒪_X)`. Then `dim_k H⁰(X, ℒ) - dim_k H¹(X, ℒ) = deg(ℒ) + dim_k H⁰(X,
𝒪_X) - g`. -/
theorem finrank_cohomologyOverField_zero_sub_one_eq [IsProper f]
    (hdim : topologicalKrullDim X ≤ 1) (L : X.Modules)
    (hL : DCAG.SheafOfModules.IsInvertible X.sheaf.obj X.ringCatSheaf.property L) :
    (Module.finrank k (cohomologyOverField k f L 0) : ℤ)
        - (Module.finrank k (cohomologyOverField k f L 1) : ℤ) =
      @invertibleCurveDegree k _ X f _ hdim L hL
        + (Module.finrank k
            (cohomologyOverField k f (SheafOfModules.unit X.ringCatSheaf) 0) : ℤ)
        - (genus f : ℤ) := by
  have hgenus : (genus f : ℤ) = (Module.finrank k
      (cohomologyOverField k f (SheafOfModules.unit X.ringCatSheaf) 1) : ℤ) := by
    rw [genus_eq_finrank_structureSheafCohomology,
      (structureSheafCohomologyIsoCohomologyOverField k f 1).toLinearEquiv.finrank_eq]
  rw [@invertibleCurveDegree_eq_finrank_sub k _ X f _ hdim L hL, hgenus]
  ring

/-! ### The geometric step: the exact sequence of the zero divisor of a section -/

/-- For a closed subscheme `D` of `X` finite over the field `k` and a coherent `F`, the first
cohomology of `i_* i^* F` vanishes, `i` being the inclusion of `D`. -/
private theorem isZero_cohomologyOverField_one_pushforward_pullback [IsProper f]
    (D : X.IdealSheafData) (hD : IsFinite (D.subschemeι ≫ f)) (F : X.Modules)
    (hF : SheafOfModules.IsCoherent F) :
    IsZero (cohomologyOverField k f ((Scheme.Modules.pushforward D.subschemeι).obj
      ((Scheme.Modules.pullback D.subschemeι).obj F)) 1) := by
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian f
  have : IsAffine D.subscheme := isAffine_of_isAffineHom (D.subschemeι ≫ f)
  have : IsLocallyNoetherian D.subscheme := isLocallyNoetherian_of_isFinite (D.subschemeι ≫ f)
  have : SheafOfModules.IsCoherent ((Scheme.Modules.pullback D.subschemeι).obj F) :=
    isCoherent_pullback D.subschemeι _
  have : ((Scheme.Modules.pullback D.subschemeι).obj F).IsQuasicoherent :=
    (DCAG.AlgebraicGeometry.CoherentTFAE.isQuasicoherent_isFiniteType_of_isCoherent _).1
  exact (isZero_cohomologyOverField_pos_of_isAffine k (D.subschemeι ≫ f) _ 1 Nat.one_pos).of_iso
    (cohomologyOverFieldPushforwardIsoOfIsClosedImmersion k D.subschemeι f _ 1).symm

/-- Let `X` be an integral scheme proper of dimension at most one over a field, and let `𝒩` and `ℒ`
be modules such that `𝒩` and `ℒ ⊗ 𝒩^{⊗ -1}` are invertible. If `H¹(X, 𝒩) = 0` and `H⁰(X, ℒ ⊗ 𝒩^{⊗
-1}) ≠ 0`, then `H¹(X, ℒ) = 0`. -/
theorem isZero_cohomologyOverField_one_of_tensorInverse_section [IsProper f] [IsIntegral X]
    (hdim : topologicalKrullDim X ≤ 1) (N L : X.Modules)
    [hNs : DCAG.SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.property N]
    [hNa : DCAG.SheafOfModules.IsInvertible X.sheaf.obj X.ringCatSheaf.property N]
    [hMa : DCAG.SheafOfModules.IsInvertible X.sheaf.obj X.ringCatSheaf.property
      (L ⊗ tensorPowerModule N (-1) : X.Modules)]
    (hN1 : IsZero (cohomologyOverField k f N 1))
    (hpos : 0 < Module.finrank k
      (cohomologyOverField k f (L ⊗ tensorPowerModule N (-1) : X.Modules) 0)) :
    IsZero (cohomologyOverField k f L 1) := by
  have hnoeth : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian f
  set M : X.Modules := (L ⊗ tensorPowerModule N (-1) : X.Modules)
  obtain ⟨s, hs⟩ := exists_section_of_finrank_pos k f M hpos
  have hreg : IsRegularSection X.sheaf.obj X.ringCatSheaf.property s :=
    isRegularSection_of_eval_top_ne_zero M s hs
  obtain ⟨w, hSE⟩ := shortExact_zeroScheme_twist_of_isRegularSection X M s hreg N
  have hMs : DCAG.SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.property M := hMa
  have hNMs : DCAG.SheafOfModules.IsInvertible X.sheaf.obj X.ringCatSheaf.property
      (N ⊗ M : X.Modules) :=
    DCAG.SheafOfModules.tensorProduct_isInvertible X.presheaf X.ringCatSheaf.property N M
  have hNMcoh : SheafOfModules.IsCoherent (N ⊗ M : X.Modules) :=
    DCAG.AlgebraicGeometry.CoherenceCriteria.isCoherent_of_isInvertible X _
  have hmid := isZero_cohomologyOverField_of_shortExact k f hSE 1 hN1
    (isZero_cohomologyOverField_one_pushforward_pullback k f (zeroScheme X M (s.eval (op ⊤)))
      (isFinite_zeroScheme_of_eval_top_ne_zero k f hdim M s hs) _ hNMcoh)
  exact hmid.of_iso (cohomologyOverFieldIso k f (tensorInverseIso N L) 1).symm

/-! ### The global functions of a proper integral scheme -/

/-- Let `Z` be an integral scheme proper over an algebraically closed field `k`. Then `Γ(Z, 𝒪_Z)`
has dimension one over `k`. -/
theorem finrank_globalSections_eq_one [IsAlgClosed k] {Z : Scheme.{u}}
    (g : Z ⟶ Spec (.of k)) [IsProper g] [IsIntegral Z] :
    letI : Algebra k Γ(Z, ⊤) := ((Scheme.ΓSpecIso (.of k)).inv ≫ g.appTop).hom.toAlgebra
    Module.finrank k Γ(Z, ⊤) = 1 := by
  let : Algebra k Γ(Z, ⊤) := ((Scheme.ΓSpecIso (.of k)).inv ≫ g.appTop).hom.toAlgebra
  have hfin : Module.Finite k Γ(Z, ⊤) :=
    DCAG.AlgebraicGeometry.ProperSectionsGeom.moduleFinite_globalSections_of_isProper k g
  have hint : Algebra.IsIntegral k Γ(Z, ⊤) := Algebra.IsIntegral.of_finite k _
  have hbij : Function.Bijective (algebraMap k Γ(Z, ⊤)) :=
    IsAlgClosed.algebraMap_bijective_of_isIntegral
  rw [← (AlgEquiv.ofBijective (Algebra.ofId k Γ(Z, ⊤)) hbij).toLinearEquiv.finrank_eq,
    Module.finrank_self]

end AlgebraicGeometry
