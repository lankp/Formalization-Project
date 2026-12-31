/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Duality/RelativeDualizing/VanishingAndSupport.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to what this library needs,
and revised to its conventions.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.RelativeDualizing.CoherentCohomology
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.RelativeDualizing.DerivedStalkHomology
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.RelativeDualizingModule
public import DerivedCategoriesInGeometry.Scheme.DualizingComplexes.CanonicalModuleDepth
public import DerivedCategoriesInGeometry.Scheme.DualizingComplexes.NormalizedHomologyRange
public import Preliminaries.ModulesOnSites.Sheaf.CoherentSite
public import Preliminaries.ModulesOnSites.Sheaf.LocalOnCover.FinitePresentation
public import Preliminaries.MoreOnAlgebra.DerivedCategory.StandardModuleCatModel
public import Preliminaries.SetTheory.HeightCoheight
public import Preliminaries.Topology.Dimension.ClosedSubsetDimension
public import SchemeTheory.CohomologyOfSchemes.Coherent.Depth
public import SchemeTheory.CohomologyOfSchemes.IdealFiltration.FiltrationData
public import SchemeTheory.Descent.FlatBaseChange
public import SchemeTheory.LocalCohomology.BaseChangeGeneralSupport.ComparisonMap
public import SchemeTheory.MorphismsOfSchemes.DevissageNoetherian.Support
public import SchemeTheory.PropertiesOfSchemes.Dimension
public import SchemeTheory.PropertiesOfSchemes.ResolutionsAndBounds.FiniteTypeGeneration
public import SchemeTheory.PropertiesOfSchemes.ResolutionsAndBounds.GraphKernelRestriction

/-!
# Degrees and supports of the cohomology of a dualizing complex

Let `K` be a complex on a Noetherian scheme `X` of dimension `n` whose stalk at `x`, shifted by the
dimension of the closure of `x`, is a normalized dualizing complex.  Then `K` has cohomology only
in the degrees from `-n` to `0`, the support of `H^i(K)` has dimension at most `-i`, and
`H^{-n}(K)` has property `(S₂)`.

## Main definitions

* `DCAG.Duality.HasNormalizedStalks`: the condition on `K`.

## Main results

* `DCAG.Duality.mem_Icc_of_not_isZero_homology`: the degrees, [Stacks, Tag 0AWN (1)].
* `DCAG.Duality.topologicalKrullDim_supp_homology_le`: the supports, [Stacks, Tag 0AWN (2)].
* `DCAG.Duality.sheafHasPropertySk_two_homology_neg`: property `(S₂)`, [Stacks, Tag 0AWN (4)].

## References

* [Stacks Project, Tag 0AWN](https://stacks.math.columbia.edu/tag/0AWN)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits CategoryTheory.ObjectProperty
  TopologicalSpace

attribute [local instance] HasDerivedCategory.standard

universe w u

namespace DCAG.Duality

/-- The stalk of a sheaf of modules on a scheme at a point, as a module over the local ring. -/
abbrev moduleStalkAtPoint {X : Scheme.{u}} (F : X.Modules) (x : X) :=
  TopCat.Presheaf.stalk
    (_root_.SheafOfModules.val
      (R := structureSheafRing X.toRingedSpace)
      F).presheaf x

/-- The cohomology in degree `i` of an object of the standard derived category of `A`. -/
abbrev standardHomology {A : Type u} [CommRing A] (L : ringDerivedCategory A) (i : ℤ) :
    ModuleCat.{u} A :=
  (@DerivedCategory.homologyFunctor (ModuleCat.{u} A) _ _ (HasDerivedCategory.standard _) i).obj L

/-- The complex `K` is a dualizing complex on the Noetherian scheme `X` of dimension `n`.  At every
point `x`, its stalk shifted by `e = dim(closure {x})` is a normalized dualizing complex over
`𝒪_{X,x}`, and `e + dim 𝒪_{X,x} ≤ n`.  The shift is given by its effect on the cohomology. -/
structure HasNormalizedStalks {X : Scheme.{u}} [IsNoetherian X]
    [HasDerivedCategory.{w} X.Modules] (K : DerivedCategory X.Modules) (n : ℕ) : Prop where
  /-- `n` is the dimension of `X`. -/
  dim_eq : topologicalKrullDim X = (n : WithBot ℕ∞)
  /-- `K` is a dualizing complex on `X`. -/
  isDualizingComplex : IsDualizingComplex K
  /-- At every point the derived stalk of `K`, shifted by the dimension of the closure of the
  point, is a normalized dualizing complex over the local ring. -/
  exists_normalized : ∀ x : X,
    ∃ (L : ringDerivedCategory (X.presheaf.stalk x)) (e h : ℕ),
      _root_.Dualizing.IsNormalizedDualizingComplex.{u, u} L ∧
        topologicalKrullDim (closure ({x} : Set X)) = (e : WithBot ℕ∞) ∧
          ringKrullDim (X.presheaf.stalk x) = (h : WithBot ℕ∞) ∧ e + h ≤ n ∧
            ∀ i : ℤ, Nonempty
              (moduleStalkAtPoint ((DerivedCategory.homologyFunctor X.Modules i).obj K) x
                ≃ₗ[X.presheaf.stalk x] standardHomology L (i + (e : ℤ)))

variable {X : Scheme.{u}} [IsNoetherian X] [HasDerivedCategory.{w} X.Modules]
  {K : DerivedCategory X.Modules} {n : ℕ}

/-- If the stalk of `H^i(K)` at `x` is nonzero, then `e = dim(closure {x})` and `h = dim 𝒪_{X,x}`
satisfy `e + h ≤ n` and `-h ≤ i + e ≤ 0`. -/
theorem exists_bounds_of_nontrivial_stalk_homology (hloc : HasNormalizedStalks K n) (i : ℤ)
    (x : X)
    (hx : Nontrivial (moduleStalkAtPoint ((DerivedCategory.homologyFunctor X.Modules i).obj K) x)) :
    ∃ e h : ℕ, topologicalKrullDim (closure ({x} : Set X)) = (e : WithBot ℕ∞) ∧
      ringKrullDim (X.presheaf.stalk x) = (h : WithBot ℕ∞) ∧ e + h ≤ n ∧
        -(h : ℤ) ≤ i + (e : ℤ) ∧ i + (e : ℤ) ≤ 0 := by
  obtain ⟨L, e, h, hL, he, hh, hle, hiso⟩ := hloc.exists_normalized x
  obtain ⟨φ⟩ := hiso i
  have hnt := φ.toEquiv.nontrivial_congr.mp hx
  have hbd := _root_.Dualizing.mem_Icc_of_nontrivial_homology L hL h hh (i + (e : ℤ)) hnt
  exact ⟨e, h, he, hh, hle, hbd.1, hbd.2⟩

/-- If `x` lies in the support of `H^i(K)`, then `-n ≤ i ≤ 0`, and the closure of `x` has dimension
at most `-i`. -/
theorem mem_Icc_of_mem_supp_homology (hloc : HasNormalizedStalks K n) (i : ℤ) {x : X}
    (hx : x ∈ _root_.SheafOfModules.supp
      ((DerivedCategory.homologyFunctor X.Modules i).obj K)) :
    i ∈ Set.Icc (-(n : ℤ)) 0 ∧
      topologicalKrullDim (closure ({x} : Set X)) ≤ ((Int.toNat (-i) : ℕ) : WithBot ℕ∞) := by
  have hnt := (_root_.SheafOfModules.mem_supp_iff_nontrivial_stalk _ x).mp hx
  obtain ⟨e, h, he, hh, hle, hlow, hhigh⟩ :=
    exists_bounds_of_nontrivial_stalk_homology hloc i x hnt
  refine ⟨⟨by lia, by lia⟩, ?_⟩
  rw [he]
  exact_mod_cast (show e ≤ Int.toNat (-i) by lia)

/-- **Stacks Project, Tag 0AWN, part (1).** The complex `K` has cohomology only in the degrees from
`-n` to `0`. -/
theorem mem_Icc_of_not_isZero_homology (hloc : HasNormalizedStalks K n) (i : ℤ)
    (hi : ¬ IsZero ((DerivedCategory.homologyFunctor X.Modules i).obj K)) :
    i ∈ Set.Icc (-(n : ℤ)) 0 := by
  by_contra hcon
  refine hi (DCAG.AlgebraicGeometry.DevissageNoetherian.isZero_of_supp_eq_empty _ ?_)
  refine Set.eq_empty_iff_forall_notMem.mpr fun x hx ↦ ?_
  exact hcon (mem_Icc_of_mem_supp_homology hloc i hx).1

/-- **Stacks Project, Tag 0AWN, part (2).** The support of `H^i(K)` has dimension at most `-i`. -/
theorem topologicalKrullDim_supp_homology_le (hloc : HasNormalizedStalks K n) (i : ℤ) :
    topologicalKrullDim (_root_.SheafOfModules.supp
        ((DerivedCategory.homologyFunctor X.Modules i).obj K)) ≤
      ((Int.toNat (-i) : ℕ) : WithBot ℕ∞) :=
  topologicalKrullDim_le_of_forall_closure
    (DCAG.AlgebraicGeometry.DevissageNoetherian.isClosed_supp_of_isCoherent _
      (isCoherent_homology_of_isDualizingComplex hloc.isDualizingComplex i))
    fun _ hx ↦ (mem_Icc_of_mem_supp_homology hloc i hx).2

/-- The support of `H^{-n}(K)` is the set of points `x` with `dim(closure {x}) + dim 𝒪_{X,x} = n`.
-/
theorem supp_homology_neg_eq_setOf (hloc : HasNormalizedStalks K n) :
    _root_.SheafOfModules.supp
        ((DerivedCategory.homologyFunctor X.Modules (-(n : ℤ))).obj K) =
      {x : X | topologicalKrullDim (closure ({x} : Set X)) +
        ringKrullDim (X.presheaf.stalk x) = (n : WithBot ℕ∞)} := by
  ext x
  refine (_root_.SheafOfModules.mem_supp_iff_nontrivial_stalk _ x).trans ?_
  change _ ↔ topologicalKrullDim (closure ({x} : Set X)) +
    ringKrullDim (X.presheaf.stalk x) = (n : WithBot ℕ∞)
  constructor
  · intro hnt
    obtain ⟨e, h, he, hh, hle, hlow, -⟩ :=
      exists_bounds_of_nontrivial_stalk_homology hloc _ x hnt
    rw [he, hh, ← Nat.cast_add, show e + h = n by lia]
  · intro hsum
    obtain ⟨L, e, h, hL, he, hh, -, hiso⟩ := hloc.exists_normalized x
    obtain ⟨φ⟩ := hiso (-(n : ℤ))
    rw [he, hh] at hsum
    have hsum' : e + h = n := by exact_mod_cast hsum
    have hdeg : -(n : ℤ) + (e : ℤ) = -(h : ℤ) := by lia
    refine φ.toEquiv.nontrivial_congr.mpr ?_
    rw [hdeg]
    exact _root_.Dualizing.nontrivial_homology_neg_ringKrullDim L hL h hh

/-- The support of `H^{-n}(K)` is the union of the irreducible components of dimension `n`, if
these consist of the points `x` with `dim(closure {x}) + dim 𝒪_{X,x} = n`. -/
theorem supp_homology_neg_eq_topDimensionalComponents (hloc : HasNormalizedStalks K n)
    (hcomp : ∀ x : X, topologicalKrullDim (closure ({x} : Set X)) +
          ringKrullDim (X.presheaf.stalk x) = (n : WithBot ℕ∞) ↔
        x ∈ ⋃₀ {C ∈ irreducibleComponents X | topologicalKrullDim C = (n : WithBot ℕ∞)}) :
    _root_.SheafOfModules.supp
        ((DerivedCategory.homologyFunctor X.Modules (-(n : ℤ))).obj K) =
      ⋃₀ {C ∈ irreducibleComponents X | topologicalKrullDim C = (n : WithBot ℕ∞)} := by
  rw [supp_homology_neg_eq_setOf hloc]
  exact Set.ext fun x ↦ hcomp x

/-- If `K` has normalized stalks and `X` has dimension `n`, then `H^{-n}(K)` has property `(S₂)`
([Stacks, Tag 0AWN (4)]). -/
theorem sheafHasPropertySk_two_homology_neg (hloc : HasNormalizedStalks K n) :
    SheafHasPropertySk X ((DerivedCategory.homologyFunctor X.Modules (-(n : ℤ))).obj K) 2 := by
  intro x
  obtain ⟨L, e, h, hL, he, hh, hle, hiso⟩ := hloc.exists_normalized x
  obtain ⟨φ⟩ := hiso (-(n : ℤ))
  rcases eq_or_lt_of_le hle with heq | hlt
  · have hdeg : -(n : ℤ) + (e : ℤ) = -(h : ℤ) := by lia
    rw [hdeg] at φ
    have hdepth := _root_.Dualizing.min_two_le_depth_canonicalModule h L hL hh
    rw [← Module.depth_eq_depth_of_linearEquiv _ φ] at hdepth
    have hsupp := (Module.supportDim_eq_of_equiv φ).trans_le
      ((Module.supportDim_le_ringKrullDim _ _).trans (le_of_eq hh))
    rcases le_total (h : ℕ∞) 2 with hcase | hcase
    · refine (min_le_right _ _).trans (hsupp.trans ?_)
      rw [min_eq_left hcase] at hdepth
      exact_mod_cast hdepth
    · refine (min_le_left _ _).trans ?_
      rw [min_eq_right hcase] at hdepth
      exact WithBot.coe_le_coe.mpr hdepth
  · have hdeg : -(n : ℤ) + (e : ℤ) < -(h : ℤ) := by lia
    have hzero := _root_.Dualizing.isZero_homology_of_lt_neg_ringKrullDim L hL h hh
      (-(n : ℤ) + (e : ℤ)) hdeg
    have hsubL := ModuleCat.isZero_iff_subsingleton.mp hzero
    have := (φ.toEquiv.subsingleton_congr).mpr hsubL
    rw [Module.supportDim_eq_bot_of_subsingleton]
    exact (min_le_right _ _).trans bot_le

end DCAG.Duality
