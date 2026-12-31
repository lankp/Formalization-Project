/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/Dualizing/CanonicalModuleDepth.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DualizingComplexes.LocalCohomology.Basic
public import DerivedCategoriesInGeometry.Scheme.DualizingComplexes.NormalizedFiniteLengthQuotient
public import DerivedCategoriesInGeometry.Scheme.DualizingComplexes.NormalizedRegularQuotient
public import DerivedCategoriesInGeometry.Scheme.DualizingComplexes.UbiquityDualizingComplexes.FlatBaseChange
public import DerivedCategoriesInGeometry.Scheme.DualizingComplexes.UniversallyCatenary
public import DerivedCategoriesInGeometry.Scheme.DualizingComplexes.UpperShriek.Normalized
public import Mathlib.RingTheory.Coalgebra.IsFrobenius
public import Mathlib.Tactic.Basify
public import Preliminaries.Categories.Subobject.Quotient
public import Preliminaries.CommutativeAlgebra.Depth.AlgebraMap
public import Preliminaries.CommutativeAlgebra.Depth.ShortExact
public import Preliminaries.DerivedCategories.SingleHomology
public import Preliminaries.MoreOnAlgebra.Module.InjectiveHull.DirectSum
public import Preliminaries.MoreOnAlgebra.Module.InjectiveHull.Existence
public import Preliminaries.MoreOnAlgebra.Module.InjectiveHull.Indecomposable
public import Preliminaries.SetTheory.HeightCoheight
public import Preliminaries.Topology.Dimension.DimensionFunctionDifference
public import Preliminaries.Topology.Dimension.Krull
public import SchemeTheory.LocalCohomology.BaseChangeGeneralSupport.ComparisonMap
import Preliminaries.CommutativeAlgebra.CohenMacaulay.Dimension
import Preliminaries.CommutativeAlgebra.Flat.LocalCriteria.FibreCriteria
import Preliminaries.CommutativeAlgebra.Flat.LocalCriteria.SquareZeroTor
import Preliminaries.CommutativeAlgebra.Flat.LocalCriteria.TorAndNilpotentDescent

/-!
# Depth of the canonical module

Let `A` be a Noetherian local ring of dimension `d` with a normalized dualizing complex `ω_A`, and
let `H^{-d}(ω_A)` be its canonical module.  Then `depth H^{-d}(ω_A) ≥ min(d, 2)`.

## Main results

* `Dualizing.min_two_le_depth_canonicalModule`: the bound.

## References

* [Stacks Project, Tag 0AWE](https://stacks.math.columbia.edu/tag/0AWE)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Pretriangulated CategoryTheory.Limits IsLocalRing
open scoped Pointwise

attribute [local instance] HasDerivedCategory.standard

universe u

namespace Dualizing

/-- The cohomology module `H^i(K)`. -/
private noncomputable abbrev H {A : Type u} [CommRing A] (K : DerivedCategory (ModuleCat.{u} A))
    (i : ℤ) : ModuleCat.{u} A :=
  (DerivedCategory.homologyFunctor (ModuleCat.{u} A) i).obj K

section Surjective

variable {A B : Type u} [CommRing A] [CommRing B] (q : A →+* B)

/-- The cohomology of a complex of `B`-modules, over `A`. -/
private noncomputable def homologyRestrictScalarsEquiv (L : DerivedCategory (ModuleCat.{u} B))
    (i : ℤ) : H ((ModuleCat.restrictScalars q).mapDerivedCategory.obj L) i ≃ₗ[A]
      (ModuleCat.restrictScalars q).obj (H L i) :=
  ((DCAG.PseudoCoherence.mapDerivedCategoryCompHomologyFunctorIso
    (ModuleCat.restrictScalars q) i).app L).toLinearEquiv

/-- Over a surjection `A → B` of local rings, the cohomology modules of a complex of `B`-modules
have the same depth over `A` and over `B`. -/
private lemma depth_homology_restrictScalars [IsLocalRing A] [IsLocalRing B]
    (hq : Function.Surjective q) (L : DerivedCategory (ModuleCat.{u} B)) (i : ℤ) :
    Module.depth A (maximalIdeal A) (H ((ModuleCat.restrictScalars q).mapDerivedCategory.obj L) i) =
      Module.depth B (maximalIdeal B) (H L i) := by
  let := q.toAlgebra
  have : IsScalarTower A B ((ModuleCat.restrictScalars q).obj (H L i)) :=
    .of_algebraMap_smul fun _ _ ↦ rfl
  rw [Module.depth_eq_depth_of_linearEquiv _ (homologyRestrictScalarsEquiv q L i),
    ← map_maximalIdeal_of_surjective (algebraMap A B) hq]
  exact Module.depth_eq_depth_map_algebraMap hq _ ((ModuleCat.restrictScalars q).obj (H L i))

/-- Over a surjection `A → B`, the cohomology modules of a complex of `B`-modules which are finite
over `B` are finite over `A`. -/
private lemma finite_homology_restrictScalars (hq : Function.Surjective q)
    (L : DerivedCategory (ModuleCat.{u} B)) (i : ℤ) [Module.Finite B (H L i)] :
    Module.Finite A (H ((ModuleCat.restrictScalars q).mapDerivedCategory.obj L) i) := by
  let := q.toAlgebra
  have : IsScalarTower A B ((ModuleCat.restrictScalars q).obj (H L i)) :=
    .of_algebraMap_smul fun _ _ ↦ rfl
  have : Module.Finite A B := .of_surjective (Algebra.linearMap A B) hq
  have : Module.Finite B ((ModuleCat.restrictScalars q).obj (H L i)) := ‹_›
  have : Module.Finite A ((ModuleCat.restrictScalars q).obj (H L i)) := .trans B _
  exact .equiv (homologyRestrictScalarsEquiv q L i).symm

end Surjective

section Triangle

variable {A : Type u} [CommRing A] {K L : DerivedCategory (ModuleCat.{u} A)} {f : A}
  {i : L ⟶ K} {δ : K ⟶ L⟦(1 : ℤ)⟧} (hT : Triangle.mk i (f • 𝟙 K) δ ∈ distTriang _) (n : ℤ)

/-- Multiplication by `f` on a complex induces multiplication by `f` on cohomology. -/
private lemma homologyFunctor_map_smul_id_apply (x : H K n) :
    (DerivedCategory.homologyFunctor (ModuleCat.{u} A) n).map (f • 𝟙 K) x = f • x := by
  have := DerivedCategory.homologyFunctor_linear (C := ModuleCat.{u} A) A n
  simp [CategoryTheory.Functor.map_smul]

include hT

/-- If `L → K → K` is a triangle with second map multiplication by `f` and `H^n(L) = 0`, then `f`
is a nonzerodivisor on `H^n(K)`. -/
private lemma isSMulRegular_homology (hL : IsZero (H L n)) : IsSMulRegular (H K n) f := by
  have h := (ModuleCat.mono_iff_injective _).mp
    ((DerivedCategory.HomologySequence.mono_homologyMap_mor₂_iff _ hT n).mpr (hL.eq_of_src _ _))
  intro x y hxy
  apply h
  exact (homologyFunctor_map_smul_id_apply n x).trans
    (hxy.trans (homologyFunctor_map_smul_id_apply n y).symm)

/-- If `L → K → K` is a triangle with second map multiplication by `f`, then `H^n(K) / f H^n(K)`
embeds into `H^{n+1}(L)`. -/
private lemma exists_injective_quotSMulTop_homology (m : ℤ) (hm : n + 1 = m) :
    ∃ g : QuotSMulTop f (H K n) →ₗ[A] H L m, Function.Injective g := by
  let d : H K n ⟶ H L m := DerivedCategory.HomologySequence.δ (Triangle.mk i (f • 𝟙 K) δ) n m hm
  have h : LinearMap.ker d.hom = _ := LinearMap.exact_iff.mp
    ((ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mp
      (DerivedCategory.HomologySequence.exact₃ _ hT n m hm))
  have hr : f • (⊤ : Submodule A (H K n)) =
      LinearMap.ker d.hom := by
    refine Eq.trans ?_ h.symm
    ext y
    simp only [Submodule.mem_smul_pointwise_iff_exists, Submodule.mem_top, true_and]
    exact exists_congr fun x ↦ by rw [← homologyFunctor_map_smul_id_apply]; rfl
  exact ⟨Submodule.liftQ _ _ hr.le,
    LinearMap.ker_eq_bot.mp (Submodule.ker_liftQ_eq_bot _ _ _ hr.ge)⟩

end Triangle

/-- In a triangle `L → K → C` with `H^{n-1}(C) = H^n(C) = 0`, the map `H^n(L) → H^n(K)` is
invertible. -/
private lemma isIso_homology_map {A : Type u} [CommRing A]
    {L K C : DerivedCategory (ModuleCat.{u} A)} {f : L ⟶ K} {g : K ⟶ C} {δ : C ⟶ L⟦(1 : ℤ)⟧}
    (hT : Triangle.mk f g δ ∈ distTriang _) (n : ℤ) (h₀ : IsZero (H C (n - 1)))
    (h₁ : IsZero (H C n)) :
    IsIso ((DerivedCategory.homologyFunctor (ModuleCat.{u} A) n).map f) := by
  have : Mono ((DerivedCategory.homologyFunctor (ModuleCat.{u} A) n).map f) :=
    (DerivedCategory.HomologySequence.mono_homologyMap_mor₁_iff _ hT (n - 1) n (by lia)).mpr
      (h₀.eq_of_src _ _)
  have : Epi ((DerivedCategory.homologyFunctor (ModuleCat.{u} A) n).map f) :=
    (DerivedCategory.HomologySequence.epi_homologyMap_mor₁_iff _ hT n).mpr (h₁.eq_of_tgt _ _)
  exact isIso_of_mono_of_epi _

/-- If `f ∈ 𝔪` is a nonzerodivisor on `M` and `M / fM` embeds into a finite module of positive
depth, then `M` has depth at least `2`. -/
private lemma two_le_depth_of_quotSMulTop_embeds {R : Type u} [CommRing R] [IsNoetherianRing R]
    {M N : Type u} [AddCommGroup M] [Module R M] [Module.Finite R M] [AddCommGroup N] [Module R N]
    [Module.Finite R N] {I : Ideal R} {x : R} (hx : x ∈ I) (hM : IsSMulRegular M x)
    (g : QuotSMulTop x M →ₗ[R] N) (hg : Function.Injective g) (hN : 1 ≤ Module.depth R I N) :
    2 ≤ Module.depth R I M := by
  obtain ⟨y, hy, hyN⟩ := (Module.one_le_depth_iff_exists_isSMulRegular I).mp hN
  have hQ : 1 ≤ Module.depth R I (QuotSMulTop x M) :=
    (Module.one_le_depth_iff_exists_isSMulRegular I).mpr
      ⟨y, hy, fun a b hab ↦ hg (hyN (by simpa using congrArg g hab))⟩
  rw [← (Module.depth_quotSMulTop_succ_eq_depth_and_exists_isRegular_append I M).1 x hx hM,
    ← one_add_one_eq_two]
  gcongr

variable {A : Type u} [CommRing A] [IsNoetherianRing A] [IsLocalRing A]

/-- The quotient of a local ring by an ideal inside the maximal ideal is local. -/
private lemma isLocalRing_quotient {A : Type u} [CommRing A] [IsLocalRing A] {I : Ideal A}
    (h : I ≤ maximalIdeal A) : IsLocalRing (A ⧸ I) :=
  have : Nontrivial (A ⧸ I) := Ideal.Quotient.nontrivial_iff.mpr
    (lt_of_le_of_lt h (maximalIdeal.isMaximal A).lt_top).ne
  .of_surjective' (Ideal.Quotient.mk I) Ideal.Quotient.mk_surjective

/-- The induction step for a local ring of positive depth: if the bound holds in dimension `d`, it
holds for a ring of dimension `d + 1` and positive depth. -/
private lemma min_two_le_depth_of_depth_pos (d : ℕ)
    (ih : ∀ {B : Type u} [CommRing B] [IsNoetherianRing B] [IsLocalRing B]
      (L : DerivedCategory (ModuleCat.{u} B)), IsNormalizedDualizingComplex.{u, u} L →
        ringKrullDim B = (d : WithBot ℕ∞) →
          min (d : ℕ∞) 2 ≤ Module.depth B (maximalIdeal B) (H L (-(d : ℤ))))
    (hd : ringKrullDim A = ((d + 1 : ℕ) : WithBot ℕ∞))
    (K : DerivedCategory (ModuleCat.{u} A)) (hK : IsNormalizedDualizingComplex.{u, u} K)
    (hdepth : 1 ≤ Module.depth A (maximalIdeal A) A) :
    min ((d + 1 : ℕ) : ℕ∞) 2 ≤
      Module.depth A (maximalIdeal A) (H K (-((d + 1 : ℕ) : ℤ))) := by
  obtain ⟨f, hf, hfA⟩ := (Module.one_le_depth_iff_exists_isSMulRegular _).mp hdepth
  have hf0 : f ∈ nonZeroDivisors A :=
    mem_nonZeroDivisors_iff_right.mpr fun x hx ↦ hfA (by simpa [mul_comm] using hx)
  let q := Ideal.Quotient.mk (Ideal.span {f})
  have hq : Function.Surjective q := Ideal.Quotient.mk_surjective
  have : IsLocalRing (A ⧸ Ideal.span {f}) :=
    isLocalRing_quotient ((Ideal.span_singleton_le_iff_mem _).mpr hf)
  obtain ⟨KB, hKB, i, δ, hT⟩ :=
    exists_distinguishedTriangle_quotient_nonZeroDivisor.{u, u} K hK f hf hf0
  have hdB : ringKrullDim (A ⧸ Ideal.span {f}) = (d : WithBot ℕ∞) := ENat.WithBot.add_one_cancel.mp
    ((ringKrullDim_quotient_span_singleton_succ_eq_ringKrullDim_of_mem_nonZeroDivisors
      hf0 hf).trans (hd.trans (by push_cast; rfl)))
  have hfin (n : ℤ) : Module.Finite A (H K n) := hK.1.finiteCohomology n
  have hfinB (n : ℤ) : Module.Finite _ (H KB n) := hKB.1.finiteCohomology n
  have hzero : IsZero (H ((ModuleCat.restrictScalars q).mapDerivedCategory.obj KB)
      (-((d + 1 : ℕ) : ℤ))) :=
    ((DCAG.PseudoCoherence.mapDerivedCategoryCompHomologyFunctorIso
      (ModuleCat.restrictScalars q) _).app KB).isZero_iff.mpr
        ((ModuleCat.restrictScalars q).map_isZero
          (isZero_homology_of_lt_neg_ringKrullDim KB hKB d hdB _ (by lia)))
  have hreg := isSMulRegular_homology hT _ hzero
  rcases Nat.eq_zero_or_pos d with rfl | hd0
  · exact (min_le_left _ _).trans
      ((Module.one_le_depth_iff_exists_isSMulRegular _).mpr ⟨f, hf, hreg⟩)
  obtain ⟨g, hg⟩ := exists_injective_quotSMulTop_homology hT (-((d + 1 : ℕ) : ℤ))
    (-(d : ℤ)) (by lia)
  have := finite_homology_restrictScalars q hq KB (-(d : ℤ))
  refine (min_le_right _ _).trans (two_le_depth_of_quotSMulTop_embeds hf hreg g hg ?_)
  rw [depth_homology_restrictScalars q hq]
  exact (le_min (by exact_mod_cast hd0) one_le_two).trans (ih KB hKB hdB)

/-- Let `I` be the ideal of elements of `A` killed by a power of the maximal ideal.  If `A` has
positive dimension, then `I` is a proper ideal, and `A ⧸ I` has the dimension of `A` and positive
depth. -/
private lemma quotient_maximalIdealPowerTorsion (hA : 0 < ringKrullDim A) :
    ∃ hI : maximalIdealPowerTorsion (A := A) A ≤ maximalIdeal A,
      ringKrullDim (A ⧸ maximalIdealPowerTorsion (A := A) A) = ringKrullDim A ∧
      letI := isLocalRing_quotient hI
      1 ≤ Module.depth (A ⧸ maximalIdealPowerTorsion (A := A) A) (maximalIdeal _)
        (A ⧸ maximalIdealPowerTorsion (A := A) A) := by
  have hdim : ringKrullDim (A ⧸ maximalIdealPowerTorsion (A := A) A) = ringKrullDim A := by
    rw [← Module.supportDim_quotient_eq_ringKrullDim, ← Module.supportDim_self_eq_ringKrullDim]
    exact supportDim_quotientMaximalIdealPowerTorsion A A
      (by rwa [Module.supportDim_self_eq_ringKrullDim])
  have hI : maximalIdealPowerTorsion (A := A) A ≤ maximalIdeal A := le_maximalIdeal fun h ↦ by
    have := Ideal.Quotient.subsingleton_iff.mpr h
    rw [← hdim, ringKrullDim_eq_bot_of_subsingleton] at hA
    exact not_lt_bot hA
  have := isLocalRing_quotient hI
  refine ⟨hI, hdim, ?_⟩
  rw [← map_maximalIdeal_of_surjective (algebraMap A _) Ideal.Quotient.mk_surjective,
    ← Module.depth_eq_depth_map_algebraMap Ideal.Quotient.mk_surjective]
  exact Order.one_le_iff_pos.mpr (depth_quotientMaximalIdealPowerTorsion_pos A A)

/-- For a Noetherian local ring `A` of dimension `d` with a normalized dualizing complex `K`, the
canonical module `H^{-d}(K)` has depth at least `min(d, 2)`. -/
theorem min_two_le_depth_canonicalModule (d : ℕ) {A : Type u} [CommRing A] [IsNoetherianRing A]
    [IsLocalRing A] (K : DerivedCategory (ModuleCat.{u} A))
    (hK : IsNormalizedDualizingComplex.{u, u} K) (hd : ringKrullDim A = (d : WithBot ℕ∞)) :
    min (d : ℕ∞) 2 ≤ Module.depth A (IsLocalRing.maximalIdeal A)
      ((DerivedCategory.homologyFunctor (ModuleCat.{u} A) (-(d : ℤ))).obj K) := by
  induction d generalizing A with
  | zero => simp
  | succ d ih =>
    by_cases hdepth : 1 ≤ Module.depth A (maximalIdeal A) A
    · exact min_two_le_depth_of_depth_pos d ih hd K hK hdepth
    obtain ⟨hI, hdB, hB⟩ :=
      quotient_maximalIdealPowerTorsion (A := A) (by rw [hd]; exact_mod_cast d.succ_pos)
    have : IsLocalRing (A ⧸ maximalIdealPowerTorsion (A := A) A) := isLocalRing_quotient hI
    obtain ⟨E, i, hi, hE⟩ := Module.exists_isInjectiveHull.{u, u} A
      ((ModuleCat.uliftFunctor.{u} A).obj (ModuleCat.of A (A ⧸ maximalIdeal A)))
    obtain ⟨KB, hKB, f, g, δ, hT⟩ :=
      exists_distTriang_normalizedDualizing_quotient_finiteLengthIdeal.{u, u}
        K hK _ hI (isFiniteLength_maximalIdealPowerTorsion A A) E i hE
    have hz (j : ℤ) (hj : 0 ≠ j) := DerivedCategory.isZero_homology_singleFunctor_obj_of_ne
      (ModuleCat.of A (maximalIdealPowerTorsion (A := A) A →ₗ[A] E)) hj
    have := isIso_homology_map hT (-((d + 1 : ℕ) : ℤ)) (hz _ (by lia)) (hz _ (by lia))
    rw [← Module.depth_eq_depth_of_linearEquiv _ (asIso ((DerivedCategory.homologyFunctor
      (ModuleCat.{u} A) (-((d + 1 : ℕ) : ℤ))).map f)).toLinearEquiv]
    refine (min_two_le_depth_of_depth_pos d ih (hdB.trans hd) KB hKB hB).trans_eq
      (depth_homology_restrictScalars _ Ideal.Quotient.mk_surjective KB _).symm

end Dualizing

end
