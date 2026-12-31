/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Homology/ProjectiveDimension/Criteria.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import Mathlib.Algebra.Category.ModuleCat.EnoughInjectives
public import Mathlib.Algebra.Category.ModuleCat.Ext.HasExt
public import Mathlib.Algebra.Lie.OfAssociative
public import Mathlib.Algebra.Module.StablyFree.Basic
public import Mathlib.RingTheory.Coalgebra.CoassocSimps
public import Preliminaries.DerivedCategories.DerivedCategory.DerivedFunctorsOnDerivedCategories
public import Preliminaries.DerivedCategories.DerivedCategory.Ext.Basic.SplittingAndResolutions
public import Mathlib.Algebra.Order.Ring.Star
public import Mathlib.Algebra.Order.Star.Int
public import Mathlib.CategoryTheory.Abelian.Pseudoelements
public import Mathlib.CategoryTheory.EffectiveEpi.Comp
public import Mathlib.CategoryTheory.ExtremalEpi
public import Mathlib.CategoryTheory.Limits.FunctorCategory.EpiMono
public import Preliminaries.DerivedCategories.HomotopyCategory.DegreewiseSplit
public import Preliminaries.DerivedCategories.Resolution.ProjectiveResolution.BoundedAbove
public import Mathlib.Algebra.Category.ModuleCat.Projective
public import Mathlib.Algebra.Homology.DerivedCategory.KProjective
public import Mathlib.Algebra.Homology.DerivedCategory.TStructure
public import Preliminaries.DerivedCategories.Resolution.ProjectiveResolution.KProjective
public import Preliminaries.MoreOnAlgebra.Homology.ProjectiveDimension.Amplitude

/-!
# Projective amplitude and the vanishing of `Ext`

If `K` in `D(R)` has projective amplitude in `[a, b]`, then `Extⁱ(K, N) = 0` for `i ∉ [-b, -a]`.
Conversely, if `Ext⁻ᵃ⁺¹(K, N) = 0` for all modules `N`, then a complex of projective modules that
represents `K` can be truncated in degree `a`.

## Main results

* `DCAG.ProjectiveDimension.HasProjectiveAmplitude.hom_eq_zero`: morphisms to objects without
  cohomology in degrees `≥ a` are zero.
* `DCAG.ProjectiveDimension.subsingleton_ext_of_hasProjectiveAmplitude`: the vanishing of `Ext`.
* `DCAG.ProjectiveDimension.projective_opcycles_of_ext_subsingleton`: the projective opcycles.

## References

* [Stacks Project, Tag 0A5P](https://stacks.math.columbia.edu/tag/0A5P)
-/

@[expose] public section

open CategoryTheory Limits HomologicalComplex

universe w v u

namespace DCAG.ProjectiveDimension
variable {R : Type u} [Ring R] [HasDerivedCategory.{w} (ModuleCat.{v} R)]

/-- A morphism from an object of projective amplitude in `[a, b]` to an object without cohomology
in degrees `≥ a` is zero. -/
lemma HasProjectiveAmplitude.hom_eq_zero {K L : DerivedCategory (ModuleCat.{v} R)} {a b : ℤ}
    (hL : HasProjectiveAmplitude L a b) [K.IsLE (a - 1)] (f : L ⟶ K) : f = 0 := by
  obtain ⟨P, ⟨e⟩, hP, _, _⟩ := hL
  have (i : ℤ) : CategoryTheory.Projective (P.X i) :=
    have := hP i
    (P.X i).projective_of_categoryTheory_projective
  have : P.IsKProjective := CochainComplex.isKProjective_of_projective P b
  obtain ⟨X, _, ⟨eX⟩⟩ := K.exists_iso_Q_obj_of_isLE (a - 1)
  rw [← cancel_epi e.hom, ← cancel_mono eX.hom, comp_zero, zero_comp]
  exact (CochainComplex.IsKProjective.hom_eq_zero_of_isStrictlyGE_of_isLE P X a (a - 1)
    (by lia)).2 _

/-- If `K` has projective amplitude in `[a, b]`, then `Extⁱ(K, N) = 0` for all modules `N` and all
`i ∉ [-b, -a]`. -/
lemma subsingleton_ext_of_hasProjectiveAmplitude
    {K : DerivedCategory (ModuleCat.{v} R)} {a b : ℤ}
    (h : HasProjectiveAmplitude K a b)
    (N : ModuleCat.{v} R) (i : ℤ) (hi : i ∉ Set.Icc (-b) (-a)) :
    Subsingleton (DerivedCategory.Ext K
      ((DerivedCategory.singleFunctor (ModuleCat.{v} R) 0).obj N) i) := by
  let S := ((DerivedCategory.singleFunctor (ModuleCat.{v} R) 0).obj N)⟦i⟧
  have : S.IsLE (-i) := DerivedCategory.TStructure.t.isLE_shift _ 0 i _ (by lia)
  have : S.IsGE (-i) := DerivedCategory.TStructure.t.isGE_shift _ 0 i _ (by lia)
  refine subsingleton_of_forall_eq (α := K ⟶ S) 0 fun f ↦ ?_
  simp only [Set.mem_Icc, not_and_or, not_le] at hi
  rcases hi with hi | hi
  · obtain ⟨P, ⟨e⟩, _, _, _⟩ := h
    have : K.IsLE b := DerivedCategory.TStructure.t.isLE_of_iso e b
    exact DerivedCategory.TStructure.t.zero_of_isLE_of_isGE f b (-i) (by lia) inferInstance
      inferInstance
  · have : S.IsLE (a - 1) := DerivedCategory.TStructure.t.isLE_of_le S (-i) _ (by lia)
    exact h.hom_eq_zero f

section

variable {C : Type u} [Category.{v} C] [Abelian C] [HasDerivedCategory.{w} C]

/-- If every morphism from `P` to `N`, placed in degree `n`, is zero in the derived category, then
every morphism `Pⁿ ⟶ N` that kills the boundaries extends along the differential. -/
private lemma exists_d_comp_eq_of_hom_single_eq_zero (P : CochainComplex C ℤ) [P.IsKProjective]
    (N : C) (n : ℤ)
    (h : ∀ f : DerivedCategory.Q.obj P ⟶ (DerivedCategory.singleFunctor C n).obj N, f = 0)
    (f : P.X n ⟶ N) (hf : P.d (n - 1) n ≫ f = 0) :
    ∃ g : P.X (n + 1) ⟶ N, P.d n (n + 1) ≫ g = f := by
  let φ : P ⟶ (CochainComplex.singleFunctor C n).obj N := mkHomToSingle f fun j hj ↦ by
    obtain rfl : j = n - 1 := by simp at hj; lia
    exact hf
  obtain ⟨H⟩ : Nonempty (Homotopy φ 0) := by
    apply (HomotopyCategory.quotient_map_eq_zero_iff φ).1
    apply (CochainComplex.IsKProjective.Qh_map_bijective P _).injective
    rw [Functor.map_zero, ← cancel_mono ((DerivedCategory.quotientCompQhIso C).hom.app _)]
    simp only [DerivedCategory.quotientCompQhIso_hom_naturality,
      h (DerivedCategory.Q.map φ), comp_zero, zero_comp]
  refine ⟨H.hom (n + 1) n ≫ (singleObjXSelf (.up ℤ) n N).hom, ?_⟩
  have hh := H.comm n
  rw [dNext_eq _ (show (ComplexShape.up ℤ).Rel n (n + 1) by simp),
    prevD_eq _ (show (ComplexShape.up ℤ).Rel (n - 1) n by simp)] at hh
  dsimp [φ] at hh
  simpa only [mkHomToSingle_f, single_obj_d, comp_zero, zero_f, add_zero, Iso.inv_hom_id,
    Category.comp_id, Category.assoc] using
      congrArg (· ≫ (singleObjXSelf (.up ℤ) n N).hom) hh.symm

/-- The opcycles of a K-projective complex `P` in degree `n + 1` are projective if `Pⁿ⁺¹` is and
every morphism from `P` to an object placed in degree `n` is zero in the derived category. -/
private lemma projective_opcycles_of_hom_single_eq_zero (P : CochainComplex C ℤ) [P.IsKProjective]
    (n : ℤ) [Projective (P.X (n + 1))]
    (h : ∀ (N : C) (f : DerivedCategory.Q.obj P ⟶ (DerivedCategory.singleFunctor C n).obj N),
      f = 0) : Projective (P.opcycles (n + 1)) := by
  refine ⟨fun {E X} f e _ ↦ ?_⟩
  let g := Projective.factorThru (P.pOpcycles (n + 1) ≫ f) e
  have hg : g ≫ e = P.pOpcycles (n + 1) ≫ f := Projective.factorThru_comp ..
  let φ : P.X n ⟶ kernel e := kernel.lift e (P.d n (n + 1) ≫ g) (by simp [hg])
  obtain ⟨t, ht⟩ := exists_d_comp_eq_of_hom_single_eq_zero P (kernel e) n (h _) φ
    ((cancel_mono (kernel.ι e)).1 (by simp [φ]))
  refine ⟨P.descOpcycles (g - t ≫ kernel.ι e) n (by simp) ?_, ?_⟩
  · rw [Preadditive.comp_sub, ← Category.assoc, ht, kernel.lift_ι, sub_self]
  · rw [← cancel_epi (P.pOpcycles (n + 1))]
    simp [hg]

end

/-- Let `P` be a bounded above complex of projective modules that represents `K`. If
`Ext⁻ᵃ⁺¹(K, N) = 0` for all modules `N`, then the opcycles of `P` in degree `a` are projective. -/
lemma projective_opcycles_of_ext_subsingleton (P : CochainComplex (ModuleCat.{v} R) ℤ)
    (K : DerivedCategory (ModuleCat.{v} R)) (e : DerivedCategory.Q.obj P ≅ K)
    (a b : ℤ) [P.IsStrictlyLE b] [∀ i, CategoryTheory.Projective (P.X i)]
    (h : ∀ N : ModuleCat.{v} R,
      Subsingleton (DerivedCategory.Ext K
        ((DerivedCategory.singleFunctor (ModuleCat.{v} R) 0).obj N) (-a + 1))) :
    CategoryTheory.Projective (P.opcycles a) := by
  obtain ⟨n, rfl⟩ : ∃ n, a = n + 1 := ⟨a - 1, by lia⟩
  have : P.IsKProjective := CochainComplex.isKProjective_of_projective P b
  refine projective_opcycles_of_hom_single_eq_zero P n fun N f ↦ ?_
  have hN (g : K ⟶ ((DerivedCategory.singleFunctor (ModuleCat.{v} R) 0).obj N)⟦-(n + 1) + 1⟧) :
      g = 0 := (h N).elim g 0
  let s := ((DerivedCategory.singleFunctors (ModuleCat.{v} R)).shiftIso (-(n + 1) + 1) n 0
    (by lia)).app N
  rw [← cancel_epi e.inv, ← cancel_mono s.inv, comp_zero, zero_comp]
  exact hN _

end DCAG.ProjectiveDimension
