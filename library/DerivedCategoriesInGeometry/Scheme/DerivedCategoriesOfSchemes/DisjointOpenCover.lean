/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.QcqsCompactGeneration
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.SingleDegreeRankOpenUniversal
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfVarieties.FourierMukai.Composition
public import SchemeTheory.PropertiesOfSchemes.PushforwardDisjointRange
public import TriangulatedCategories.OrthogonalDecomposition.FiniteGluing
import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.SingleDegreeRankOpenInt
public import Preliminaries.CohomologyOfSheaves.BaseChange.OpenImmersion
public import Preliminaries.CohomologyOfSheaves.RelativeMayerVietoris.UnboundedDerivedPushforward
public import Preliminaries.DerivedCategories.ComponentwiseInvertibility

/-!
# Sheaves on a finite disjoint union of open subschemes

Let a scheme $X$ be the disjoint union of finitely many open subschemes $U_i$. Every family of
sheaves of modules on the $U_i$ is the family of restrictions of a sheaf of modules on $X$, two
objects of $D(X)$ whose restrictions to every $U_i$ are isomorphic are isomorphic, and morphisms
from the $U_i$ to a scheme glue.

## Main results

* `AlgebraicGeometry.Scheme.Modules.exists_forall_nonempty_restrict_iso`: gluing of modules.
* `AlgebraicGeometry.Scheme.Modules.nonempty_iso_of_forall_derivedPullback_iso`: isomorphisms in the
  derived category.
* `AlgebraicGeometry.Scheme.exists_forall_comp_eq_of_disjoint`: gluing of morphisms.
-/

public noncomputable section

open CategoryTheory CategoryTheory.Limits
open DCAG.Cohomology.DerivedBaseChange
open DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces hiding derivedPullback derivedPushforward

universe u

namespace AlgebraicGeometry.Scheme.Modules

attribute [local instance 100000] HasDerivedCategory.standard

variable {X : Scheme.{u}}

/-- The restriction along an open immersion $j$ of the direct image of a module along a morphism $f$
is zero if the images of $j$ and $f$ are disjoint. -/
theorem isZero_restrict_pushforward_of_disjoint_range {V W : Scheme.{u}} (j : V ⟶ X) (f : W ⟶ X)
    [IsOpenImmersion j] (h : Disjoint (Set.range j) (Set.range f)) (M : W.Modules) :
    IsZero ((restrictFunctor j).obj ((pushforward f).obj M)) := by
  rw [IsZero.iff_id_eq_zero]
  ext T x
  have : Subsingleton Γ((pushforward f).obj M, j ''ᵁ T) := by
    refine subsingleton_pushforward_sections_of_disjoint_range _ _ _ ?_
    rw [← Set.disjoint_iff_inter_eq_empty]
    exact h.mono_left (Set.image_subset_range _ _)
  exact Subsingleton.elim (α := Γ((pushforward f).obj M, j ''ᵁ T)) _ _

/-- The restriction along an open immersion $j$ of the derived direct image along an open immersion
$f$ is zero if the images of $j$ and $f$ are disjoint. -/
theorem isZero_derivedPullback_derivedPushforward_of_disjoint {V W : Scheme.{u}} (j : V ⟶ X)
    (f : W ⟶ X) [IsOpenImmersion j] (h : Disjoint (Set.range j) (Set.range f))
    (E : DerivedCategory W.Modules) :
      IsZero ((derivedPullback j).obj ((derivedPushforward f).obj E)) := by
  let P := Limits.pullback f j
  have : IsEmpty ↥P := ⟨fun x ↦ by
    have h₁ := congrArg (fun q : P ⟶ X ↦ q x) (Limits.pullback.condition (f := f) (g := j))
    exact Set.disjoint_left.1 h ⟨_, h₁.symm⟩ ⟨Limits.pullback.fst f j x, rfl⟩⟩
  have sq := isPullback_toShHom_of_isOpenImmersion _ _ _ _ (IsPullback.of_hasPullback f j)
  let e : (derivedPullback j).obj ((derivedPushforward f).obj E) ≅
      (derivedPushforward (Limits.pullback.snd f j)).obj
        ((derivedPullback (Limits.pullback.fst f j)).obj E) :=
    (derivedPushforwardRestrictIsoCanonical _ _ _ _ sq).app E
  have h₀ : IsZero ((derivedPullback (Limits.pullback.fst f j)).obj E) :=
    (DerivedCategory.isZero_iff_forall_isZero_homology _).2 fun _ ↦ isZero_of_isEmpty (Z := P) _
  let adj := derivedAdjunction (Limits.pullback.snd f j).toLRSHom.toShHom
  refine IsZero.of_iso ((IsZero.iff_id_eq_zero _).2 ?_) e
  exact (adj.homEquiv _ _).symm.injective (h₀.eq_of_tgt _ _)

/-- If $X$ is the disjoint union of open subschemes $U_i$, morphisms $U_i \to Y$ glue. -/
theorem _root_.AlgebraicGeometry.Scheme.exists_forall_comp_eq_of_disjoint {Y : Scheme.{u}}
    {I : Type*} {U : I → Scheme.{u}} (j : ∀ i, U i ⟶ X) [∀ i, IsOpenImmersion (j i)]
    (hj : ∀ x, ∃ i, x ∈ Set.range (j i))
    (hd : ∀ i i', i ≠ i' → Disjoint (Set.range (j i)) (Set.range (j i'))) (g : ∀ i, U i ⟶ Y) :
    ∃ h : X ⟶ Y, ∀ i, j i ≫ h = g i := by
  have key (i i' : I) : Limits.pullback.fst (j i) (j i') ≫ g i =
      Limits.pullback.snd (j i) (j i') ≫ g i' := by
    by_cases h : i = i'
    · subst h
      have : Mono (j i) := inferInstance
      exact congrArg (· ≫ g i)
        ((cancel_mono (j i)).1 (Limits.pullback.condition (f := j i) (g := j i)))
    · have : IsEmpty ↥(Limits.pullback (j i) (j i')) := ⟨fun x ↦ by
        have h₁ := congrArg (fun q : Limits.pullback (j i) (j i') ⟶ X ↦ q x)
          (Limits.pullback.condition (f := j i) (g := j i'))
        exact Set.disjoint_left.1 (hd i i' h) ⟨Limits.pullback.fst (j i) (j i') x, rfl⟩
          ⟨Limits.pullback.snd (j i) (j i') x, h₁.symm⟩⟩
      exact isInitialOfIsEmpty.hom_ext _ _
  let 𝒰 : X.OpenCover := Cover.mkOfCovers I U j hj inferInstance
  exact ⟨𝒰.glueMorphisms g key, 𝒰.ι_glueMorphisms g key⟩

variable {I : Type*} [Finite I] {U : I → Scheme.{u}} (j : ∀ i, U i ⟶ X)
  [∀ i, IsOpenImmersion (j i)] (hj : ∀ x, ∃ i, x ∈ Set.range (j i))
  (hd : ∀ i i', i ≠ i' → Disjoint (Set.range (j i)) (Set.range (j i')))

include hd in
/-- If $X$ is the disjoint union of the open subschemes $U_i$, every family of modules on the $U_i$
is the family of restrictions of a module on $X$. -/
theorem exists_forall_nonempty_restrict_iso (M : ∀ i, (U i).Modules) :
    ∃ N : X.Modules, ∀ i, Nonempty ((restrictFunctor (j i)).obj N ≅ M i) :=
  Adjunction.exists_forall_nonempty_iso (fun i ↦ restrictAdjunction (j i))
    (fun i i' h N ↦ isZero_restrict_pushforward_of_disjoint_range _ _ (hd i i' h) N) M

include hj hd in
/-- If $X$ is the disjoint union of the open subschemes $U_i$, two objects of $D(X)$ with isomorphic
restrictions to every $U_i$ are isomorphic. -/
theorem nonempty_iso_of_forall_derivedPullback_iso {E F : DerivedCategory X.Modules}
    (h : ∀ i, Nonempty ((derivedPullback (j i)).obj E ≅ (derivedPullback (j i)).obj F)) :
      Nonempty (E ≅ F) := by
  have (i : I) : IsIso (derivedAdjunction (j i).toLRSHom.toShHom).counit :=
    isIso_derivedAdjunction_counit_of_isOpenImmersion _
  refine Adjunction.nonempty_iso_of_forall_nonempty_iso
    (fun i ↦ derivedAdjunction (j i).toLRSHom.toShHom)
    (fun i i' h N ↦ isZero_derivedPullback_derivedPushforward_of_disjoint _ _ (hd i i' h) N)
    (fun A B f hf ↦ ?_) h
  rw [DerivedCategory.isIso_iff]
  refine fun n ↦ DCAG.Duality.QcqsGeneration.isIso_of_isIso_restrictFunctor _ j hj fun i ↦ ?_
  have h₁ : IsIso ((restrictFunctor (j i)).mapDerivedCategory.map f) :=
    (NatIso.isIso_map_iff (derivedPullbackIsoMapDerivedCategoryRestrict (j i)) f).1 (hf i)
  exact (NatIso.isIso_map_iff ((restrictFunctor (j i)).mapDerivedCategoryHomologyIso n) f).1
    (inferInstanceAs (IsIso ((DerivedCategory.homologyFunctor _ n).map
      ((restrictFunctor (j i)).mapDerivedCategory.map f))))

end AlgebraicGeometry.Scheme.Modules
