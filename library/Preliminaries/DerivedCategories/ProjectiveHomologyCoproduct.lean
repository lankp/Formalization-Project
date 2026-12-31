/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.Duality.QuasiCoherentAdjoint.HomologyCoproducts
public import Mathlib.Algebra.Category.ModuleCat.Projective
public import Preliminaries.Categories.Limits.SigmaDesc
public import Preliminaries.DerivedCategories.DerivedCategory.ProjectiveCorepresents
public import Preliminaries.DerivedCategories.Duality.CompactGeneration.HomologyDirectSums
public import Preliminaries.DerivedCategories.SingleHomology
public import Preliminaries.MoreOnAlgebra.DerivedCategory.LocallySmall

/-!
# Complexes with projective cohomology

Let `A` be a Grothendieck abelian category.  An unbounded complex whose cohomology objects are
projective is, in `D(A)`, the direct sum of its cohomology objects, each in its degree.  Hence every
object of the derived category of a field `k` is a direct sum of shifts of `k`.

## Main results

* `DerivedCategory.nonempty_sigma_homology_iso`: the decomposition by cohomology.
* `DerivedCategory.exists_sigma_iso_of_field`: the decomposition over a field.

## References

* [Nee92] A. Neeman, *The chromatic tower for `D(R)`*, Topology 31 (1992), 2.1.5.

## Tags

derived category, projective, field, direct sum
-/

public section

universe w v u

open CategoryTheory Limits

namespace DerivedCategory

section Grothendieck

variable {A : Type u} [Category.{v} A] [Abelian A] [IsGrothendieckAbelian.{v} A]
  [HasDerivedCategory.{w} A]

attribute [local instance] DCAG.SmallDerivedCategory.hasColimitsOfShape_discrete_derivedCategory

/-- **Projective cohomology splits**: an object of `D(A)` with projective cohomology objects is the
direct sum of its cohomology objects, each in its degree. -/
theorem nonempty_sigma_homology_iso (E : DerivedCategory A)
    [∀ q, Projective ((homologyFunctor A q).obj E)] :
    Nonempty ((∐ fun q : ULift.{v} ℤ ↦
      (singleFunctor A q.down).obj ((homologyFunctor A q.down).obj E)) ≅ E) := by
  let s (q : ULift.{v} ℤ) :=
    (homologyFromSingleAddEquiv ((homologyFunctor A q.down).obj E) E q.down).symm (𝟙 _)
  have hs (q : ULift.{v} ℤ) : IsIso ((homologyFunctor A q.down).map (s q)) := by
    have h : (singleFunctorCompHomologyFunctorIso A q.down).inv.app _ ≫
        (homologyFunctor A q.down).map (s q) = 𝟙 _ :=
      (homologyFromSingleAddEquiv ((homologyFunctor A q.down).obj E) E q.down).apply_symm_apply _
    exact IsIso.of_isIso_fac_left h
  have : IsIso (Limits.Sigma.desc s) := by
    refine (isIso_iff _ _).2 fun q ↦ ?_
    have := DCAG.Duality.preservesColimitsOfShape_derivedHomologyFunctor A (J := ULift.{v} ℤ) q
    exact isIso_map_sigmaDesc_of_isZero _ _ ⟨q⟩
      (fun j hj ↦ isZero_homology_singleFunctor_obj_of_ne _ fun h ↦ hj (ULift.ext h)) s (hs ⟨q⟩)
  exact ⟨asIso (Limits.Sigma.desc s)⟩

end Grothendieck

attribute [local instance] DCAG.SmallDerivedCategory.hasColimitsOfShape_discrete_derivedCategory

/-- The inclusion of a Grothendieck abelian category in its derived category, in degree `n`,
preserves direct sums. -/
theorem preservesColimitsOfShape_discrete_singleFunctor {A : Type u} [Category.{v} A] [Abelian A]
    [IsGrothendieckAbelian.{v} A] [HasDerivedCategory.{w} A] (J : Type v) (n : ℤ) :
    PreservesColimitsOfShape (Discrete J) (singleFunctor A n) := by
  have := DCAG.SmallDerivedCategory.derivedCategoryQ_preservesCoproducts A J
  have : PreservesColimitsOfShape (Discrete J) (CochainComplex.singleFunctor A n) :=
    inferInstanceAs (PreservesColimitsOfShape (Discrete J) (HomologicalComplex.single A _ n))
  exact preservesColimitsOfShape_of_natIso (singleFunctorIsoCompQ A n).symm

/-- **The derived category of a field** ([Nee92, 2.1.5]): every object of `D(k)`, for a field `k`,
is a direct sum of shifts of `k`. -/
theorem exists_sigma_iso_of_field {k : Type u} [Field k] [HasDerivedCategory.{w} (ModuleCat.{u} k)]
    (E : DerivedCategory (ModuleCat.{u} k)) : ∃ (J : Type u) (n : J → ℤ),
      Nonempty ((∐ fun j ↦ (singleFunctor _ (n j)).obj (ModuleCat.of k k)) ≅ E) := by
  let H (q : ULift.{u} ℤ) := (homologyFunctor (ModuleCat.{u} k) q.down).obj E
  have (q : ℤ) : Projective ((homologyFunctor (ModuleCat.{u} k) q).obj E) :=
    ModuleCat.projective_of_free (Module.Basis.ofVectorSpace k _)
  obtain ⟨e⟩ := nonempty_sigma_homology_iso E
  let B (q : ULift.{u} ℤ) : Type u := Module.Basis.ofVectorSpaceIndex k (H q)
  let F (q : ULift.{u} ℤ) := singleFunctor (ModuleCat.{u} k) q.down
  have e' (q : ULift.{u} ℤ) : (∐ fun _ : B q ↦ (F q).obj (ModuleCat.of k k)) ≅ (F q).obj (H q) :=
    have := preservesColimitsOfShape_discrete_singleFunctor (A := ModuleCat.{u} k) (B q) q.down
    (PreservesCoproduct.iso (F q) fun _ ↦ ModuleCat.of k k).symm ≪≫ (F q).mapIso
      ((colimit.isColimit _).coconePointUniqueUpToIso (ModuleCat.finsuppCoconeIsColimit k k _) ≪≫
        (Module.Basis.ofVectorSpace k (H q)).repr.symm.toModuleIso)
  exact ⟨Σ q, B q, fun j ↦ j.1.down, ⟨(sigmaSigmaIso B fun q _ ↦
    (F q).obj (ModuleCat.of k k)).symm ≪≫ Sigma.mapIso e' ≪≫ e⟩⟩

end DerivedCategory
