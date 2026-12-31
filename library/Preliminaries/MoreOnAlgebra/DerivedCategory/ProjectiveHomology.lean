/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Homology/Perfect/Duality/DerivedDual.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Algebra.Order.Star.Int
import Mathlib.CategoryTheory.Abelian.Pseudoelements
import Mathlib.CategoryTheory.EffectiveEpi.Comp
import Mathlib.CategoryTheory.ExtremalEpi
import Mathlib.CategoryTheory.Limits.FunctorCategory.EpiMono
import Preliminaries.DerivedCategories.HomotopyCategory.DegreewiseSplit
import Preliminaries.DerivedCategories.Resolution.ProjectiveResolution.BoundedAbove
public import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence
public import Mathlib.Algebra.Homology.SingleHomology
import Mathlib.Algebra.Homology.HomotopyCategory.HomComplexSingle
import Preliminaries.DerivedCategories.Resolution.ProjectiveResolution.KProjective

/-!
# Morphisms from a projective object to an object of the derived category

Let `P` be a projective object of an abelian category `C` and let `X` be an object of `D(C)`.  Then
`Hom_{D(C)}(P[-n], X) = Hom_C(P, H^n(X))`, by the `n`-th cohomology.

## Main results

* `DCAG.Perfect.single_derived_homology_bijective`: this bijection.

## References

* [Stacks Project, Tag 064B](https://stacks.math.columbia.edu/tag/064B)
-/

public section

open CategoryTheory CochainComplex CochainComplex.HomComplex HomologicalComplex

universe u v w

namespace DCAG.Perfect

variable {C : Type u} [Category.{v} C] [Abelian C]

private theorem single_homology_surjective (P : C) [Projective P]
    (L : CochainComplex C ℤ) (n : ℤ) (h : P ⟶ L.homology n) :
    ∃ f : (single C (ComplexShape.up ℤ) n).obj P ⟶ L,
      (singleObjHomologySelfIso (ComplexShape.up ℤ) n P).inv ≫ homologyMap f n = h := by
  let z := Projective.factorThru h (L.homologyπ n)
  let f := mkHomFromSingle (z ≫ L.iCycles n) (by simp)
  have hz : (singleObjCyclesSelfIso (ComplexShape.up ℤ) n P).inv ≫ cyclesMap f n = z := by
    rw [← cancel_mono (L.iCycles n), Category.assoc, cyclesMap_i, mkHomFromSingle_f]
    simp
  exact ⟨f, by rw [← singleObjCyclesSelfIso_inv_homologyπ, Category.assoc, homologyπ_naturality,
    ← Category.assoc, hz, Projective.factorThru_comp]⟩

private theorem single_homology_zero (P : C) [Projective P] (L : CochainComplex C ℤ) (n : ℤ)
    (f : (single C (ComplexShape.up ℤ) n).obj P ⟶ L) (hf : homologyMap f n = 0) :
    Nonempty (Homotopy f 0) := by
  let z := (singleObjCyclesSelfIso (ComplexShape.up ℤ) n P).inv ≫ cyclesMap f n
  have hz : z ≫ L.homologyπ n = 0 := by
    rw [Category.assoc, ← homologyπ_naturality, hf, Limits.comp_zero, Limits.comp_zero]
  have hS := ShortComplex.exact_of_g_is_cokernel (ShortComplex.mk _ _
    (L.toCycles_comp_homologyπ (n - 1) n)) (L.homologyIsCokernel (n - 1) n (by simp))
  let k : P ⟶ L.X (n - 1) := hS.liftFromProjective z hz
  have hk : k ≫ L.d (n - 1) n = (singleObjXSelf (ComplexShape.up ℤ) n P).inv ≫ f.f n := by
    rw [← L.toCycles_i (n - 1) n, ← Category.assoc,
      show k ≫ L.toCycles (n - 1) n = z from hS.liftFromProjective_comp z hz]
    simp [z]
  refine ⟨(Cochain.equivHomotopy f 0).symm ⟨Cochain.fromSingleMk k (by lia), ?_⟩⟩
  rw [Cochain.ofHom_zero, add_zero, Cochain.δ_fromSingleMk _ _ 0 n (add_zero n)]
  refine (Cochain.fromSingleEquiv (add_zero n)).injective ?_
  rw [Cochain.fromSingleEquiv_fromSingleMk, hk]
  exact congrArg (_ ≫ ·) (Cochain.ofHom_v f n)

private theorem single_derived_homology_bijective_model [HasDerivedCategory.{w} C]
    (P : C) [Projective P] (L : CochainComplex C ℤ) (n : ℤ) :
    let U := (single C (ComplexShape.up ℤ) n).obj P
    let H := DerivedCategory.homologyFunctor C n
    let e := (DerivedCategory.homologyFunctorFactors C n).app U ≪≫
      singleObjHomologySelfIso (ComplexShape.up ℤ) n P
    Function.Bijective (fun f : DerivedCategory.Q.obj U ⟶ DerivedCategory.Q.obj L ↦
      e.inv ≫ H.map f) := by
  intro U H e
  have : CochainComplex.IsKProjective U := isKProjective_of_projective U n
  let F := DerivedCategory.homologyFunctorFactors C n
  have nat (g : U ⟶ L) : H.map (DerivedCategory.Q.map g) ≫ F.hom.app L =
      F.hom.app U ≫ homologyMap g n := F.hom.naturality g
  refine ⟨fun f g hfg ↦ sub_eq_zero.mp ?_, fun h ↦ ?_⟩
  · obtain ⟨k, hk⟩ := IsKProjective.Q_map_surjective U L (f - g)
    have hzero : H.map (DerivedCategory.Q.map k) = 0 := by
      rw [hk, Functor.map_sub]
      exact sub_eq_zero.mpr ((cancel_epi e.inv).mp hfg)
    obtain ⟨ht⟩ := single_homology_zero P L n k <| (cancel_epi (F.hom.app U)).mp <|
      (nat k).symm.trans <| (congrArg (· ≫ F.hom.app L) hzero).trans <|
        Limits.zero_comp.trans Limits.comp_zero.symm
    rw [← hk, DerivedCategory.Q_map_eq_of_homotopy C ht, Functor.map_zero]
  · obtain ⟨f, hf⟩ := single_homology_surjective P L n (h ≫ F.hom.app L)
    have he : e.inv ≫ F.hom.app U = (singleObjHomologySelfIso (ComplexShape.up ℤ) n P).inv :=
      (Category.assoc _ _ _).trans <|
        (congrArg (_ ≫ ·) (F.inv_hom_id_app U)).trans (Category.comp_id _)
    refine ⟨DerivedCategory.Q.map f, (cancel_mono (F.hom.app L)).mp ?_⟩
    rw [Category.assoc, nat f]
    exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ homologyMap f n) he).trans hf)

/-- Let `P` be a projective object of `C`, let `U` be the complex with `P` in degree `n` and zero
elsewhere, and let `X` be an object of `D(C)`.  Cohomology in degree `n` is a bijection from the
morphisms `U ⟶ X` to the morphisms `P ⟶ H^n(X)`. -/
theorem single_derived_homology_bijective [HasDerivedCategory.{w} C]
    (P : C) [Projective P] (X : DerivedCategory C) (n : ℤ) :
    let U := (single C (ComplexShape.up ℤ) n).obj P
    let H := DerivedCategory.homologyFunctor C n
    let e := (DerivedCategory.homologyFunctorFactors C n).app U ≪≫
      singleObjHomologySelfIso (ComplexShape.up ℤ) n P
    Function.Bijective (fun f : DerivedCategory.Q.obj U ⟶ X ↦ e.inv ≫ H.map f) := by
  intro U H e
  let i := DerivedCategory.Q.objObjPreimageIso X
  convert (Iso.homCongr (Iso.refl P) (H.mapIso i)).bijective.comp
    ((single_derived_homology_bijective_model P (DerivedCategory.Q.objPreimage X) n).comp
      (Iso.homCongr (Iso.refl (DerivedCategory.Q.obj U)) i.symm).bijective) using 1
  ext f
  simp [Iso.homCongr, Functor.map_comp, Category.assoc, e, U, H]

end DCAG.Perfect
