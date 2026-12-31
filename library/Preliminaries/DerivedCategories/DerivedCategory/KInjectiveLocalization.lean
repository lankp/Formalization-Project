/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Homology/DerivedCategory/KInjectiveLocalization.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Mathlib.Algebra.Category.Grp.Zero
public import Mathlib.Algebra.Homology.DerivedCategory.Ext.EnoughInjectives
public import Mathlib.Algebra.Homology.Functor
public import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.ColimCoyoneda
public import Mathlib.CategoryTheory.Generator.Preadditive
public import Mathlib.CategoryTheory.Preadditive.Injective.InjectiveObject
public import Mathlib.CategoryTheory.Preadditive.Injective.LiftingProperties
public import Preliminaries.HomologicalAlgebra.Homology.InverseLimit
public import Preliminaries.Injectives.KInjective.Enlargement
public import Mathlib.Algebra.Homology.DerivedCategory.ExactFunctor
public import Mathlib.CategoryTheory.Functor.Derived.RightDerived
public import Preliminaries.DerivedCategories.DerivedCategory.Basic
public import Preliminaries.DerivedCategories.DerivedCategory.KInjective.AdjointAndProducts
public import Preliminaries.DerivedCategories.DerivedCategory.KInjective.InverseLimit
public import Preliminaries.DerivedCategories.DerivedCategory.KInjective.Locality
public import Preliminaries.Injectives.KInjective.FunctorialResolution

/-!
# Right derived functors on a Grothendieck abelian category and K-injective complexes

Let `C` be a Grothendieck abelian category.  Every complex in `C` has a quasi-isomorphism into a
K-injective one, so statements on functors out of `D(C)` can be checked at K-injective complexes.

## Main results

* `DCAG.Cohomology.Localization.enoughKInjectives`: the existence of K-injective resolutions.
* `DCAG.Cohomology.Localization.derivedUnit_isIsoOnKInjective`: the unit of a right derived functor
  is invertible at a K-injective complex.
* `DCAG.Cohomology.Localization.isIso_derivedUnit_app_iff_of_quasiIso`: it is invertible at `K` if
  and only if the functor inverts a quasi-isomorphism from `K` to a K-injective complex.
* `DCAG.Cohomology.Localization.natTrans_isIso_of_kInjectives`: a natural transformation of functors
  on `D(C)` is an isomorphism if it is one at the K-injective complexes.
* `DCAG.Cohomology.Localization.rightDerived_of_kInjectives`: a map `F ⟶ Qh ⋙ RF` makes `RF` a right
  derived functor of `F` if it is invertible at the K-injective complexes.

## References

* [Stacks Project, Tag 070K](https://stacks.math.columbia.edu/tag/070K)
* [Stacks Project, Tag 079P](https://stacks.math.columbia.edu/tag/079P)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u v wG vH uH wD

namespace DCAG.Cohomology.Localization

variable {C : Type u} [Category.{v} C] [Abelian C] [IsGrothendieckAbelian.{wG} C]

/-- Every complex in a Grothendieck abelian category has a quasi-isomorphism into a K-injective
complex. -/
lemma enoughKInjectives (K : CochainComplex C ℤ) :
    ∃ (I : CochainComplex C ℤ) (f : K ⟶ I), I.IsKInjective ∧ QuasiIso f :=
  ⟨_, (DCAG.Injectives.kInjectiveResolutionInclusion C).app K, inferInstance, inferInstance⟩

variable [HasDerivedCategory.{wD} C] {H : Type uH} [Category.{vH} H]

/-- The unit of a right derived functor is invertible at a K-injective complex. -/
lemma derivedUnit_isIsoOnKInjective
    (F : HomotopyCategory C (.up ℤ) ⥤ H) (RF : DerivedCategory C ⥤ H)
    (α : F ⟶ DerivedCategory.Qh ⋙ RF)
    [RF.IsRightDerivedFunctor α (HomotopyCategory.quasiIso C (.up ℤ))]
    (I : CochainComplex C ℤ) [I.IsKInjective] :
    IsIso (α.app ((HomotopyCategory.quotient C (.up ℤ)).obj I)) :=
  (Functor.hasPointwiseRightDerivedFunctor_and_isIso_app_of_exists_quasiIso_isKInjective.{v, vH, wD,
    u, uH, max u v}
    F enoughKInjectives).2 DerivedCategory.Qh RF α I inferInstance

/-- Let `f : K ⟶ I` be a quasi-isomorphism with `I` K-injective.  The unit of a right derived
functor of `F` is invertible at `K` if and only if `F(f)` is an isomorphism. -/
lemma isIso_derivedUnit_app_iff_of_quasiIso
    (F : HomotopyCategory C (.up ℤ) ⥤ H) (RF : DerivedCategory C ⥤ H)
    (α : F ⟶ DerivedCategory.Qh ⋙ RF)
    [RF.IsRightDerivedFunctor α (HomotopyCategory.quasiIso C (.up ℤ))]
    {K I : CochainComplex C ℤ} (f : K ⟶ I) [QuasiIso f] [I.IsKInjective] :
    IsIso (α.app ((HomotopyCategory.quotient C (.up ℤ)).obj K)) ↔
      IsIso (F.map ((HomotopyCategory.quotient C (.up ℤ)).map f)) := by
  have := derivedUnit_isIsoOnKInjective F RF α I
  have : IsIso (DerivedCategory.Qh.map ((HomotopyCategory.quotient C (.up ℤ)).map f)) :=
    Localization.inverts _ (HomotopyCategory.quasiIso C (.up ℤ)) _
      ((HomotopyCategory.quotient_map_mem_quasiIso_iff _).2 ‹QuasiIso f›)
  have : IsIso ((DerivedCategory.Qh ⋙ RF).map ((HomotopyCategory.quotient C (.up ℤ)).map f)) :=
    inferInstanceAs (IsIso (RF.map _))
  rw [← isIso_comp_right_iff _ ((DerivedCategory.Qh ⋙ RF).map
      ((HomotopyCategory.quotient C (.up ℤ)).map f)), ← α.naturality, isIso_comp_right_iff]

/-- A natural transformation of functors on `D(C)` is an isomorphism if it is one at every
K-injective complex. -/
lemma natTrans_isIso_of_kInjectives {F G : DerivedCategory C ⥤ H} (τ : F ⟶ G)
    (h : ∀ (I : CochainComplex C ℤ) [I.IsKInjective],
      IsIso (τ.app (DerivedCategory.Qh.obj
        ((HomotopyCategory.quotient C (.up ℤ)).obj I)))) : IsIso τ := by
  suffices ∀ K, IsIso (τ.app K) from NatIso.isIso_of_isIso_app τ
  intro K
  rw [← NatTrans.isIso_app_iff_of_iso τ (DerivedCategory.Qh.objObjPreimageIso K)]
  obtain ⟨L, hL⟩ := HomotopyCategory.quotient_obj_surjective (DerivedCategory.Qh.objPreimage K)
  rw [← hL]
  obtain ⟨I, q, hI, hq⟩ := enoughKInjectives L
  have hqi : IsIso (DerivedCategory.Qh.map ((HomotopyCategory.quotient C (.up ℤ)).map q)) := by
    apply Localization.inverts DerivedCategory.Qh (HomotopyCategory.quasiIso C (.up ℤ))
    rwa [HomotopyCategory.quotient_map_mem_quasiIso_iff]
  rw [NatTrans.isIso_app_iff_of_iso τ (asIso (DerivedCategory.Qh.map
    ((HomotopyCategory.quotient C (.up ℤ)).map q)))]
  exact h I

/-- A map `F ⟶ Qh ⋙ RF` that is invertible at every K-injective complex makes `RF` a right derived
functor of `F`. -/
lemma rightDerived_of_kInjectives
    (F : HomotopyCategory C (.up ℤ) ⥤ H) (RF : DerivedCategory C ⥤ H)
    (α : F ⟶ DerivedCategory.Qh ⋙ RF)
    (h : ∀ (I : CochainComplex C ℤ) [I.IsKInjective],
      IsIso (α.app ((HomotopyCategory.quotient C (.up ℤ)).obj I))) :
    RF.IsRightDerivedFunctor α (HomotopyCategory.quasiIso C (.up ℤ)) := by
  let _ :=
    (Functor.hasPointwiseRightDerivedFunctor_and_isIso_app_of_exists_quasiIso_isKInjective.{v, vH,
      wD, u, uH, max u v}
    F enoughKInjectives).1
  let R := F.totalRightDerived DerivedCategory.Qh (HomotopyCategory.quasiIso C (.up ℤ))
  let β := F.totalRightDerivedUnit DerivedCategory.Qh (HomotopyCategory.quasiIso C (.up ℤ))
  rw [Functor.isRightDerivedFunctor_iff_isIso_rightDerivedDesc R β]
  refine natTrans_isIso_of_kInjectives _ fun I _ ↦ ?_
  have := derivedUnit_isIsoOnKInjective F R β I
  exact (isIso_comp_left_iff (β.app _) _).mp
    (R.rightDerived_fac_app β (HomotopyCategory.quasiIso C (.up ℤ)) RF α _ ▸ h I)

end DCAG.Cohomology.Localization
