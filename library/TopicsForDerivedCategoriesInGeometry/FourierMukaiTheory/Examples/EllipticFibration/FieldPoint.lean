/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.SchemeAsSpace
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.AffineMorphismCohomologyIso
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.Spaces.Chow.GenericFibreResidueFieldSquare
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ModuleHigherPushforwardEtaleBaseChange
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleDerivedPullbackLocallyFree
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Functors
public import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.BaseChange.BoundedCoherent.Reflecting
public import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.Examples.EllipticFibration.DerivedSplitting
public import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.Examples.EllipticFibration.ExtUnit
public import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.Examples.EllipticFibration.FieldPointCoherent
public import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.Examples.EllipticFibration.SphericalFibre

/-!
# `D^b_coh` of the spectrum of a field

Guisado Villalgordo–Lank, *Relative Fourier–Mukai theory for algebraic spaces* (GL26), proof of
**Theorem 1.7** (`thm:elliptic_fibration_autoequivalence`): the twist argument on the fibre
`π : C ⟶ Spec k` uses two facts about `D(𝒪_{Spec k})`, for a field-valued point
`x : Spec k ⟶ X` of an algebraic space (`Representative X`).

Both are used in the proof of Theorem 1.7
(`FourierMukaiTheory/Examples/EllipticFibration/Autoequivalence.lean`).

## Main results

* `homStructureObj_shift_eq_zero`: `Hom(𝒪, 𝒪[n]) = 0` for `n ≠ 0`.
* `exists_isColimit_cofan_of_dbCoh`: every object of `D^b_coh(Spec k)` is a finite coproduct of
  shifts `𝒪[n]`.

## Implementation notes

The proof uses AxiomMath's `isZero_rightDerived_globalSectionsFunctor_of_isAffine` (Stacks 03DW),
`isAbsolutelyQuasiSeparated_yoneda_of_isAffine` and `isPseudoCoherent_iff_of_isNoetherian`
(Stacks 08IK).

### Non-vacuity

The hypotheses are about a representative `x` of a point, which exists for every point of every
algebraic space (Stacks 03BT).

## References

* [GL26] Theorem 1.7.
* [Stacks Project](https://stacks.math.columbia.edu), Tags 03BT, 03DW, 08IK.
-/

public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated AlgebraicGeometry
  AlgebraicGeometry.Space

namespace DCAG.Examples.Elliptic

open DCAG.AlgebraicSpace DCAG.Examples.Elliptic.DerivedSplitting
  DCAG.IntegralTransform

universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian
attribute [-instance] DCAG.Cohomology.SiteModules.moduleSheavesAbelian
  DCAG.Cohomology.SiteModules.moduleSheavesGrothendieck
attribute [local instance 6000] hasInjectiveResolutions_modules

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

section Ext

/-- **`Hⁿ(Spec k, 𝒪) = 0` for `n > 0`** on the small étale site (Stacks 03DW), as an abelian
group (`globalSectionsAb`). -/
theorem isZero_rightDerived_globalSectionsAb_structure {X : AlgebraicSpaces B S hS}
    (x : Representative X) (n : ℕ) (hn : 0 < n) :
    IsZero (((globalSectionsAb B S hS x.space).rightDerived n).obj (SheafOfModules.unit _)) := by
  have h := isZero_rightDerived_globalSectionsFunctor_of_isAffine B S hS (x.siteObject B S hS X.1)
    (isAffine_toScheme_obj_siteObject B S hS x)
    (SheafOfModules.unit _) (_root_.SheafOfModules.isQuasicoherentOnSite_unit _) n hn
  let O := DCAG.SheafOfModules.Tensor.ringSheaf
    (smallEtaleRingedSite B S hS x.space.1 x.space.2).O
  exact (Functor.map_isZero (forget₂ _ AddCommGrpCat.{u + 1}) h).of_iso
    ((Functor.rightDerivedCompIso
      (DCAG.Cohomology.SiteModules.globalSectionsFunctor.{u + 1, u, u, u} O)
      (forget₂ (ModuleCat.{u + 1} ↥(DCAG.Cohomology.SiteModules.GlobalSectionRing O))
        AddCommGrpCat.{u + 1}) n).app _)

/-- **`Hom(𝒪, 𝒪[n]) = 0` for `n ≠ 0` on the spectrum of a field** (GL26, proof of Theorem 1.7,
`thm:elliptic_fibration_autoequivalence`): for a representative `x : Spec k ⟶ X` of a point of an
algebraic space, every morphism `𝒪_{Spec k} ⟶ 𝒪_{Spec k}[n]` in `D(𝒪_{Spec k})` with `n ≠ 0` is
zero.  For `n > 0` it is a class in `Hⁿ(Spec k, 𝒪) = 0` (`homStructureObjAddEquiv`, Stacks 03DW);
for `n < 0` the standard t-structure. -/
theorem homStructureObj_shift_eq_zero {X : AlgebraicSpaces B S hS} (x : Representative X)
    (n : ℤ) (hn : n ≠ 0) (g : structureObj x.space ⟶ (structureObj x.space)⟦n⟧) : g = 0 := by
  obtain ⟨m, rfl⟩ | hneg : (∃ m : ℕ, (m : ℤ) = n) ∨ n < 0 := by
    rcases le_or_gt 0 n with h | h
    · exact .inl ⟨n.toNat, Int.toNat_of_nonneg h⟩
    · exact .inr h
  · have hm : 0 < m := by lia
    let e := homStructureObjAddEquiv x.space (SheafOfModules.unit _) m
    have h0 : e g = 0 := by
      have := AddCommGrpCat.subsingleton_of_isZero
        (isZero_rightDerived_globalSectionsAb_structure x m hm)
      exact Subsingleton.elim _ _
    exact e.injective (h0.trans (map_zero e).symm)
  · have h₀ : (structureObj x.space).IsGE 0 := (DerivedCategory.isGE_iff _ 0).2
      fun i hi ↦ DerivedCategory.isZero_homology_singleFunctor_obj_of_ne _ (by lia)
    have h₁ : (structureObj x.space).IsLE 0 := (DerivedCategory.isLE_iff _ 0).2
      fun i hi ↦ DerivedCategory.isZero_homology_singleFunctor_obj_of_ne _ (by lia)
    have : ((structureObj x.space)⟦n⟧).IsGE (-n) :=
      (DerivedCategory.TStructure.t).isGE_shift _ 0 n (-n) (by lia)
    exact (DerivedCategory.TStructure.t).zero g 0 (-n) (by lia)

end Ext

section Split

/-- **`D^b_coh` of the spectrum of a field is generated by `𝒪` as a semisimple category** (GL26,
proof of Theorem 1.7, `thm:elliptic_fibration_autoequivalence`): for a representative
`x : Spec k ⟶ X` of a point of an algebraic space, every `V ∈ D^b_coh(Spec k)` is a finite
coproduct in `D(𝒪_{Spec k})` of shifts `𝒪[n i]`.

The proof uses Stacks 08IK. -/
theorem exists_isColimit_cofan_of_dbCoh
    {X : AlgebraicSpaces B S hS} (x : Representative X) (V : D B S hS x.space)
    (hVb : DbCoh x.space V) :
    ∃ (ι : Type) (_ : Finite ι) (n : ι → ℤ) (a : ∀ i, (structureObj x.space)⟦n i⟧ ⟶ V),
      Nonempty (IsColimit (Cofan.mk V a)) := by
  obtain ⟨⟨⟨a, ha⟩, ⟨b, hb⟩⟩, hc⟩ := (BaseChange.dbCoh_iff_of_isNoetherian
    (BaseChange.isNoetherianSpace_space x) V).1 hVb
  exact exists_isColimit_cofan_shift (O := SheafOfModules.unit _)
    (fun k hk g ↦ homStructureObj_shift_eq_zero x k (by lia) g) V a b
    ((DerivedCategory.isGE_iff V a).2 ha) ((DerivedCategory.isLE_iff V b).2 hb)
    (fun n ↦ isFiniteSumOf_unit_of_coh x _
      (coh_iff.2 ⟨(hc n).toIsQuasicoherentOnSite, (hc n).toIsCoherentOnSite⟩))

end Split

end DCAG.Examples.Elliptic
