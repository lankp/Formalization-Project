/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Duality/DerivedPushforward/UniformBoundAnyModel.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names, docstrings and proofs.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.AffinePushforwardAnyModel
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.UniformBound
import Preliminaries.Tags.StacksAttribute

/-!
# The cohomological dimension of derived pushforward, for any derived categories

Let `f : X ⟶ Y` be a quasi-compact and quasi-separated morphism of schemes with `Y` quasi-compact.
The functor `Rf_*` has finite cohomological dimension on objects with quasi-coherent cohomology, for
any choice of the derived categories. The statement for complexes, with a K-injective resolution,
contains no derived category.

## Main definitions

* `DCAG.Duality.derivedPushforwardUnit`
* `DCAG.Duality.derivedPushforwardObjIso`

## Main results

* `DCAG.Duality.exists_isZero_homology_modulePushforward_of_qcqs`
* `DCAG.Duality.exists_isLE_derivedPushforward_obj_anyModel`

## References

* [Stacks Project, Tag 08D5](https://stacks.math.columbia.edu/tag/08D5)
* [Stacks Project, Tag 070K](https://stacks.math.columbia.edu/tag/070K)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe w u

namespace DCAG.Duality

variable {X Y : Scheme.{u}} (f : X ⟶ Y)

/-! ### The morphism `f_* ⟶ Rf_*` -/

section AnyModel

variable [HasDerivedCategory.{w} X.Modules] [HasDerivedCategory.{w} Y.Modules]

/-- The canonical morphism `f_* ⟶ Rf_*`. -/
abbrev derivedPushforwardUnit :
    (Scheme.Modules.pushforward f).mapHomotopyCategory (ComplexShape.up ℤ) ⋙
        DerivedCategory.Qh ⟶
      DerivedCategory.Qh ⋙ derivedPushforward f :=
  (homotopyPushforward f).totalRightDerivedUnit DerivedCategory.Qh
    (HomotopyCategory.quasiIso X.Modules (ComplexShape.up ℤ))

/-- For a K-injective complex `I`, the morphism `f_*I ⟶ Rf_*I` is an isomorphism. -/
theorem isIso_derivedPushforwardUnit_app_of_isKInjective
    (I : CochainComplex X.Modules ℤ) (hI : I.IsKInjective) :
    IsIso ((derivedPushforwardUnit.{w} f).app
      ((HomotopyCategory.quotient X.Modules (ComplexShape.up ℤ)).obj I)) :=
  (Functor.hasPointwiseRightDerivedFunctor_and_isIso_app_of_exists_quasiIso_isKInjective.{
      u, w, w, u + 1, u + 1, u + 1}
      (homotopyPushforward.{w} f)
      (AlgebraicGeometry.Scheme.Modules.exists_quasiIso_isKInjective X)).2
    DerivedCategory.Qh (derivedPushforward.{w} f) (derivedPushforwardUnit.{w} f) I hI

/-- For a quasi-isomorphism `K ⟶ I` into a K-injective complex, the isomorphism `Rf_*K ≅ f_*I`. -/
def derivedPushforwardObjIso {K I : CochainComplex X.Modules ℤ} (s : K ⟶ I)
    (hI : I.IsKInjective) (hs : QuasiIso s) :
    (derivedPushforward.{w} f).obj (DerivedCategory.Qh.obj
        ((HomotopyCategory.quotient X.Modules (ComplexShape.up ℤ)).obj K)) ≅
      DerivedCategory.Q.obj (((Scheme.Modules.pushforward f).mapHomologicalComplex
        (ComplexShape.up ℤ)).obj I) :=
  have := (DCAG.SmallDerivedCategory.isIso_Qh_map_quotient_map_iff s).2 hs
  have := isIso_derivedPushforwardUnit_app_of_isKInjective.{w} f I hI
  (derivedPushforward.{w} f).mapIso (asIso (DerivedCategory.Qh.map
      ((HomotopyCategory.quotient _ (ComplexShape.up ℤ)).map s))) ≪≫
    (asIso ((derivedPushforwardUnit.{w} f).app
      ((HomotopyCategory.quotient _ (ComplexShape.up ℤ)).obj I))).symm ≪≫
    (DCAG.SmallDerivedCategory.mapHomotopyCategoryCompQhFactors
      (Scheme.Modules.pushforward f)).app I

/-- The cohomology of the object represented by a complex is that of the complex. -/
def homologyQhObjIso (K : CochainComplex X.Modules ℤ) (n : ℤ) :
    (DerivedCategory.homologyFunctor X.Modules n).obj (DerivedCategory.Qh.obj
        ((HomotopyCategory.quotient X.Modules (ComplexShape.up ℤ)).obj K)) ≅
      K.homology n :=
  (DerivedCategory.homologyFunctor X.Modules n).mapIso
      ((DerivedCategory.quotientCompQhIso X.Modules).app K) ≪≫
    (DerivedCategory.homologyFunctorFactors X.Modules n).app K

end AnyModel

/-! ### The bound for complexes -/

section Standard

attribute [local instance 10000] HasDerivedCategory.standard

/-- Let `f : X ⟶ Y` be a quasi-compact and quasi-separated morphism of schemes with `Y`
quasi-compact. There is an integer `N` such that, for a complex `K` with quasi-coherent cohomology
in degrees `≤ b` and a quasi-isomorphism `K ⟶ I` into a K-injective complex, `f_*I` has no
cohomology in degrees `≥ b + N`. -/
theorem exists_isZero_homology_modulePushforward_of_qcqs
    [QuasiCompact f] [QuasiSeparated f] [CompactSpace Y] :
    ∃ N : ℤ, ∀ (K I : CochainComplex X.Modules ℤ),
      (∀ n : ℤ, (K.homology n).IsQuasicoherent) → ∀ b : ℤ,
      (∀ n : ℤ, b < n → IsZero (K.homology n)) →
      ∀ s : K ⟶ I, I.IsKInjective → QuasiIso s → ∀ m : ℤ, b + N ≤ m →
        IsZero ((((Scheme.Modules.pushforward f).mapHomologicalComplex
          (ComplexShape.up ℤ)).obj I).homology m) := by
  obtain ⟨N, hN⟩ := exists_isLE_derivedPushforward_obj f
  refine ⟨N + 1, fun K I hqc b hle s hI hs m hm ↦ ?_⟩
  have hcoh : ∀ n : ℤ, ((DerivedCategory.homologyFunctor X.Modules n).obj
      (DerivedCategory.Qh.obj ((HomotopyCategory.quotient X.Modules
        (ComplexShape.up ℤ)).obj K))).IsQuasicoherent := fun n ↦
    (SheafOfModules.isQuasicoherent X.ringCatSheaf).prop_of_iso
      (homologyQhObjIso K n).symm (hqc n)
  have hEle : (DerivedCategory.Qh.obj ((HomotopyCategory.quotient X.Modules
      (ComplexShape.up ℤ)).obj K)).IsLE b :=
    (DerivedCategory.isLE_iff _ _).2 fun i hi ↦ (hle i hi).of_iso (homologyQhObjIso K i)
  have hpush := hN _ hcoh b hEle
  have hbase : IsZero ((DerivedCategory.homologyFunctor Y.Modules m).obj
      ((derivedPushforward f).obj (DerivedCategory.Qh.obj
        ((HomotopyCategory.quotient X.Modules (ComplexShape.up ℤ)).obj K)))) :=
    DerivedCategory.isZero_of_isLE _ (b + N) m (by lia)
  exact hbase.of_iso (((DerivedCategory.homologyFunctor Y.Modules m).mapIso
      (derivedPushforwardObjIso f s hI hs) ≪≫
    (DerivedCategory.homologyFunctorFactors Y.Modules m).app _).symm)

end Standard

/-! ### The bound for any derived categories -/

section AnyModel

variable [HasDerivedCategory.{w} X.Modules] [HasDerivedCategory.{w} Y.Modules]

/-- Let `f : X ⟶ Y` be a quasi-compact and quasi-separated morphism of schemes with `Y`
quasi-compact. There is an integer `N` such that, for `E` with quasi-coherent cohomology in degrees
`≤ b`, `Hᵐ(Rf_*E) = 0` for `m ≥ b + N`. -/
theorem exists_isZero_homology_derivedPushforward_anyModel
    [QuasiCompact f] [QuasiSeparated f] [CompactSpace Y] :
    ∃ N : ℤ, ∀ E : DerivedCategory X.Modules,
      (∀ j : ℤ, ((DerivedCategory.homologyFunctor X.Modules j).obj E).IsQuasicoherent) →
      ∀ b : ℤ, E.IsLE b → ∀ m : ℤ, b + N ≤ m →
        IsZero ((DerivedCategory.homologyFunctor Y.Modules m).obj
          ((derivedPushforward.{w} f).obj E)) := by
  obtain ⟨N, hN⟩ := exists_isZero_homology_modulePushforward_of_qcqs f
  refine ⟨N, fun E hcoh b hE m hm ↦ ?_⟩
  let K := DerivedCategory.Q.objPreimage E
  let eQ : DerivedCategory.Q.obj K ≅ E := DerivedCategory.Q.objObjPreimageIso E
  have eK : ∀ n : ℤ, (DerivedCategory.homologyFunctor X.Modules n).obj E ≅ K.homology n :=
    fun n ↦ ((DerivedCategory.homologyFunctor X.Modules n).mapIso eQ).symm ≪≫
      (DerivedCategory.homologyFunctorFactors X.Modules n).app K
  have hKcoh : ∀ n : ℤ, (K.homology n).IsQuasicoherent := fun n ↦
    (SheafOfModules.isQuasicoherent X.ringCatSheaf).prop_of_iso (eK n) (hcoh n)
  have hKle : ∀ n : ℤ, b < n → IsZero (K.homology n) := fun n hn ↦
    (DerivedCategory.isZero_of_isLE E b n hn).of_iso (eK n).symm
  obtain ⟨I, s, hI, hs⟩ := AlgebraicGeometry.Scheme.Modules.exists_quasiIso_isKInjective X K
  exact (hN K I hKcoh b hKle s hI hs m hm).of_iso
    ((((DerivedCategory.homologyFunctorFactors Y.Modules m).app _).symm ≪≫
      (DerivedCategory.homologyFunctor Y.Modules m).mapIso
        ((derivedPushforwardObjIso.{w} f s hI hs).symm ≪≫ (derivedPushforward.{w} f).mapIso
          ((DerivedCategory.quotientCompQhIso X.Modules).app K ≪≫ eQ))).symm)

/-- Let `f : X ⟶ Y` be a quasi-compact and quasi-separated morphism of schemes with `Y`
quasi-compact. There is an integer `N` such that, for `E` with quasi-coherent cohomology in degrees
`≤ b`, `Rf_*E` has cohomology only in degrees `≤ b + N`. The derived categories are arbitrary. -/
@[stacks 08D5 "part (2), for any derived categories"]
theorem exists_isLE_derivedPushforward_obj_anyModel
    [QuasiCompact f] [QuasiSeparated f] [CompactSpace Y] :
    ∃ N : ℤ, ∀ E : DerivedCategory X.Modules,
      (∀ j : ℤ, ((DerivedCategory.homologyFunctor X.Modules j).obj E).IsQuasicoherent) →
      ∀ b : ℤ, E.IsLE b → ((derivedPushforward.{w} f).obj E).IsLE (b + N) := by
  obtain ⟨N, hN⟩ := exists_isZero_homology_derivedPushforward_anyModel.{w} f
  exact ⟨N - 1, fun E hE b hb ↦
    (DerivedCategory.isLE_iff _ _).2 fun i hi ↦ hN E hE b hb i (by lia)⟩

end AnyModel

end DCAG.Duality

end
