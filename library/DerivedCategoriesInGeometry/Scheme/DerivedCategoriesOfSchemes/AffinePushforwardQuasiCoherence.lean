/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/QuasiCoherent/Coherator/AffinePushforwardQuasiCoherence.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.AffinePushforwardBounds
public import SchemeTheory.CohomologyOfSchemes.AffineCohomologyVanishing.Quasicoherent

/-!
# Quasi-coherence of the derived direct image along an affine morphism

Let `f : X ⟶ Y` be an affine morphism of schemes and `E` an object of `D(𝒪_X)` with quasi-coherent
cohomology. Then `Rf_* E` has quasi-coherent cohomology; this is a case of [Stacks, Tag 08D5], part
(1). By truncation the claim follows from the case of a quasi-coherent module in one degree.

## Main results

* `DCAG.SmallDerivedCategory.isGE_obj_of_isGE`: a right derived functor computed by K-injective
  complexes preserves lower bounds.
* `AlgebraicGeometry.isIso_homologyFunctor_map_derivedPushforward_truncLEι`:
  `H^i(Rf_*(τ_{≤ a} E)) ≅ H^i(Rf_* E)` for `i ≤ a` and every morphism `f`.
* `AlgebraicGeometry.isQuasicoherent_homologyFunctor_derivedPushforward_of_isAffineHom`: `Rf_* E`
  has quasi-coherent cohomology for an affine morphism `f`.

## References

* [Stacks Project, Tag 05TC](https://stacks.math.columbia.edu/tag/05TC)
* [Stacks Project, Tag 08D4](https://stacks.math.columbia.edu/tag/08D4)
* [Stacks Project, Tag 08D5](https://stacks.math.columbia.edu/tag/08D5)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open TopologicalSpace AlgebraicGeometry RingedSpaceModuleAdjunction
open DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces
  (derivedPushforward derivedPushforwardUnit isIso_derivedPushforwardUnit_app_of_isKInjective)
open DCAG.Cohomology.Affine.HigherDirectImage
  (isQuasicoherent_rightDerivedPlus_pushforward_of_isAffineHom)

universe u

namespace DCAG.SmallDerivedCategory

/-! ### Right derived functors computed by K-injective complexes -/

section KInjectiveComputation

variable {A B : Type*} [Category* A] [Category* B] [Abelian A] [Abelian B]
  [HasDerivedCategory A] [HasDerivedCategory B] [EnoughInjectives A]
  (F : A ⥤ B) [F.Additive]
  (R : DerivedCategory A ⥤ DerivedCategory B)
  (β : F.mapHomotopyCategory (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh ⟶
    DerivedCategory.Qh ⋙ R)
  (hcomp : ∀ I : CochainComplex A ℤ, I.IsKInjective →
    IsIso (β.app ((HomotopyCategory.quotient A (ComplexShape.up ℤ)).obj I)))

include hcomp in
/-- Let `R` be a right derived functor that is computed by K-injective complexes. If `E` lives in
degrees `≥ a`, then so does `R(E)`. -/
theorem isGE_obj_of_isGE (E : DerivedCategory A) (a : ℤ) (hE : E.IsGE a) :
    (R.obj E).IsGE a := by
  let E' : DerivedCategory.Plus A := ⟨E, ⟨a, hE⟩⟩
  obtain ⟨e⟩ := CategoryTheory.Functor.nonempty_obj_iso_rightDerivedFunctorPlus
    F R β hcomp E' a hE
  have h : DerivedCategory.TStructure.t.IsGE (F.rightDerivedFunctorPlus.obj E').obj a :=
    (DerivedCategory.Plus.isGE_ι_obj_iff (F.rightDerivedFunctorPlus.obj E') a).2
      (@Functor.isGE_rightDerivedFunctorPlus_obj _ _ _ _ _ _ _ _ F _ _ E' a
        ((DerivedCategory.Plus.isGE_ι_obj_iff E' a).1 hE))
  exact DerivedCategory.TStructure.t.isGE_of_iso e.symm a

include hcomp in
/-- Let `R` be a right derived functor of `F` that is computed by K-injective complexes. If all
`R^p F(M)` have a property `Q`, then so have all `H^i(R(M[-n]))`. -/
theorem prop_homologyFunctor_obj_singleFunctor_obj [R.CommShift ℤ]
    (Q : ObjectProperty B) [Q.IsClosedUnderIsomorphisms] (M : A)
    (hM : ∀ p : ℤ, Q ((F.rightDerivedPlus p).obj M)) (n i : ℤ) :
    Q ((DerivedCategory.homologyFunctor B i).obj
      (R.obj ((DerivedCategory.singleFunctor A n).obj M))) := by
  obtain ⟨e⟩ := CategoryTheory.Functor.nonempty_obj_iso_rightDerivedFunctorPlus
    F R β hcomp ((DerivedCategory.Plus.singleFunctor A 0).obj M) 0 (by
      change ((DerivedCategory.singleFunctor A 0).obj M).IsGE 0
      infer_instance)
  have eshift : R.obj ((DerivedCategory.singleFunctor A n).obj M) ≅
      (R.obj ((DerivedCategory.singleFunctor A 0).obj M))⟦-n⟧ :=
    (R.mapIso (((DerivedCategory.singleFunctors A).shiftIso (-n) n 0 (by lia)).app M)).symm ≪≫
      ((R.commShiftIso (-n)).app ((DerivedCategory.singleFunctor A 0).obj M))
  exact Q.prop_of_iso (((DerivedCategory.homologyFunctor B (-n + i)).mapIso e).symm ≪≫
    (((DerivedCategory.homologyFunctor B 0).shiftIso (-n) i (-n + i) rfl).app _).symm ≪≫
    (DerivedCategory.homologyFunctor B i).mapIso eshift.symm) (hM (-n + i))

end KInjectiveComputation

end DCAG.SmallDerivedCategory

namespace AlgebraicGeometry

attribute [local instance] HasDerivedCategory.standard
attribute [local instance]
  DCAG.Cohomology.UnboundedHigherDirectImage.isGrothendieckAbelian_moduleSheaves

variable {X Y : Scheme.{u}}

/-! ### Lower bounds -/

/-- If `E` lives in degrees `≥ a`, then so does `Rf_* E`. -/
theorem isGE_derivedPushforward_obj (f : X ⟶ Y)
    (E : DerivedCategory (SheafOfModules.{u} (structureSheafRing X.toRingedSpace))) (a : ℤ)
    (hE : E.IsGE a) : ((derivedPushforward f.toLRSHom.toShHom).obj E).IsGE a :=
  DCAG.SmallDerivedCategory.isGE_obj_of_isGE (modulePushforward f.toLRSHom.toShHom)
    (derivedPushforward f.toLRSHom.toShHom) (derivedPushforwardUnit f.toLRSHom.toShHom)
    (isIso_derivedPushforwardUnit_app_of_isKInjective f.toLRSHom.toShHom) E a hE

/-- The map `H^i(Rf_*(τ_{≤ a} E)) ⟶ H^i(Rf_* E)` is an isomorphism for `i ≤ a`. -/
theorem isIso_homologyFunctor_map_derivedPushforward_truncLEι (f : X ⟶ Y)
    (E : DerivedCategory (SheafOfModules.{u} (structureSheafRing X.toRingedSpace))) (a i : ℤ)
    (hi : i ≤ a) :
    IsIso ((DerivedCategory.homologyFunctor
      (SheafOfModules.{u} (structureSheafRing Y.toRingedSpace)) i).map
      ((derivedPushforward f.toLRSHom.toShHom).map
        ((DerivedCategory.TStructure.t.truncLEι a).app E))) := by
  have _ := SheafOfModules.isGrothendieckAbelianU.{u, u, u} (structureSheafRing X.toRingedSpace)
  let _ := Functor.IsRightDerivedFunctor.commShift (derivedPushforward f.toLRSHom.toShHom)
    (derivedPushforwardUnit f.toLRSHom.toShHom)
    (HomotopyCategory.quasiIso (SheafOfModules.{u} (structureSheafRing X.toRingedSpace))
      (ComplexShape.up ℤ)) ℤ
  have _ : (derivedPushforward f.toLRSHom.toShHom).IsTriangulated :=
    DCAG.Injectives.rightDerivedFunctor_isTriangulated
      (modulePushforward f.toLRSHom.toShHom) _ (derivedPushforwardUnit f.toLRSHom.toShHom)
  let T := (derivedPushforward f.toLRSHom.toShHom).mapTriangle.obj
    ((DerivedCategory.TStructure.t.triangleLEGE a (a + 1) rfl).obj E)
  have hT : T ∈ distTriang
      (DerivedCategory (SheafOfModules.{u} (structureSheafRing Y.toRingedSpace))) :=
    (derivedPushforward f.toLRSHom.toShHom).map_distinguished _
      (DerivedCategory.TStructure.t.triangleLEGE_distinguished a (a + 1) rfl E)
  have hg : T.obj₃.IsGE (a + 1) :=
    isGE_derivedPushforward_obj f ((DerivedCategory.TStructure.t.truncGE (a + 1)).obj E) (a + 1)
      inferInstance
  exact DerivedCategory.isIso_homologyMap_mor₁ T hT i
    (T.obj₃.isZero_of_isGE (a + 1) i (by lia)) (T.obj₃.isZero_of_isGE (a + 1) (i - 1) (by lia))

/-- Let `f` be an affine morphism and `M` a quasi-coherent module. Then `Rf_*(M[-n])` has
quasi-coherent cohomology. -/
theorem isQuasicoherent_homologyFunctor_derivedPushforward_singleFunctor_obj (f : X ⟶ Y)
    [IsAffineHom f] (M : SheafOfModules.{u} (structureSheafRing X.toRingedSpace))
    (hM : M.IsQuasicoherent) (n i : ℤ) :
    ((DerivedCategory.homologyFunctor
      (SheafOfModules.{u} (structureSheafRing Y.toRingedSpace)) i).obj
      ((derivedPushforward f.toLRSHom.toShHom).obj
        ((DerivedCategory.singleFunctor
          (SheafOfModules.{u} (structureSheafRing X.toRingedSpace)) n).obj
            M))).IsQuasicoherent := by
  have _ := SheafOfModules.isGrothendieckAbelianU.{u, u, u} (structureSheafRing X.toRingedSpace)
  let _ := Functor.IsRightDerivedFunctor.commShift (derivedPushforward f.toLRSHom.toShHom)
    (derivedPushforwardUnit f.toLRSHom.toShHom)
    (HomotopyCategory.quasiIso (SheafOfModules.{u} (structureSheafRing X.toRingedSpace))
      (ComplexShape.up ℤ)) ℤ
  exact DCAG.SmallDerivedCategory.prop_homologyFunctor_obj_singleFunctor_obj
    (modulePushforward f.toLRSHom.toShHom) (derivedPushforward f.toLRSHom.toShHom)
    (derivedPushforwardUnit f.toLRSHom.toShHom)
    (isIso_derivedPushforwardUnit_app_of_isKInjective f.toLRSHom.toShHom)
    (SheafOfModules.isQuasicoherent (structureSheafRing Y.toRingedSpace)) M
    (fun p ↦ @isQuasicoherent_rightDerivedPlus_pushforward_of_isAffineHom X Y f M ‹_› hM p) n i

/-- Let `f` be an affine morphism. If `E` has quasi-coherent cohomology, then so has `Rf_* E`. -/
theorem isQuasicoherent_homologyFunctor_derivedPushforward_of_isAffineHom (f : X ⟶ Y)
    [IsAffineHom f] (E : DerivedCategory (SheafOfModules.{u} (structureSheafRing X.toRingedSpace)))
    (hcoh : ∀ i : ℤ, ((DerivedCategory.homologyFunctor
      (SheafOfModules.{u} (structureSheafRing X.toRingedSpace)) i).obj E).IsQuasicoherent)
    (i : ℤ) :
    ((DerivedCategory.homologyFunctor
      (SheafOfModules.{u} (structureSheafRing Y.toRingedSpace)) i).obj
      ((derivedPushforward f.toLRSHom.toShHom).obj E)).IsQuasicoherent := by
  have hP := containsZero_isQuasicoherent X
  let PX := SheafOfModules.isQuasicoherent (structureSheafRing X.toRingedSpace)
  let PY := SheafOfModules.isQuasicoherent (structureSheafRing Y.toRingedSpace)
  let E₁ := (DerivedCategory.TStructure.t.truncGE i).obj E
  have hcoh₁ : ∀ j : ℤ, PX ((DerivedCategory.homologyFunctor
      (SheafOfModules.{u} (structureSheafRing X.toRingedSpace)) j).obj E₁) := fun j ↦
    @DCAG.SmallDerivedCategory.prop_homologyFunctor_truncGE_obj _ _ _ _ PX _ hP E hcoh i j
  let E₂ := (DerivedCategory.TStructure.t.truncLE i).obj E₁
  have hcoh₂ : ∀ j : ℤ, PX ((DerivedCategory.homologyFunctor
      (SheafOfModules.{u} (structureSheafRing X.toRingedSpace)) j).obj E₂) := fun j ↦
    @DCAG.SmallDerivedCategory.prop_homologyFunctor_truncLE_obj _ _ _ _ PX _ hP E₁ hcoh₁ i j
  have _ : E₂.IsGE i := inferInstanceAs
    (((DerivedCategory.TStructure.t.truncLE i).obj E₁).IsGE i)
  have _ : E₂.IsLE i := inferInstanceAs
    (((DerivedCategory.TStructure.t.truncLE i).obj E₁).IsLE i)
  obtain ⟨M, ⟨e⟩⟩ := E₂.exists_iso_singleFunctor_obj_of_isGE_of_isLE i
  have hM : M.IsQuasicoherent := PX.prop_of_iso
    ((DerivedCategory.homologyFunctor
        (SheafOfModules.{u} (structureSheafRing X.toRingedSpace)) i).mapIso e ≪≫
      (DerivedCategory.singleFunctorCompHomologyFunctorIso
        (SheafOfModules.{u} (structureSheafRing X.toRingedSpace)) i).app M) (hcoh₂ i)
  let H := DerivedCategory.homologyFunctor
    (SheafOfModules.{u} (structureSheafRing Y.toRingedSpace)) i
  let R := derivedPushforward f.toLRSHom.toShHom
  have hι := isIso_homologyFunctor_map_derivedPushforward_truncLEι f E₁ i i le_rfl
  have hπ := isIso_homologyFunctor_map_derivedPushforward_truncGEπ f E hcoh i i le_rfl
  refine PY.prop_of_iso (@asIso _ _ _ _ _ hπ).symm (PY.prop_of_iso (@asIso _ _ _ _ _ hι) ?_)
  exact PY.prop_of_iso (H.mapIso (R.mapIso e)).symm
    (isQuasicoherent_homologyFunctor_derivedPushforward_singleFunctor_obj f M hM i i)

end AlgebraicGeometry

end
