/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/QuasicoherentDerivedPushforwardAffine.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names, docstrings and proofs.
-/
module

public import SchemeTheory.MorphismsOfSchemes.ClosedImmersionFinitePresentation.Basic
public import SchemeTheory.Divisors.NormInvertible.TensorGenerator
public import SchemeTheory.Divisors.NormInvertible.PullbackGenerator
public import SchemeTheory.Divisors.NormInvertible.Cocycle
public import SchemeTheory.Divisors.FiniteTrivialize.TargetCover
public import Preliminaries.SheavesOfModules.PicardGroup.Scheme
public import Preliminaries.SheavesOfModules.PicardGroup.Descent
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.AffineDirectImageQuasicoherent
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.AffineHigherPushforwardVanishing
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.AffineBaseChangeChart
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.AffineChartDerivedSections
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ModulePushforwardChartComparison

/-!
# The derived direct image along an affine morphism on `D_QCoh`

Let `g : W ⟶ Y` be an affine morphism of algebraic spaces over `S`, and `Rg_*` a right derived
functor of the direct image on the unbounded derived categories.

## Main results

* `exactAt_modulePushforward_of_isAffineHom`: the direct image of a K-injective complex with
  quasi-coherent cohomology in degrees `≤ c` is exact above `c`.
* `isLE_rightDerived_modulePushforward_of_isAffineHom`: if `E` in `D_QCoh(𝒪_W)` lies in degrees `≤
  c`, then so does `Rg_*E`.
* `isQuasicoherentOnSite_homology_rightDerived_modulePushforward_of_isAffineHom`: `Rg_*` carries
  `D_QCoh(𝒪_W)` into `D_QCoh(𝒪_Y)`.

## References

* [Stacks Project](https://stacks.math.columbia.edu), Tags 073H, 08F7
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite

attribute [local instance 5000] SheafOfModules.instAbelian

universe u

namespace AlgebraicGeometry.Space

attribute [local instance] HasDerivedCategory.standard

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

attribute [local instance] hasProductsOfShape_nat_modules_ringUniverse
  enoughInjectives_modules_ringUniverse isGrothendieckAbelian_modules_ringUniverse

variable {W Y : AlgebraicSpaces B S hS}

/-- The direct image along an affine morphism of a K-injective complex with quasi-coherent
cohomology that vanishes above `c` is exact above `c`. -/
theorem exactAt_modulePushforward_of_isAffineHom (g : W ⟶ Y) (hg : IsAffineHom B S hS g.hom)
    (I : CochainComplex (Modules.{u, u} B S hS W.1 W.2) ℤ) (hI : I.IsKInjective)
    (hqc : ∀ q : ℤ, (I.homology q).IsQuasicoherentOnSite)
    (c : ℤ) (hc : ∀ q : ℤ, c < q → IsZero (I.homology q)) (j : ℤ) (hj : c < j) :
    (((modulePushforward B S hS g).mapHomologicalComplex (ComplexShape.up ℤ)).obj I).ExactAt j := by
  have hrep := relativelyRepresentable_of_isAffineHom B S hS g hg
  have := Functor.preservesZeroMorphisms_of_iso (modulePushforwardChartIso B S hS g hrep)
  refine HomologicalComplex.ExactAt.of_iso ?_
    ((NatIso.mapHomologicalComplex (modulePushforwardChartIso B S hS g hrep)
      (ComplexShape.up ℤ)).app I).symm
  refine exactAt_of_forall_isAffineChart B S hS Y.1 Y.2 _ j fun V hV ↦ ?_
  have hV' := isAffine_smallBaseChange_obj B S hS g hrep hg V hV
  have h := exactAt_sections_of_isKInjective_of_isAffineChart B S hS W.1 W.2
    ((smallBaseChange B S hS g hrep).obj V) hV' I hI hqc c hc j hj
  rw [HomologicalComplex.exactAt_iff' _ (j - 1) j (j + 1) (by simp) (by simp),
    ShortComplex.ab_exact_iff] at h ⊢
  exact h

/-- Every object of `D(𝒪_W)` is isomorphic to a K-injective complex. -/
theorem exists_isKInjective_iso_modules (E : DerivedCategory (Modules.{u, u} B S hS W.1 W.2)) :
    ∃ (I : CochainComplex (Modules.{u, u} B S hS W.1 W.2) ℤ), I.IsKInjective ∧
      Nonempty (E ≅ DerivedCategory.Q.obj I) := by
  obtain ⟨I, φ, hI, hφ⟩ := exists_quasiIso_isKInjective_modules B S hS W.1 W.2
    (DerivedCategory.Q.objPreimage E)
  exact ⟨I, hI, ⟨(DerivedCategory.Q.objObjPreimageIso E).symm ≪≫
    asIso (DerivedCategory.Q.map φ)⟩⟩

/-- A quasi-coherent module, as a complex in one degree, has quasi-coherent cohomology. -/
private theorem isQuasicoherentOnSite_homology_singleFunctor_obj (M : Modules.{u, u} B S hS W.1 W.2)
    (hM : M.IsQuasicoherentOnSite) (q : ℤ) :
    ((DerivedCategory.homologyFunctor _ q).obj
      ((DerivedCategory.singleFunctor (Modules.{u, u} B S hS W.1 W.2) 0).obj
        M)).IsQuasicoherentOnSite := by
  let PW := SheafOfModules.isQuasicoherentOnSite.{u + 1, u, u, u}
    ((DCAG.SheafOfModules.Tensor.ringSheaf (smallEtaleRingedSite B S hS W.1 W.2).O))
  rcases lt_trichotomy q 0 with hq | rfl | hq
  · exact PW.prop_of_isZero (DerivedCategory.isZero_of_isGE _ 0 q hq)
  · exact PW.prop_of_iso ((DerivedCategory.singleFunctorCompHomologyFunctorIso _ 0).app M).symm hM
  · exact PW.prop_of_isZero (DerivedCategory.isZero_of_isLE _ 0 q hq)

section RightDerived

variable (g : W ⟶ Y)
  (RF : DerivedCategory (Modules.{u, u} B S hS W.1 W.2) ⥤
    DerivedCategory (Modules.{u, u} B S hS Y.1 Y.2))
  (α : (modulePushforward B S hS g).mapHomotopyCategory (ComplexShape.up ℤ) ⋙
    DerivedCategory.Qh ⟶ DerivedCategory.Qh ⋙ RF)
  [RF.IsRightDerivedFunctor α
    (HomotopyCategory.quasiIso (Modules.{u, u} B S hS W.1 W.2) (ComplexShape.up ℤ))]

include α in
/-- A right derived functor `RF` of the direct image is computed by K-injective complexes `I`:
`RF(I) ≅ g_* I`. -/
theorem nonempty_rightDerived_obj_iso_of_isKInjective
    (I : CochainComplex (Modules.{u, u} B S hS W.1 W.2) ℤ) (hI : I.IsKInjective) :
    Nonempty (RF.obj (DerivedCategory.Q.obj I) ≅
      DerivedCategory.Q.obj (((modulePushforward B S hS g).mapHomologicalComplex
        (ComplexShape.up ℤ)).obj I)) := by
  have h := isIso_app_of_isKInjective_modulePushforward B S hS g DerivedCategory.Qh RF α I hI
  exact ⟨RF.mapIso ((DerivedCategory.quotientCompQhIso _).app I).symm ≪≫
    (@asIso _ _ _ _ (α.app ((HomotopyCategory.quotient _ _).obj I)) h).symm ≪≫
    (DerivedCategory.quotientCompQhIso _).app _⟩

include α in
/-- If `E` has quasi-coherent cohomology and lies in degrees `≤ c`, then `Rg_*E` lies in degrees `≤
c`, for an affine `g`. -/
theorem isLE_rightDerived_modulePushforward_of_isAffineHom (hg : IsAffineHom B S hS g.hom)
    (E : DerivedCategory (Modules.{u, u} B S hS W.1 W.2))
    (hqc : ∀ q : ℤ, ((DerivedCategory.homologyFunctor
      (Modules.{u, u} B S hS W.1 W.2) q).obj E).IsQuasicoherentOnSite)
    (c : ℤ) (hE : E.IsLE c) : (RF.obj E).IsLE c := by
  obtain ⟨I, hI, ⟨e⟩⟩ := exists_isKInjective_iso_modules B S hS E
  obtain ⟨e'⟩ := nonempty_rightDerived_obj_iso_of_isKInjective B S hS g RF α I hI
  have hIc : (DerivedCategory.Q.obj I).IsLE c := DerivedCategory.TStructure.t.isLE_of_iso e c
  rw [DerivedCategory.isLE_Q_obj_iff, CochainComplex.isLE_iff] at hIc
  have hEI : ∀ q : ℤ, (I.homology q).IsQuasicoherentOnSite := fun q ↦
    SheafOfModules.IsQuasicoherentOnSite.of_iso
      ((DerivedCategory.homologyFunctor _ q).mapIso e ≪≫
        (DerivedCategory.homologyFunctorFactors _ q).app I) (hqc q)
  have hpush : CochainComplex.IsLE (((modulePushforward B S hS g).mapHomologicalComplex
      (ComplexShape.up ℤ)).obj I) c := by
    rw [CochainComplex.isLE_iff]
    exact fun j hj ↦ exactAt_modulePushforward_of_isAffineHom B S hS g hg I hI hEI c
      (fun q hq ↦ (hIc q hq).isZero_homology) j hj
  exact DerivedCategory.TStructure.t.isLE_of_iso (RF.mapIso e ≪≫ e').symm c

include α in
/-- For an affine `g` and `E` with quasi-coherent cohomology, the truncation `E ⟶ τ_{≥ i} E` induces
an isomorphism on the cohomology of `Rg_*` in degree `i`. -/
private theorem isIso_homologyFunctor_map_truncGEπ [RF.CommShift ℤ] [RF.IsTriangulated]
    (hg : IsAffineHom B S hS g.hom)
    (E : DerivedCategory (Modules.{u, u} B S hS W.1 W.2))
    (hqc : ∀ q : ℤ, ((DerivedCategory.homologyFunctor
      (Modules.{u, u} B S hS W.1 W.2) q).obj E).IsQuasicoherentOnSite)
    (i : ℤ) :
    IsIso ((DerivedCategory.homologyFunctor _ i).map
      (RF.map ((DerivedCategory.TStructure.t.truncGEπ i).app E))) := by
  let T := RF.mapTriangle.obj ((DerivedCategory.TStructure.t.triangleLEGE
    (i - 1) i (by lia)).obj E)
  have hT : T ∈ distTriang _ := RF.map_distinguished _
    (DerivedCategory.TStructure.t.triangleLEGE_distinguished (i - 1) i (by lia) E)
  have hl : T.obj₁.IsLE (i - 1) :=
    isLE_rightDerived_modulePushforward_of_isAffineHom B S hS g RF α hg _
      (fun q ↦ DCAG.SmallDerivedCategory.prop_homologyFunctor_truncLE_obj
        (SheafOfModules.isQuasicoherentOnSite.{u + 1, u, u, u} _) E hqc (i - 1) q) (i - 1)
      inferInstance
  have : Mono ((DerivedCategory.homologyFunctor _ i).map T.mor₂) :=
    (DerivedCategory.HomologySequence.mono_homologyMap_mor₂_iff T hT i).2
      ((T.obj₁.isZero_of_isLE (i - 1) i (by lia)).eq_of_src _ _)
  have : Epi ((DerivedCategory.homologyFunctor _ i).map T.mor₂) :=
    (DerivedCategory.HomologySequence.epi_homologyMap_mor₂_iff T hT i (i + 1) rfl).2
      ((T.obj₁.isZero_of_isLE (i - 1) (i + 1) (by lia)).eq_of_tgt _ _)
  exact isIso_of_mono_of_epi ((DerivedCategory.homologyFunctor _ i).map T.mor₂)

include α in
/-- The truncation `τ_{≤ i} E ⟶ E` induces an isomorphism on the cohomology of `Rg_*` in degree `i`.
-/
private theorem isIso_homologyFunctor_map_truncLEι [RF.CommShift ℤ] [RF.IsTriangulated]
    (E : DerivedCategory (Modules.{u, u} B S hS W.1 W.2)) (i : ℤ) :
    IsIso ((DerivedCategory.homologyFunctor _ i).map
      (RF.map ((DerivedCategory.TStructure.t.truncLEι i).app E))) := by
  let T := RF.mapTriangle.obj ((DerivedCategory.TStructure.t.triangleLEGE i (i + 1) rfl).obj E)
  have hT : T ∈ distTriang _ := RF.map_distinguished _
    (DerivedCategory.TStructure.t.triangleLEGE_distinguished i (i + 1) rfl E)
  have hg' : T.obj₃.IsGE (i + 1) :=
    DCAG.SmallDerivedCategory.isGE_obj_of_isGE (modulePushforward B S hS g) RF α
      (isIso_app_of_isKInjective_modulePushforward B S hS g DerivedCategory.Qh RF α)
      ((DerivedCategory.TStructure.t.truncGE (i + 1)).obj E) (i + 1) inferInstance
  have : Epi ((DerivedCategory.homologyFunctor _ i).map T.mor₁) :=
    (DerivedCategory.HomologySequence.epi_homologyMap_mor₁_iff T hT i).2
      ((T.obj₃.isZero_of_isGE (i + 1) i (by lia)).eq_of_tgt _ _)
  have : Mono ((DerivedCategory.homologyFunctor _ i).map T.mor₁) :=
    (DerivedCategory.HomologySequence.mono_homologyMap_mor₁_iff T hT (i - 1) i (by lia)).2
      ((T.obj₃.isZero_of_isGE (i + 1) (i - 1) (by lia)).eq_of_src _ _)
  exact isIso_of_mono_of_epi ((DerivedCategory.homologyFunctor _ i).map T.mor₁)

include α in
/-- For an affine `g` and a quasi-coherent module `M`, in any degree, `Rg_*M` has quasi-coherent
cohomology. -/
private theorem isQuasicoherentOnSite_homology_rightDerived_singleFunctor_obj [RF.CommShift ℤ]
    (hg : IsAffineHom B S hS g.hom) (M : Modules.{u, u} B S hS W.1 W.2)
    (hM : M.IsQuasicoherentOnSite) (n j : ℤ) :
    ((DerivedCategory.homologyFunctor (Modules.{u, u} B S hS Y.1 Y.2) j).obj
      (RF.obj ((DerivedCategory.singleFunctor _ n).obj M))).IsQuasicoherentOnSite := by
  let PY := SheafOfModules.isQuasicoherentOnSite.{u + 1, u, u, u}
    ((DCAG.SheafOfModules.Tensor.ringSheaf (smallEtaleRingedSite B S hS Y.1 Y.2).O))
  have hcomp := isIso_app_of_isKInjective_modulePushforward B S hS g DerivedCategory.Qh RF α
  refine DCAG.SmallDerivedCategory.prop_homologyFunctor_obj_singleFunctor_obj
    (modulePushforward B S hS g) RF α hcomp PY M (fun p ↦ ?_) n j
  obtain ⟨e⟩ := CategoryTheory.Functor.nonempty_obj_iso_rightDerivedFunctorPlus
    (modulePushforward B S hS g) RF α hcomp
    ((DerivedCategory.Plus.singleFunctor _ 0).obj M) 0
    (inferInstanceAs (((DerivedCategory.singleFunctor _ 0).obj M).IsGE 0))
  have a : ((modulePushforward B S hS g).rightDerivedPlus p).obj M ≅
      (DerivedCategory.homologyFunctor _ p).obj
        (RF.obj ((DerivedCategory.singleFunctor _ 0).obj M)) :=
    ((DerivedCategory.homologyFunctor _ p).mapIso e).symm
  rcases lt_trichotomy p 0 with hp | rfl | hp
  · have := DCAG.SmallDerivedCategory.isGE_obj_of_isGE (modulePushforward B S hS g) RF α hcomp
      ((DerivedCategory.singleFunctor _ 0).obj M) 0 inferInstance
    exact PY.prop_of_isZero (.of_iso ((RF.obj _).isZero_of_isGE 0 p hp) a)
  · exact PY.prop_of_iso
      (DCAG.RightDerivedPlus.rightDerivedPlusZeroObjIso (modulePushforward B S hS g) M).symm
      (isQuasicoherentOnSite_modulePushforward_of_isAffineHom B S hS g hg M hM)
  · have := isLE_rightDerived_modulePushforward_of_isAffineHom B S hS g RF α hg _
      (isQuasicoherentOnSite_homology_singleFunctor_obj B S hS M hM) 0 inferInstance
    exact PY.prop_of_isZero (.of_iso ((RF.obj _).isZero_of_isLE 0 p hp) a)

include α in
/-- If `E` has quasi-coherent cohomology, then so has `Rg_*E`, for an affine `g`. -/
theorem isQuasicoherentOnSite_homology_rightDerived_modulePushforward_of_isAffineHom
    (hg : IsAffineHom B S hS g.hom)
    (E : DerivedCategory (Modules.{u, u} B S hS W.1 W.2))
    (hqc : ∀ q : ℤ, ((DerivedCategory.homologyFunctor
      (Modules.{u, u} B S hS W.1 W.2) q).obj E).IsQuasicoherentOnSite)
    (i : ℤ) :
    ((DerivedCategory.homologyFunctor (Modules.{u, u} B S hS Y.1 Y.2) i).obj
      (RF.obj E)).IsQuasicoherentOnSite := by
  let PW := SheafOfModules.isQuasicoherentOnSite.{u + 1, u, u, u}
    ((DCAG.SheafOfModules.Tensor.ringSheaf (smallEtaleRingedSite B S hS W.1 W.2).O))
  let PY := SheafOfModules.isQuasicoherentOnSite.{u + 1, u, u, u}
    ((DCAG.SheafOfModules.Tensor.ringSheaf (smallEtaleRingedSite B S hS Y.1 Y.2).O))
  let _ := Functor.IsRightDerivedFunctor.commShift RF α
    (HomotopyCategory.quasiIso (Modules.{u, u} B S hS W.1 W.2) (ComplexShape.up ℤ)) ℤ
  have : RF.IsTriangulated :=
    DCAG.Injectives.rightDerivedFunctor_isTriangulated
      (modulePushforward B S hS g) RF α
  let E₁ := (DerivedCategory.TStructure.t.truncGE i).obj E
  let E₂ := (DerivedCategory.TStructure.t.truncLE i).obj E₁
  have _ := isIso_homologyFunctor_map_truncGEπ B S hS g RF α hg E hqc i
  have _ := isIso_homologyFunctor_map_truncLEι B S hS g RF α E₁ i
  have hqc₂ : PW ((DerivedCategory.homologyFunctor _ i).obj E₂) :=
    DCAG.SmallDerivedCategory.prop_homologyFunctor_truncLE_obj PW E₁
      (DCAG.SmallDerivedCategory.prop_homologyFunctor_truncGE_obj PW E hqc i) i i
  obtain ⟨M, ⟨e⟩⟩ := E₂.exists_iso_singleFunctor_obj_of_isGE_of_isLE i
  have hM : M.IsQuasicoherentOnSite := PW.prop_of_iso
    ((DerivedCategory.homologyFunctor _ i).mapIso e ≪≫
      (DerivedCategory.singleFunctorCompHomologyFunctorIso _ i).app M) hqc₂
  refine PY.prop_of_iso ((DerivedCategory.homologyFunctor _ i).mapIso (RF.mapIso e.symm) ≪≫
    asIso ((DerivedCategory.homologyFunctor _ i).map
      (RF.map ((DerivedCategory.TStructure.t.truncLEι i).app E₁))) ≪≫
    (asIso ((DerivedCategory.homologyFunctor _ i).map
      (RF.map ((DerivedCategory.TStructure.t.truncGEπ i).app E)))).symm) ?_
  exact isQuasicoherentOnSite_homology_rightDerived_singleFunctor_obj B S hS g RF α hg M hM i i

end RightDerived

end AlgebraicGeometry.Space

end
