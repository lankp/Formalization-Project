/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/QuasiCoherent/Coherator/AffinePushforwardLeray.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names, docstrings and proofs.
-/
module

public import Preliminaries.CohomologyOfSheaves.CechAcyclicity.FlasqueModulesAreAcyclic
public import Preliminaries.CohomologyOfSheaves.CechAcyclicity.FlasquePushforwardVanishing
public import Preliminaries.CohomologyOfSheaves.HigherDirectImage.LocalizationComparison
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.AffinePushforwardQuasiCoherence
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.QcqsPushforwardBounds
public import Preliminaries.CohomologyOfSheaves.RelativeLeray.Basic
public import Preliminaries.DerivedCategories.AffineVanishingUnbounded
public import Preliminaries.DerivedCategories.DerivedAcyclic.BoundedBelowComparison
public import Preliminaries.DerivedCategories.DerivedCategory.TriangleMorphismHomology
public import Preliminaries.DerivedCategories.Embedding.StupidTrunc
public import SchemeTheory.CohomologyOfSchemes.Duality.DerivedPushforward.QuasicoherentWeakSerre

/-!
# The derived direct image of a complex of quasi-coherent modules along an affine morphism

## Main results

* `AlgebraicGeometry.rightAcyclic_modulePushforward_of_isQuasicoherent`: a quasi-coherent module is
  acyclic for the direct image along an affine morphism of schemes.
* `AlgebraicGeometry.isIso_derivedPushforwardUnit_app_of_isAffineHom`: if `f` is an affine morphism
  and `K` is a complex of quasi-coherent modules, then `f_* K ⟶ Rf_* K` is an isomorphism.

## References

* [Stacks Project, Tag 0G9N](https://stacks.math.columbia.edu/tag/0G9N)
* [Stacks Project, Tag 01XC](https://stacks.math.columbia.edu/tag/01XC)
* [Stacks Project, Tag 08D5](https://stacks.math.columbia.edu/tag/08D5)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open TopologicalSpace AlgebraicGeometry RingedSpaceModuleAdjunction
open DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces (derivedPushforward derivedPushforwardUnit)

universe u

namespace AlgebraicGeometry

attribute [local instance 2000] HasDerivedCategory.standard
attribute [local instance]
  DCAG.Cohomology.UnboundedHigherDirectImage.isGrothendieckAbelian_moduleSheaves

/-- If `f` is an affine morphism of schemes, then every quasi-coherent module is acyclic for `f_*`
([Stacks, Tag 01XC]). -/
theorem rightAcyclic_modulePushforward_of_isQuasicoherent {X Y : Scheme.{u}} (f : X ⟶ Y)
    [IsAffineHom f] (M : SheafOfModules.{u} (structureSheafRing X.toRingedSpace))
    (hM : M.IsQuasicoherent) :
    (modulePushforward f.toLRSHom.toShHom).rightAcyclic M := by
  refine ((Functor.rightAcyclic_iff_isIso_and_isZero_rightDerivedPlus
    (modulePushforward f.toLRSHom.toShHom) M).2
    inferInstance).2 fun i hi ↦ ?_
  exact @DCAG.Cohomology.Affine.isZero_rightDerived_pushforward_of_isAffineHom
    X Y f M ‹_› hM i hi

section StupidTrunc

variable {A : Type*} [Category* A] [Abelian A] (P : ObjectProperty A) (K : CochainComplex A ℤ)

/-- If the terms of `K` have a property that holds for zero objects, then so do those of `σ_{≤ a}K`.
-/
private lemma prop_stupidTruncLE_X [P.IsClosedUnderIsomorphisms] [P.ContainsZero]
    (hK : ∀ n : ℤ, P (K.X n)) (a i : ℤ) :
    P ((K.stupidTrunc (ComplexShape.embeddingUpIntLE a)).X i) := by
  by_cases hi : ∃ j : ℕ, (ComplexShape.embeddingUpIntLE a).f j = i
  · obtain ⟨j, hj⟩ := hi
    exact P.prop_of_iso (K.stupidTruncXIso (ComplexShape.embeddingUpIntLE a) hj).symm (hK i)
  · exact P.prop_of_isZero (K.isZero_stupidTrunc_X (ComplexShape.embeddingUpIntLE a) i
      (by simpa using hi))

/-- If the terms of `K` lie in a weak Serre class, then so does the cohomology of `K` in `D(A)`. -/
private lemma prop_homologyFunctor_Q_obj [HasDerivedCategory A] [P.IsWeakSerreClass]
    (hK : ∀ n : ℤ, P (K.X n)) (i : ℤ) :
    P ((DerivedCategory.homologyFunctor A i).obj (DerivedCategory.Q.obj K)) :=
  P.prop_of_iso ((DerivedCategory.homologyFunctorFactors A i).app K).symm
    (P.prop_of_isColimit_cokernelCofork
      (K.homologyIsCokernel ((ComplexShape.up ℤ).prev i) i rfl) (hK _)
      (P.prop_of_isLimit_kernelFork
        (K.cyclesIsKernel i ((ComplexShape.up ℤ).next i) rfl) (hK i) (hK _)))

/-- Let `RF : D(A) ⥤ D(B)` be an exact functor that maps `σ_{≤ c}K` to `D^{≤ c}`. Then
`H^q(RF(σ_{≥ c + 1}K)) ⟶ H^q(RF(K))` is an isomorphism for `c + 1 < q`. -/
private lemma isIso_homologyMap_map_ιStupidTrunc {B : Type*} [Category* B] [Abelian B]
    [HasDerivedCategory A] [HasDerivedCategory B] (RF : DerivedCategory A ⥤ DerivedCategory B)
    [RF.CommShift ℤ] [RF.IsTriangulated] (c q : ℤ) (hc : c + 1 < q)
    (hLE : (RF.obj (DerivedCategory.Q.obj
      (K.stupidTrunc (ComplexShape.embeddingUpIntLE c)))).IsLE c) :
    IsIso ((DerivedCategory.homologyFunctor B q).map ((DerivedCategory.Qh ⋙ RF).map
      ((HomotopyCategory.quotient A (ComplexShape.up ℤ)).map
        (K.ιStupidTrunc (ComplexShape.embeddingUpIntGE (c + 1)))))) := by
  let T := (DerivedCategory.Qh ⋙ RF).mapTriangle.obj (Functor.stupidTruncTriangleh K c)
  have hT : T.obj₃.IsLE c := DerivedCategory.TStructure.t.isLE_of_iso (RF.mapIso
    ((DerivedCategory.quotientCompQhIso A).app
      (K.stupidTrunc (ComplexShape.embeddingUpIntLE c)))).symm c
  exact DerivedCategory.isIso_homologyMap_mor₁ T ((DerivedCategory.Qh ⋙ RF).map_distinguished _
    (Functor.stupidTruncTriangleh_distinguished K c)) q
    (T.obj₃.isZero_of_isLE c q (by lia)) (T.obj₃.isZero_of_isLE c (q - 1) (by lia))

end StupidTrunc

/-- Let `f : X ⟶ Y` be an affine morphism of schemes and `K` a complex of quasi-coherent
`𝒪_X`-modules, not necessarily bounded. Then `f_* K ⟶ Rf_* K` is an isomorphism in `D(𝒪_Y)`. This is
[Stacks, Tag 0G9N] for an affine morphism. -/
theorem isIso_derivedPushforwardUnit_app_of_isAffineHom {X Y : Scheme.{u}} (f : X ⟶ Y)
    [IsAffineHom f] (K : CochainComplex (SheafOfModules.{u} (structureSheafRing X.toRingedSpace)) ℤ)
    (hqc : ∀ n : ℤ, (K.X n).IsQuasicoherent) :
    IsIso ((derivedPushforwardUnit f.toLRSHom.toShHom).app
      ((HomotopyCategory.quotient (SheafOfModules.{u} (structureSheafRing X.toRingedSpace))
        (ComplexShape.up ℤ)).obj K)) := by
  let g := f.toLRSHom.toShHom
  let P := SheafOfModules.isQuasicoherent (structureSheafRing X.toRingedSpace)
  have : P.IsWeakSerreClass :=
    DCAG.AlgebraicGeometry.QuasicoherentWeakSerre.isQuasicoherent_isWeakSerreClass X
  let _ := Functor.IsRightDerivedFunctor.commShift (derivedPushforward g)
    (derivedPushforwardUnit g) (HomotopyCategory.quasiIso _ (ComplexShape.up ℤ)) ℤ
  have : (derivedPushforward g).IsTriangulated :=
    DCAG.Injectives.rightDerivedFunctor_isTriangulated (modulePushforward g) _
      (derivedPushforwardUnit g)
  refine (DerivedCategory.isIso_iff _ _).2 fun q ↦ ?_
  refine (NatTrans.isIso_map_app_iff (derivedPushforwardUnit g)
    (DerivedCategory.homologyFunctor _ q) ((HomotopyCategory.quotient _ (ComplexShape.up ℤ)).map
      (K.ιStupidTrunc (ComplexShape.embeddingUpIntGE (q - 2 + 1))))
    (DCAG.DerivedAcyclic.isIso_homologyFunctor_map_termwise_stupidTrunc (modulePushforward g) K
      (q - 2 + 1) q (by lia))
    (isIso_homologyMap_map_ιStupidTrunc K (derivedPushforward g) (q - 2) q (by lia)
      (isLE_derivedPushforward_obj_of_isAffineHom f _
        (prop_homologyFunctor_Q_obj P _ (prop_stupidTruncLE_X P K hqc (q - 2))) (q - 2)
        (DCAG.DerivedAcyclic.isLE_stupidTruncLE K (q - 2))))).1 ?_
  have := DCAG.DerivedAcyclic.isIso_app_of_plus_of_rightAcyclic (modulePushforward g)
    (derivedPushforward g) (derivedPushforwardUnit g) _
    (DCAG.DerivedAcyclic.plus_stupidTruncGE K (q - 2 + 1))
    (DCAG.DerivedAcyclic.rightAcyclic_stupidTruncGE (modulePushforward g) K
      (fun n ↦ rightAcyclic_modulePushforward_of_isQuasicoherent f _ (hqc n)) (q - 2 + 1))
  infer_instance

end AlgebraicGeometry

end
