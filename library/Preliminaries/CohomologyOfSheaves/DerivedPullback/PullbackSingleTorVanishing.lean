/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Topology/Sheaves/Cohomology/DerivedPullback/PullbackSingleTorVanishing.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Mathlib.Algebra.Category.ModuleCat.EnoughInjectives
public import Mathlib.Algebra.Homology.DerivedCategory.RightDerivedFunctorPlus
public import Mathlib.Algebra.Homology.ShortComplex.Linear
public import Mathlib.CategoryTheory.Linear.FunctorCategory
public import Preliminaries.CohomologyOfSheaves.DerivedPullback.Unconditional
public import Preliminaries.DerivedCategories.DerivedCategory.DerivedLimits
public import Preliminaries.DerivedCategories.DistinguishedOfIso
public import Preliminaries.DerivedCategories.MapTotalComplex
public import Preliminaries.MoreOnAlgebra.HomComplex.DerivedAdjunction
public import Preliminaries.MoreOnAlgebra.Tor.DerivedTensorUniverse
public import Preliminaries.MoreOnAlgebra.Tor.ExtendScalarsSingleTor

/-!
# The derived pullback of a module with vanishing Tor

Let `f : X ⟶ Y` be a morphism of ringed spaces and `M` a sheaf of `O_Y`-modules. Suppose that
`Tor_n(O_{X,x}, M_{f(x)}) = 0` over `O_{Y,f(x)}` for each point `x` of `X` and each `n > 0`. Then
the derived pullback of `M` is `f^* M`.

## Main definitions

* `DCAG.Cohomology.PullbackSingleTor.StalkTorVanishing`: the condition on the stalks.

## Main results

* `DCAG.Cohomology.PullbackSingleTor.quasiIso_modulePullback_map_of_stalkTorVanishing`: the pullback
  of a K-flat resolution of `M` is a quasi-isomorphism.
* `isIso_derivedPullbackComparison_app_single_of_stalkTorVanishing`:
  the comparison `Lf^* M ⟶ f^* M` is an isomorphism.

## References

* [Stacks Project, Tag 06YB](https://stacks.math.columbia.edu/tag/06YB)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace
open AlgebraicGeometry RingedSpaceModuleAdjunction
open AlgebraicGeometry.SheafOfModules

universe u w₁ w₂

namespace DCAG.Cohomology.PullbackSingleTor

variable {X Y : AlgebraicGeometry.RingedSpace.{u, u}} (f : X ⟶ Y)

/-- The condition that `Tor_n(O_{X,x}, M_{f(x)}) = 0` over `O_{Y,f(x)}` for each point `x` of `X`
and each `n > 0`. -/
def StalkTorVanishing (ℳ : SheafOfModules.{u} (structureSheafRing Y)) : Prop :=
  ∀ (x : X.carrier) (n : ℕ), 0 < n →
    letI := DCAG.RingedSpace.structureStalkCommRing Y (f.hom.base x)
    letI := DCAG.RingedSpace.structureStalkCommRing X x
    IsZero (((Tor (ModuleCat.{u} (TopCat.Presheaf.stalk (C := RingCat.{u}) (X := Y.carrier)
        (structureSheafRing Y).obj (f.hom.base x))) n).obj
      (CochainComplex.DerivedExtensionScalars.baseModule
        (DCAG.RingedSpace.stalkRingMap f x).hom)).obj
      ((stalkFunctor (structureSheafRing Y) (f.hom.base x)).obj ℳ))

/-- If the positive Tor modules of the stalks vanish, then the pullback of a quasi-isomorphism from
a K-flat complex to `M` is a quasi-isomorphism. -/
theorem quasiIso_modulePullback_map_of_stalkTorVanishing
    {ℳ : SheafOfModules.{u} (structureSheafRing Y)} (hTor : StalkTorVanishing f ℳ)
    {P : CochainComplex (SheafOfModules.{u} (structureSheafRing Y)) ℤ}
    (hP : DCAG.Cohomology.KFlatDerivedPullback.KFlatComplex Y P)
    (π : P ⟶ (HomologicalComplex.single (SheafOfModules.{u} (structureSheafRing Y))
      (ComplexShape.up ℤ) 0).obj ℳ) [QuasiIso π] :
    QuasiIso (((modulePullback f).mapHomologicalComplex (ComplexShape.up ℤ)).map π) := by
  refine AlgebraicGeometry.SheafOfModules.quasiIso_of_forall_stalk_quasiIso _ _ fun x ↦ ?_
  let := DCAG.RingedSpace.structureStalkCommRing Y (f.hom.base x)
  let := DCAG.RingedSpace.structureStalkCommRing X x
  set φ := (DCAG.RingedSpace.stalkRingMap f x).hom
  set Sf := (stalkFunctor (structureSheafRing Y) (f.hom.base x)).mapHomologicalComplex
    (ComplexShape.up ℤ)
  let e := (HomologicalComplex.singleMapHomologicalComplex
    (stalkFunctor (structureSheafRing Y) (f.hom.base x)) (ComplexShape.up ℤ) 0).app ℳ
  have : QuasiIso (Sf.map π) := HomologicalComplex.quasiIso_map_of_preservesHomology _ _
  have : QuasiIso e.hom := quasiIso_of_isIso e.hom
  have hkf : CochainComplex.KFlat.{u, u} (Sf.obj P) :=
    (DCAG.SheafOfModules.KFlatStalkCriterion.kFlat_iff_stalkwise Y.sheaf P).1 hP (f.hom.base x)
  have key : QuasiIso ((CochainComplex.extendScalarsLarge.{u, u, u} φ).map (Sf.map π ≫ e.hom)) :=
    CochainComplex.DerivedExtensionScalars.quasiIso_extendScalars_map_single_of_isZero_tor
      φ _ (fun n hn ↦ hTor x n hn) hkf (Sf.map π ≫ e.hom)
  have key' : QuasiIso ((CochainComplex.extendScalarsLarge.{u, u, u} φ).map (Sf.map π)) := by
    rw [Functor.map_comp] at key
    have : QuasiIso ((CochainComplex.extendScalarsLarge.{u, u, u} φ).map e.hom) :=
      quasiIso_of_isIso _
    exact (quasiIso_iff_comp_right _ _).1 key
  refine (quasiIso_iff_of_arrow_mk_iso _ _ (Arrow.isoMk
    ((DCAG.RingedSpace.stalkModulePullbackComplexIso f x (ComplexShape.up ℤ)).app P)
    ((DCAG.RingedSpace.stalkModulePullbackComplexIso f x (ComplexShape.up ℤ)).app _)
    ((DCAG.RingedSpace.stalkModulePullbackComplexIso f x
      (ComplexShape.up ℤ)).hom.naturality π).symm)).2 key'

/-- A quasi-isomorphism of complexes becomes invertible in the derived category after passing
to the homotopy category. -/
private theorem isIso_Qh_map_quotient_map_of_quasiIso {C : Type*} [Category C] [Abelian C]
    [HasDerivedCategory C] {K L : CochainComplex C ℤ} (p : K ⟶ L) [QuasiIso p] :
    IsIso (DerivedCategory.Qh.map ((HomotopyCategory.quotient C (ComplexShape.up ℤ)).map p)) :=
  Localization.inverts DerivedCategory.Qh (HomotopyCategory.quasiIso C (ComplexShape.up ℤ)) _
    ((HomotopyCategory.quotient_map_mem_quasiIso_iff p).2
      ((HomologicalComplex.mem_quasiIso_iff p).2 ‹_›))

/-- If the positive Tor modules of the stalks vanish, then the comparison `Lf^* M ⟶ f^* M` is an
isomorphism for the module `M` placed in degree zero. -/
theorem isIso_derivedPullbackComparison_app_single_of_stalkTorVanishing
    [HasDerivedCategory.{w₁} (SheafOfModules.{u} (structureSheafRing X))]
    [HasDerivedCategory.{w₂} (SheafOfModules.{u} (structureSheafRing Y))]
    {ℳ : SheafOfModules.{u} (structureSheafRing Y)} (hTor : StalkTorVanishing f ℳ) :
    IsIso ((DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces.derivedPullbackComparison f).app
      ((HomotopyCategory.quotient (SheafOfModules.{u} (structureSheafRing Y))
        (ComplexShape.up ℤ)).obj
        ((HomologicalComplex.single (SheafOfModules.{u} (structureSheafRing Y))
          (ComplexShape.up ℤ) 0).obj ℳ))) := by
  obtain ⟨P, p, hP, -, hp, -⟩ := DCAG.Cohomology.KFlatDerivedPullback.exists_kFlatResolution Y
    ((HomologicalComplex.single (SheafOfModules.{u} (structureSheafRing Y))
      (ComplexShape.up ℤ) 0).obj ℳ)
  set s := (HomotopyCategory.quotient (SheafOfModules.{u} (structureSheafRing Y))
    (ComplexShape.up ℤ)).map p
  have h1 : IsIso (DerivedCategory.Qh.map s) := isIso_Qh_map_quotient_map_of_quasiIso p
  have h1' : IsIso ((DerivedCategory.Qh ⋙
      DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces.derivedPullback f).map s) :=
    inferInstanceAs (IsIso ((DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces.derivedPullback
      f).map (DerivedCategory.Qh.map s)))
  have h2 :=
    DCAG.Cohomology.KFlatDerivedPullback.isIso_derivedPullbackComparison_app_of_kFlat f P hP
  have h3 : IsIso ((DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces.pullbackOnHomotopy f).map
      s) := by
    have := quasiIso_modulePullback_map_of_stalkTorVanishing f hTor hP p
    exact isIso_Qh_map_quotient_map_of_quasiIso
      (((modulePullback f).mapHomologicalComplex (ComplexShape.up ℤ)).map p)
  have h4 : IsIso ((DerivedCategory.Qh ⋙
        DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces.derivedPullback f).map s ≫
      (DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces.derivedPullbackComparison f).app
        ((HomotopyCategory.quotient (SheafOfModules.{u} (structureSheafRing Y))
          (ComplexShape.up ℤ)).obj
          ((HomologicalComplex.single (SheafOfModules.{u} (structureSheafRing Y))
            (ComplexShape.up ℤ) 0).obj ℳ))) := by
    rw [(DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces.derivedPullbackComparison
      f).naturality s]
    infer_instance
  exact IsIso.of_isIso_comp_left ((DerivedCategory.Qh ⋙
    DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces.derivedPullback f).map s) _

end DCAG.Cohomology.PullbackSingleTor

end
