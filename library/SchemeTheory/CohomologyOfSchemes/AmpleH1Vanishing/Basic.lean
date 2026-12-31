/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/AmpleH1Vanishing/Basic.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Preliminaries.MoreOnAlgebra.Homology.PseudoCoherent
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.TensorPowerCoherence
public import Preliminaries.SheavesOfModules.ClosedImmersion.Defs
public import Preliminaries.SheavesOfModules.Divisors.TensorPower
public import Preliminaries.SheavesOfModules.PullbackTensorIso.Invertible
public import Preliminaries.Topology.Dimension.CatenaryOfDimensionFunction
public import SchemeTheory.CohomologyOfSchemes.AmpleH1Vanishing.SectionsEpi
public import SchemeTheory.CohomologyOfSchemes.ProjectionFormula.Basic
public import SchemeTheory.Descent.FpqcQuasiFinite
public import SchemeTheory.Descent.SchemeProperty.FpqcLocal
public import SchemeTheory.Descent.SurjectiveEtaleDescent
public import SchemeTheory.EtaleCohomology.Topologies.SmallEtaleGlobalFunctions
public import SchemeTheory.MorphismsOfSchemes.Descent.Germs.EtaleQuasiFinite
public import SchemeTheory.Schemes.ModuleGlobalSections
public import SchemeTheory.TopologiesOnSchemes.ChangeOfSites.ChosenEtaleSite
public import SchemeTheory.TopologiesOnSchemes.Spaces.Presentation.BigFppfSite

/-!
# Extension of sections from a closed subscheme

Let `i : Z ⟶ X` be a closed immersion with ideal `ℐ` and `𝓛` an invertible `𝒪_X`-module.  If
`H¹(X, ℐ ⊗ 𝓛) = 0`, then `Γ(X, 𝓛) ⟶ Γ(Z, i^* 𝓛)` is surjective.

The sequence `0 ⟶ ℐ ⊗ 𝓛 ⟶ 𝓛 ⟶ i_* 𝒪_Z ⊗ 𝓛 ⟶ 0` is exact, and `i_* 𝒪_Z ⊗ 𝓛 ≅ i_* i^* 𝓛` by the
projection formula.

## Main results

* `DCAG.Cohomology.AmpleH1.shortExact_map_tensorLeft`: the tensor product with an invertible module
  is exact.
* `DCAG.Cohomology.AmpleH1.shortExact_idealSheaf`: the sequence `0 ⟶ ℐ ⟶ 𝒪_X ⟶ i_* 𝒪_Z ⟶ 0`.
* `DCAG.Cohomology.AmpleH1.epi_globalSections_map_unit_app`: sections of `i^* 𝓛` extend.

## References

* [Stacks Project](https://stacks.math.columbia.edu), Tags 01CD, 01CU, 0B5P
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

universe u

namespace DCAG.Cohomology.AmpleH1

attribute [local instance] HasDerivedCategory.standard

/-- The symmetry `L ⊗ - ≅ - ⊗ L` of the tensor product of modules on a scheme. -/
noncomputable def tensorLeftIsoRight (X : Scheme.{u})
    (L : _root_.SheafOfModules.{u} ((DCAG.SheafOfModules.Tensor.ringSheaf X.sheaf))) :
    ((DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u} X.sheaf).obj (L)) ≅
      ((DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u} X.sheaf).flip.obj (L)) :=
  SheafOfModules.TensorPower.tensorLeftIsoTensorRight X.presheaf
    (structureSheafRing X.toRingedSpace).property L

/-- The tensor product with an invertible module is an equivalence. -/
instance tensorLeft_isEquivalence (X : Scheme.{u})
    (L : _root_.SheafOfModules.{u} ((DCAG.SheafOfModules.Tensor.ringSheaf X.sheaf)))
    [DCAG.SheafOfModules.IsInvertible X.presheaf
      (structureSheafRing X.toRingedSpace).property L] :
    (((DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u} X.sheaf).obj (L))).IsEquivalence :=
  DCAG.SheafOfModules.tensorLeftFunctor_isEquivalence X.presheaf
    (structureSheafRing X.toRingedSpace).property L

/-- The tensor product with an invertible module preserves zero morphisms. -/
instance tensorLeft_preservesZeroMorphisms (X : Scheme.{u})
    (L : _root_.SheafOfModules.{u} ((DCAG.SheafOfModules.Tensor.ringSheaf X.sheaf)))
    [DCAG.SheafOfModules.IsInvertible X.presheaf
      (structureSheafRing X.toRingedSpace).property L] :
    (((DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u} X.sheaf).obj
      (L))).PreservesZeroMorphisms :=
  have : PreservesLimit
      (Functor.empty.{0}
        (_root_.SheafOfModules.{u} ((DCAG.SheafOfModules.Tensor.ringSheaf X.sheaf))))
      (((DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u} X.sheaf).obj
        (L))) := inferInstance
  Functor.preservesZeroMorphisms_of_map_zero_object
    ((((DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u} X.sheaf).obj (L))).mapIso
        HasZeroObject.zeroIsoTerminal ≪≫
      PreservesTerminal.iso
        (((DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u} X.sheaf).obj (L))) ≪≫
      HasZeroObject.zeroIsoTerminal.symm)

/-- The tensor product with an invertible module preserves short exact sequences. -/
theorem shortExact_map_tensorLeft (X : Scheme.{u})
    (L : _root_.SheafOfModules.{u} ((DCAG.SheafOfModules.Tensor.ringSheaf X.sheaf)))
    [DCAG.SheafOfModules.IsInvertible X.presheaf
      (structureSheafRing X.toRingedSpace).property L]
    {S : ShortComplex
      (_root_.SheafOfModules.{u} ((DCAG.SheafOfModules.Tensor.ringSheaf X.sheaf)))}
    (hS : S.ShortExact) :
    (S.map (((DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u} X.sheaf).obj
      (L)))).ShortExact :=
  hS.map_of_exact _

/-- Let `0 ⟶ X₁ ⟶ X₂ ⟶ X₃ ⟶ 0` be exact and `L` invertible with `H¹(X, X₁ ⊗ L) = 0`.  Then
`Γ(X, L ⊗ X₂) ⟶ Γ(X, L ⊗ X₃)` is surjective. -/
theorem epi_globalSections_map_tensorLeft_g (X : Scheme.{u})
    (L : _root_.SheafOfModules.{u} ((DCAG.SheafOfModules.Tensor.ringSheaf X.sheaf)))
    [DCAG.SheafOfModules.IsInvertible X.presheaf
      (structureSheafRing X.toRingedSpace).property L]
    {S : ShortComplex
      (_root_.SheafOfModules.{u} ((DCAG.SheafOfModules.Tensor.ringSheaf X.sheaf)))}
    (hS : S.ShortExact)
    (hzero : IsZero (((AlgebraicGeometry.moduleGlobalSections X).rightDerived 1).obj
      ((((DCAG.SheafOfModules.Tensor.sheafTensor
        ⟨((X.toRingedSpace)).presheaf, ((X.toRingedSpace)).IsSheaf⟩).obj (S.X₁)).obj (L))))) :
    Epi ((((DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u} X.sheaf).obj (L)) ⋙
      AlgebraicGeometry.moduleGlobalSections X).map S.g) := by
  refine DCAG.Cohomology.SectionsEpi.epi_map_g_of_isZero_rightDerived_one
    (AlgebraicGeometry.moduleGlobalSections X) (shortExact_map_tensorLeft X L hS) ?_
  exact IsZero.of_iso hzero
    (((AlgebraicGeometry.moduleGlobalSections X).rightDerived 1).mapIso
      (DCAG.SheafOfModules.Invertible.tensorProductBraiding X.presheaf
        (structureSheafRing X.toRingedSpace).property L S.X₁))

/-- If `Γ(X, L ⊗ A) ⟶ Γ(X, L ⊗ B)` is surjective, then so is `Γ(X, A ⊗ L) ⟶ Γ(X, B ⊗ L)`. -/
theorem epi_tensorRight_map_of_tensorLeft (X : Scheme.{u})
    (L : _root_.SheafOfModules.{u} ((DCAG.SheafOfModules.Tensor.ringSheaf X.sheaf)))
    [DCAG.SheafOfModules.IsInvertible X.presheaf
      (structureSheafRing X.toRingedSpace).property L]
    {A B : _root_.SheafOfModules.{u} ((DCAG.SheafOfModules.Tensor.ringSheaf X.sheaf))} (φ : A ⟶ B)
    (h : Epi ((((DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u} X.sheaf).obj (L)) ⋙
      AlgebraicGeometry.moduleGlobalSections X).map φ)) :
    Epi ((((DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u} X.sheaf).flip.obj (L)) ⋙
      AlgebraicGeometry.moduleGlobalSections X).map φ) :=
  (DCAG.PseudoCoherence.epi_map_iff_of_natIso
    (Functor.isoWhiskerRight (tensorLeftIsoRight X L)
      (AlgebraicGeometry.moduleGlobalSections X)) φ).mp h

/-- The short exact sequence `0 ⟶ ℐ ⟶ 𝒪_X ⟶ i_* 𝒪_Z ⟶ 0` of a closed immersion with ideal `ℐ`. -/
theorem shortExact_idealSheaf {Z X : Scheme.{u}} (i : Z ⟶ X) [IsClosedImmersion i] :
    (ShortComplex.mk
      (kernel.ι (_root_.SheafOfModules.unitToPushforwardObjUnit
        (RingedSpaceModuleAdjunction.structureSheafHom i.toLRSHom.toShHom)))
      (_root_.SheafOfModules.unitToPushforwardObjUnit
        (RingedSpaceModuleAdjunction.structureSheafHom i.toLRSHom.toShHom))
      (kernel.condition _)).ShortExact :=
  have : Epi (_root_.SheafOfModules.unitToPushforwardObjUnit
    (RingedSpaceModuleAdjunction.structureSheafHom i.toLRSHom.toShHom)) :=
    DCAG.ClosedImmersion.epi_unitToPushforwardObjUnit_structureSheafHom i
  { exact := ShortComplex.exact_kernel _ }

/-- If `H¹(X, ℐ ⊗ 𝓛) = 0`, then `Γ(X, 𝒪_X ⊗ 𝓛) ⟶ Γ(X, i_* 𝒪_Z ⊗ 𝓛)` is surjective. -/
theorem epi_tensorRight_globalSections_map_structureComorphism
    {Z X : Scheme.{u}} (i : Z ⟶ X) [IsClosedImmersion i]
    (P : _root_.SheafOfModules.{u} ((DCAG.SheafOfModules.Tensor.ringSheaf X.sheaf)))
    [DCAG.SheafOfModules.IsInvertible X.presheaf
      (structureSheafRing X.toRingedSpace).property P]
    (hzero : IsZero (((AlgebraicGeometry.moduleGlobalSections X).rightDerived 1).obj
      ((((DCAG.SheafOfModules.Tensor.sheafTensor
        ⟨((X.toRingedSpace)).presheaf, ((X.toRingedSpace)).IsSheaf⟩).obj
          ((DCAG.ClosedImmersion.idealSheaf i.toLRSHom.toShHom))).obj (P))))) :
    Epi ((((DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u} X.sheaf).flip.obj (P)) ⋙
        AlgebraicGeometry.moduleGlobalSections X).map
      (_root_.SheafOfModules.unitToPushforwardObjUnit
        (RingedSpaceModuleAdjunction.structureSheafHom i.toLRSHom.toShHom))) := by
  have h1 := shortExact_idealSheaf i
  have h2 := epi_globalSections_map_tensorLeft_g X P h1 hzero
  exact epi_tensorRight_map_of_tensorLeft X P
    (_root_.SheafOfModules.unitToPushforwardObjUnit
      (RingedSpaceModuleAdjunction.structureSheafHom i.toLRSHom.toShHom)) h2

/-- The unit `𝒪_X ⟶ i_* i^* 𝒪_X`, followed by `i_* i^* 𝒪_X ≅ i_* 𝒪_Z`, is the homomorphism
`𝒪_X ⟶ i_* 𝒪_Z` of the immersion. -/
theorem unit_app_unit_comp {Z X : Scheme.{u}} (i : Z ⟶ X)
    [(_root_.SheafOfModules.pushforward
      (RingedSpaceModuleAdjunction.structureSheafHom i.toLRSHom.toShHom)).IsRightAdjoint]
    [(Opens.map i.toLRSHom.toShHom.hom.base).Final] :
    (RingedSpaceModuleAdjunction.modulePullbackPushforwardAdjunction i.toLRSHom.toShHom).unit.app
        (_root_.SheafOfModules.unit ((DCAG.SheafOfModules.Tensor.ringSheaf X.sheaf))) ≫
      (RingedSpaceModuleAdjunction.modulePushforward i.toLRSHom.toShHom).map
        (_root_.SheafOfModules.pullbackObjUnitToUnit
          (RingedSpaceModuleAdjunction.structureSheafHom i.toLRSHom.toShHom)) =
      _root_.SheafOfModules.unitToPushforwardObjUnit
        (RingedSpaceModuleAdjunction.structureSheafHom i.toLRSHom.toShHom) :=
  ((RingedSpaceModuleAdjunction.modulePullbackPushforwardAdjunction
      i.toLRSHom.toShHom).homEquiv_unit _ _ _).symm.trans
    (_root_.SheafOfModules.pullbackPushforwardAdjunction_homEquiv_pullbackObjUnitToUnit _)

/-- If `f ≫ g = h` with an isomorphism `g`, and `F(h)` is an epimorphism, then so is `F(f)`. -/
private theorem epi_map_of_epi_map_of_comp_eq {C D : Type*} [Category C] [Category D]
    (F : C ⥤ D)
    {A B B' : C} (f : A ⟶ B) (g : B ⟶ B') (h : A ⟶ B') (hfg : f ≫ g = h)
    (hg : IsIso g) (hh : Epi (F.map h)) : Epi (F.map f) :=
  have := hg
  have e1 : F.map f ≫ F.map g = F.map h :=
    (F.map_comp f g).symm.trans (congrArg F.map hfg)
  (epi_comp_iff_of_isIso _ _).mp (e1 ▸ hh)

/-- If `H¹(X, ℐ ⊗ 𝓛) = 0`, then `Γ(X, 𝒪_X ⊗ 𝓛) ⟶ Γ(X, i_* i^* 𝒪_X ⊗ 𝓛)` is surjective. -/
theorem epi_tensorRight_globalSections_map_unit_app_unit
    {Z X : Scheme.{u}} (i : Z ⟶ X) [IsClosedImmersion i]
    (P : _root_.SheafOfModules.{u} ((DCAG.SheafOfModules.Tensor.ringSheaf X.sheaf)))
    [DCAG.SheafOfModules.IsInvertible X.presheaf
      (structureSheafRing X.toRingedSpace).property P]
    (hzero : IsZero (((AlgebraicGeometry.moduleGlobalSections X).rightDerived 1).obj
      ((((DCAG.SheafOfModules.Tensor.sheafTensor
        ⟨((X.toRingedSpace)).presheaf, ((X.toRingedSpace)).IsSheaf⟩).obj
          ((DCAG.ClosedImmersion.idealSheaf i.toLRSHom.toShHom))).obj (P))))) :
    Epi ((((DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u} X.sheaf).flip.obj (P)) ⋙
        AlgebraicGeometry.moduleGlobalSections X).map
      ((RingedSpaceModuleAdjunction.modulePullbackPushforwardAdjunction i.toLRSHom.toShHom).unit.app
        (_root_.SheafOfModules.unit ((DCAG.SheafOfModules.Tensor.ringSheaf X.sheaf))))) := by
  let : (_root_.SheafOfModules.pushforward
      (RingedSpaceModuleAdjunction.structureSheafHom i.toLRSHom.toShHom)).IsRightAdjoint :=
    RingedSpaceModuleAdjunction.modulePushforward_isRightAdjoint i.toLRSHom.toShHom
  let : (RingedSpaceModuleAdjunction.modulePullback i.toLRSHom.toShHom).IsLeftAdjoint :=
    ⟨_, ⟨RingedSpaceModuleAdjunction.modulePullbackPushforwardAdjunction i.toLRSHom.toShHom⟩⟩
  let : (Opens.map i.toLRSHom.toShHom.hom.base).Final :=
    CategoryTheory.final_of_representablyFlat _
  have hIso : IsIso (_root_.SheafOfModules.pullbackObjUnitToUnit
      (RingedSpaceModuleAdjunction.structureSheafHom i.toLRSHom.toShHom)) := inferInstance
  have hIso2 : IsIso ((RingedSpaceModuleAdjunction.modulePushforward i.toLRSHom.toShHom).map
      (_root_.SheafOfModules.pullbackObjUnitToUnit
        (RingedSpaceModuleAdjunction.structureSheafHom i.toLRSHom.toShHom))) := inferInstance
  exact epi_map_of_epi_map_of_comp_eq
    (((DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u} X.sheaf).flip.obj (P)) ⋙
      AlgebraicGeometry.moduleGlobalSections X) _ _ _
    (unit_app_unit_comp i) hIso2
    (epi_tensorRight_globalSections_map_structureComorphism i P hzero)

/-- If `f ≫ g = h ≫ k` with an isomorphism `g`, and `F(f)` is an epimorphism, then so is `F(h ≫ k)`.
-/
private theorem epi_map_comp_of_comp_eq_comp {C D : Type*} [Category C] [Category D]
    (F : C ⥤ D)
    {A B B' A' : C} (f : A ⟶ B) (g : B ⟶ B') (h : A ⟶ A') (k : A' ⟶ B')
    (hfg : f ≫ g = h ≫ k) (hg : IsIso g) (hf : Epi (F.map f)) :
    Epi (F.map (h ≫ k)) := by
  have := hg
  rw [← hfg, F.map_comp]
  infer_instance

open scoped CategoryTheory.Prod in
private theorem epi_globalSections_map_unit_app_tensorRight_unit_aux {Z X : Scheme.{u}} {i : Z ⟶ X}
    [IsClosedImmersion i]
    {P : _root_.SheafOfModules.{u} ((DCAG.SheafOfModules.Tensor.ringSheaf X.sheaf))}
    [SheafOfModules.IsInvertible X.presheaf (structureSheafRing X.toRingedSpace).property P]
    (hzero : IsZero (((AlgebraicGeometry.moduleGlobalSections X).rightDerived 1).obj
      ((((DCAG.SheafOfModules.Tensor.sheafTensor
      ⟨((X.toRingedSpace)).presheaf, ((X.toRingedSpace)).IsSheaf⟩).obj
      ((DCAG.ClosedImmersion.idealSheaf i.toLRSHom.toShHom))).obj (P)))))
    [hk : IsIso ((RingedSpaceModuleAdjunction.modulePushforward i.toLRSHom.toShHom).map
      ((DCAG.RingedSpace.comparisonNatTrans i.toLRSHom.toShHom).app
      (_root_.SheafOfModules.unit ((DCAG.SheafOfModules.Tensor.ringSheaf X.sheaf)), P)))] :
    Epi
      ((moduleGlobalSections X).map
        ((RingedSpaceModuleAdjunction.modulePullbackPushforwardAdjunction
                (LocallyRingedSpace.Hom.toShHom (Scheme.Hom.toLRSHom i))).unit.app
          (((SheafOfModules.Tensor.sheafTensor X.sheaf).flip.obj P).obj
            (SheafOfModules.unit (SheafOfModules.Tensor.ringSheaf X.sheaf))))) := by
  refine epi_map_of_epi_map_of_comp_eq (AlgebraicGeometry.moduleGlobalSections X) _ _ _ rfl hk
    (epi_map_comp_of_comp_eq_comp (AlgebraicGeometry.moduleGlobalSections X)
    ((((DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u} X.sheaf).flip.obj (P))).map
      ((RingedSpaceModuleAdjunction.modulePullbackPushforwardAdjunction i.toLRSHom.toShHom).unit.app
        (_root_.SheafOfModules.unit ((DCAG.SheafOfModules.Tensor.ringSheaf X.sheaf)))))
    (DCAG.AffineProjectionFormula.closedImmersionProjectionFormulaIso i
      ((DCAG.RingedSpace.pullbackFunctor i.toLRSHom.toShHom).obj
        (_root_.SheafOfModules.unit ((DCAG.SheafOfModules.Tensor.ringSheaf X.sheaf)))) P).hom
    _ _ ?_ (Iso.isIso_hom _)
    (epi_tensorRight_globalSections_map_unit_app_unit i P hzero))
  have h := (DCAG.AffineProjectionFormula.closedImmersionProjectionFormulaIso_hom_natural_unit
    i (_root_.SheafOfModules.unit ((DCAG.SheafOfModules.Tensor.ringSheaf X.sheaf))) P).trans
      ((RingedSpaceModuleAdjunction.modulePullbackPushforwardAdjunction
        i.toLRSHom.toShHom).homEquiv_unit _ _ _)
  let tensor := DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u} X.sheaf
  let η :=
    (RingedSpaceModuleAdjunction.modulePullbackPushforwardAdjunction i.toLRSHom.toShHom).unit.app
      (_root_.SheafOfModules.unit (DCAG.SheafOfModules.Tensor.ringSheaf X.sheaf))
  have hid := (congrArg ((tensor.map η).app P ≫ ·) ((tensor.obj _).map_id P)).trans
    (Category.comp_id ((tensor.map η).app P))
  exact (congrArg (· ≫ _) hid.symm).trans h

open scoped CategoryTheory.Prod in
/-- If `H¹(X, ℐ ⊗ 𝓛) = 0`, then `Γ(X, 𝒪_X ⊗ 𝓛) ⟶ Γ(X, i_* i^* (𝒪_X ⊗ 𝓛))` is surjective. -/
theorem epi_globalSections_map_unit_app_tensorRight_unit
    {Z X : Scheme.{u}} (i : Z ⟶ X) [IsClosedImmersion i]
    (P : _root_.SheafOfModules.{u} ((DCAG.SheafOfModules.Tensor.ringSheaf X.sheaf)))
    [DCAG.SheafOfModules.IsInvertible X.presheaf
      (structureSheafRing X.toRingedSpace).property P]
    (hzero : IsZero (((AlgebraicGeometry.moduleGlobalSections X).rightDerived 1).obj
      ((((DCAG.SheafOfModules.Tensor.sheafTensor
        ⟨((X.toRingedSpace)).presheaf, ((X.toRingedSpace)).IsSheaf⟩).obj
          ((DCAG.ClosedImmersion.idealSheaf i.toLRSHom.toShHom))).obj (P))))) :
    Epi ((AlgebraicGeometry.moduleGlobalSections X).map
      ((RingedSpaceModuleAdjunction.modulePullbackPushforwardAdjunction i.toLRSHom.toShHom).unit.app
        ((((DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u} X.sheaf).flip.obj (P))).obj
          (_root_.SheafOfModules.unit ((DCAG.SheafOfModules.Tensor.ringSheaf X.sheaf)))))) := by
  have hc : IsIso ((DCAG.RingedSpace.comparisonNatTrans i.toLRSHom.toShHom).app
      (_root_.SheafOfModules.unit ((DCAG.SheafOfModules.Tensor.ringSheaf X.sheaf)), P)) :=
    DCAG.RingedSpace.comparisonNatTrans_app_isIso _ _
  have hk : IsIso ((RingedSpaceModuleAdjunction.modulePushforward i.toLRSHom.toShHom).map
      ((DCAG.RingedSpace.comparisonNatTrans i.toLRSHom.toShHom).app
        (_root_.SheafOfModules.unit ((DCAG.SheafOfModules.Tensor.ringSheaf X.sheaf)), P))) :=
    ((RingedSpaceModuleAdjunction.modulePushforward i.toLRSHom.toShHom).mapIso
      (@asIso _ _ _ _ ((DCAG.RingedSpace.comparisonNatTrans i.toLRSHom.toShHom).app
        (_root_.SheafOfModules.unit ((DCAG.SheafOfModules.Tensor.ringSheaf X.sheaf)), P))
          hc)).isIso_hom
  exact epi_globalSections_map_unit_app_tensorRight_unit_aux hzero

/-- Let `i : Z ⟶ X` be a closed immersion with ideal `ℐ` and `𝓛` an invertible `𝒪_X`-module with
`H¹(X, ℐ ⊗ 𝓛) = 0`.  Then `Γ(X, 𝓛) ⟶ Γ(Z, i^* 𝓛)` is surjective. -/
theorem epi_globalSections_map_unit_app
    {Z X : Scheme.{u}} (i : Z ⟶ X) [IsClosedImmersion i]
    (P : _root_.SheafOfModules.{u} ((DCAG.SheafOfModules.Tensor.ringSheaf X.sheaf)))
    [DCAG.SheafOfModules.IsInvertible X.presheaf
      (structureSheafRing X.toRingedSpace).property P]
    (hzero : IsZero (((AlgebraicGeometry.moduleGlobalSections X).rightDerived 1).obj
      ((((DCAG.SheafOfModules.Tensor.sheafTensor
        ⟨((X.toRingedSpace)).presheaf, ((X.toRingedSpace)).IsSheaf⟩).obj
          ((DCAG.ClosedImmersion.idealSheaf i.toLRSHom.toShHom))).obj (P))))) :
    Epi ((AlgebraicGeometry.moduleGlobalSections X).map
      ((RingedSpaceModuleAdjunction.modulePullbackPushforwardAdjunction
        i.toLRSHom.toShHom).unit.app P)) := by
  have hu : (((DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u} X.sheaf).flip.obj (P))).obj
      (_root_.SheafOfModules.unit ((DCAG.SheafOfModules.Tensor.ringSheaf X.sheaf))) ≅ P :=
    DCAG.SheafOfModules.Invertible.tensorProductLeftUnitor X.presheaf
      (structureSheafRing X.toRingedSpace).property P
  have hg : IsIso ((RingedSpaceModuleAdjunction.modulePullback i.toLRSHom.toShHom ⋙
      RingedSpaceModuleAdjunction.modulePushforward i.toLRSHom.toShHom).map hu.hom) :=
    ((RingedSpaceModuleAdjunction.modulePullback i.toLRSHom.toShHom ⋙
      RingedSpaceModuleAdjunction.modulePushforward i.toLRSHom.toShHom).mapIso hu).isIso_hom
  have h := epi_map_comp_of_comp_eq_comp (AlgebraicGeometry.moduleGlobalSections X)
    ((RingedSpaceModuleAdjunction.modulePullbackPushforwardAdjunction i.toLRSHom.toShHom).unit.app
      ((((DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u} X.sheaf).flip.obj (P))).obj
        (_root_.SheafOfModules.unit ((DCAG.SheafOfModules.Tensor.ringSheaf X.sheaf)))))
    ((RingedSpaceModuleAdjunction.modulePullback i.toLRSHom.toShHom ⋙
      RingedSpaceModuleAdjunction.modulePushforward i.toLRSHom.toShHom).map hu.hom) hu.hom _
    ((RingedSpaceModuleAdjunction.modulePullbackPushforwardAdjunction
      i.toLRSHom.toShHom).unit.naturality hu.hom).symm hg
    (epi_globalSections_map_unit_app_tensorRight_unit i P hzero)
  exact epi_of_epi_fac (f := (AlgebraicGeometry.moduleGlobalSections X).map hu.hom)
    ((AlgebraicGeometry.moduleGlobalSections X).map_comp _ _).symm

end DCAG.Cohomology.AmpleH1
