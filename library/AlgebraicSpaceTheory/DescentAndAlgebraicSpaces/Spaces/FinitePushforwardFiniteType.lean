/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/FinitePushforwardFiniteType.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules, docstrings and
proofs.
-/
module

public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.AffineDirectImageCartesian
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.AffineHigherPushforwardVanishing
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.CoherentChartSectionsFinite
public import AlgebraicSpaceTheory.DescentAndAlgebraicSpaces.Spaces.ModuleFinitenessDescent
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Descent.AffineHomEtaleDescent
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.IntegralFinite
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.QuasicoherentPushforwardReduction
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.FinitePushforwardChartRing
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ModuleHigherPushforwardEtaleBaseChange
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleBinaryProducts
public import Preliminaries.CohomologyOnSites.InternalHom.HomComplex
public import Preliminaries.CommutativeAlgebra.ModuleBaseChangePushout
public import Preliminaries.ModulesOnSites.Sheaf.LocalOnCover.FiniteType
public import Preliminaries.ModulesOnSites.Sheaf.SiteFiniteTypeBridge
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.TensorCoherence
public import Preliminaries.SitesAndSheaves.CoversTopRefinement

/-!
# Direct images along finite morphisms and modules of finite type

Let `f : X ⟶ Y` be a finite morphism of algebraic spaces over `S`. A quasi-coherent module on `X`
is of finite type if and only if its direct image on `Y` is.

## Main results

* `AlgebraicGeometry.Space.coversTop_smallBaseChange_affineCharts`: the base changes of the affine
  étale charts of `Y` cover `X`.
* `AlgebraicGeometry.Space.isFiniteType_iff_smallBaseChangePushforward_of_isQuasicoherentOnSite`: a
  quasi-coherent module is of finite type if and only if its direct image along a finite morphism
  is.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite TensorProduct

attribute [local instance] AlgebraicGeometry.Space.isContinuous_smallBaseChange

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
  {X Y : AlgebraicSpaces B S hS}

section Pushforward

variable (f : X ⟶ Y) (hf : yoneda.relativelyRepresentable f.hom)

/-- The direct image of `M` along `f`, with sections over an étale chart `V` of `Y` those of `M`
over `V ×_Y X`. -/
noncomputable abbrev smallBaseChangePushforwardModules (M : Modules.{u, u} B S hS X.1 X.2) :
    Modules.{u, u} B S hS Y.1 Y.2 :=
  (smallBaseChangeModulePushforward B S hS f hf).obj M

variable (M : Modules.{u, u} B S hS X.1 X.2)

/-- The sections of the direct image of `M` over `A`, as a module over the functions on `A`. -/
private noncomputable abbrev pushforwardSectionsModule (A : SmallEtale B S hS Y.1) :
    Module (chartRing B S hS Y.1 Y.2 A)
      (M.val.obj (op ((smallBaseChange B S hS f hf).obj A)) : Type u) :=
  ((smallBaseChangePushforwardModules B S hS f hf M).val.obj (op A)).isModule

/-- The functions on `A` act on the sections of the direct image of `M` over `A` through those on
the base change of `A`. -/
private theorem isScalarTower_pushforwardSectionsModule (A : SmallEtale B S hS Y.1) :
    let := baseChangeChartAlgebra B S hS f hf A
    let := pushforwardSectionsModule B S hS f hf M A
    IsScalarTower (chartRing B S hS Y.1 Y.2 A)
      (chartRing B S hS X.1 X.2 ((smallBaseChange B S hS f hf).obj A))
      (M.val.obj (op ((smallBaseChange B S hS f hf).obj A)) : Type u) := by
  let := baseChangeChartAlgebra B S hS f hf A
  let := pushforwardSectionsModule B S hS f hf M A
  exact IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl

/-- The base changes of the étale charts of `Y` cover `X`. -/
theorem coversTop_smallBaseChange_obj :
    (smallEtaleRingedSite B S hS X.1 X.2).J.CoversTop
      (fun A : SmallEtale B S hS Y.1 ↦ (smallBaseChange B S hS f hf).obj A) := by
  obtain ⟨V, hV⟩ := exists_isSurjective_chart B S hS Y
  exact (SmallEtale.coversTop_of_isSurjective B S hS X.1 X.2
    ((smallBaseChange B S hS f hf).obj V)
    (isSurjective_smallBaseChange_obj_hom B S hS f hf V hV)).of_exists_hom
    fun _ ↦ ⟨V, ⟨𝟙 _⟩⟩

/-- The base changes of the affine étale charts of `Y` cover `X`. -/
theorem coversTop_smallBaseChange_affineCharts :
    (smallEtaleRingedSite B S hS X.1 X.2).J.CoversTop
      (fun A : {A : SmallEtale B S hS Y.1 // IsAffine (chartScheme A)} ↦
        (smallBaseChange B S hS f hf).obj A.1) :=
  GrothendieckTopology.coversTop_obj_subtype (smallBaseChange B S hS f hf)
    (SmallEtale.topology B S hS Y.1) (SmallEtale.topology B S hS X.1)
    (coversTop_smallBaseChange_obj B S hS f hf) (fun A ↦ IsAffine (chartScheme A)) fun U ↦ by
      obtain ⟨I, V, ι, hVaff, hcov, -⟩ := SmallEtale.exists_affine_etale_ofArrows B S hS Y.1 U
      refine ⟨Presieve.ofArrows V ι, hcov, ?_⟩
      rintro W g ⟨j⟩
      exact hVaff j

/-- Let `f` be finite and `A` an affine étale chart of `Y`. If the sections of `M` over the base
change of `A` are a finite module, then so are those of the direct image over `A`. -/
theorem moduleFinite_sections_smallBaseChangeModulePushforward (hfin : IsFinite B S hS f.hom)
    (A : SmallEtale B S hS Y.1) (hA : IsAffine (chartScheme A))
    (hMA : Module.Finite (chartRing B S hS X.1 X.2 ((smallBaseChange B S hS f hf).obj A))
      (M.val.obj (op ((smallBaseChange B S hS f hf).obj A)))) :
    Module.Finite (chartRing B S hS Y.1 Y.2 A)
      ((smallBaseChangePushforwardModules B S hS f hf M).val.obj (op A)) := by
  let algRS := baseChangeChartAlgebra B S hS f hf A
  have := moduleFinite_chartRing_smallBaseChange B S hS f hf hfin A hA
  let modRMo := pushforwardSectionsModule B S hS f hf M A
  have towRSMo := isScalarTower_pushforwardSectionsModule B S hS f hf M A
  exact Module.Finite.trans
    (chartRing B S hS X.1 X.2 ((smallBaseChange B S hS f hf).obj A))
    (M.val.obj (op ((smallBaseChange B S hS f hf).obj A)) : Type u)

/-- If the sections of the direct image of `M` over `A` are a finite module over the functions on
`A`, then those of `M` over the base change of `A` are finite over the functions there. -/
theorem moduleFinite_sections_baseChangeChart (A : SmallEtale B S hS Y.1)
    (hNA : Module.Finite (chartRing B S hS Y.1 Y.2 A)
      ((smallBaseChangePushforwardModules B S hS f hf M).val.obj (op A))) :
    Module.Finite (chartRing B S hS X.1 X.2 ((smallBaseChange B S hS f hf).obj A))
      (M.val.obj (op ((smallBaseChange B S hS f hf).obj A))) := by
  let algRS := baseChangeChartAlgebra B S hS f hf A
  let modRMo := pushforwardSectionsModule B S hS f hf M A
  have towRSMo := isScalarTower_pushforwardSectionsModule B S hS f hf M A
  have : Module.Finite (chartRing B S hS Y.1 Y.2 A)
      (M.val.obj (op ((smallBaseChange B S hS f hf).obj A)) : Type u) := hNA
  exact Module.Finite.of_restrictScalars_finite (chartRing B S hS Y.1 Y.2 A)
    (chartRing B S hS X.1 X.2 ((smallBaseChange B S hS f hf).obj A))
    (M.val.obj (op ((smallBaseChange B S hS f hf).obj A)) : Type u)

end Pushforward

/-- **Stacks 060Z.** For a finite morphism of algebraic spaces, a quasi-coherent module on the
source is of finite type if and only if its direct image is. -/
@[stacks 060Z]
theorem isFiniteType_iff_smallBaseChangePushforward_of_isQuasicoherentOnSite
    {X Y : AlgebraicSpaces B S hS} (f : X ⟶ Y) (hf : IsFinite B S hS f.hom)
    (F : Modules.{u, u} B S hS X.1 X.2) (hqc : F.IsQuasicoherentOnSite) :
    F.IsFiniteType ↔
      ((smallBaseChangeModulePushforward B S hS f
        (relativelyRepresentable_hom_of_isFinite B S hS f hf)).obj F).IsFiniteType := by
  have hrep := relativelyRepresentable_hom_of_isFinite B S hS f hf
  have hFcart : IsCartesianOnAffineCharts F :=
    isCartesianOnAffineCharts_of_isQuasicoherentOnSite B S hS X.1 X.2 F hqc
  have hNcart :
      IsCartesianOnAffineCharts (smallBaseChangePushforwardModules B S hS f hrep F) :=
    isCartesianOnAffineCharts_smallBaseChangeModulePushforward_of_isAffineHom f hrep
      hf.isAffineHom hFcart
  constructor
  · intro h
    refine SheafOfModules.isFiniteType_of_presheaf_isFiniteType
      (smallBaseChangePushforwardModules B S hS f hrep F)
      (isFiniteType_of_forall_affine_moduleFinite B S hS Y.1 Y.2 _ hNcart fun A hA ↦ ?_)
    exact moduleFinite_sections_smallBaseChangeModulePushforward B S hS f hrep F hf A hA
      (moduleFinite_sections_of_isFiniteType B S hS X.1 X.2 hFcart
        (DCAG.SheafOfModules.presheaf_isFiniteType_of_isFiniteType F h)
        (isAffine_smallBaseChange_obj B S hS f hrep hf.isAffineHom A hA))
  · intro h
    refine SheafOfModules.isFiniteType_of_presheaf_isFiniteType F
      (isFiniteType_of_coversTop_affine_moduleFinite B S hS X.1 X.2 F hFcart
        (fun A : {A : SmallEtale B S hS Y.1 // IsAffine (chartScheme A)} ↦
          (smallBaseChange B S hS f hrep).obj A.1)
        (fun A ↦ isAffine_smallBaseChange_obj B S hS f hrep hf.isAffineHom A.1 A.2)
        (coversTop_smallBaseChange_affineCharts B S hS f hrep) fun A ↦ ?_)
    exact moduleFinite_sections_baseChangeChart B S hS f hrep F A.1
      (moduleFinite_sections_of_isFiniteType B S hS Y.1 Y.2 hNcart
        (DCAG.SheafOfModules.presheaf_isFiniteType_of_isFiniteType
          (smallBaseChangePushforwardModules B S hS f hrep F) h) A.2)

end AlgebraicGeometry.Space

end
