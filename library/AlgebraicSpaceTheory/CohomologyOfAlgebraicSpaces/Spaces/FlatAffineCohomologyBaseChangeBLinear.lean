/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/FlatAffineCohomologyBaseChangeBLinear.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings.
-/
module

public import SchemeTheory.EtaleMorphismsOfSchemes.Morphisms.Permanence
public import SchemeTheory.Divisors.NormInvertible.Recognition
public import Preliminaries.MoreOnAlgebra.BaseChange
public import Preliminaries.DividedPowerAlgebra.TateResolution.TwistedDerivation
public import Preliminaries.DividedPowerAlgebra.TateResolution.TorComputation
public import Preliminaries.DividedPowerAlgebra.LocalCompleteIntersection.Basic
public import Preliminaries.CommutativeAlgebra.CompleteIntersection.FieldGlobalToRingMap
public import SchemeTheory.Divisors.Meromorphic.TotalQuotient
public import SchemeTheory.Divisors.AssociatedPoints.WeaklyAssociated
public import SchemeTheory.Divisors.AssociatedPoints.Reduced
public import SchemeTheory.Divisors.AssociatedPoints.MinimalSupport
public import SchemeTheory.Divisors.AssociatedPoints.Basic
public import Preliminaries.DifferentialGradedAlgebra.DifferentialGraded.HomRepresentation
public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.MeromorphicFunctions
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.FlatAffineCohomologyBaseChangeIso
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleModelLinear
import Preliminaries.MoreOnAlgebra.CompositeCollapseComparison
import SchemeTheory.LimitsOfSchemes.DerivedFunctorAdditive

/-!
# The steps of flat base change commute with the action of the new ring

In the cartesian square of a flat base change with affine bases `Y = Spec A` and `Y' = Spec B`, the
isomorphism `H^i(X, 𝓕) ⊗_A B ≅ H^i(X', 𝓕')` is a composite of `H^i(X', 𝓕') ≅ H^i(X, g'_* 𝓕')`, `g'_*
𝓕' ≅ 𝓕 ⊗_A B` and the comparison with the tensor product. Each of them commutes with multiplication
by `b ∈ B`.

## References

* [Stacks Project, Tag 073K](https://stacks.math.columbia.edu/tag/073K)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite TensorProduct
open DCAG.Cohomology.SiteModules
open DCAG.FlatDevissage
open DCAG.SheafOfModules.Tensor (ringSheaf)
open DCAG.TensorByBaseModule hiding ringSheaf

attribute [local instance] AlgebraicGeometry.RingedSite.globalSectionsCommRing

universe v w u

namespace DCAG.RightDerivedComp

/-- For an isomorphism `R ⁿ (G ⋙ T) ≅ K` and a `G`-acyclic object `A`, the isomorphism `K A ≅ R ⁿ T
(G A)` commutes with endomorphisms of `A`. -/
theorem objIso_comp_naturality {C D E : Type*} [Category* C] [Category* D] [Category* E]
    [Abelian C] [Abelian D] [Abelian E] [HasInjectiveResolutions C] [HasInjectiveResolutions D]
    (G : C ⥤ D) [G.Additive] [PreservesFiniteLimits G] [G.PreservesInjectiveObjects]
    (T : D ⥤ E) [T.Additive] (n : ℕ) {A : C}
    (hA : ∀ n, 0 < n → IsZero ((G.rightDerived n).obj A)) {K : C ⥤ E}
    (e : (G ⋙ T).rightDerived n ≅ K) (g : A ⟶ A) :
    K.map g ≫ (e.inv.app A ≫ (objIso G (injectiveResolution A) hA T n).hom) =
      (e.inv.app A ≫ (objIso G (injectiveResolution A) hA T n).hom) ≫
        (T.rightDerived n).map (G.map g) := by
  rw [← Category.assoc, e.inv.naturality, Category.assoc,
    objIso_hom_naturality G T n hA hA g, Category.assoc]

end DCAG.RightDerivedComp

namespace CategoryTheory

/-- The isomorphism between the values at an object of two equal functors. -/
def Functor.eqToIsoObj {C D : Type*} [Category* C] [Category* D] {F F' : C ⥤ D} (hF : F = F')
    (M : C) : F.obj M ≅ F'.obj M :=
  eqToIso (congrArg (fun G ↦ G.obj M) hF)

/-- The isomorphism `eqToIsoObj` commutes with endomorphisms. -/
theorem Functor.eqToIsoObj_comm {C D : Type*} [Category* C] [Category* D] {F F' : C ⥤ D}
    (hF : F = F') {M : C} (u : M ⟶ M) :
    F.map u ≫ (Functor.eqToIsoObj hF M).hom =
      (Functor.eqToIsoObj hF M).hom ≫ F'.map u := by
  subst hF
  simp [Functor.eqToIsoObj]

/-- A functor preserves commutative squares of endomorphisms. -/
theorem Functor.map_comm {C D : Type*} [Category* C] [Category* D] (F : C ⥤ D) {X Y : C}
    {a : X ⟶ X} {b : Y ⟶ Y} {f : X ⟶ Y} (h : a ≫ f = f ≫ b) :
    F.map a ≫ F.map f = F.map f ≫ F.map b := by
  rw [← F.map_comp, h, F.map_comp]

/-- Two commutative squares of endomorphisms compose. -/
theorem endComm_comp {C : Type*} [Category* C] {X Y Z : C} {a : X ⟶ X} {b : Y ⟶ Y} {c : Z ⟶ Z}
    {f : X ⟶ Y} {g : Y ⟶ Z} (h₁ : a ≫ f = f ≫ b) (h₂ : b ≫ g = g ≫ c) :
    a ≫ f ≫ g = (f ≫ g) ≫ c := by
  rw [← Category.assoc, h₁, Category.assoc, h₂, Category.assoc]

/-- If an isomorphism commutes with endomorphisms, then so does its inverse. -/
theorem Iso.comm_inv {C : Type*} [Category* C] {X Y : C} (e : X ≅ Y) {a : X ⟶ X} {b : Y ⟶ Y}
    (h : a ≫ e.hom = e.hom ≫ b) : b ≫ e.inv = e.inv ≫ a := by
  rw [Iso.comp_inv_eq, Category.assoc, h, Iso.inv_hom_id_assoc]

end CategoryTheory

namespace DCAG.FlatDevissage

/-- Multiplication by `b` as an `A`-linear endomorphism of a commutative `A`-algebra. -/
def mulBaseMap {A : Type u} [CommRing A] {R : Type u} [CommRing R] [Algebra A R] (b : R) :
    ModuleCat.of A R ⟶ ModuleCat.of A R :=
  ModuleCat.ofHom (LinearMap.mulLeft A b)

/-- The homomorphism `mulBaseMap b` takes `c` to `b * c`. -/
@[simp]
theorem mulBaseMap_apply {A : Type u} [CommRing A] {R : Type u} [CommRing R] [Algebra A R]
    (b c : R) : (mulBaseMap (A := A) b).hom c = b * c :=
  rfl

/-- The isomorphism `P ⊗ M ≅ P' ⊗ M` of an isomorphism `P ≅ P'` is natural in `M`. -/
theorem tensorLeftObjIso_comm {A : Type u} [CommRing A] {P P' : ModuleCat.{w} A} (e : P ≅ P')
    {M : ModuleCat.{v} A} (u : M ⟶ M) :
    (tensorLeftFunctor.{u, w, v} P).map u ≫ (tensorLeftObjIso e M).hom =
      (tensorLeftObjIso e M).hom ≫ (tensorLeftFunctor.{u, w, v} P').map u :=
  ModuleCat.hom_ext (TensorProduct.ext' fun _ _ ↦ rfl)

end DCAG.FlatDevissage

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- Multiplication by a global function `σ` on a module induces multiplication by `σ` on the
cohomology. -/
theorem rightDerived_globalSections_map_globalSmul (X : AlgebraicSpaces B S hS)
    [HasInjectiveResolutions (Modules.{u, u} B S hS X.1 X.2)]
    (σ : GlobalSectionRing (ringSheaf (smallEtaleRingedSite B S hS X.1 X.2).O))
    (M : Modules.{u, u} B S hS X.1 X.2) (i : ℕ) :
    ((globalSectionsFunctor.{u + 1, u, u, u}
          (ringSheaf (smallEtaleRingedSite B S hS X.1 X.2).O)).rightDerived i).map
        (globalSmul _ σ M) =
      σ • 𝟙 (((globalSectionsFunctor.{u + 1, u, u, u}
        (ringSheaf (smallEtaleRingedSite B S hS X.1 X.2).O)).rightDerived i).obj M) := by
  rw [globalSmul_eq_smul_id]
  exact (Functor.linear_iff _ _).1 inferInstance M σ

/-- The functors `𝓕 ⊗_A -` of `baseChartCoefficientMap` and of `geometricCoefficientMap` are equal.
-/
theorem tensorByBaseChartModule_eq {X Y : AlgebraicSpaces B S hS} (f : X ⟶ Y)
    {V₀ : SmallEtale B S hS Y.1} (hV₀ : IsTerminal V₀) [IsIso V₀.obj.hom]
    (𝓕 : Modules.{u, u} B S hS X.1 X.2) :
    tensorByBaseChartModule B S hS f hV₀ 𝓕 =
      tensorByBaseModuleOfHom (baseChartRing B S hS Y V₀) (SmallEtale.topology B S hS X.1)
        (structureSheaf B S hS X.1 X.2) 𝓕 (geometricCoefficientMap B S hS f V₀) :=
  congrArg (fun θ ↦ tensorByBaseModuleOfHom (baseChartRing B S hS Y V₀)
      (SmallEtale.topology B S hS X.1) (structureSheaf B S hS X.1 X.2) 𝓕 θ)
    (baseChartCoefficientMap_eq B S hS f hV₀)

variable {B S hS}

namespace BaseChangeDiagram

variable (D : BaseChangeDiagram B S hS)

/-- If `g'` is affine, then `R^n g'_* 𝓕' = 0` for `n > 0`. -/
theorem isZero_rightDerived_pushforward_pulledBack
    (haff : IsAffineHom B S hS D.g'.hom) (n : ℕ) (hn : 0 < n) :
    have := hasInjectiveResolutions_modules B S hS D.X'.1 D.X'.2
    IsZero (((modulePushforward B S hS D.g').rightDerived n).obj D.pulledBack) :=
  isZero_rightDerived_modulePushforward_of_isAffineHom_of_isQuasicoherentOnSite
    B S hS D.g' haff D.pulledBack D.isQuasicoherentOnSite_pulledBack n hn

/-- The isomorphism `H^i(X', 𝓕') ≅ H^i(X, g'_* 𝓕')` in terms of the injective resolution of `𝓕'`. -/
theorem cohomologyPushforwardIso_eq (hg : IsFlat B S hS D.g.hom)
    (hY : IsAffineSpace B S hS D.Y.1) (hY' : IsAffineSpace B S hS D.Y'.1) (i : ℕ) :
    have := hasInjectiveResolutions_modules B S hS D.X'.1 D.X'.2
    have := enoughInjectives_modules B S hS D.X.1 D.X.2
    have := preservesInjectiveObjects_modulePushforward_of_isFlat B S hS D.g' (D.isFlat_g' hg)
    D.cohomologyPushforwardIso hg hY hY' i =
      ((derivedGlobalSectionsPushforwardIso B S hS D.g' i).app D.pulledBack).symm ≪≫
        DCAG.RightDerivedComp.objIso (modulePushforward B S hS D.g')
          (injectiveResolution D.pulledBack)
          (D.isZero_rightDerived_pushforward_pulledBack
            (D.isAffineHom_g' hY hY'))
          (globalSectionsFunctor.{u + 1, u, u, u}
            (ringSheaf (smallEtaleRingedSite B S hS D.X.1 D.X.2).O)) i := by
  have := hasInjectiveResolutions_modules B S hS D.X'.1 D.X'.2
  have := enoughInjectives_modules B S hS D.X.1 D.X.2
  have := preservesInjectiveObjects_modulePushforward_of_isFlat B S hS D.g' (D.isFlat_g' hg)
  have := preservesFiniteLimits_globalSectionsFunctor_structureRingSheaf B S hS D.X.1 D.X.2
  refine congrArg (fun e ↦
    ((derivedGlobalSectionsPushforwardIso B S hS D.g' i).app D.pulledBack).symm ≪≫ e) ?_
  exact (DCAG.RightDerivedComp.objIso_eq_objIsoOfAcyclicImage
    (modulePushforward B S hS D.g')
    (globalSectionsFunctor.{u + 1, u, u, u}
      (ringSheaf (smallEtaleRingedSite B S hS D.X.1 D.X.2).O))
    (fun n hn ↦ D.isZero_rightDerived_pushforward_pulledBack
      (D.isAffineHom_g' hY hY') n hn)
    (acyclicPushforwardOfInjective B S hS D.g') i).symm

/-- The isomorphism `H^i(X', 𝓕') ≅ H^i(X, g'_* 𝓕')` commutes with endomorphisms of `𝓕'`. -/
theorem cohomologyPushforwardIso_naturality (hg : IsFlat B S hS D.g.hom)
    (hY : IsAffineSpace B S hS D.Y.1)
    (hY' : IsAffineSpace B S hS D.Y'.1) (i : ℕ) (ν : D.pulledBack ⟶ D.pulledBack) :
    have := hasInjectiveResolutions_modules B S hS D.X'.1 D.X'.2
    have := enoughInjectives_modules B S hS D.X.1 D.X.2
    ((globalSectionsFunctor.{u + 1, u, u, u}
              (ringSheaf (smallEtaleRingedSite B S hS D.X'.1 D.X'.2).O)).rightDerived i ⋙
            globalSectionsRestrictScalars B S hS D.g').map ν ≫
        (D.cohomologyPushforwardIso hg hY hY' i).hom =
      (D.cohomologyPushforwardIso hg hY hY' i).hom ≫
        ((globalSectionsFunctor.{u + 1, u, u, u}
            (ringSheaf (smallEtaleRingedSite B S hS D.X.1 D.X.2).O)).rightDerived
          i).map ((modulePushforward B S hS D.g').map ν) := by
  have := hasInjectiveResolutions_modules B S hS D.X'.1 D.X'.2
  have := enoughInjectives_modules B S hS D.X.1 D.X.2
  have := preservesInjectiveObjects_modulePushforward_of_isFlat B S hS D.g' (D.isFlat_g' hg)
  rw [D.cohomologyPushforwardIso_eq hg hY hY' i]
  exact DCAG.RightDerivedComp.objIso_comp_naturality (modulePushforward B S hS D.g')
    (globalSectionsFunctor.{u + 1, u, u, u}
      (ringSheaf (smallEtaleRingedSite B S hS D.X.1 D.X.2).O)) i
    (D.isZero_rightDerived_pushforward_pulledBack
      (D.isAffineHom_g' hY hY'))
    (derivedGlobalSectionsPushforwardIso B S hS D.g' i) ν

variable (hg' : yoneda.relativelyRepresentable D.g'.hom)
  (V₀ : SmallEtale B S hS D.Y.1) [IsIso V₀.obj.hom]
  (V₀' : SmallEtale B S hS D.Y'.1) [IsIso V₀'.obj.hom]

/-- On sections over a chart, the map `𝓕 ⊗_A B ⟶ g'_* 𝓕'` takes `s ⊗ (c ⊗ b b')` to `b` times the
value at `s ⊗ (c ⊗ b')`. -/
theorem pushforwardTensorAppLinear_tmul_mul (U : SmallEtale B S hS D.X.1)
    (s : D.F.val.obj (op U)) (c : chartRing B S hS D.X.1 D.X.2 U)
    (b b' : baseChartRing B S hS D.Y' V₀') :
    letI := D.chartBaseAlgebra V₀ U
    letI := baseChartAlgebra B S hS D.g V₀ V₀'
    letI := D.pushforwardSectionsModule hg' U
    D.pushforwardTensorAppLinear hg' V₀ V₀' U
        (s ⊗ₜ[chartRing B S hS D.X.1 D.X.2 U]
          (c ⊗ₜ[baseChartRing B S hS D.Y V₀] (b * b'))) =
      D.baseChangeChartBaseHom hg' V₀' U b •
        D.pushforwardTensorAppLinear hg' V₀ V₀' U
          (s ⊗ₜ[chartRing B S hS D.X.1 D.X.2 U] (c ⊗ₜ[baseChartRing B S hS D.Y V₀] b')) := by
  let := D.chartBaseAlgebra V₀ U
  let := baseChartAlgebra B S hS D.g V₀ V₀'
  let := D.chartBaseChangeChartAlgebra hg' U
  let := D.pushforwardSectionsModule hg' U
  have hring : D.chartRingTensorHom hg' V₀ V₀' U
        (c ⊗ₜ[baseChartRing B S hS D.Y V₀] (b * b')) =
      D.baseChangeChartBaseHom hg' V₀' U b •
        D.chartRingTensorHom hg' V₀ V₀' U (c ⊗ₜ[baseChartRing B S hS D.Y V₀] b') := by
    rw [D.chartRingTensorHom_tmul hg' V₀ V₀' U c (b * b'),
      D.chartRingTensorHom_tmul hg' V₀ V₀' U c b', map_mul, smul_eq_mul,
      Algebra.smul_def, Algebra.smul_def]
    ring
  have key : ∀ y : baseChartRing B S hS D.Y' V₀',
      D.pushforwardTensorAppLinear hg' V₀ V₀' U
          (s ⊗ₜ[chartRing B S hS D.X.1 D.X.2 U] (c ⊗ₜ[baseChartRing B S hS D.Y V₀] y)) =
        D.chartRingTensorHom hg' V₀ V₀' U (c ⊗ₜ[baseChartRing B S hS D.Y V₀] y) •
          D.unitSection hg' U s := fun _ ↦ rfl
  rw [key (b * b'), key b', hring, smul_eq_mul, mul_smul]

/-- On sections over a chart, the map `𝓕 ⊗_A B ⟶ g'_* 𝓕'` takes multiplication by `b` on `B` to that
on `𝓕'`. -/
theorem pushforwardTensorAppLinear_globalSmul (hV₀' : IsTerminal V₀')
    (b : baseChartRing B S hS D.Y' V₀') (U : SmallEtale B S hS D.X.1)
    (s : D.F.val.obj (op U)) (c : chartRing B S hS D.X.1 D.X.2 U)
    (b' : baseChartRing B S hS D.Y' V₀') :
    letI := D.chartBaseAlgebra V₀ U
    letI := baseChartAlgebra B S hS D.g V₀ V₀'
    letI := D.pushforwardSectionsModule hg' U
    D.pushforwardTensorAppLinear hg' V₀ V₀' U
        (s ⊗ₜ[chartRing B S hS D.X.1 D.X.2 U]
          (c ⊗ₜ[baseChartRing B S hS D.Y V₀] (b * b'))) =
      (globalSmul _ (baseChartGlobalSectionRingHom B S hS D.f' hV₀' b)
          D.pulledBack).val.app (op (D.baseChangeChart hg' U))
        (D.pushforwardTensorAppLinear hg' V₀ V₀' U
          (s ⊗ₜ[chartRing B S hS D.X.1 D.X.2 U]
            (c ⊗ₜ[baseChartRing B S hS D.Y V₀] b'))) := by
  let := D.chartBaseAlgebra V₀ U
  let := baseChartAlgebra B S hS D.g V₀ V₀'
  let := D.pushforwardSectionsModule hg' U
  have hb : (baseChartGlobalSectionRingHom B S hS D.f' hV₀' b).val
        (op (D.baseChangeChart hg' U)) = D.baseChangeChartBaseHom hg' V₀' U b :=
    baseChartRingHom_apply B S hS D.f' hV₀' (D.baseChangeChart hg' U) b
  rw [globalSmul_app, hb]
  exact D.pushforwardTensorAppLinear_tmul_mul hg' V₀ V₀' U s c b b'

/-- Multiplication by `b` on the `A`-module `B`. -/
def baseModuleMul (b : baseChartRing B S hS D.Y' V₀') :
    D.baseModule V₀ V₀' ⟶ D.baseModule V₀ V₀' :=
  letI := baseChartAlgebra B S hS D.g V₀ V₀'
  mulBaseMap b

/-- Multiplication on `𝓕'` by the pullback of `b ∈ B` to `X'`. -/
def pulledBackMul (hV₀' : IsTerminal V₀') (b : baseChartRing B S hS D.Y' V₀') :
    D.pulledBack ⟶ D.pulledBack :=
  globalSmul _ (baseChartGlobalSectionRingHom B S hS D.f' hV₀' b) D.pulledBack

/-- The morphism of presheaves `𝓕 ⊗_A B ⟶ g'_* 𝓕'` commutes with multiplication by `b` on the
elements `s ⊗ n`. -/
theorem pushforwardTensorApp_globalSmul_tmul (hV₀' : IsTerminal V₀')
    (b : baseChartRing B S hS D.Y' V₀') {W : (SmallEtale B S hS D.X.1)ᵒᵖ}
    (s : D.F.val.obj W)
    (n : ((DCAG.PresheafOfModules.ChangeOfRings.changeOfRings
        (geometricCoefficientMap B S hS D.f V₀)).obj
      ((DCAG.TensorByBaseModule.constantModulePresheaf
        (baseChartRing B S hS D.Y V₀)).obj (D.baseModule V₀ V₀'))).obj W) :
    (((tensorByBaseModulePresheafOfHom (baseChartRing B S hS D.Y V₀)
              (SmallEtale.topology B S hS D.X.1) (structureSheaf B S hS D.X.1 D.X.2) D.F
              (geometricCoefficientMap B S hS D.f V₀)).map (D.baseModuleMul V₀ V₀' b) ≫
          D.pushforwardTensorComparison hg' V₀ V₀').app W).hom (s ⊗ₜ n) =
      ((D.pushforwardTensorComparison hg' V₀ V₀' ≫
          (PresheafOfModules.restrictScalars
              (𝟙 (DCAG.TensorByBaseModule.ringSheaf (SmallEtale.topology B S hS D.X.1)
                (structureSheaf B S hS D.X.1 D.X.2)).obj)).map
            ((SheafOfModules.forget _).map
              ((smallBaseChangeModulePushforward B S hS D.g' hg').map
                (D.pulledBackMul V₀' hV₀' b)))).app W).hom (s ⊗ₜ n) := by
  let := ((geometricCoefficientMap B S hS D.f V₀).app W).hom.toAlgebra
  let : Module (((structureSheaf B S hS D.X.1 D.X.2).obj ⋙
        forget₂ CommRingCat.{u} RingCat.{u}).obj W) (D.F.val.obj W) :=
    (D.F.val.obj W).isModule
  let : Module ((DCAG.TensorByBaseModule.constantRingPresheaf
        (C := SmallEtale B S hS D.X.1) (baseChartRing B S hS D.Y V₀)).obj W)
      (((DCAG.TensorByBaseModule.constantModulePresheaf
        (baseChartRing B S hS D.Y V₀)).obj (D.baseModule V₀ V₀')).obj W) :=
    (((DCAG.TensorByBaseModule.constantModulePresheaf
      (baseChartRing B S hS D.Y V₀)).obj (D.baseModule V₀ V₀')).obj W).isModule
  let : Module (((structureSheaf B S hS D.X.1 D.X.2).obj ⋙
        forget₂ CommRingCat.{u} RingCat.{u}).obj W)
      ((structureSheaf B S hS D.X.1 D.X.2).obj.obj W ⊗[
          (DCAG.TensorByBaseModule.constantRingPresheaf
            (C := SmallEtale B S hS D.X.1) (baseChartRing B S hS D.Y V₀)).obj W]
        (((DCAG.TensorByBaseModule.constantModulePresheaf
          (baseChartRing B S hS D.Y V₀)).obj (D.baseModule V₀ V₀')).obj W)) :=
    (((DCAG.PresheafOfModules.ChangeOfRings.changeOfRings
        (geometricCoefficientMap B S hS D.f V₀)).obj
      ((DCAG.TensorByBaseModule.constantModulePresheaf
        (baseChartRing B S hS D.Y V₀)).obj (D.baseModule V₀ V₀'))).obj W).isModule
  let : Module ((structureSheaf B S hS D.X.1 D.X.2).obj.obj W) (D.F.val.obj W) :=
    (D.F.val.obj W).isModule
  induction n using TensorProduct.inductionOn with
  | add x y hx hy =>
    exact ((congrArg _ (TensorProduct.tmul_add s x y)).trans (map_add _ _ _)).trans
      ((congrArg₂ (· + ·) hx hy).trans
        (((congrArg _ (TensorProduct.tmul_add s x y)).trans (map_add _ _ _)).symm))
  | tmul c b' =>
    exact D.pushforwardTensorAppLinear_globalSmul hg' V₀ V₀' hV₀' b W.unop s c b'

/-- The morphism of presheaves `𝓕 ⊗_A B ⟶ g'_* 𝓕'` commutes with multiplication by `b`. -/
theorem pushforwardTensorComparison_globalSmul (hV₀' : IsTerminal V₀')
    (b : baseChartRing B S hS D.Y' V₀') :
    (tensorByBaseModulePresheafOfHom (baseChartRing B S hS D.Y V₀)
          (SmallEtale.topology B S hS D.X.1) (structureSheaf B S hS D.X.1 D.X.2) D.F
          (geometricCoefficientMap B S hS D.f V₀)).map (D.baseModuleMul V₀ V₀' b) ≫
        D.pushforwardTensorComparison hg' V₀ V₀' =
      D.pushforwardTensorComparison hg' V₀ V₀' ≫
        (PresheafOfModules.restrictScalars
            (𝟙 (DCAG.TensorByBaseModule.ringSheaf (SmallEtale.topology B S hS D.X.1)
              (structureSheaf B S hS D.X.1 D.X.2)).obj)).map
          ((SheafOfModules.forget _).map
            ((smallBaseChangeModulePushforward B S hS D.g' hg').map
              (D.pulledBackMul V₀' hV₀' b))) := by
  refine PresheafOfModules.hom_ext fun W ↦ ModuleCat.hom_ext (LinearMap.ext fun t ↦ ?_)
  induction t using TensorProduct.inductionOn with
  | add x y hx hy =>
    exact (map_add _ x y).trans ((congrArg₂ (· + ·) hx hy).trans (map_add _ x y).symm)
  | tmul s n => exact D.pushforwardTensorApp_globalSmul_tmul hg' V₀ V₀' hV₀' b s n

/-- The isomorphism `𝓕 ⊗_A B ≅ g'_* 𝓕'` is adjoint to the morphism of presheaves. -/
theorem pushforwardTensorIso_hom (_hV₀' : IsTerminal V₀')
    [IsAffine (chartScheme V₀)] [IsAffine (chartScheme V₀')] :
    (D.pushforwardTensorIso hg' V₀ V₀').hom =
      (PresheafOfModules.sheafificationHomEquiv.{u}
        (𝟙 (DCAG.TensorByBaseModule.ringSheaf (SmallEtale.topology B S hS D.X.1)
          (structureSheaf B S hS D.X.1 D.X.2)).obj)).symm
        (D.pushforwardTensorComparison hg' V₀ V₀') :=
  rfl

/-- The isomorphism `pr_* pr^* 𝓕 ≅ 𝓕 ⊗_A B` is the sheafification of the comparison of presheaves,
followed by the counit. -/
theorem pushforwardTensorIso_hom_eq_map_comp_counit (hV₀' : IsTerminal V₀')
    [IsAffine (chartScheme V₀)] [IsAffine (chartScheme V₀')] :
    (D.pushforwardTensorIso hg' V₀ V₀').hom =
    (PresheafOfModules.sheafification.{u}
        (𝟙 (DCAG.TensorByBaseModule.ringSheaf (SmallEtale.topology B S hS D.X.1)
          (structureSheaf B S hS D.X.1 D.X.2)).obj)).map
        (D.pushforwardTensorComparison hg' V₀ V₀') ≫
      (PresheafOfModules.sheafificationAdjunction.{u}
        (𝟙 (DCAG.TensorByBaseModule.ringSheaf (SmallEtale.topology B S hS D.X.1)
          (structureSheaf B S hS D.X.1 D.X.2)).obj)).counit.app
        (D.pushforwardPulledBack hg') := by
  have hHE : (PresheafOfModules.sheafificationHomEquiv.{u}
        (𝟙 (DCAG.TensorByBaseModule.ringSheaf (SmallEtale.topology B S hS D.X.1)
          (structureSheaf B S hS D.X.1 D.X.2)).obj)
        (P := (tensorByBaseModulePresheafOfHom (baseChartRing B S hS D.Y V₀)
          (SmallEtale.topology B S hS D.X.1) (structureSheaf B S hS D.X.1 D.X.2) D.F
          (geometricCoefficientMap B S hS D.f V₀)).obj (D.baseModule V₀ V₀'))
        (F := D.pushforwardPulledBack hg')) =
      (PresheafOfModules.sheafificationAdjunction.{u}
        (𝟙 (DCAG.TensorByBaseModule.ringSheaf (SmallEtale.topology B S hS D.X.1)
          (structureSheaf B S hS D.X.1 D.X.2)).obj)).homEquiv _ _ :=
    Equiv.ext fun _ ↦ rfl
  rw [D.pushforwardTensorIso_hom hg' V₀ V₀' hV₀', hHE]
  exact Adjunction.homEquiv_counit _ _ _ _

/-- The isomorphism `𝓕 ⊗_A B ≅ g'_* 𝓕'` commutes with multiplication by `b`. -/
theorem pushforwardTensorIso_globalSmul (hV₀' : IsTerminal V₀')
    [IsAffine (chartScheme V₀)] [IsAffine (chartScheme V₀')]
    (b : baseChartRing B S hS D.Y' V₀') :
    (tensorByBaseModuleOfHom (baseChartRing B S hS D.Y V₀)
          (SmallEtale.topology B S hS D.X.1) (structureSheaf B S hS D.X.1 D.X.2) D.F
          (geometricCoefficientMap B S hS D.f V₀)).map (D.baseModuleMul V₀ V₀' b) ≫
        (D.pushforwardTensorIso hg' V₀ V₀').hom =
      (D.pushforwardTensorIso hg' V₀ V₀').hom ≫
        (smallBaseChangeModulePushforward B S hS D.g' hg').map (D.pulledBackMul V₀' hV₀' b) := by
  have hhom := D.pushforwardTensorIso_hom_eq_map_comp_counit hg' V₀ V₀' hV₀'
  have hmap : (tensorByBaseModuleOfHom (baseChartRing B S hS D.Y V₀)
        (SmallEtale.topology B S hS D.X.1) (structureSheaf B S hS D.X.1 D.X.2) D.F
        (geometricCoefficientMap B S hS D.f V₀)).map (D.baseModuleMul V₀ V₀' b) =
      (PresheafOfModules.sheafification.{u}
        (𝟙 (DCAG.TensorByBaseModule.ringSheaf (SmallEtale.topology B S hS D.X.1)
          (structureSheaf B S hS D.X.1 D.X.2)).obj)).map
        ((tensorByBaseModulePresheafOfHom (baseChartRing B S hS D.Y V₀)
          (SmallEtale.topology B S hS D.X.1) (structureSheaf B S hS D.X.1 D.X.2) D.F
          (geometricCoefficientMap B S hS D.f V₀)).map (D.baseModuleMul V₀ V₀' b)) := rfl
  have hnat := (PresheafOfModules.sheafificationAdjunction.{u}
    (𝟙 (DCAG.TensorByBaseModule.ringSheaf (SmallEtale.topology B S hS D.X.1)
      (structureSheaf B S hS D.X.1 D.X.2)).obj)).counit.naturality
      ((smallBaseChangeModulePushforward B S hS D.g' hg').map (D.pulledBackMul V₀' hV₀' b))
  have h1 := Functor.map_comm (PresheafOfModules.sheafification.{u}
    (𝟙 (DCAG.TensorByBaseModule.ringSheaf (SmallEtale.topology B S hS D.X.1)
      (structureSheaf B S hS D.X.1 D.X.2)).obj))
    (D.pushforwardTensorComparison_globalSmul hg' V₀ V₀' hV₀' b)
  rw [hmap, hhom]
  exact endComm_comp h1 hnat

omit [IsIso V₀'.obj.hom] in
/-- The isomorphism between the two forms of `𝓕 ⊗_A B` commutes with multiplication by `b`, after
any functor. -/
theorem map_tensorByBaseChartModule_baseModuleMul_comm {E : Type (u + 2)} [Category.{u + 1} E]
    (hV₀ : IsTerminal V₀)
    (G : Modules.{u, u} B S hS D.X.1 D.X.2 ⥤ E) (b : baseChartRing B S hS D.Y' V₀') :
    G.map ((tensorByBaseChartModule B S hS D.f hV₀ D.F).map (D.baseModuleMul V₀ V₀' b)) ≫
        G.map (Functor.eqToIsoObj (tensorByBaseChartModule_eq B S hS D.f hV₀ D.F)
          (D.baseModule V₀ V₀')).hom =
      G.map (Functor.eqToIsoObj (tensorByBaseChartModule_eq B S hS D.f hV₀ D.F)
          (D.baseModule V₀ V₀')).hom ≫
        G.map ((tensorByBaseModuleOfHom (baseChartRing B S hS D.Y V₀)
          (SmallEtale.topology B S hS D.X.1) (structureSheaf B S hS D.X.1 D.X.2) D.F
          (geometricCoefficientMap B S hS D.f V₀)).map (D.baseModuleMul V₀ V₀' b)) :=
  Functor.map_comm G
    (Functor.eqToIsoObj_comm (tensorByBaseChartModule_eq B S hS D.f hV₀ D.F)
      (D.baseModuleMul V₀ V₀' b))

/-- The isomorphism `𝓕 ⊗_A B ≅ g'_* 𝓕'` commutes with multiplication by `b`, after any functor. -/
theorem map_pushforwardTensorIso_globalSmul_comm {E : Type (u + 2)} [Category.{u + 1} E]
    (hV₀' : IsTerminal V₀')
    [IsAffine (chartScheme V₀)] [IsAffine (chartScheme V₀')]
    (G : Modules.{u, u} B S hS D.X.1 D.X.2 ⥤ E) (b : baseChartRing B S hS D.Y' V₀') :
    G.map ((tensorByBaseModuleOfHom (baseChartRing B S hS D.Y V₀)
          (SmallEtale.topology B S hS D.X.1) (structureSheaf B S hS D.X.1 D.X.2) D.F
          (geometricCoefficientMap B S hS D.f V₀)).map (D.baseModuleMul V₀ V₀' b)) ≫
        G.map (D.pushforwardTensorIso hg' V₀ V₀').hom =
      G.map (D.pushforwardTensorIso hg' V₀ V₀').hom ≫
        G.map ((smallBaseChangeModulePushforward B S hS D.g' hg').map
          (D.pulledBackMul V₀' hV₀' b)) :=
  Functor.map_comm G (D.pushforwardTensorIso_globalSmul hg' V₀ V₀' hV₀' b)

omit [IsIso V₀'.obj.hom] in
/-- The isomorphism between the two forms of `g'_* 𝓕'` commutes with multiplication by `b`, after
any functor. -/
theorem map_modulePushforwardChartIso_inv_globalSmul_comm {E : Type (u + 2)} [Category.{u + 1} E]
    (hV₀' : IsTerminal V₀')
    (G : Modules.{u, u} B S hS D.X.1 D.X.2 ⥤ E) (b : baseChartRing B S hS D.Y' V₀') :
    G.map ((smallBaseChangeModulePushforward B S hS D.g' hg').map
          (D.pulledBackMul V₀' hV₀' b)) ≫
        G.map ((modulePushforwardChartIso B S hS D.g' hg').app D.pulledBack).inv =
      G.map ((modulePushforwardChartIso B S hS D.g' hg').app D.pulledBack).inv ≫
        G.map ((modulePushforward B S hS D.g').map (D.pulledBackMul V₀' hV₀' b)) :=
  Functor.map_comm G
    (Iso.comm_inv ((modulePushforwardChartIso B S hS D.g' hg').app D.pulledBack)
      ((modulePushforwardChartIso B S hS D.g' hg').hom.naturality
        (D.pulledBackMul V₀' hV₀' b)))

omit [IsIso V₀'.obj.hom] in
/-- The isomorphism `H^i(X', 𝓕') ≅ H^i(X, g'_* 𝓕')` commutes with multiplication by `b`, after any
functor. -/
theorem map_cohomologyPushforwardIso_inv_globalSmul_comm {E : Type (u + 2)} [Category.{u + 1} E]
    (hg : IsFlat B S hS D.g.hom)
    (hY : IsAffineSpace B S hS D.Y.1) (hY' : IsAffineSpace B S hS D.Y'.1)
    (hV₀' : IsTerminal V₀') (i : ℕ)
    (G : ModuleCat.{u + 1} (RingCat.sectionsSubring
      (ringSheaf (smallEtaleRingedSite B S hS D.X.1 D.X.2).O).obj) ⥤ E)
    (b : baseChartRing B S hS D.Y' V₀') :
    have := hasInjectiveResolutions_modules B S hS D.X.1 D.X.2
    have := hasInjectiveResolutions_modules B S hS D.X'.1 D.X'.2
    have := enoughInjectives_modules B S hS D.X.1 D.X.2
    G.map (((globalSectionsFunctor.{u + 1, u, u, u}
            (ringSheaf (smallEtaleRingedSite B S hS D.X.1 D.X.2).O)).rightDerived i).map
          ((modulePushforward B S hS D.g').map (D.pulledBackMul V₀' hV₀' b))) ≫
        G.map (D.cohomologyPushforwardIso hg hY hY' i).inv =
      G.map (D.cohomologyPushforwardIso hg hY hY' i).inv ≫
        G.map ((((globalSectionsFunctor.{u + 1, u, u, u}
              (ringSheaf (smallEtaleRingedSite B S hS D.X'.1 D.X'.2).O)).rightDerived i ⋙
            globalSectionsRestrictScalars B S hS D.g').map (D.pulledBackMul V₀' hV₀' b))) :=
  have _h1 := hasInjectiveResolutions_modules B S hS D.X.1 D.X.2
  have _h2 := hasInjectiveResolutions_modules B S hS D.X'.1 D.X'.2
  have _h3 := enoughInjectives_modules B S hS D.X.1 D.X.2
  Functor.map_comm G
    (Iso.comm_inv (D.cohomologyPushforwardIso hg hY hY' i)
      (D.cohomologyPushforwardIso_naturality hg hY hY' i (D.pulledBackMul V₀' hV₀' b)))

end BaseChangeDiagram

end AlgebraicGeometry.Space
