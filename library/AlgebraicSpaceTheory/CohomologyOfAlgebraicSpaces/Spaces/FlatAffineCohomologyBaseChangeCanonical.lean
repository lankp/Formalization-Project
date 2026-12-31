/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/FlatAffineCohomologyBaseChangeCanonical.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings.
-/
module

public import SchemeTheory.EtaleMorphismsOfSchemes.Morphisms.Permanence
public import SchemeTheory.Divisors.NormInvertible.Recognition
public import Preliminaries.MoreOnAlgebra.Concatenation.QuasiRegularAppend
public import Preliminaries.MoreOnAlgebra.BaseChange
public import Preliminaries.DividedPowerAlgebra.TateResolution.TwistedDerivation
public import Preliminaries.DividedPowerAlgebra.TateResolution.TorComputation
public import Preliminaries.DividedPowerAlgebra.LocalCompleteIntersection.Basic
public import Preliminaries.CommutativeAlgebra.CompleteIntersection.FieldGlobalToRingMap
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.FlatAffineCohomologyBaseChangeIso

/-!
# The restriction of flat base change to the cohomology of the base

The isomorphism `H^i(X, 𝓕) ⊗_A B ≅ H^i(X', 𝓕')` of a flat base change with affine bases, composed
with `x ↦ x ⊗ 1`, is induced by the morphism `𝓕 ⟶ 𝓕 ⊗_A B ≅ g'_* 𝓕'`.

## References

* [Stacks Project, Tag 073K](https://stacks.math.columbia.edu/tag/073K)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite
open DCAG.Cohomology.SiteModules
open DCAG.FlatDevissage
open DCAG.TensorByBaseModule

attribute [local instance 5000] SheafOfModules.instAbelian
attribute [local instance] AlgebraicGeometry.RingedSite.globalSectionsCommRing

universe u w v₂ u₂ w₂

namespace DCAG.FlatDevissage

variable {A : Type u} [CommRing A]
  (Φ : ModuleCat.{u} A ⥤ ModuleCat.{max u w} A) [Φ.Additive] [Functor.Linear A Φ]

/-- The morphism `Φ(A) ⊗ M ⟶ Φ(M)` takes `x ⊗ m` to the image of `x` under `Φ` of `a ↦ a • m`. -/
theorem tensorComparisonUniv_map_spanHom {M : ModuleCat.{u} A} (m : M) :
    (tensorLeftFunctor.{u, max u w, u} (Φ.obj (unitModule A))).map (spanHom m) ≫
        (tensorComparisonUniv Φ).app M =
      (tensorComparisonUnivUnitIso Φ).hom ≫ Φ.map (spanHom m) := by
  rw [(tensorComparisonUniv Φ).naturality, tensorComparisonUniv_app_unit]

/-- For `e : H ≅ Φ(A)`, the morphism `H ⊗ M ⟶ Φ(M)` takes `x ⊗ m` to the image of `e x` under `Φ` of
`a ↦ a • m`. -/
@[reassoc]
theorem tensorLeftObjIso_map_spanHom_comp_tensorComparisonUniv {H : ModuleCat.{max u w} A}
    (e : H ≅ Φ.obj (unitModule A)) {M : ModuleCat.{u} A} (m : M) :
    (tensorLeftFunctor.{u, max u w, u} H).map (spanHom m) ≫
        ((tensorLeftObjIso e M).hom ≫ (tensorComparisonUniv Φ).app M) =
      (TensorProduct.rid A H).toModuleIso.hom ≫ e.hom ≫ Φ.map (spanHom m) := by
  have hnat : (tensorLeftFunctor.{u, max u w, u} H).map (spanHom m) ≫ (tensorLeftObjIso e M).hom =
      (tensorLeftObjIso e (unitModule A)).hom ≫
        (tensorLeftFunctor.{u, max u w, u} (Φ.obj (unitModule A))).map (spanHom m) :=
    ModuleCat.hom_ext (TensorProduct.ext' fun _ _ ↦ rfl)
  have hunit : (tensorLeftObjIso e (unitModule A)).hom ≫ (tensorComparisonUnivUnitIso Φ).hom =
      (TensorProduct.rid A H).toModuleIso.hom ≫ e.hom :=
    ModuleCat.hom_ext (TensorProduct.ext' fun x a ↦ (map_smul e.hom.hom a x).symm)
  rw [← Category.assoc, hnat, Category.assoc, tensorComparisonUniv_map_spanHom,
    ← Category.assoc, hunit]
  exact Category.assoc _ _ _

end DCAG.FlatDevissage

namespace DCAG.TensorByBaseModule

open DCAG.FlatDevissage

variable {C : Type u₂} [CategoryTheory.Category.{v₂} C] (R : Type w₂) [CommRing R]
  (J : CategoryTheory.GrothendieckTopology C)
  [J.HasSheafCompose (CategoryTheory.forget₂ CommRingCat.{w₂} RingCat.{w₂})]
  (O : CategoryTheory.Sheaf J CommRingCat.{w₂})
  (𝓕 : SheafOfModules.{w₂} (ringSheaf J O)) (θ : constantRingPresheaf (C := C) R ⟶ O.obj)
  [J.WEqualsLocallyBijective AddCommGrpCat.{w₂}]
  [CategoryTheory.HasWeakSheafify J AddCommGrpCat.{w₂}]

omit [J.HasSheafCompose (CategoryTheory.forget₂ CommRingCat.{w₂} RingCat.{w₂})] in
/-- The bijection of the sheafification adjunction is `sheafificationHomEquiv`. -/
theorem sheafificationAdjunction_homEquiv_eq (P : PresheafOfModules (ringSheaf J O).obj)
    (F : SheafOfModules.{w₂} (ringSheaf J O)) :
    (PresheafOfModules.sheafificationAdjunction (𝟙 (ringSheaf J O).obj)).homEquiv P F =
      PresheafOfModules.sheafificationHomEquiv (𝟙 (ringSheaf J O).obj) :=
  Equiv.ext fun _ ↦ rfl

omit [J.HasSheafCompose (CategoryTheory.forget₂ CommRingCat.{w₂} RingCat.{w₂})] in
/-- The morphism of sheaves of a morphism of presheaves `u ≫ ψ` with `ψ : 𝓕 ⟶ F` a morphism of
sheaves is the sheafification of `u`, followed by the counit and `ψ`. -/
theorem comp_symm_map_of_sheaf (P : PresheafOfModules (ringSheaf J O).obj)
    (F : SheafOfModules.{w₂} (ringSheaf J O))
    (ψ : 𝓕 ⟶ F)
    (u : P ⟶ (SheafOfModules.forget (ringSheaf J O) ⋙
      PresheafOfModules.restrictScalars (𝟙 (ringSheaf J O).obj)).obj 𝓕) :
    ((PresheafOfModules.sheafificationAdjunction (𝟙 (ringSheaf J O).obj)).homEquiv P F).symm
        (u ≫ (SheafOfModules.forget (ringSheaf J O) ⋙
          PresheafOfModules.restrictScalars (𝟙 (ringSheaf J O).obj)).map ψ) =
      (PresheafOfModules.sheafification (𝟙 (ringSheaf J O).obj)).map u ≫
        (PresheafOfModules.sheafificationAdjunction
          (𝟙 (ringSheaf J O).obj)).counit.app 𝓕 ≫ ψ := by
  rw [Adjunction.homEquiv_naturality_left_symm]
  refine congrArg ((PresheafOfModules.sheafification (𝟙 (ringSheaf J O).obj)).map u ≫ ·) ?_
  refine (Equiv.symm_apply_eq _).mpr ?_
  rw [Adjunction.homEquiv_unit, Functor.map_comp, ← Category.assoc,
    Adjunction.right_triangle_components, Category.id_comp]

end DCAG.TensorByBaseModule

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

namespace BaseChangeDiagram

variable {B S hS} (D : BaseChangeDiagram B S hS)
  (V₀ : SmallEtale B S hS D.Y.1) [IsIso V₀.obj.hom]
  (V₀' : SmallEtale B S hS D.Y'.1) [IsIso V₀'.obj.hom]

/-- The morphism `𝓕 ⟶ 𝓕 ⊗_A B` with `s ↦ s ⊗ 1`. -/
def tensorOneMap (hV₀ : IsTerminal V₀) :
    D.F ⟶ (tensorByBaseChartModule B S hS D.f hV₀ D.F).obj (D.baseModule V₀ V₀') :=
  (tensorByBaseChartModuleUnitIso B S hS D.f hV₀ D.F).inv ≫
    (tensorByBaseChartModule B S hS D.f hV₀ D.F).map
      (spanHom (M := D.baseModule V₀ V₀') (1 : baseChartRing B S hS D.Y' V₀'))

/-- The isomorphism `H^i(X, 𝓕) ⊗_A B ≅ H^i(X', 𝓕')` as a composite. -/
theorem affineCohomologyBaseChangeIso_hom
    (hg : IsFlat B S hS D.g.hom) (hqc : IsQuasiCompact B S hS D.f.hom)
    (hqs : IsQuasiSeparated B S hS D.f.hom)
    [IsAffine (chartScheme V₀)] [IsAffine (chartScheme V₀')] (i : ℕ) :
    letI hV₀ : IsTerminal V₀ := isTerminalOfIsIsoChart B S hS D.Y V₀
    letI hY : IsAffineSpace B S hS D.Y.1 := isAffineSpace_of_isIso_chart B S hS D.Y V₀
    letI hY' : IsAffineSpace B S hS D.Y'.1 := isAffineSpace_of_isIso_chart B S hS D.Y' V₀'
    letI hg' : yoneda.relativelyRepresentable D.g'.hom := D.relativelyRepresentable_g' hY hY'
    letI hXqc : IsQuasiCompactSpace B S hS D.X.1 :=
      isQuasiCompactSpace_of_isQuasiCompact_of_isAffineSpace B S hS D.f.hom hY hqc
    letI hXqs : IsAbsolutelyQuasiSeparated B S hS D.X.1 :=
      isAbsolutelyQuasiSeparated_of_isQuasiSeparated_of_isAffineSpace B S hS D.f.hom
        D.X.property hY hqs
    (D.affineCohomologyBaseChangeIso hg hqc hqs V₀ V₀' i).hom =
      (tensorLeftObjIso (cohomologyTensorFunctorUnitIso B S hS D.f hV₀ D.F i).symm
          (D.baseModule V₀ V₀')).hom ≫
        (cohomologyTensorComparison B S hS D.f hV₀ hXqc hXqs D.F i).app
          (D.baseModule V₀ V₀') ≫
        (cohomologyFunctorOverBaseChart B S hS D.f hV₀ i).map
          (D.pushforwardTensorChartIso hg' V₀ V₀' hV₀).hom ≫
        (cohomologyFunctorOverBaseChart B S hS D.f hV₀ i).map
          ((modulePushforwardChartIso B S hS D.g' hg').app D.pulledBack).inv ≫
        (globalSectionsRestrictScalars B S hS D.f ⋙
            baseChartRestrictScalars B S hS D.Y hV₀).map
          (D.cohomologyPushforwardIso hg hY hY' i).inv ≫
        (baseChartRestrictScalars B S hS D.Y hV₀).map
          (D.restrictScalarsSquareIso.hom.app
            (((globalSectionsFunctor.{u + 1, u, u, u}
              (DCAG.SheafOfModules.Tensor.ringSheaf
                (smallEtaleRingedSite B S hS D.X'.1 D.X'.2).O)).rightDerived
                i).obj D.pulledBack)) :=
  rfl

/-- The composite of the maps on `H^i(X, -)` of `𝓕 ≅ 𝓕 ⊗_A A`, `𝓕 ⊗_A A ⟶ 𝓕 ⊗_A B` and
`𝓕 ⊗_A B ≅ g'_* 𝓕'` is that of the composite. -/
theorem cohomologyFunctorOverBaseChart_tensorOneMap_assoc
    (hg' : yoneda.relativelyRepresentable D.g'.hom) (hV₀ : IsTerminal V₀)
    [IsAffine (chartScheme V₀)] [IsAffine (chartScheme V₀')] (i : ℕ)
    {T : ModuleCat.{u + 1} (baseChartRing B S hS D.Y V₀)}
    (r : have := hasInjectiveResolutions_modules B S hS D.X.1 D.X.2
      (cohomologyFunctorOverBaseChart B S hS D.f hV₀ i).obj (D.pushforwardPulledBack hg') ⟶ T) :
    have := hasInjectiveResolutions_modules B S hS D.X.1 D.X.2
    (cohomologyTensorFunctorUnitIso B S hS D.f hV₀ D.F i).symm.hom ≫
        (cohomologyTensorFunctor B S hS D.f hV₀ D.F i).map
          (spanHom (M := D.baseModule V₀ V₀') (1 : baseChartRing B S hS D.Y' V₀')) ≫
        (cohomologyFunctorOverBaseChart B S hS D.f hV₀ i).map
          (D.pushforwardTensorChartIso hg' V₀ V₀' hV₀).hom ≫ r =
      (cohomologyFunctorOverBaseChart B S hS D.f hV₀ i).map
          (D.tensorOneMap V₀ V₀' hV₀ ≫ (D.pushforwardTensorChartIso hg' V₀ V₀' hV₀).hom) ≫ r := by
  have h1 := hasInjectiveResolutions_modules B S hS D.X.1 D.X.2
  rw [tensorOneMap, Functor.map_comp, Functor.map_comp, Category.assoc, Category.assoc]
  rfl

/-- The isomorphism `H^i(X, 𝓕) ⊗_A B ≅ H^i(X', 𝓕')`, composed with `x ↦ x ⊗ 1`, is induced by
`𝓕 ⟶ 𝓕 ⊗_A B ≅ g'_* 𝓕'`, followed by `H^i(X, g'_* 𝓕') ≅ H^i(X', 𝓕')`. -/
theorem spanHom_comp_affineCohomologyBaseChangeIso_hom
    (hg : IsFlat B S hS D.g.hom) (hqc : IsQuasiCompact B S hS D.f.hom)
    (hqs : IsQuasiSeparated B S hS D.f.hom)
    [IsAffine (chartScheme V₀)] [IsAffine (chartScheme V₀')] (i : ℕ) :
    letI hV₀ : IsTerminal V₀ := isTerminalOfIsIsoChart B S hS D.Y V₀
    letI hY : IsAffineSpace B S hS D.Y.1 := isAffineSpace_of_isIso_chart B S hS D.Y V₀
    letI hY' : IsAffineSpace B S hS D.Y'.1 := isAffineSpace_of_isIso_chart B S hS D.Y' V₀'
    letI hg' : yoneda.relativelyRepresentable D.g'.hom := D.relativelyRepresentable_g' hY hY'
    (tensorLeftFunctor.{u, u + 1, u}
        ((cohomologyFunctorOverBaseChart B S hS D.f hV₀ i).obj D.F)).map
          (spanHom (M := D.baseModule V₀ V₀') (1 : baseChartRing B S hS D.Y' V₀')) ≫
        (D.affineCohomologyBaseChangeIso hg hqc hqs V₀ V₀' i).hom =
      (TensorProduct.rid (baseChartRing B S hS D.Y V₀)
            ((cohomologyFunctorOverBaseChart B S hS D.f hV₀ i).obj D.F)).toModuleIso.hom ≫
        (cohomologyFunctorOverBaseChart B S hS D.f hV₀ i).map
          (D.tensorOneMap V₀ V₀' hV₀ ≫ (D.pushforwardTensorChartIso hg' V₀ V₀' hV₀).hom) ≫
        (cohomologyFunctorOverBaseChart B S hS D.f hV₀ i).map
          ((modulePushforwardChartIso B S hS D.g' hg').app D.pulledBack).inv ≫
        (globalSectionsRestrictScalars B S hS D.f ⋙
            baseChartRestrictScalars B S hS D.Y hV₀).map
          (D.cohomologyPushforwardIso hg hY hY' i).inv ≫
        (baseChartRestrictScalars B S hS D.Y hV₀).map
          (D.restrictScalarsSquareIso.hom.app
            (((globalSectionsFunctor.{u + 1, u, u, u}
              (DCAG.SheafOfModules.Tensor.ringSheaf
                (smallEtaleRingedSite B S hS D.X'.1 D.X'.2).O)).rightDerived
                i).obj D.pulledBack)) := by
  have h1 := hasInjectiveResolutions_modules B S hS D.X.1 D.X.2
  have h2 := hasInjectiveResolutions_modules B S hS D.X'.1 D.X'.2
  have h3 := enoughInjectives_modules B S hS D.X.1 D.X.2
  have : Functor.Linear (baseChartRing B S hS D.Y V₀)
      (cohomologyTensorFunctor B S hS D.f
        (isTerminalOfIsIsoChart B S hS D.Y V₀) D.F i) :=
    linear_cohomologyTensorFunctor B S hS D.f
      (isTerminalOfIsIsoChart B S hS D.Y V₀) D.F i
  rw [affineCohomologyBaseChangeIso_hom]
  refine (tensorLeftObjIso_map_spanHom_comp_tensorComparisonUniv_assoc
    (cohomologyTensorFunctor B S hS D.f (isTerminalOfIsIsoChart B S hS D.Y V₀) D.F i)
    (cohomologyTensorFunctorUnitIso B S hS D.f
      (isTerminalOfIsIsoChart B S hS D.Y V₀) D.F i).symm
    (M := D.baseModule V₀ V₀') (1 : baseChartRing B S hS D.Y' V₀') _).trans ?_
  refine (Category.assoc _ _ _).trans ?_
  exact congrArg ((TensorProduct.rid (baseChartRing B S hS D.Y V₀)
      ((cohomologyFunctorOverBaseChart B S hS D.f
          (isTerminalOfIsIsoChart B S hS D.Y V₀) i).obj D.F)).toModuleIso.hom ≫ ·)
    ((Category.assoc _ _ _).trans
      (D.cohomologyFunctorOverBaseChart_tensorOneMap_assoc V₀ V₀'
        (D.relativelyRepresentable_g' (isAffineSpace_of_isIso_chart B S hS D.Y V₀)
          (isAffineSpace_of_isIso_chart B S hS D.Y' V₀'))
        (isTerminalOfIsIsoChart B S hS D.Y V₀) i _))

end BaseChangeDiagram

end AlgebraicGeometry.Space
