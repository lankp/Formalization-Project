/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/FlatAffineCohomologyBaseChangeCanonicalPartTwo.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules, docstrings.
-/
module

public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.FlatAffineCohomologyBaseChangeBLinear
import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.FlatAffineCohomologyBaseChangeCanonical
import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.FlatAffineCohomologyBaseChangeTranspose

/-!
# Flat base change over affine bases is linear over the new ring

The `A`-linear isomorphism `H^i(X, 𝓕) ⊗_A B ≅ H^i(X', 𝓕')` commutes with the actions of `B`. The map
`chartTensorToSource` compares the tensor product over the rings `A` and `B` of the charts with that
over the rings of global functions.

## References

* [Stacks Project, Tag 073K](https://stacks.math.columbia.edu/tag/073K)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite TensorProduct
open DCAG.Cohomology.SiteModules
open DCAG.FlatDevissage
open DCAG.SheafOfModules.Tensor (ringSheaf)
open DCAG.TensorByBaseModule hiding ringSheaf
open scoped ChangeOfRings

attribute [local instance 5000] SheafOfModules.instAbelian
attribute [local instance] AlgebraicGeometry.RingedSite.globalSectionsCommRing

universe u

/-- If `s = s'`, then `s ⊗ m = s' ⊗ m`. -/
theorem ModuleCat.extendScalars_tmul_congr_left {R : Type u} {S : Type u} [CommRing R]
    [CommRing S] (f : R →+* S) {M : ModuleCat.{u} R} {s s' : S} (h : s = s') (m : M) :
    (s ⊗ₜ[R, f] m : (ModuleCat.extendScalars f).obj M) = s' ⊗ₜ[R, f] m :=
  congrArg (fun t ↦ (t ⊗ₜ[R, f] m : (ModuleCat.extendScalars f).obj M)) h

namespace AlgebraicGeometry.Space

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

namespace BaseChangeDiagram

variable (D : BaseChangeDiagram B S hS) (V₀ : SmallEtale B S hS D.Y.1) [IsIso V₀.obj.hom]
  (V₀' : SmallEtale B S hS D.Y'.1) [IsIso V₀'.obj.hom]

/-- The isomorphism `𝓕 ⊗_A B ≅ g'_* 𝓕'` commutes with multiplication by `b`, on the cohomology. -/
theorem map_pushforwardTensorChartIso_globalSmul_comm
    (hg' : yoneda.relativelyRepresentable D.g'.hom)
    (hV₀ : IsTerminal V₀) (hV₀' : IsTerminal V₀')
    [IsAffine (chartScheme V₀)] [IsAffine (chartScheme V₀')]
    (b : baseChartRing B S hS D.Y' V₀') (i : ℕ) :
    have := hasInjectiveResolutions_modules B S hS D.X.1 D.X.2
    (cohomologyFunctorOverBaseChart B S hS D.f hV₀ i).map
          ((tensorByBaseChartModule B S hS D.f hV₀ D.F).map (D.baseModuleMul V₀ V₀' b)) ≫
        (cohomologyFunctorOverBaseChart B S hS D.f hV₀ i).map
          (D.pushforwardTensorChartIso hg' V₀ V₀' hV₀).hom =
      (cohomologyFunctorOverBaseChart B S hS D.f hV₀ i).map
          (D.pushforwardTensorChartIso hg' V₀ V₀' hV₀).hom ≫
        (cohomologyFunctorOverBaseChart B S hS D.f hV₀ i).map
          ((smallBaseChangeModulePushforward B S hS D.g' hg').map
            (D.pulledBackMul V₀' hV₀' b)) := by
  have := hasInjectiveResolutions_modules B S hS D.X.1 D.X.2
  have hiso : D.pushforwardTensorChartIso hg' V₀ V₀' hV₀ =
      Functor.eqToIsoObj (tensorByBaseChartModule_eq B S hS D.f hV₀ D.F)
          (D.baseModule V₀ V₀') ≪≫
        D.pushforwardTensorIso hg' V₀ V₀' := rfl
  have hsplit : (cohomologyFunctorOverBaseChart B S hS D.f hV₀ i).map
        (D.pushforwardTensorChartIso hg' V₀ V₀' hV₀).hom =
      (cohomologyFunctorOverBaseChart B S hS D.f hV₀ i).map
          (Functor.eqToIsoObj (tensorByBaseChartModule_eq B S hS D.f hV₀ D.F)
            (D.baseModule V₀ V₀')).hom ≫
        (cohomologyFunctorOverBaseChart B S hS D.f hV₀ i).map
          (D.pushforwardTensorIso hg' V₀ V₀').hom :=
    (congrArg (fun z ↦ (cohomologyFunctorOverBaseChart B S hS D.f hV₀ i).map (Iso.hom z))
      hiso).trans ((cohomologyFunctorOverBaseChart B S hS D.f hV₀ i).map_comp _ _)
  rw [hsplit]
  exact endComm_comp
    (D.map_tensorByBaseChartModule_baseModuleMul_comm V₀ V₀' hV₀
      (cohomologyFunctorOverBaseChart B S hS D.f hV₀ i) b)
    (D.map_pushforwardTensorIso_globalSmul_comm hg' V₀ V₀' hV₀'
      (cohomologyFunctorOverBaseChart B S hS D.f hV₀ i) b)

/-- The isomorphism `H^i(X, 𝓕) ⊗_A B ≅ H^i(X', 𝓕')` commutes with multiplication by `b`. -/
theorem affineCohomologyBaseChangeIso_globalSmul
    (hg : IsFlat B S hS D.g.hom) (hqc : IsQuasiCompact B S hS D.f.hom)
    (hqs : IsQuasiSeparated B S hS D.f.hom)
    [IsAffine (chartScheme V₀)] [IsAffine (chartScheme V₀')] (i : ℕ)
    (b : baseChartRing B S hS D.Y' V₀') :
    have := hasInjectiveResolutions_modules B S hS D.X.1 D.X.2
    have := hasInjectiveResolutions_modules B S hS D.X'.1 D.X'.2
    have := enoughInjectives_modules B S hS D.X.1 D.X.2
    (tensorLeftFunctor.{u, u + 1, u} (D.affineCohomologyOverBaseChart V₀ i)).map
          (D.baseModuleMul V₀ V₀' b) ≫
        (D.affineCohomologyBaseChangeIso hg hqc hqs V₀ V₀' i).hom =
      (D.affineCohomologyBaseChangeIso hg hqc hqs V₀ V₀' i).hom ≫
        (baseChartRestrictScalars B S hS D.Y (isTerminalOfIsIsoChart B S hS D.Y V₀)).map
          ((globalSectionsRestrictScalars B S hS D.f' ⋙
              globalSectionsRestrictScalars B S hS D.g).map
            (((globalSectionsFunctor.{u + 1, u, u, u}
              (ringSheaf (smallEtaleRingedSite B S hS D.X'.1 D.X'.2).O)).rightDerived
                i).map (D.pulledBackMul V₀'
                  (isTerminalOfIsIsoChart B S hS D.Y' V₀') b))) := by
  have h1 := hasInjectiveResolutions_modules B S hS D.X.1 D.X.2
  have h2 := hasInjectiveResolutions_modules B S hS D.X'.1 D.X'.2
  have h3 := enoughInjectives_modules B S hS D.X.1 D.X.2
  let hV₀ : IsTerminal V₀ := isTerminalOfIsIsoChart B S hS D.Y V₀
  let hV₀' : IsTerminal V₀' := isTerminalOfIsIsoChart B S hS D.Y' V₀'
  let hY : IsAffineSpace B S hS D.Y.1 := isAffineSpace_of_isIso_chart B S hS D.Y V₀
  let hY' : IsAffineSpace B S hS D.Y'.1 := isAffineSpace_of_isIso_chart B S hS D.Y' V₀'
  let hg' : yoneda.relativelyRepresentable D.g'.hom := D.relativelyRepresentable_g' hY hY'
  let hXqc : IsQuasiCompactSpace B S hS D.X.1 :=
    isQuasiCompactSpace_of_isQuasiCompact_of_isAffineSpace B S hS D.f.hom hY hqc
  let hXqs : IsAbsolutelyQuasiSeparated B S hS D.X.1 :=
    isAbsolutelyQuasiSeparated_of_isQuasiSeparated_of_isAffineSpace B S hS D.f.hom
      D.X.property hY hqs
  have hS5 := D.map_cohomologyPushforwardIso_inv_globalSmul_comm V₀' hg hY hY' hV₀' i
    (globalSectionsRestrictScalars B S hS D.f ⋙ baseChartRestrictScalars B S hS D.Y hV₀) b
  have hS6 := Functor.map_comm (baseChartRestrictScalars B S hS D.Y hV₀)
    (D.restrictScalarsSquareIso.hom.naturality
      (((globalSectionsFunctor.{u + 1, u, u, u}
        (ringSheaf (smallEtaleRingedSite B S hS D.X'.1 D.X'.2).O)).rightDerived i).map
          (D.pulledBackMul V₀' hV₀' b)))
  rw [D.affineCohomologyBaseChangeIso_hom V₀ V₀' hg hqc hqs i]
  exact endComm_comp
    (tensorLeftObjIso_comm (cohomologyTensorFunctorUnitIso B S hS D.f hV₀ D.F i).symm
      (D.baseModuleMul V₀ V₀' b))
    (endComm_comp ((cohomologyTensorComparison B S hS D.f hV₀ hXqc hXqs D.F i).naturality
        (D.baseModuleMul V₀ V₀' b))
      (endComm_comp (D.map_pushforwardTensorChartIso_globalSmul_comm V₀ V₀' hg' hV₀ hV₀' b i)
        (endComm_comp (D.map_modulePushforwardChartIso_inv_globalSmul_comm hg' V₀' hV₀'
            (cohomologyFunctorOverBaseChart B S hS D.f hV₀ i) b)
          (endComm_comp hS5 hS6))))

omit [IsIso V₀.obj.hom] [IsIso V₀'.obj.hom] in
/-- Multiplication by `b` on `𝓕'` induces multiplication by `b` on `H^i(X', 𝓕')`. -/
theorem pulledBackMul_targetOverBaseChart_apply
    [HasInjectiveResolutions (Modules.{u, u} B S hS D.X'.1 D.X'.2)]
    (hV₀ : IsTerminal V₀) (hV₀' : IsTerminal V₀') (i : ℕ)
    (b : baseChartRing B S hS D.Y' V₀')
    (y : (cohomologyFunctorOverBaseChart B S hS D.f' hV₀' i).obj D.pulledBack) :
    ((baseChartRestrictScalars B S hS D.Y hV₀).map
        ((globalSectionsRestrictScalars B S hS D.f' ⋙
            globalSectionsRestrictScalars B S hS D.g).map
          (((globalSectionsFunctor.{u + 1, u, u, u}
            (ringSheaf (smallEtaleRingedSite B S hS D.X'.1 D.X'.2).O)).rightDerived
              i).map (D.pulledBackMul V₀' hV₀' b)))).hom y = b • y := by
  have key : (((globalSectionsFunctor.{u + 1, u, u, u}
        (ringSheaf (smallEtaleRingedSite B S hS D.X'.1 D.X'.2).O)).rightDerived i).map
          (D.pulledBackMul V₀' hV₀' b)) =
      (baseChartGlobalSectionRingHom B S hS D.f' hV₀' b) • 𝟙 _ :=
    rightDerived_globalSections_map_globalSmul B S hS D.X'
      (baseChartGlobalSectionRingHom B S hS D.f' hV₀' b) D.pulledBack i
  exact congrArg (fun m : (((globalSectionsFunctor.{u + 1, u, u, u}
      (ringSheaf (smallEtaleRingedSite B S hS D.X'.1 D.X'.2).O)).rightDerived i).obj
        D.pulledBack ⟶
      ((globalSectionsFunctor.{u + 1, u, u, u}
        (ringSheaf (smallEtaleRingedSite B S hS D.X'.1 D.X'.2).O)).rightDerived i).obj
          D.pulledBack) ↦ ModuleCat.Hom.hom m y) key

/-- The isomorphism `H^i(X, 𝓕) ⊗_A B ≅ H^i(X', 𝓕')` takes `h ⊗ b c` to `b` times the image of `h ⊗
c`. -/
theorem affineCohomologyBaseChangeIso_hom_tmul_mul
    (hg : IsFlat B S hS D.g.hom) (hqc : IsQuasiCompact B S hS D.f.hom)
    (hqs : IsQuasiSeparated B S hS D.f.hom)
    [IsAffine (chartScheme V₀)] [IsAffine (chartScheme V₀')] (i : ℕ)
    (b c : baseChartRing B S hS D.Y' V₀')
    (x : D.affineCohomologyOverBaseChart V₀ i) :
    have := hasInjectiveResolutions_modules B S hS D.X.1 D.X.2
    have := hasInjectiveResolutions_modules B S hS D.X'.1 D.X'.2
    have := enoughInjectives_modules B S hS D.X.1 D.X.2
    letI : Module (baseChartRing B S hS D.Y' V₀')
        ↥(D.affineCohomologyTargetOverBaseChart V₀ i) :=
      ((baseChartRestrictScalars B S hS D.Y'
        (isTerminalOfIsIsoChart B S hS D.Y' V₀')).obj (D.affineCohomologyTarget i)).isModule
    (D.affineCohomologyBaseChangeIso hg hqc hqs V₀ V₀' i).hom.hom
        (x ⊗ₜ[baseChartRing B S hS D.Y V₀] (b * c)) =
      b • (D.affineCohomologyBaseChangeIso hg hqc hqs V₀ V₀' i).hom.hom
        (x ⊗ₜ[baseChartRing B S hS D.Y V₀] c) := by
  have h1 := hasInjectiveResolutions_modules B S hS D.X.1 D.X.2
  have h2 := hasInjectiveResolutions_modules B S hS D.X'.1 D.X'.2
  have h3 := enoughInjectives_modules B S hS D.X.1 D.X.2
  exact (DFunLike.congr_fun
      (congrArg ModuleCat.Hom.hom
        (D.affineCohomologyBaseChangeIso_globalSmul V₀ V₀' hg hqc hqs i b))
      ((x ⊗ₜ[baseChartRing B S hS D.Y V₀] c :
        ↥((tensorLeftFunctor.{u, u + 1, u} (D.affineCohomologyOverBaseChart V₀ i)).obj
          (D.baseModule V₀ V₀'))))).trans
    (D.pulledBackMul_targetOverBaseChart_apply V₀ V₀' (isTerminalOfIsIsoChart B S hS D.Y V₀)
      (isTerminalOfIsIsoChart B S hS D.Y' V₀') i b _)

omit [IsIso V₀'.obj.hom] in
/-- The homomorphism `B ⟶ Γ(Y', 𝒪_{Y'})` takes `a • b` to the image of `a` times that of `b`. -/
theorem baseChartBaseRingHom_smul (hV₀ : IsTerminal V₀) (hV₀' : IsTerminal V₀')
    (a : baseChartRing B S hS D.Y V₀) (b : baseChartRing B S hS D.Y' V₀') :
    letI := baseChartAlgebra B S hS D.g V₀ V₀'
    baseChartBaseRingHom B S hS D.Y' hV₀' (a • b) =
      globalSectionsRingHomSite B S hS D.g (baseChartBaseRingHom B S hS D.Y hV₀ a) *
        baseChartBaseRingHom B S hS D.Y' hV₀' b := by
  let _ := baseChartAlgebra B S hS D.g V₀ V₀'
  change baseChartBaseRingHom B S hS D.Y' hV₀'
      (algebraMap (baseChartRing B S hS D.Y V₀) (baseChartRing B S hS D.Y' V₀') a * b) = _
  rw [map_mul, D.baseChartBaseRingHom_algebraMap V₀ V₀' hV₀ hV₀' a]

/-- The additive map `h ↦ 1 ⊗ h` from `H^i(X, 𝓕)` to `Γ(Y', 𝒪_{Y'}) ⊗ H^i(X, 𝓕)`. -/
def affineCohomologySourceUnit (i : ℕ) :
    have := hasInjectiveResolutions_modules B S hS D.X.1 D.X.2
    ↥(D.affineCohomologyOverBase i) →+ ↥(D.affineCohomologySource i) :=
  have := hasInjectiveResolutions_modules B S hS D.X.1 D.X.2
  (((ModuleCat.extendRestrictScalarsAdj.{u + 1, u + 1, u + 1}
    (globalSectionsRingHomSite B S hS D.g)).unit.app
      (D.affineCohomologyOverBase i)).hom : _ →ₗ[_] _).toAddMonoidHom

/-- The map `h ↦ 1 ⊗ h` is `Γ(Y, 𝒪_Y)`-linear. -/
theorem affineCohomologySourceUnit_smul (i : ℕ)
    (t : RingCat.sectionsSubring
      (ringSheaf (smallEtaleRingedSite B S hS D.Y.1 D.Y.2).O).obj)
    (x : have := hasInjectiveResolutions_modules B S hS D.X.1 D.X.2
      ↥(D.affineCohomologyOverBase i)) :
    have := hasInjectiveResolutions_modules B S hS D.X.1 D.X.2
    D.affineCohomologySourceUnit i (t • x) =
      globalSectionsRingHomSite B S hS D.g t • D.affineCohomologySourceUnit i x :=
  have := hasInjectiveResolutions_modules B S hS D.X.1 D.X.2
  ((ModuleCat.extendRestrictScalarsAdj.{u + 1, u + 1, u + 1}
    (globalSectionsRingHomSite B S hS D.g)).unit.app
      (D.affineCohomologyOverBase i)).hom.map_smul t x

omit [IsIso V₀'.obj.hom] in
/-- The map `(h, b) ↦ b · (1 ⊗ h)` is balanced over `A`. -/
theorem baseChartSmul_affineCohomologySourceUnit (hV₀ : IsTerminal V₀)
    (hV₀' : IsTerminal V₀') (i : ℕ)
    (a : baseChartRing B S hS D.Y V₀) (b : baseChartRing B S hS D.Y' V₀')
    (x : have := hasInjectiveResolutions_modules B S hS D.X.1 D.X.2
      ↥(D.affineCohomologyOverBase i)) :
    have := hasInjectiveResolutions_modules B S hS D.X.1 D.X.2
    letI := baseChartAlgebra B S hS D.g V₀ V₀'
    baseChartBaseRingHom B S hS D.Y' hV₀' b •
        D.affineCohomologySourceUnit i (baseChartBaseRingHom B S hS D.Y hV₀ a • x) =
      baseChartBaseRingHom B S hS D.Y' hV₀' (a • b) • D.affineCohomologySourceUnit i x := by
  have := hasInjectiveResolutions_modules B S hS D.X.1 D.X.2
  refine Eq.trans (congrArg (fun y : ↥(D.affineCohomologySource i) ↦
      baseChartBaseRingHom B S hS D.Y' hV₀' b • y)
    (D.affineCohomologySourceUnit_smul i (baseChartBaseRingHom B S hS D.Y hV₀ a) x)) ?_
  refine Eq.trans (smul_smul _ _ _) ?_
  exact congrArg (fun s : RingCat.sectionsSubring
      (ringSheaf (smallEtaleRingedSite B S hS D.Y'.1 D.Y'.2).O).obj ↦
        s • D.affineCohomologySourceUnit i x)
    ((mul_comm (baseChartBaseRingHom B S hS D.Y' hV₀' b)
        (globalSectionsRingHomSite B S hS D.g
          (baseChartBaseRingHom B S hS D.Y hV₀ a))).trans
      (D.baseChartBaseRingHom_smul V₀ V₀' hV₀ hV₀' a b).symm)

/-- The additive map `H^i(X, 𝓕) ⊗_A B ⟶ Γ(Y', 𝒪_{Y'}) ⊗ H^i(X, 𝓕)` with `h ⊗ b ↦ b · (1 ⊗ h)`, where
the second tensor product is over `Γ(Y, 𝒪_Y)`. -/
def chartTensorToSource (i : ℕ) :
    have := hasInjectiveResolutions_modules B S hS D.X.1 D.X.2
    ↥((tensorLeftFunctor.{u, u + 1, u} (D.affineCohomologyOverBaseChart V₀ i)).obj
        (D.baseModule V₀ V₀')) →+ ↥(D.affineCohomologySource i) := by
  have := hasInjectiveResolutions_modules B S hS D.X.1 D.X.2
  letI hV₀ : IsTerminal V₀ := isTerminalOfIsIsoChart B S hS D.Y V₀
  letI hV₀' : IsTerminal V₀' := isTerminalOfIsIsoChart B S hS D.Y' V₀'
  letI := baseChartAlgebra B S hS D.g V₀ V₀'
  refine TensorProduct.liftAddHom (R := baseChartRing B S hS D.Y V₀)
    (M := ↥(D.affineCohomologyOverBaseChart V₀ i))
    (N := baseChartRing B S hS D.Y' V₀')
    { toFun := fun x ↦
        { toFun := fun b ↦
            baseChartBaseRingHom B S hS D.Y' hV₀' b • D.affineCohomologySourceUnit i x
          map_zero' :=
            (congrArg (· • D.affineCohomologySourceUnit i x)
              (map_zero (baseChartBaseRingHom B S hS D.Y' hV₀'))).trans (zero_smul _ _)
          map_add' := fun b₁ b₂ ↦
            (congrArg (· • D.affineCohomologySourceUnit i x)
              (map_add (baseChartBaseRingHom B S hS D.Y' hV₀') b₁ b₂)).trans
                (add_smul _ _ _) }
      map_zero' := AddMonoidHom.ext fun b ↦
        (congrArg (fun y : ↥(D.affineCohomologySource i) ↦
            baseChartBaseRingHom B S hS D.Y' hV₀' b • y)
          (map_zero (D.affineCohomologySourceUnit i))).trans (smul_zero _)
      map_add' := fun x₁ x₂ ↦ AddMonoidHom.ext fun b ↦
        (congrArg (fun y : ↥(D.affineCohomologySource i) ↦
            baseChartBaseRingHom B S hS D.Y' hV₀' b • y)
          (map_add (D.affineCohomologySourceUnit i) x₁ x₂)).trans (smul_add _ _ _) } ?_
  intro a x b
  change baseChartBaseRingHom B S hS D.Y' hV₀' b • D.affineCohomologySourceUnit i (a • x) =
    baseChartBaseRingHom B S hS D.Y' hV₀' (a • b) • D.affineCohomologySourceUnit i x
  exact D.baseChartSmul_affineCohomologySourceUnit V₀ V₀' hV₀ hV₀' i a b x

/-- The map `chartTensorToSource` takes `h ⊗ b` to `b · (1 ⊗ h)`. -/
theorem chartTensorToSource_tmul (i : ℕ)
    (x : have := hasInjectiveResolutions_modules B S hS D.X.1 D.X.2
      ↥(D.affineCohomologyOverBase i))
    (b : baseChartRing B S hS D.Y' V₀') :
    have := hasInjectiveResolutions_modules B S hS D.X.1 D.X.2
    letI := baseChartAlgebra B S hS D.g V₀ V₀'
    D.chartTensorToSource V₀ V₀' i (x ⊗ₜ[baseChartRing B S hS D.Y V₀] b) =
      baseChartBaseRingHom B S hS D.Y'
          (isTerminalOfIsIsoChart B S hS D.Y' V₀') b •
        D.affineCohomologySourceUnit i x :=
  rfl

/-- The equation `s · (1 ⊗ h) = s ⊗ h`. -/
theorem smul_affineCohomologySourceUnit (i : ℕ)
    (s : RingCat.sectionsSubring
      (ringSheaf (smallEtaleRingedSite B S hS D.Y'.1 D.Y'.2).O).obj)
    (m : have := hasInjectiveResolutions_modules B S hS D.X.1 D.X.2
      ↥(D.affineCohomologyOverBase i)) :
    have := hasInjectiveResolutions_modules B S hS D.X.1 D.X.2
    s • D.affineCohomologySourceUnit i m =
      s ⊗ₜ[RingCat.sectionsSubring
        (ringSheaf (smallEtaleRingedSite B S hS D.Y.1 D.Y.2).O).obj,
        globalSectionsRingHomSite B S hS D.g] m := by
  have := hasInjectiveResolutions_modules B S hS D.X.1 D.X.2
  exact (ModuleCat.ExtendScalars.smul_tmul
      (M := D.affineCohomologyOverBase i) (globalSectionsRingHomSite B S hS D.g) s 1 m).trans
    (ModuleCat.extendScalars_tmul_congr_left (globalSectionsRingHomSite B S hS D.g)
      (mul_one s) m)

/-- The map `chartTensorToSource` is surjective. -/
theorem chartTensorToSource_surjective (i : ℕ) :
    have := hasInjectiveResolutions_modules B S hS D.X.1 D.X.2
    Function.Surjective (D.chartTensorToSource V₀ V₀' i) := by
  have := hasInjectiveResolutions_modules B S hS D.X.1 D.X.2
  let hV₀' : IsTerminal V₀' := isTerminalOfIsIsoChart B S hS D.Y' V₀'
  let _ := baseChartAlgebra B S hS D.g V₀ V₀'
  change Function.Surjective (D.chartTensorToSource V₀ V₀' i)
  intro w
  refine TensorProduct.inductionOn
    (motive := fun w ↦ ∃ z, D.chartTensorToSource V₀ V₀' i z = w) w ?_ ?_
  · intro s m
    refine ⟨m ⊗ₜ[baseChartRing B S hS D.Y V₀]
      globalSectionsChartRingEquiv B S hS D.Y' hV₀' s, ?_⟩
    refine Eq.trans (D.chartTensorToSource_tmul V₀ V₀' i m _) ?_
    refine Eq.trans (congrArg (fun t : RingCat.sectionsSubring
        (ringSheaf (smallEtaleRingedSite B S hS D.Y'.1 D.Y'.2).O).obj ↦
          t • D.affineCohomologySourceUnit i m)
      ((globalSectionsChartRingEquiv B S hS D.Y' hV₀').symm_apply_apply s)) ?_
    exact D.smul_affineCohomologySourceUnit i s m
  · rintro w₁ w₂ ⟨z₁, e₁⟩ ⟨z₂, e₂⟩
    exact ⟨z₁ + z₂, (map_add _ _ _).trans (congrArg₂ (· + ·) e₁ e₂)⟩

end BaseChangeDiagram

end AlgebraicGeometry.Space
