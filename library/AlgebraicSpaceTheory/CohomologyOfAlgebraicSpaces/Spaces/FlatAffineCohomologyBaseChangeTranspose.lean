/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/FlatAffineCohomologyBaseChangeTranspose.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings.
-/
module

public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.FlatAffineCohomologyBaseChangeBLinear
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.FlatAffineCohomologyBaseChangeIso
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.FlatAffineCohomologyBaseChangeUnitEquation
public import Preliminaries.MoreOnAlgebra.CompositeCollapseComparison

/-!
# The flat base change isomorphism on the elements `h ⊗ 1`

## References

* [Stacks Project, Tag 073K](https://stacks.math.columbia.edu/tag/073K)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite TensorProduct
open DCAG.Cohomology.SiteModules
open DCAG.FlatDevissage
open DCAG.SheafOfModules.Tensor (ringSheaf)
open DCAG.TensorByBaseModule hiding ringSheaf

attribute [local instance 5000] SheafOfModules.instAbelian
attribute [local instance] AlgebraicGeometry.RingedSite.globalSectionsCommRing

universe u v

namespace AlgebraicGeometry.Space

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

namespace BaseChangeDiagram

variable (D : BaseChangeDiagram B S hS)


/-! ### The pullback map on cohomology, on elements -/

/-- The pullback `H^i(X, 𝓕) ⟶ H^i(X', 𝓕')` is induced by the unit `𝓕 ⟶ g'_* 𝓕'`, followed by
`H^i(X, g'_* 𝓕') ≅ H^i(X', 𝓕')`. -/
theorem affineCohomologyPullbackOverBase_hom_apply (hg : IsFlat B S hS D.g.hom)
    (hY : IsAffineSpace B S hS D.Y.1) (hY' : IsAffineSpace B S hS D.Y'.1) (i : ℕ)
    (h : have := hasInjectiveResolutions_modules B S hS D.X.1 D.X.2
      D.affineCohomologyOverBase i) :
    have := hasInjectiveResolutions_modules B S hS D.X.1 D.X.2
    have := hasInjectiveResolutions_modules B S hS D.X'.1 D.X'.2
    have := enoughInjectives_modules B S hS D.X.1 D.X.2
    (D.affineCohomologyPullbackOverBase hg hY hY' i).hom h =
      (D.restrictScalarsSquareIso.hom.app
          (((globalSectionsFunctor.{u + 1, u, u, u}
            (ringSheaf (smallEtaleRingedSite B S hS D.X'.1 D.X'.2).O)).rightDerived
              i).obj D.pulledBack)).hom
        ((D.cohomologyPushforwardIso hg hY hY' i).inv.hom
          ((((globalSectionsFunctor.{u + 1, u, u, u}
              (ringSheaf (smallEtaleRingedSite B S hS D.X.1 D.X.2).O)).rightDerived
                i).map ((modulePullbackAdjunction B S hS D.g').unit.app D.F)).hom h)) := by
  have := hasInjectiveResolutions_modules B S hS D.X.1 D.X.2
  have := hasInjectiveResolutions_modules B S hS D.X'.1 D.X'.2
  have := enoughInjectives_modules B S hS D.X.1 D.X.2
  have hdef : (globalSectionsRestrictScalars B S hS D.f).map
        (cohomologyPullbackMap B S hS D.g' (D.isAffineHom_g' hY hY') (D.isFlat_g' hg) D.F
          D.isQuasicoherent i) ≫
        D.restrictScalarsSquareIso.hom.app
          (((globalSectionsFunctor.{u + 1, u, u, u}
            (ringSheaf (smallEtaleRingedSite B S hS D.X'.1 D.X'.2).O)).rightDerived
              i).obj D.pulledBack) =
      D.affineCohomologyPullbackOverBase hg hY hY' i := rfl
  rw [cohomologyPullbackMap_eq] at hdef
  exact (DFunLike.congr_fun (congrArg ModuleCat.Hom.hom hdef) h).symm

/-! ### The isomorphism on the elements `h ⊗ 1` -/

variable (V₀ : SmallEtale B S hS D.Y.1) [IsIso V₀.obj.hom]
  (V₀' : SmallEtale B S hS D.Y'.1) [IsIso V₀'.obj.hom]

/-- The isomorphism `H^i(X, 𝓕) ⊗_A B ≅ H^i(X', 𝓕')` takes `h ⊗ 1` to the pullback of `h`. -/
theorem affineCohomologyBaseChangeIso_hom_tmul_one
    (hg : IsFlat B S hS D.g.hom) (hqc : IsQuasiCompact B S hS D.f.hom)
    (hqs : IsQuasiSeparated B S hS D.f.hom)
    [IsAffine (chartScheme V₀)] [IsAffine (chartScheme V₀')] (i : ℕ)
    (h : D.affineCohomologyOverBaseChart V₀ i) :
    have := hasInjectiveResolutions_modules B S hS D.X.1 D.X.2
    have := hasInjectiveResolutions_modules B S hS D.X'.1 D.X'.2
    have := enoughInjectives_modules B S hS D.X.1 D.X.2
    letI hY : IsAffineSpace B S hS D.Y.1 := isAffineSpace_of_isIso_chart B S hS D.Y V₀
    letI hY' : IsAffineSpace B S hS D.Y'.1 := isAffineSpace_of_isIso_chart B S hS D.Y' V₀'
    (D.affineCohomologyBaseChangeIso hg hqc hqs V₀ V₀' i).hom.hom
        (h ⊗ₜ[baseChartRing B S hS D.Y V₀] (1 : baseChartRing B S hS D.Y' V₀')) =
      (D.restrictScalarsSquareIso.hom.app
          (((globalSectionsFunctor.{u + 1, u, u, u}
            (ringSheaf (smallEtaleRingedSite B S hS D.X'.1 D.X'.2).O)).rightDerived
              i).obj D.pulledBack)).hom
        ((D.cohomologyPushforwardIso hg hY hY' i).inv.hom
          ((((globalSectionsFunctor.{u + 1, u, u, u}
              (ringSheaf (smallEtaleRingedSite B S hS D.X.1 D.X.2).O)).rightDerived
                i).map ((modulePullbackAdjunction B S hS D.g').unit.app D.F)).hom h)) := by
  have := hasInjectiveResolutions_modules B S hS D.X.1 D.X.2
  have := hasInjectiveResolutions_modules B S hS D.X'.1 D.X'.2
  have := enoughInjectives_modules B S hS D.X.1 D.X.2
  have hY : IsAffineSpace B S hS D.Y.1 := isAffineSpace_of_isIso_chart B S hS D.Y V₀
  have hY' : IsAffineSpace B S hS D.Y'.1 := isAffineSpace_of_isIso_chart B S hS D.Y' V₀'
  have hg' : yoneda.relativelyRepresentable D.g'.hom := D.relativelyRepresentable_g' hY hY'
  have hiso : (D.tensorOneMap V₀ V₀' (isTerminalOfIsIsoChart B S hS D.Y V₀) ≫
        (D.pushforwardTensorChartIso hg' V₀ V₀' (isTerminalOfIsIsoChart B S hS D.Y V₀)).hom) ≫
      ((modulePushforwardChartIso B S hS D.g' hg').app D.pulledBack).inv =
      (modulePullbackAdjunction B S hS D.g').unit.app D.F :=
    (Iso.comp_inv_eq _).2
      (D.tensorOneMap_comp_pushforwardTensorChartIso hg' V₀ V₀'
        (isTerminalOfIsIsoChart B S hS D.Y V₀))
  have key := congrArg (fun m ↦ ModuleCat.Hom.hom m
      (h ⊗ₜ[baseChartRing B S hS D.Y V₀] (1 : baseChartRing B S hS D.Y V₀)))
    (D.spanHom_comp_affineCohomologyBaseChangeIso_hom V₀ V₀' hg hqc hqs i)
  refine Eq.trans ?_ (Eq.trans key ?_)
  · exact congrArg (fun z ↦ (D.affineCohomologyBaseChangeIso hg hqc hqs V₀ V₀' i).hom.hom
      (h ⊗ₜ[baseChartRing B S hS D.Y V₀] z)) (one_smul _ _).symm
  · have hPhi := (((cohomologyFunctorOverBaseChart B S hS D.f
          (isTerminalOfIsIsoChart B S hS D.Y V₀) i).map_comp
        (D.tensorOneMap V₀ V₀' (isTerminalOfIsIsoChart B S hS D.Y V₀) ≫
          (D.pushforwardTensorChartIso hg' V₀ V₀' (isTerminalOfIsIsoChart B S hS D.Y V₀)).hom)
        ((modulePushforwardChartIso B S hS D.g' hg').app D.pulledBack).inv).symm.trans
      (congrArg (cohomologyFunctorOverBaseChart B S hS D.f
        (isTerminalOfIsIsoChart B S hS D.Y V₀) i).map hiso))
    have hPhih := DFunLike.congr_fun (congrArg ModuleCat.Hom.hom hPhi)
      ((TensorProduct.rid (baseChartRing B S hS D.Y V₀)
        (D.affineCohomologyOverBaseChart V₀ i)).toModuleIso.hom.hom
          (h ⊗ₜ[baseChartRing B S hS D.Y V₀] (1 : baseChartRing B S hS D.Y V₀)))
    have hr : (TensorProduct.rid (baseChartRing B S hS D.Y V₀)
        (D.affineCohomologyOverBaseChart V₀ i)).toModuleIso.hom.hom
          (h ⊗ₜ[baseChartRing B S hS D.Y V₀] (1 : baseChartRing B S hS D.Y V₀)) = h :=
      (TensorProduct.rid_tmul h (1 : baseChartRing B S hS D.Y V₀)).trans (one_smul _ h)
    refine Eq.trans (congrArg (fun y ↦ ModuleCat.Hom.hom
        ((baseChartRestrictScalars B S hS D.Y (isTerminalOfIsIsoChart B S hS D.Y V₀)).map
          (D.restrictScalarsSquareIso.hom.app
            (((globalSectionsFunctor.{u + 1, u, u, u}
              (ringSheaf (smallEtaleRingedSite B S hS D.X'.1 D.X'.2).O)).rightDerived
                i).obj D.pulledBack)))
        (ModuleCat.Hom.hom ((globalSectionsRestrictScalars B S hS D.f ⋙
            baseChartRestrictScalars B S hS D.Y (isTerminalOfIsIsoChart B S hS D.Y V₀)).map
          (D.cohomologyPushforwardIso hg hY hY' i).inv) y)) hPhih) ?_
    exact congrArg _ (congrArg _ (congrArg _ hr))

/-! ### The homomorphism `A ⟶ B` -/

omit [IsIso V₀'.obj.hom] in
/-- The homomorphisms `A ⟶ B ⟶ Γ(Y', 𝒪_{Y'})` and `A ⟶ Γ(Y, 𝒪_Y) ⟶ Γ(Y', 𝒪_{Y'})` are equal. -/
theorem baseChartBaseRingHom_algebraMap (hV₀ : IsTerminal V₀) (hV₀' : IsTerminal V₀')
    (a : baseChartRing B S hS D.Y V₀) :
    letI := baseChartAlgebra B S hS D.g V₀ V₀'
    baseChartBaseRingHom B S hS D.Y' hV₀'
        (algebraMap (baseChartRing B S hS D.Y V₀) (baseChartRing B S hS D.Y' V₀') a) =
      globalSectionsRingHomSite B S hS D.g (baseChartBaseRingHom B S hS D.Y hV₀ a) := by
  let _ := baseChartAlgebra B S hS D.g V₀ V₀'
  refine ((globalSectionsChartRingEquiv B S hS D.Y' hV₀').symm_apply_eq).2 ?_
  exact (baseChartRingHom_apply B S hS D.g hV₀ V₀' a).symm

end BaseChangeDiagram

end AlgebraicGeometry.Space
