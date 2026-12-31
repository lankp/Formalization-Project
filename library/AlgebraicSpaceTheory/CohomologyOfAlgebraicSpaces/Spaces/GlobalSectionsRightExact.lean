/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/GlobalSectionsRightExact.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library.
-/
module

public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.AffineChartSurjectivityFromDescent
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.AffineDirectImageCartesian
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.QuasicoherentStructureSheaf
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.SmallEtaleModelCoveringSet
public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.EffectiveCartierDivisorSumEffective
public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.EffectiveCartierEtaleCharts
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.QuasicoherentPushforwardExactSequence
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.WeaklyAssociatedPushforward
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ForkOfTypes
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ModuleChartCorrespondence
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.MorphismToAffineScheme
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.QuasicoherentCokernelsUnconditional
public import Mathlib.RingTheory.Etale.Finite
public import SchemeTheory.Divisors.Meromorphic.RegularSections
public import SchemeTheory.GroupoidSchemes.InvariantSubobject
public import SchemeTheory.Schemes.IdealSheafComapMul

/-!
# Global sections and epimorphisms of modules

## Main results

* `AlgebraicGeometry.Space.epi_of_surjective_val_app_of_isAffine`: a morphism of modules that is
  surjective on the sections over every affine étale chart is an epimorphism.
* `AlgebraicGeometry.Space.isPullback_smallBaseChange_of_isPullback`: the base change of an étale
  chart along `W ×_V X ⟶ X` is a fibre product of schemes.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite TensorProduct

universe u m

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

attribute [local instance 5000] SheafOfModules.instAbelian

/-- A morphism of modules that is surjective on the sections over every affine étale chart is an
epimorphism. -/
theorem epi_of_surjective_val_app_of_isAffine {X : AlgebraicSpaces B S hS}
    {P Q : Modules.{u, m} B S hS X.1 X.2} (g : P ⟶ Q)
    (h : ∀ W : SmallEtale B S hS X.1,
      IsAffine ((BigFppfOver.toScheme B S hS).obj ((SmallEtale.toOver B S hS X.1).obj W)) →
        Function.Surjective (g.val.app (op W))) : Epi g := by
  obtain ⟨Uc, hUc⟩ := exists_isSurjective_chart B S hS X
  refine DCAG.SheafOfModules.EpiMono.epi_of_isLocallySurjective g ⟨fun {U} s ↦ ?_⟩
  refine sieve_mem_of_forall_isAffine_hom B S hS X Uc hUc U _ (fun A hA _ k ↦ ?_)
  exact h A hA (Q.val.map k.op s)

/-- The value of a global section `s` of `M` over `V` is the image of `1` under the morphism `𝒪_X ⟶
M` given by `s`. -/
private theorem sections_eval_eq_val_app_one {X : AlgebraicSpaces B S hS}
    {M : Modules.{u, u} B S hS X.1 X.2} (s : M.sections) (V : (SmallEtale B S hS X.1)ᵒᵖ) :
    PresheafOfModules.sections.eval s V = (M.unitHomEquiv.symm s).val.app V
      (1 : (DCAG.SheafOfModules.Tensor.ringSheaf (smallEtaleRingedSite B S hS X.1 X.2).O).obj.obj
          V) := by
  conv_lhs => rw [← M.unitHomEquiv.apply_symm_apply s]
  rfl

/-- The morphism `𝒪_X ⟶ M` given by a global section `s` sends a function `r` on a chart to `r • s`.
-/
theorem unitHomEquiv_symm_val_app {X : AlgebraicSpaces B S hS}
    {M : Modules.{u, u} B S hS X.1 X.2} (s : M.sections) (V : (SmallEtale B S hS X.1)ᵒᵖ)
    (r : (DCAG.SheafOfModules.Tensor.ringSheaf (smallEtaleRingedSite B S hS X.1 X.2).O).obj.obj V)
        :
    (M.unitHomEquiv.symm s).val.app V r = r • PresheafOfModules.sections.eval s V := by
  rw [sections_eval_eq_val_app_one B S hS s V, ← (((M.unitHomEquiv.symm s).val.app V).hom.map_smul r
    (1 : (DCAG.SheafOfModules.Tensor.ringSheaf (smallEtaleRingedSite B S hS X.1 X.2).O).obj.obj
        V))]
  congr 1
  exact (mul_one r).symm

/-- The pullback of functions along `X ⟶ W ⟶ V` is the pullback along `W ⟶ V` followed by that along
`X ⟶ W`. -/
theorem pullbackToGlobalFunctions_comp_schemeSpaceMap (X : AlgebraicSpaces B S hS)
    {V W : BigFppfOver B S hS} (f : X ⟶ schemeSpace W) (q : W ⟶ V)
    (x : Γ((BigFppfOver.toScheme B S hS).obj V, ⊤)) :
    pullbackToGlobalFunctions B S hS X V (f ≫ schemeSpaceMap q) x =
      pullbackToGlobalFunctions B S hS X W f
        (Scheme.Γ.map ((BigFppfOver.toScheme B S hS).map q).op x) := by
  refine Subtype.ext (funext fun j ↦ ?_)
  change Scheme.Γ.map ((BigFppfOver.toScheme B S hS).map
      (yoneda.preimage (j.unop.1.hom ≫ (f ≫ schemeSpaceMap q).hom))).op x =
    Scheme.Γ.map ((BigFppfOver.toScheme B S hS).map (yoneda.preimage (j.unop.1.hom ≫ f.hom))).op
      (Scheme.Γ.map ((BigFppfOver.toScheme B S hS).map q).op x)
  have h : yoneda.preimage (j.unop.1.hom ≫ (f ≫ schemeSpaceMap q).hom) =
      yoneda.preimage (j.unop.1.hom ≫ f.hom) ≫ q :=
    yoneda.map_injective ((yoneda.map_preimage _).trans
      (((congrArg (· ≫ yoneda.map q) (yoneda.map_preimage _)).trans
        (Category.assoc _ _ _)).symm.trans (yoneda.map_comp _ _).symm).symm.symm)
  rw [h, Functor.map_comp, op_comp, Functor.map_comp]
  exact ConcreteCategory.comp_apply _ _ _

section BaseChange

variable {X X' : AlgebraicSpaces B S hS} {V W : BigFppfOver B S hS}
  (p : X ⟶ schemeSpace V) (q : W ⟶ V) {pr' : X' ⟶ schemeSpace W} {pr : X' ⟶ X}
  (sq : IsPullback pr' pr (schemeSpaceMap q) p)
  (hrep : yoneda.relativelyRepresentable pr.hom)

include sq in
/-- Let `X' = W ×_V X` with schemes `V` and `W` of the site. For an étale chart `U` of `X`, the base
change `U ×_X X'` is the fibre product of schemes `U ×_V W`. -/
theorem isPullback_smallBaseChange_of_isPullback (U : SmallEtale B S hS X.1) :
    IsPullback (yoneda.preimage (hrep.fst U.1.hom ≫ pr'.hom))
      (hrep.snd U.1.hom) q (yoneda.preimage (U.1.hom ≫ p.hom)) := by
  refine IsPullback.of_map_of_faithful yoneda ?_
  rw [Functor.map_preimage, Functor.map_preimage]
  exact IsPullback.paste_horiz (hrep.isPullback U.1.hom) (AlgebraicSpaces.isPullback_hom B S hS sq)

include sq in
/-- The two morphisms `U ×_X X' ⟶ V`, through `W` and through `U`, are equal. -/
theorem preimage_comp_eq_of_isPullback (U : SmallEtale B S hS X.1) :
    hrep.snd U.1.hom ≫ yoneda.preimage (U.1.hom ≫ p.hom) =
      yoneda.preimage (hrep.fst U.1.hom ≫ pr'.hom) ≫ q :=
  (isPullback_smallBaseChange_of_isPullback B S hS p q sq hrep U).w.symm

end BaseChange

end AlgebraicGeometry.Space

end
