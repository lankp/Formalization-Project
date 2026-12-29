/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/GlobalSectionsRightExact.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Category.Ring.Constructions
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.AffineChartSurjectivityFromDescent
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.AffineDirectImageCartesian
public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.EffectiveCartierDivisorSumEffective
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.MorphismToAffineScheme
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.QuasicoherentCokernelsUnconditional
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.QuasicoherentPushforwardExactSequence
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.QuasicoherentStructureSheaf
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ModuleChartCorrespondence
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ModuleDirectImage
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleBaseChangeRestriction
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleChartCorrespondence
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SpacesEtaleGlobalSectionsFork
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.SmallEtaleModelCoveringSet
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.WeaklyAssociatedPushforward
public import Preliminaries.CommutativeAlgebra.UniversallyExact

/-!
# Right exactness of global sections on quasi-coherent modules

Let `X` be an algebraic space over a scheme `S` contained in a big fppf site `B`.  Global
sections on the small étale site of `X` are left exact; they are *right exact on quasi-coherent
modules* when every epimorphism of quasi-coherent `𝒪_X`-modules is surjective on global
sections.  This holds as soon as the first cohomology of every quasi-coherent module vanishes,
which is the hypothesis of Stacks 07UY.

This file shows that the property passes to every algebraic space affine over `X`, and that it
computes the global functions of a base change: if `p : X ⟶ Spec A` induces a surjection from
`A` onto the global functions of a quasi-compact `X` with the property, and `A ⟶ A'` is a ring
map, then every global function on `X' = X ×_{Spec A} Spec A'` comes from `A'`, and if `p`
induces a bijection then `A' ⟶ Γ(X', 𝒪_{X'})` is a bijection (Stacks 07V0).

## Main results

* `AlgebraicGeometry.Space.epi_of_surjective_val_app_of_isAffine`: a morphism of modules which
  is surjective on sections over every affine étale chart is an epimorphism.

## Implementation notes

The hypothesis is surjectivity on global sections rather than vanishing of first cohomology:
the first cohomology of Stacks 07UY is taken at a module universe containing the universe of the
objects of the small étale site, whereas the direct image of modules along a morphism of algebraic
spaces exists only at the universe of the structure rings.

## References

* [Stacks Project, Tag 07UY](https://stacks.math.columbia.edu/tag/07UY)
* [Stacks Project, Tag 07UZ](https://stacks.math.columbia.edu/tag/07UZ)
* [Stacks Project, Tag 07V0](https://stacks.math.columbia.edu/tag/07V0)
* [Stacks Project, Tag 07U8](https://stacks.math.columbia.edu/tag/07U8)
* [Stacks Project, Tag 058K](https://stacks.math.columbia.edu/tag/058K)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite TensorProduct

universe u m

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

attribute [local instance 5000] SheafOfModules.instAbelian

/-- **A morphism of `𝒪_X`-modules surjective on every affine étale chart is an epimorphism.** -/
theorem epi_of_surjective_val_app_of_isAffine {X : AlgebraicSpaces B S hS}
    {P Q : Modules.{u, m} B S hS X.1 X.2} (g : P ⟶ Q)
    (h : ∀ W : SmallEtale B S hS X.1,
      IsAffine ((BigFppfOver.toScheme B S hS).obj ((SmallEtale.toOver B S hS X.1).obj W)) →
        Function.Surjective (g.val.app (op W))) : Epi g := by
  obtain ⟨Uc, hUc⟩ := exists_isSurjective_chart B S hS X
  refine DCAG.SheafOfModules.EpiMono.epi_of_isLocallySurjective g ⟨fun {U} s => ?_⟩
  refine sieve_mem_of_forall_isAffine_hom B S hS X Uc hUc U _ (fun A hA _ k => ?_)
  exact h A hA (Q.val.map k.op s)

/-- The section `s` of `M` over `V` is the image of `1` under the morphism `𝒪_X ⟶ M` attached
to `s`. -/
private theorem sections_eval_eq_val_app_one {X : AlgebraicSpaces B S hS}
    {M : Modules.{u, u} B S hS X.1 X.2} (s : M.sections) (V : (SmallEtale B S hS X.1)ᵒᵖ) :
    PresheafOfModules.sections.eval s V = (M.unitHomEquiv.symm s).val.app V
      (1 : (DCAG.SheafOfModules.Tensor.ringSheaf (smallEtaleRingedSite B S hS X.1 X.2).O).obj.obj
          V) := by
  conv_lhs => rw [← M.unitHomEquiv.apply_symm_apply s]
  rfl

/-- The morphism `𝒪_X ⟶ M` attached to a global section `s` sends a function `r` over a chart to
`r • s`. -/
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

/-- **Pulling back along a composite with a morphism of the site.** For `f : X ⟶ W` and a
morphism `q : W ⟶ V` of the site, pulling a function on `V` back along `f ≫ q` is pulling back
its pullback to `W` along `f`. -/
theorem pullbackToGlobalFunctions_comp_schemeSpaceMap (X : AlgebraicSpaces B S hS)
    {V W : BigFppfOver B S hS} (f : X ⟶ schemeSpace W) (q : W ⟶ V)
    (x : Γ((BigFppfOver.toScheme B S hS).obj V, ⊤)) :
    pullbackToGlobalFunctions B S hS X V (f ≫ schemeSpaceMap q) x =
      pullbackToGlobalFunctions B S hS X W f
        (Scheme.Γ.map ((BigFppfOver.toScheme B S hS).map q).op x) := by
  refine Subtype.ext (funext fun j => ?_)
  change Scheme.Γ.map ((BigFppfOver.toScheme B S hS).map
      (yoneda.preimage (j.unop.1.hom ≫ (f ≫ schemeSpaceMap q).hom))).op x =
    Scheme.Γ.map ((BigFppfOver.toScheme B S hS).map (yoneda.preimage (j.unop.1.hom ≫ f.hom))).op
      (Scheme.Γ.map ((BigFppfOver.toScheme B S hS).map q).op x)
  have h : yoneda.preimage (j.unop.1.hom ≫ (f ≫ schemeSpaceMap q).hom) =
      yoneda.preimage (j.unop.1.hom ≫ f.hom) ≫ q :=
    yoneda.map_injective (by
      rw [Functor.map_comp, Functor.map_preimage, Functor.map_preimage]
      rfl)
  rw [h, Functor.map_comp, op_comp, Functor.map_comp]
  rfl

section BaseChange

variable {X X' : AlgebraicSpaces B S hS} {V W : BigFppfOver B S hS}
  (p : X ⟶ schemeSpace V) (q : W ⟶ V) {pr' : X' ⟶ schemeSpace W} {pr : X' ⟶ X}
  (sq : IsPullback pr' pr (schemeSpaceMap q) p)
  (hrep : yoneda.relativelyRepresentable pr.hom)

include sq in
/-- **The base change of an étale chart is a fibre product of schemes.** For a cartesian square
`X' = W ×_V X` of algebraic spaces with `V` and `W` objects of the site, and a chart `U` of `X`,
the base-changed chart `U ×_X X'` is `U ×_V W`. -/
theorem isPullback_smallBaseChange_of_isPullback (U : SmallEtale B S hS X.1) :
    IsPullback (yoneda.preimage (hrep.fst U.1.hom ≫ pr'.hom))
      (hrep.snd U.1.hom) q (yoneda.preimage (U.1.hom ≫ p.hom)) := by
  refine IsPullback.of_map_of_faithful yoneda ?_
  rw [Functor.map_preimage, Functor.map_preimage]
  exact IsPullback.paste_horiz (hrep.isPullback U.1.hom) (AlgebraicSpaces.isPullback_hom B S hS sq)

include sq in
/-- The two maps from a base-changed chart `U ×_X X'` to `V`, through `W` and through `U`,
agree. -/
theorem preimage_comp_eq_of_isPullback (U : SmallEtale B S hS X.1) :
    hrep.snd U.1.hom ≫ yoneda.preimage (U.1.hom ≫ p.hom) =
      yoneda.preimage (hrep.fst U.1.hom ≫ pr'.hom) ≫ q :=
  (isPullback_smallBaseChange_of_isPullback B S hS p q sq hrep U).w.symm

end BaseChange

end AlgebraicGeometry.Space

end
