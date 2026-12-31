/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/RelativeProjQcohSheaf/QuadruplePullback.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library.
-/
module

public import Preliminaries.ModulesOnSites.Sheaf.PullbackStrictUnit
public import SchemeTheory.ConstructionsOfSchemes.RelativeProjQcohSheaf.Quadruple
public import SchemeTheory.ConstructionsOfSchemes.RelativeProjQcohSheaf.TwistingPullback

/-!
# The pullback of a quadruple

Let `𝒜` be a graded algebra on a scheme `S` and `T` a scheme over `S`.  The pullback of a
quadruple over `f : T ⟶ S` along a morphism `g : T' ⟶ T` is a quadruple over `g ≫ f`, with the
module `g^*L`.

## Main definitions

* `DCAG.AlgebraicGeometry.RelativeProjQcohSheaf.Twisting.pullback`: the pullback of the graded map
  `ψ`.
* `DCAG.AlgebraicGeometry.RelativeProjQcohSheaf.Quadruple.pullback`: the pullback of a quadruple.

## Main results

* `DCAG.AlgebraicGeometry.RelativeProjQcohSheaf.Twisting.pullbackApp_one`: the pullback of `ψ`
  preserves the unit.

## References

* [Stacks Project, Tag 01NY](https://stacks.math.columbia.edu/tag/01NY)
* [Stacks Project, Tag 01NX](https://stacks.math.columbia.edu/tag/01NX)
* [Stacks Project, Tag 01NS](https://stacks.math.columbia.edu/tag/01NS)
* [Stacks Project, Tag 01NN](https://stacks.math.columbia.edu/tag/01NN)
* [Stacks Project, Tag 01CD](https://stacks.math.columbia.edu/tag/01CD)
* [Stacks Project, Tag 01CU](https://stacks.math.columbia.edu/tag/01CU)
-/

@[expose] public noncomputable section

open CategoryTheory MonoidalCategory

open AlgebraicGeometry DCAG.RingedSpace DCAG.PullbackTensorCoherence
open DCAG.SheafOfModules.TensorPower

attribute [local instance] DCAG.PullbackGradedAlgebra.monoidalCategory

universe u

namespace DCAG.AlgebraicGeometry.RelativeProjQcohSheaf

variable {T' T S : Scheme.{u}}

/-- The comparison `(g ≫ f)^*𝒪 ⟶ g^*f^*𝒪` is compatible with the isomorphisms of the pullbacks of
`𝒪` with `𝒪`. -/
theorem compComparison_unit (g : T' ⟶ T) (f : T ⟶ S) :
    compComparison g f (𝟙_ (SheafOfModules.{u} (structureRingSheaf S.toRingedSpace))) ≫
        (pullbackFunctor (ringedSpaceHom g)).map
            (pullbackUnitComparison (ringedSpaceHom f)) ≫
          pullbackUnitComparison (ringedSpaceHom g) =
      pullbackUnitComparison (ringedSpaceHom (g ≫ f)) :=
  DCAG.PullbackCompMonoidal.comparison_unit (ringedSpaceHom f) (ringedSpaceHom g)

/-- The unit of the Laurent algebra is the identity of the structure sheaf. -/
theorem oneHom_laurent {T : Scheme.{u}}
    (L : SheafOfModules.{u} (structureRingSheaf T.toRingedSpace))
    [DCAG.SheafOfModules.IsInvertible T.toRingedSpace.presheaf (isSheafStruct T) L] :
    SheafOfModules.GradedAlgebra.oneHom (laurent L) =
      CategoryStruct.id (𝟙_ (SheafOfModules.{u} (structureRingSheaf T.toRingedSpace))) :=
  Equiv.symm_apply_apply _ _

/-- In degree `0`, the comparison `g^*(L^{⊗ n}) ⟶ (g^*L)^{⊗ n}` is `g^*𝒪 ⟶ 𝒪`. -/
theorem laurentPullback_zero (g : T' ⟶ T)
    (L : SheafOfModules.{u} (structureRingSheaf T.toRingedSpace))
    [DCAG.SheafOfModules.IsInvertible T.toRingedSpace.presheaf (isSheafStruct T) L] :
    laurentPullback g L 0 = pullbackUnitComparison (ringedSpaceHom g) :=
  congrArg Iso.hom
    (DCAG.TensorPowerPullback.pullbackIntPowIso_zero (ringedSpaceHom g) L)

namespace Twisting

variable {f : T ⟶ S}
  {A : SheafOfModules.GradedAlgebra.{u, u} (structureRingSheaf S.toRingedSpace)} {d : ℤ}
  {L : SheafOfModules.{u} (structureRingSheaf T.toRingedSpace)}
  [DCAG.SheafOfModules.IsInvertible T.toRingedSpace.presheaf (isSheafStruct T) L]

/-- The comparison `f^*𝒪 ⟶ 𝒪` followed by the unit of `f^*𝒜` is the pullback of the unit of `𝒜`. -/
private theorem pullbackUnitComparison_comp_pullbackOne_eqToHom (f : T ⟶ S)
    (A : SheafOfModules.GradedAlgebra.{u, u} (structureRingSheaf S.toRingedSpace)) (d : ℤ)
    {Z : SheafOfModules.{u} (structureRingSheaf T.toRingedSpace)}
    (X : (pullbackFunctor (ringedSpaceHom f)).obj (A.piece (0 * d)) ⟶ Z) :
    pullbackUnitComparison (ringedSpaceHom f) ≫
        DCAG.PullbackGradedAlgebra.pullbackOne (ringedSpaceHom f) A ≫
        (pullbackFunctor (ringedSpaceHom f)).map
          (eqToHom (congrArg A.piece (by ring : (0 : ℤ) = 0 * d))) ≫ X =
      (pullbackFunctor (ringedSpaceHom f)).map
          (SheafOfModules.GradedAlgebra.oneHom A ≫
            eqToHom (congrArg A.piece (by ring : (0 : ℤ) = 0 * d))) ≫ X := by
  rw [Functor.map_comp, Category.assoc,
    ← DCAG.PullbackStrictUnit.pullbackUnitComparison_comp_pullbackOne, Category.assoc]

/-- The pullback of the unit of `𝒜` followed by `ψ` is the comparison `f^*𝒪 ⟶ 𝒪` followed by the
unit of the Laurent algebra. -/
theorem map_oneHom_comp_app_zero (ψ : Twisting f A d L) :
    (pullbackFunctor (ringedSpaceHom f)).map
          (SheafOfModules.GradedAlgebra.oneHom A ≫
            eqToHom (congrArg A.piece (by ring : (0 : ℤ) = 0 * d))) ≫ ψ.app 0 =
      pullbackUnitComparison (ringedSpaceHom f) ≫
        SheafOfModules.GradedAlgebra.oneHom (laurent L) :=
  (pullbackUnitComparison_comp_pullbackOne_eqToHom f A d _).symm.trans
    (congrArg (fun z ↦ pullbackUnitComparison (ringedSpaceHom f) ≫ z) ψ.app_one)

/-- The pullback along `g` of the unit of `𝒜` and of `ψ` in degree `0`, in terms of the comparisons
`f^*𝒪 ⟶ 𝒪` and `g^*𝒪 ⟶ 𝒪`. -/
private theorem map_map_oneHom_comp_laurentPullback (ψ : Twisting f A d L) (g : T' ⟶ T) :
    (pullbackFunctor (ringedSpaceHom g)).map
        ((pullbackFunctor (ringedSpaceHom f)).map
          (SheafOfModules.GradedAlgebra.oneHom A ≫
            eqToHom (congrArg A.piece (by ring : (0 : ℤ) = 0 * d)))) ≫
      ((pullbackFunctor (ringedSpaceHom g)).map (ψ.app 0) ≫ laurentPullback g L 0) =
    (pullbackFunctor (ringedSpaceHom g)).map
        (pullbackUnitComparison (ringedSpaceHom f)) ≫
      pullbackUnitComparison (ringedSpaceHom g) :=
  (Category.assoc _ _ _).symm.trans
    ((congrArg (fun z ↦ z ≫ laurentPullback g L 0)
        ((CategoryTheory.Functor.map_comp (pullbackFunctor (ringedSpaceHom g)) _ _).symm.trans
          (congrArg (fun z ↦ (pullbackFunctor (ringedSpaceHom g)).map z)
            (ψ.map_oneHom_comp_app_zero)))).trans
      ((congrArg (fun z ↦ (pullbackFunctor (ringedSpaceHom g)).map
            (pullbackUnitComparison (ringedSpaceHom f) ≫ z) ≫ laurentPullback g L 0)
          (oneHom_laurent L)).trans
        ((congrArg (fun z ↦ (pullbackFunctor (ringedSpaceHom g)).map z ≫
              laurentPullback g L 0)
            (Category.comp_id (pullbackUnitComparison (ringedSpaceHom f)))).trans
          (congrArg (fun z ↦ (pullbackFunctor (ringedSpaceHom g)).map
              (pullbackUnitComparison (ringedSpaceHom f)) ≫ z)
            (laurentPullback_zero g L)))))

/-- The pullback of `ψ` along `g` preserves the unit. -/
theorem pullbackApp_one (ψ : Twisting f A d L) (g : T' ⟶ T) :
    DCAG.PullbackGradedAlgebra.pullbackOne (ringedSpaceHom (g ≫ f)) A ≫
        (pullbackFunctor (ringedSpaceHom (g ≫ f))).map
          (eqToHom (congrArg A.piece (by ring : (0 : ℤ) = 0 * d))) ≫
        ψ.pullbackApp g 0 =
      SheafOfModules.GradedAlgebra.oneHom
        (laurent ((pullbackFunctor (ringedSpaceHom g)).obj L)) := by
  refine (cancel_epi (pullbackUnitComparison (ringedSpaceHom (g ≫ f)))).mp ?_
  refine Eq.trans ?_ (congrArg
    (fun z ↦ pullbackUnitComparison (ringedSpaceHom (g ≫ f)) ≫ z)
    (oneHom_laurent ((pullbackFunctor (ringedSpaceHom g)).obj L)).symm)
  refine Eq.trans ?_ (Category.comp_id _).symm
  refine Eq.trans ?_ (compComparison_unit g f)
  refine (pullbackUnitComparison_comp_pullbackOne_eqToHom (g ≫ f) A d _).trans ?_
  refine Eq.trans (congrArg (fun z ↦ (pullbackFunctor (ringedSpaceHom (g ≫ f))).map
      (SheafOfModules.GradedAlgebra.oneHom A ≫
        eqToHom (congrArg A.piece (by ring : (0 : ℤ) = 0 * d))) ≫ z)
    (show ψ.pullbackApp g 0 = compComparison g f (A.piece (0 * d)) ≫
        ((pullbackFunctor (ringedSpaceHom g)).map (ψ.app 0) ≫ laurentPullback g L 0) from
      rfl)) ?_
  refine (Category.assoc _ _ _).symm.trans ?_
  refine Eq.trans (congrArg (fun z ↦ z ≫ ((pullbackFunctor (ringedSpaceHom g)).map (ψ.app 0) ≫
      laurentPullback g L 0))
    (compComparison_naturality g f (SheafOfModules.GradedAlgebra.oneHom A ≫
      eqToHom (congrArg A.piece (by ring : (0 : ℤ) = 0 * d)))).symm) ?_
  exact (Category.assoc _ _ _).trans (congrArg
    (fun z ↦ compComparison g f
      (𝟙_ (SheafOfModules.{u} (structureRingSheaf S.toRingedSpace))) ≫ z)
    (map_map_oneHom_comp_laurentPullback ψ g))

/-- The pullback of `ψ` along `g : T' ⟶ T`. -/
def pullback (ψ : Twisting f A d L) (g : T' ⟶ T) :
    Twisting (g ≫ f) A d ((pullbackFunctor (ringedSpaceHom g)).obj L) where
  app i := ψ.pullbackApp g i
  app_mul i j := ψ.pullbackApp_mul g i j
  app_one := ψ.pullbackApp_one g

/-- The components of the pullback of `ψ`. -/
@[simp] theorem pullback_app (ψ : Twisting f A d L) (g : T' ⟶ T) (i : ℤ) :
    (ψ.pullback g).app i = ψ.pullbackApp g i := rfl

end Twisting

namespace Quadruple

variable {f : T ⟶ S}
  {A : SheafOfModules.GradedAlgebra.{u, u} (structureRingSheaf S.toRingedSpace)} {d : ℤ}

/-- The pullback of a quadruple along `g : T' ⟶ T`. -/
def pullback (P : Quadruple f A d) (g : T' ⟶ T) : Quadruple (g ≫ f) A d where
  L := (pullbackFunctor (ringedSpaceHom g)).obj P.L
  isInvertible := inferInstance
  twisting := P.twisting.pullback g
  epi_app_one := P.twisting.epi_pullbackApp g 1 P.epi_app_one

/-- The module of the pullback of a quadruple is `g^*L`. -/
@[simp] theorem pullback_L (P : Quadruple f A d) (g : T' ⟶ T) :
    (P.pullback g).L = (pullbackFunctor (ringedSpaceHom g)).obj P.L := rfl

/-- The components of the graded map of the pullback of a quadruple. -/
@[simp] theorem pullback_twisting_app (P : Quadruple f A d) (g : T' ⟶ T) (i : ℤ) :
    (P.pullback g).twisting.app i = P.twisting.pullbackApp g i := rfl

end Quadruple

end DCAG.AlgebraicGeometry.RelativeProjQcohSheaf
