/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/BaseChangeChartRingTensor.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings.
-/
module

public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.BaseChartTensorByBaseModule
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.CohomologyBaseChange

/-!
# The ring of functions of a chart after an affine base change

For a cartesian square with affine bases `Y = Spec A` and `Y' = Spec B` and an affine chart `U` of
`X`, the ring of the chart `U ×_X X'` of `X'` is `𝒪_X(U) ⊗_A B`.

## References

* [Stacks Project, Tag 073J](https://stacks.math.columbia.edu/tag/073J)
* [Stacks Project, Tag 073K](https://stacks.math.columbia.edu/tag/073K)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite TensorProduct

universe u

namespace AlgebraicGeometry.Space

attribute [local instance] BigFppfSite.hasPullbacks_schemes

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-! ### Terminal charts of an affine algebraic space -/

/-- A morphism of affine algebraic spaces is relatively representable. -/
theorem relativelyRepresentable_hom_of_isAffineSpace {X Y : AlgebraicSpaces B S hS} (f : X ⟶ Y)
    (hX : IsAffineSpace B S hS X.1) (hY : IsAffineSpace B S hS Y.1) :
    yoneda.relativelyRepresentable f.hom := by
  let : HasPullbacks (BigFppfOver B S hS) := inferInstance
  obtain ⟨T, -, ⟨eX⟩⟩ := hX
  obtain ⟨T', -, ⟨eY⟩⟩ := hY
  have h : f.hom =
      eX.hom ≫ yoneda.map (yoneda.preimage (eX.inv ≫ f.hom ≫ eY.hom)) ≫ eY.inv := by
    rw [Functor.map_preimage]
    simp
  rw [h]
  exact MorphismProperty.comp_mem _ _ _ (Functor.relativelyRepresentable.of_isIso yoneda _)
    (MorphismProperty.comp_mem _ _ _ (Functor.relativelyRepresentable.map yoneda _)
      (Functor.relativelyRepresentable.of_isIso yoneda _))

/-! ### The structure morphism of a chart over an affine base -/

variable {X Y : AlgebraicSpaces B S hS}

/-- For `f : X ⟶ Y`, a chart `U` of `X` and a chart `V₀` with `V₀ ≅ Y`, the morphism `U ⟶ V₀` over
`f`. -/
def baseChartHom (f : X ⟶ Y) (V₀ : SmallEtale B S hS Y.1) [IsIso V₀.obj.hom]
    (U : SmallEtale B S hS X.1) :
    (SmallEtale.toOver B S hS X.1).obj U ⟶ (SmallEtale.toOver B S hS Y.1).obj V₀ :=
  yoneda.preimage (U.obj.hom ≫ f.hom ≫ CategoryTheory.inv V₀.obj.hom)

/-- The image of `baseChartHom` under the Yoneda embedding. -/
theorem yoneda_map_baseChartHom (f : X ⟶ Y) (V₀ : SmallEtale B S hS Y.1) [IsIso V₀.obj.hom]
    (U : SmallEtale B S hS X.1) :
    yoneda.map (baseChartHom B S hS f V₀ U) =
      U.obj.hom ≫ f.hom ≫ CategoryTheory.inv V₀.obj.hom :=
  Functor.map_preimage _ _

/-- The morphism `baseChartHom` lies over `f`. -/
theorem yoneda_map_baseChartHom_comp (f : X ⟶ Y) (V₀ : SmallEtale B S hS Y.1) [IsIso V₀.obj.hom]
    (U : SmallEtale B S hS X.1) :
    yoneda.map (baseChartHom B S hS f V₀ U) ≫ V₀.obj.hom = U.obj.hom ≫ f.hom := by
  rw [yoneda_map_baseChartHom]
  simp

/-- The functions on a chart `U` of `X` as an algebra over the ring `A` of the chart `V₀ ≅ Y`. -/
@[instance_reducible]
def baseChartAlgebra (f : X ⟶ Y) (V₀ : SmallEtale B S hS Y.1) [IsIso V₀.obj.hom]
    (U : SmallEtale B S hS X.1) :
    Algebra (baseChartRing B S hS Y V₀) (Γ(chartScheme U, ⊤) : Type u) :=
  ((BigFppfOver.toScheme B S hS).map (baseChartHom B S hS f V₀ U)).appTop.hom.toAlgebra

namespace BaseChangeDiagram

variable {B S hS}

/-- In a cartesian square with affine bases, the projection `g' : X' ⟶ X` is relatively
representable. -/
theorem relativelyRepresentable_g' (D : BaseChangeDiagram B S hS)
    (hY : IsAffineSpace B S hS D.Y.1) (hY' : IsAffineSpace B S hS D.Y'.1) :
    yoneda.relativelyRepresentable D.g'.hom :=
  (Functor.relativelyRepresentable.isStableUnderBaseChange yoneda).of_isPullback
    (AlgebraicSpaces.isPullback_hom B S hS D.isPullback).flip
    (relativelyRepresentable_hom_of_isAffineSpace B S hS D.g hY' hY)

variable (D : BaseChangeDiagram B S hS) (hg' : yoneda.relativelyRepresentable D.g'.hom)
  (V₀ : SmallEtale B S hS D.Y.1) [IsIso V₀.obj.hom]
  (V₀' : SmallEtale B S hS D.Y'.1) [IsIso V₀'.obj.hom]
  (U : SmallEtale B S hS D.X.1)

/-- The chart `U ×_X X'` of `X'`. -/
def baseChangeChart : SmallEtale B S hS D.X'.1 :=
  (smallBaseChange B S hS D.g' hg').obj U

/-- The projection `U ×_X X' ⟶ U`. -/
def baseChangeChartProjection :
    (SmallEtale.toOver B S hS D.X'.1).obj (D.baseChangeChart hg' U) ⟶
      (SmallEtale.toOver B S hS D.X.1).obj U :=
  hg'.snd U.obj.hom

/-- The square of the charts `U ×_X X'` and `U` over `g'`. -/
def baseChangeChartDiagram : ChartDiagram B S hS D.X'.1 D.X.1 D.g'.hom where
  U := D.baseChangeChart hg' U
  V := U
  g := D.baseChangeChartProjection hg' U
  comm := hg'.w U.obj.hom

/-- The chart `U ×_X X'` is the fibre product of `U` and `Y'` over `Y`, as a square of presheaves.
-/
theorem isPullback_yoneda_baseChangeChart :
    IsPullback (yoneda.map (D.baseChangeChartProjection hg' U))
      ((D.baseChangeChart hg' U).obj.hom ≫ D.f'.hom) (U.obj.hom ≫ D.f.hom) D.g.hom :=
  (hg'.isPullback U.obj.hom).flip.paste_vert
    (AlgebraicSpaces.isPullback_hom B S hS D.isPullback)

/-- The chart `U ×_X X'` is the fibre product of `U` and `V₀'` over `V₀`, in the site. -/
theorem isPullback_site_baseChangeChart :
    IsPullback (D.baseChangeChartProjection hg' U)
      (baseChartHom B S hS D.f' V₀' (D.baseChangeChart hg' U))
      (baseChartHom B S hS D.f V₀ U) (baseChartHom B S hS D.g V₀ V₀') := by
  refine IsPullback.of_map_of_faithful yoneda ?_
  refine (D.isPullback_yoneda_baseChangeChart hg' U).of_iso (Iso.refl _) (Iso.refl _)
    (asIso V₀'.obj.hom).symm (asIso V₀.obj.hom).symm (by simp) ?_ ?_ ?_
  · rw [yoneda_map_baseChartHom B S hS D.f' V₀' (D.baseChangeChart hg' U)]
    simp
  · rw [yoneda_map_baseChartHom B S hS D.f V₀ U]
    simp
  · rw [yoneda_map_baseChartHom B S hS D.g V₀ V₀']
    simp

/-- The scheme of `U ×_X X'` is the fibre product of the schemes of `U` and `V₀'` over that of `V₀`.
-/
theorem isPullback_chartScheme_baseChangeChart :
    IsPullback ((BigFppfOver.toScheme B S hS).map (D.baseChangeChartProjection hg' U))
      ((BigFppfOver.toScheme B S hS).map
        (baseChartHom B S hS D.f' V₀' (D.baseChangeChart hg' U)))
      ((BigFppfOver.toScheme B S hS).map (baseChartHom B S hS D.f V₀ U))
      ((BigFppfOver.toScheme B S hS).map (baseChartHom B S hS D.g V₀ V₀')) :=
  (D.isPullback_site_baseChangeChart hg' V₀ V₀' U).map (BigFppfOver.toScheme B S hS)

/-- If `U`, `V₀` and `V₀'` are affine, then so is `U ×_X X'`. -/
theorem isAffine_chartScheme_baseChangeChart [IsAffine (chartScheme V₀)]
    [IsAffine (chartScheme V₀')] [IsAffine (chartScheme U)] :
    IsAffine (chartScheme (D.baseChangeChart hg' U)) := by
  exact IsAffine.of_isIso
    (D.isPullback_chartScheme_baseChangeChart hg' V₀ V₀' U).isoPullback.hom

/-- The functions on `U ×_X X'` as an algebra over `A`, through `U`. -/
@[instance_reducible]
def baseChangeChartAlgebra :
    Algebra (baseChartRing B S hS D.Y V₀)
      (Γ(chartScheme (D.baseChangeChart hg' U), ⊤) : Type u) :=
  ((BigFppfOver.toScheme B S hS).map
    (D.baseChangeChartProjection hg' U ≫ baseChartHom B S hS D.f V₀ U)).appTop.hom.toAlgebra

/-- The functions on `U ×_X X'` as an algebra over those on `U`. -/
@[instance_reducible]
def baseChangeChartChartAlgebra :
    Algebra (Γ(chartScheme U, ⊤) : Type u)
      (Γ(chartScheme (D.baseChangeChart hg' U), ⊤) : Type u) :=
  ((BigFppfOver.toScheme B S hS).map
    (D.baseChangeChartProjection hg' U)).appTop.hom.toAlgebra

/-- The pullback of a function from `V₀` to `U` and then to `U ×_X X'` is that along the composite.
-/
theorem appTop_baseChangeChart_projection (a : baseChartRing B S hS D.Y V₀) :
    ((BigFppfOver.toScheme B S hS).map (D.baseChangeChartProjection hg' U)).appTop.hom
        (((BigFppfOver.toScheme B S hS).map
          (baseChartHom B S hS D.f V₀ U)).appTop.hom a) =
      ((BigFppfOver.toScheme B S hS).map
        (D.baseChangeChartProjection hg' U ≫
          baseChartHom B S hS D.f V₀ U)).appTop.hom a := by
  rw [(BigFppfOver.toScheme B S hS).map_comp, Scheme.Hom.comp_appTop, CommRingCat.comp_apply]

/-- The pullback of a function from `V₀` to `U ×_X X'` through `V₀'` is that through `U`. -/
theorem appTop_baseChangeChart_base (a : baseChartRing B S hS D.Y V₀) :
    ((BigFppfOver.toScheme B S hS).map
          (baseChartHom B S hS D.f' V₀' (D.baseChangeChart hg' U))).appTop.hom
        (((BigFppfOver.toScheme B S hS).map
          (baseChartHom B S hS D.g V₀ V₀')).appTop.hom a) =
      ((BigFppfOver.toScheme B S hS).map
        (D.baseChangeChartProjection hg' U ≫
          baseChartHom B S hS D.f V₀ U)).appTop.hom a := by
  rw [(D.isPullback_site_baseChangeChart hg' V₀ V₀' U).w,
    (BigFppfOver.toScheme B S hS).map_comp, Scheme.Hom.comp_appTop, CommRingCat.comp_apply]

/-- The isomorphism of `A`-algebras of `𝒪_X(U) ⊗_A B` with the functions on `U ×_X X'`. -/
def chartRingTensorAlgEquiv [IsAffine (chartScheme V₀)] [IsAffine (chartScheme V₀')]
    [IsAffine (chartScheme U)] :
    letI := baseChartAlgebra B S hS D.f V₀ U
    letI := baseChartAlgebra B S hS D.g V₀ V₀'
    letI := D.baseChangeChartAlgebra hg' V₀ U
    (Γ(chartScheme U, ⊤) : Type u) ⊗[baseChartRing B S hS D.Y V₀]
        (baseChartRing B S hS D.Y' V₀') ≃ₐ[baseChartRing B S hS D.Y V₀]
      (Γ(chartScheme (D.baseChangeChart hg' U), ⊤) : Type u) := by
  letI := baseChartAlgebra B S hS D.f V₀ U
  letI := baseChartAlgebra B S hS D.g V₀ V₀'
  letI := D.baseChangeChartAlgebra hg' V₀ U
  haveI : IsAffine ((BigFppfOver.toScheme B S hS).obj
    ((SmallEtale.toOver B S hS D.Y.1).obj V₀)) := ‹IsAffine (chartScheme V₀)›
  haveI : IsAffine ((BigFppfOver.toScheme B S hS).obj
    ((SmallEtale.toOver B S hS D.Y'.1).obj V₀')) := ‹IsAffine (chartScheme V₀')›
  haveI : IsAffine ((BigFppfOver.toScheme B S hS).obj
    ((SmallEtale.toOver B S hS D.X.1).obj U)) := ‹IsAffine (chartScheme U)›
  exact AlgebraicGeometry.algEquivTensorAppTopOfIsPullback
    (D.isPullback_chartScheme_baseChangeChart hg' V₀ V₀' U) rfl rfl
    (D.appTop_baseChangeChart_projection hg' V₀ U)
    (D.appTop_baseChangeChart_base hg' V₀ V₀' U)

/-- The isomorphism takes `b ⊗ c` to the product of the pullbacks of `b` and `c`. -/
theorem chartRingTensorAlgEquiv_tmul [IsAffine (chartScheme V₀)] [IsAffine (chartScheme V₀')]
    [IsAffine (chartScheme U)] (b : Γ(chartScheme U, ⊤))
    (c : baseChartRing B S hS D.Y' V₀') :
    letI := baseChartAlgebra B S hS D.f V₀ U
    letI := baseChartAlgebra B S hS D.g V₀ V₀'
    letI := D.baseChangeChartAlgebra hg' V₀ U
    D.chartRingTensorAlgEquiv hg' V₀ V₀' U (b ⊗ₜ[baseChartRing B S hS D.Y V₀] c) =
      ((BigFppfOver.toScheme B S hS).map
          (D.baseChangeChartProjection hg' U)).appTop.hom b *
        ((BigFppfOver.toScheme B S hS).map
          (baseChartHom B S hS D.f' V₀' (D.baseChangeChart hg' U))).appTop.hom c := by
  let := baseChartAlgebra B S hS D.f V₀ U
  let := baseChartAlgebra B S hS D.g V₀ V₀'
  let := D.baseChangeChartAlgebra hg' V₀ U
  exact AlgebraicGeometry.algEquivTensorAppTopOfIsPullback_tmul
    (D.isPullback_chartScheme_baseChangeChart hg' V₀ V₀' U) rfl rfl
    (D.appTop_baseChangeChart_projection hg' V₀ U)
    (D.appTop_baseChangeChart_base hg' V₀ V₀' U) b c

/-- The isomorphism takes `b ⊗ 1` to the pullback of `b`. -/
theorem chartRingTensorAlgEquiv_tmul_one [IsAffine (chartScheme V₀)]
    [IsAffine (chartScheme V₀')] [IsAffine (chartScheme U)] (b : Γ(chartScheme U, ⊤)) :
    letI := baseChartAlgebra B S hS D.f V₀ U
    letI := baseChartAlgebra B S hS D.g V₀ V₀'
    letI := D.baseChangeChartAlgebra hg' V₀ U
    D.chartRingTensorAlgEquiv hg' V₀ V₀' U (b ⊗ₜ[baseChartRing B S hS D.Y V₀] 1) =
      ((BigFppfOver.toScheme B S hS).map
        (D.baseChangeChartProjection hg' U)).appTop.hom b := by
  let := baseChartAlgebra B S hS D.f V₀ U
  let := baseChartAlgebra B S hS D.g V₀ V₀'
  let := D.baseChangeChartAlgebra hg' V₀ U
  rw [D.chartRingTensorAlgEquiv_tmul hg' V₀ V₀' U b 1, map_one, mul_one]

/-- The isomorphism of `𝒪_X(U)`-algebras of `𝒪_X(U) ⊗_A B` with the functions on `U ×_X X'`. -/
def chartRingTensorAlgEquivChart [IsAffine (chartScheme V₀)] [IsAffine (chartScheme V₀')]
    [IsAffine (chartScheme U)] :
    letI := baseChartAlgebra B S hS D.f V₀ U
    letI := baseChartAlgebra B S hS D.g V₀ V₀'
    letI := D.baseChangeChartChartAlgebra hg' U
    (Γ(chartScheme U, ⊤) : Type u) ⊗[baseChartRing B S hS D.Y V₀]
        (baseChartRing B S hS D.Y' V₀') ≃ₐ[Γ(chartScheme U, ⊤)]
      (Γ(chartScheme (D.baseChangeChart hg' U), ⊤) : Type u) := by
  letI := baseChartAlgebra B S hS D.f V₀ U
  letI := baseChartAlgebra B S hS D.g V₀ V₀'
  letI := D.baseChangeChartAlgebra hg' V₀ U
  letI := D.baseChangeChartChartAlgebra hg' U
  refine AlgEquiv.ofRingEquiv (f := (D.chartRingTensorAlgEquiv hg' V₀ V₀' U).toRingEquiv)
    fun b ↦ ?_
  rw [Algebra.TensorProduct.algebraMap_apply]
  simp only [Algebra.algebraMap_self_apply]
  exact D.chartRingTensorAlgEquiv_tmul_one hg' V₀ V₀' U b

end BaseChangeDiagram

end AlgebraicGeometry.Space
