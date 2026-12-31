/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/AffineDirectImageCartesian.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library.
-/
module

public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.AffineDirectImageQuasicoherent
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.AffineHigherPushforwardVanishing
public import AlgebraicSpaceTheory.DescentAndAlgebraicSpaces.Spaces.QuasicoherentCartesianOnAffineCharts
public import AlgebraicSpaceTheory.DescentAndAlgebraicSpaces.Spaces.SmoothLocalProperties
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Descent.AffineHomEtaleDescent
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.ClosedSubspaceIdealCartesian
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.ClosedSubspaceIdealOrderIso
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.EtaleLocalRingFibreProduct
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.AffineBaseChangeChart
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.EtaleModulePullbackUnitComp
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ModuleHigherPushforwardEtaleBaseChange
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ModulePushforwardChartComparison
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.RepresentedAffinePushforwardQuasicoherent
public import Preliminaries.CommutativeAlgebra.Flat.EqualizerBaseChange
public import Preliminaries.ModulesOnSites.Sheaf.GlobalPresentationOfPresentation
public import Preliminaries.ModulesOnSites.Sheaf.ToposPushforwardModules.CommRingModuleData
public import Preliminaries.SheavesOfModules.InvertiblePullbackFlat.SectionGenerator
public import Preliminaries.SheavesOfModules.PicardGroup.Descent
public import Preliminaries.SheavesOfModules.PicardGroup.Scheme
public import SchemeTheory.Divisors.FiniteTrivialize.TargetCover
public import SchemeTheory.Divisors.NormAmple.Nonvanishing
public import SchemeTheory.Divisors.NormInvertible.Cocycle

/-!
# The direct image of a quasi-coherent module along an affine morphism

Let `f : X' ⟶ X` be an affine morphism of algebraic spaces and `M` a quasi-coherent module on `X'`.
Then `f_* M` is quasi-coherent. For a morphism `V ⟶ W` of affine étale charts of `X`, the ring of
functions of `V ×_X X'` is `𝒪(V) ⊗_{𝒪(W)} 𝒪(W ×_X X')`, so that `𝒪(V) ⊗_{𝒪(W)} M(W ×_X X') = M(V ×_X
X')`.

## Main results

* `AlgebraicGeometry.Space.isPushout_chartRing_smallBaseChange`: the pushout of the rings of
  functions.
* `AlgebraicGeometry.Space.isQuasicoherentOnSite_modulePushforward_of_isAffineHom'`: the direct
  image of a quasi-coherent module along an affine morphism is quasi-coherent.

## References

* [Stacks Project, Tag 07U8](https://stacks.math.columbia.edu/tag/07U8)
* [Stacks Project, Tag 03DX](https://stacks.math.columbia.edu/tag/03DX)
* [Stacks Project, Tag 01SG](https://stacks.math.columbia.edu/tag/01SG)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite TensorProduct

universe u m

/-- Let `Bb` be the pushout of `Sr` and `A` over `R`, and `P₁ ⟶ P₂` the `R`-linear map given by an
`A`-linear map `N ⟶ N'` through isomorphisms of groups that are compatible with the scalars. If `Bb
⊗_A N ⟶ N'` is bijective, then so is `Sr ⊗_R P₁ ⟶ P₂`. -/
theorem Algebra.IsPushout.bijective_liftBaseChange_of_addEquiv
    {R Sr A Bb : Type*} [CommRing R] [CommRing Sr] [CommRing A] [CommRing Bb]
    [Algebra R Sr] [Algebra R A] [Algebra A Bb] [Algebra Sr Bb] [Algebra R Bb]
    [IsScalarTower R A Bb] [IsScalarTower R Sr Bb] [Algebra.IsPushout R Sr A Bb]
    {N N' P₁ P₂ : Type*} [AddCommGroup N] [Module A N] [AddCommGroup N'] [Module A N']
    [Module Bb N'] [IsScalarTower A Bb N']
    [AddCommGroup P₁] [iP₁ : Module R P₁] [AddCommGroup P₂] [iR₂ : Module R P₂]
    [iS₂ : Module Sr P₂] [iT₂ : IsScalarTower R Sr P₂]
    (ψ : N →ₗ[A] N') (hψ : Function.Bijective (LinearMap.liftBaseChange Bb ψ))
    (φ : P₁ →ₗ[R] P₂) (e₁ : P₁ ≃+ N) (e₂ : P₂ ≃+ N')
    (h₁ : ∀ (r : R) (p : P₁), e₁ (r • p) = algebraMap R A r • e₁ p)
    (h₂ : ∀ (s : Sr) (p : P₂), e₂ (s • p) = algebraMap Sr Bb s • e₂ p)
    (hφ : ∀ p, e₂ (φ p) = ψ (e₁ p)) :
    Function.Bijective (LinearMap.liftBaseChange Sr φ) := by
  let : Module R N := Module.compHom N (algebraMap R A)
  have : IsScalarTower R A N := IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl
  let : Module Sr N' := Module.compHom N' (algebraMap Sr Bb)
  have : IsScalarTower Sr Bb N' := IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl
  let : Module R N' := Module.compHom N' (algebraMap R Bb)
  have : IsScalarTower R Sr N' := IsScalarTower.of_algebraMap_smul fun r x ↦ by
    change algebraMap Sr Bb (algebraMap R Sr r) • x = algebraMap R Bb r • x
    rw [IsScalarTower.algebraMap_apply R Sr Bb r]
  have : IsScalarTower R A N' := IsScalarTower.of_algebraMap_smul fun r x ↦
    (algebraMap_smul Bb (algebraMap R A r) x).symm.trans
      (congrArg (· • x) (IsScalarTower.algebraMap_apply R A Bb r).symm)
  let E₁ : P₁ ≃ₗ[R] N := { e₁ with map_smul' := h₁ }
  let E₂ : P₂ ≃ₗ[Sr] N' := { e₂ with map_smul' := h₂ }
  let φ' : N →ₗ[R] N' := ψ.restrictScalars R
  have h := LinearMap.bijective_liftBaseChange_restrictScalars_of_isPushout (R := R) (S := Sr)
    (B := Bb) ψ hψ
  let C := TensorProduct.AlgebraTensorModule.congr (LinearEquiv.refl Sr Sr) E₁
  have hfun : LinearMap.liftBaseChange Sr φ = E₂.symm.toLinearMap ∘ₗ
      LinearMap.liftBaseChange Sr φ' ∘ₗ C.toLinearMap :=
    TensorProduct.AlgebraTensorModule.ext fun s x ↦ E₂.injective <| by
      simp only [C, LinearMap.comp_apply, LinearMap.liftBaseChange_tmul, LinearEquiv.coe_coe,
        TensorProduct.AlgebraTensorModule.congr_tmul, LinearEquiv.apply_symm_apply, map_smul]
      change s • e₂ (φ x) = s • ψ (e₁ x)
      rw [hφ]
  rw [hfun]
  exact E₂.symm.bijective.comp (h.comp C.bijective)

namespace AlgebraicGeometry.Space

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S} {X X' : AlgebraicSpaces B S hS}

/-- Let `f : X' ⟶ X` be representable and `V ⟶ W` a morphism of affine charts of `X` with affine
`W ×_X X'`. The ring of functions of `V ×_X X'` is the pushout of those of `V` and `W ×_X X'` over
that of `W`. -/
theorem isPushout_chartRing_smallBaseChange (f : X' ⟶ X)
    (hf : yoneda.relativelyRepresentable f.hom) {V W : SmallEtale B S hS X.1} (k : V ⟶ W)
    (hXW : IsAffine ((BigFppfOver.toScheme B S hS).obj (hf.pullback W.1.hom)))
    (hV : IsAffine ((BigFppfOver.toScheme B S hS).obj V.1.left))
    (hW : IsAffine ((BigFppfOver.toScheme B S hS).obj W.1.left)) :
    letI : Algebra (chartRing B S hS X.1 X.2 W) (chartRing B S hS X.1 X.2 V) := chartAlgebra k
    letI : Algebra (chartRing B S hS X.1 X.2 W)
        (chartRing B S hS X'.1 X'.2 ((smallBaseChange B S hS f hf).obj W)) :=
      ((smallBaseChangeSharp B S hS f hf).hom.app (op W)).hom.toAlgebra
    letI : Algebra (chartRing B S hS X'.1 X'.2 ((smallBaseChange B S hS f hf).obj W))
        (chartRing B S hS X'.1 X'.2 ((smallBaseChange B S hS f hf).obj V)) :=
      chartAlgebra ((smallBaseChange B S hS f hf).map k)
    letI : Algebra (chartRing B S hS X.1 X.2 V)
        (chartRing B S hS X'.1 X'.2 ((smallBaseChange B S hS f hf).obj V)) :=
      ((smallBaseChangeSharp B S hS f hf).hom.app (op V)).hom.toAlgebra
    letI : Algebra (chartRing B S hS X.1 X.2 W)
        (chartRing B S hS X'.1 X'.2 ((smallBaseChange B S hS f hf).obj V)) :=
      (((smallBaseChangeSharp B S hS f hf).hom.app (op V)).hom.comp (chartRestrict k)).toAlgebra
    ∃ (_ : IsScalarTower (chartRing B S hS X.1 X.2 W)
        (chartRing B S hS X'.1 X'.2 ((smallBaseChange B S hS f hf).obj W))
        (chartRing B S hS X'.1 X'.2 ((smallBaseChange B S hS f hf).obj V)))
      (_ : IsScalarTower (chartRing B S hS X.1 X.2 W) (chartRing B S hS X.1 X.2 V)
        (chartRing B S hS X'.1 X'.2 ((smallBaseChange B S hS f hf).obj V))),
      Algebra.IsPushout (chartRing B S hS X.1 X.2 W) (chartRing B S hS X.1 X.2 V)
        (chartRing B S hS X'.1 X'.2 ((smallBaseChange B S hS f hf).obj W))
        (chartRing B S hS X'.1 X'.2 ((smallBaseChange B S hS f hf).obj V)) := by
  let : Algebra (chartRing B S hS X.1 X.2 W) (chartRing B S hS X.1 X.2 V) := chartAlgebra k
  let : Algebra (chartRing B S hS X.1 X.2 W)
      (chartRing B S hS X'.1 X'.2 ((smallBaseChange B S hS f hf).obj W)) :=
    ((smallBaseChangeSharp B S hS f hf).hom.app (op W)).hom.toAlgebra
  let : Algebra (chartRing B S hS X'.1 X'.2 ((smallBaseChange B S hS f hf).obj W))
      (chartRing B S hS X'.1 X'.2 ((smallBaseChange B S hS f hf).obj V)) :=
    chartAlgebra ((smallBaseChange B S hS f hf).map k)
  let : Algebra (chartRing B S hS X.1 X.2 V)
      (chartRing B S hS X'.1 X'.2 ((smallBaseChange B S hS f hf).obj V)) :=
    ((smallBaseChangeSharp B S hS f hf).hom.app (op V)).hom.toAlgebra
  let : Algebra (chartRing B S hS X.1 X.2 W)
      (chartRing B S hS X'.1 X'.2 ((smallBaseChange B S hS f hf).obj V)) :=
    (((smallBaseChangeSharp B S hS f hf).hom.app (op V)).hom.comp (chartRestrict k)).toAlgebra
  have h₁ : IsScalarTower (chartRing B S hS X.1 X.2 W)
      (chartRing B S hS X'.1 X'.2 ((smallBaseChange B S hS f hf).obj W))
      (chartRing B S hS X'.1 X'.2 ((smallBaseChange B S hS f hf).obj V)) :=
    IsScalarTower.of_algebraMap_eq fun r ↦ ConcreteCategory.congr_hom
      ((smallBaseChangeSharp B S hS f hf).hom.naturality k.op) r
  have h₂ : IsScalarTower (chartRing B S hS X.1 X.2 W) (chartRing B S hS X.1 X.2 V)
      (chartRing B S hS X'.1 X'.2 ((smallBaseChange B S hS f hf).obj V)) :=
    IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  refine ⟨h₁, h₂, (CommRingCat.isPushout_iff_isPushout.1 ?_).symm⟩
  exact isPushout_appTop_representablePullback B S hS f hf k hXW hV hW

/-- Let `f : X' ⟶ X` be representable, `M` a module on `X'` and `V ⟶ W` a morphism of affine étale
charts of `X` with affine `W ×_X X'`. If the base change of the sections of `M` along `V ×_X X' ⟶ W
×_X X'` is bijective, then so is that of the sections of `f_* M` along `V ⟶ W`. -/
theorem bijective_sectionsBaseChange_smallBaseChangeModulePushforward_of_isAffineHom
    (f : X' ⟶ X) (hf : yoneda.relativelyRepresentable f.hom)
    (M : Modules.{u, m} B S hS X'.1 X'.2) {V W : SmallEtale B S hS X.1} (k : V ⟶ W)
    (hXW : IsAffine ((BigFppfOver.toScheme B S hS).obj (hf.pullback W.1.hom)))
    (hV : IsAffine ((BigFppfOver.toScheme B S hS).obj V.1.left))
    (hW : IsAffine ((BigFppfOver.toScheme B S hS).obj W.1.left))
    (hM : Function.Bijective (sectionsBaseChange M ((smallBaseChange B S hS f hf).map k))) :
    Function.Bijective (sectionsBaseChange (F := X.1) (hF := X.2)
      ((smallBaseChangeModulePushforward B S hS f hf).obj M) k) := by
  let G := smallBaseChange B S hS f hf
  let : Algebra (chartRing B S hS X.1 X.2 W) (chartRing B S hS X.1 X.2 V) := chartAlgebra k
  let : Algebra (chartRing B S hS X.1 X.2 W)
      (chartRing B S hS X'.1 X'.2 (G.obj W)) :=
    ((smallBaseChangeSharp B S hS f hf).hom.app (op W)).hom.toAlgebra
  let : Algebra (chartRing B S hS X'.1 X'.2 (G.obj W))
      (chartRing B S hS X'.1 X'.2 (G.obj V)) :=
    chartAlgebra (G.map k)
  let : Algebra (chartRing B S hS X.1 X.2 V)
      (chartRing B S hS X'.1 X'.2 (G.obj V)) :=
    ((smallBaseChangeSharp B S hS f hf).hom.app (op V)).hom.toAlgebra
  let : Algebra (chartRing B S hS X.1 X.2 W)
      (chartRing B S hS X'.1 X'.2 (G.obj V)) :=
    (((smallBaseChangeSharp B S hS f hf).hom.app (op V)).hom.comp (chartRestrict k)).toAlgebra
  obtain ⟨_, _, _⟩ := isPushout_chartRing_smallBaseChange f hf k hXW hV hW
  let : Module (chartRing B S hS X'.1 X'.2 (G.obj W)) (M.val.obj (op (G.obj V))) :=
    chartSectionsModule M (G.map k)
  have : IsScalarTower (chartRing B S hS X'.1 X'.2 (G.obj W))
      (chartRing B S hS X'.1 X'.2 (G.obj V)) (M.val.obj (op (G.obj V))) :=
    chartSections_isScalarTower M (G.map k)
  exact Algebra.IsPushout.bijective_liftBaseChange_of_addEquiv (chartRestrictLinear M (G.map k)) hM
    (iR₂ := chartSectionsModule (F := X.1) (hF := X.2)
      ((smallBaseChangeModulePushforward B S hS f hf).obj M) k)
    (iT₂ := chartSections_isScalarTower (F := X.1) (hF := X.2)
      ((smallBaseChangeModulePushforward B S hS f hf).obj M) k)
    (chartRestrictLinear (F := X.1) (hF := X.2)
      ((smallBaseChangeModulePushforward B S hS f hf).obj M) k) (AddEquiv.refl _) (AddEquiv.refl _)
          (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ ↦ rfl)

/-- The direct image along an affine morphism of a module that is cartesian on affine charts is
cartesian on affine charts. -/
theorem isCartesianOnAffineCharts_smallBaseChangeModulePushforward_of_isAffineHom
    (f : X' ⟶ X) (hf : yoneda.relativelyRepresentable f.hom) (haff : IsAffineHom B S hS f.hom)
    {M : Modules.{u, m} B S hS X'.1 X'.2} (hM : IsCartesianOnAffineCharts M) :
    IsCartesianOnAffineCharts (F := X.1) (hF := X.2)
      ((smallBaseChangeModulePushforward B S hS f hf).obj M) := fun W V hW hV k ↦
  bijective_sectionsBaseChange_smallBaseChangeModulePushforward_of_isAffineHom f hf M k
    (isAffine_smallBaseChange_obj B S hS f hf haff W hW) hV hW
    (hM _ _ (isAffine_smallBaseChange_obj B S hS f hf haff W hW)
      (isAffine_smallBaseChange_obj B S hS f hf haff V hV) _)

/-- The direct image of a quasi-coherent module along an affine morphism, by base change of charts,
is quasi-coherent. -/
theorem isQuasicoherentOnSite_smallBaseChangeModulePushforward_of_isAffineHom
    (f : X' ⟶ X) (hf : yoneda.relativelyRepresentable f.hom) (haff : IsAffineHom B S hS f.hom)
    {M : Modules.{u, u} B S hS X'.1 X'.2} (hM : M.IsQuasicoherentOnSite) :
    ((smallBaseChangeModulePushforward B S hS f hf).obj M).IsQuasicoherentOnSite :=
  isQuasicoherentOnSite_of_isCartesianOnAffineCharts _
    (isCartesianOnAffineCharts_smallBaseChangeModulePushforward_of_isAffineHom f hf haff
      (isCartesianOnAffineCharts_of_isQuasicoherentOnSite B S hS X'.1 X'.2 M hM))

/-- The direct image of a quasi-coherent module along an affine morphism of algebraic spaces is
quasi-coherent. -/
theorem isQuasicoherentOnSite_modulePushforward_of_isAffineHom' (f : X' ⟶ X)
    (haff : IsAffineHom B S hS f.hom) {M : Modules.{u, u} B S hS X'.1 X'.2}
    (hM : M.IsQuasicoherentOnSite) :
    ((modulePushforward B S hS f).obj M).IsQuasicoherentOnSite :=
  SheafOfModules.IsQuasicoherentOnSite.of_iso
    ((modulePushforwardChartIso B S hS f
      (relativelyRepresentable_of_isAffineHom B S hS f haff)).app M).symm
    (isQuasicoherentOnSite_smallBaseChangeModulePushforward_of_isAffineHom f _ haff hM)

end AlgebraicGeometry.Space

end
