/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/HigherDirectImageGeometricStalkCohomology.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings.
-/
module

public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.CohomologyAffineFlatBaseChange
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.FormalFunctionsGeometricStalk
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.HigherDirectImageSectionsLinear
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.HigherDirectImageQuasicoherent
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.EtaleLocalRingSpectrum
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.GeometricModuleStalkQuasicoherent

/-!
# The stalk of a higher direct image at a geometric point

Let `f : X ⟶ Y` be quasi-compact and quasi-separated, `Y` locally Noetherian, `F` quasi-coherent and
`ȳ` a geometric point of `Y`. The stalk `(R ᵖ f_* F)_ȳ` is the cohomology of the inverse image of
`F` on `Spec 𝒪_{Y, ȳ} ×_Y X`, by flat base change along `Spec 𝒪_{Y, ȳ} ⟶ U₀` for an affine
neighbourhood `U₀` of `ȳ`.

## References

* [Stacks Project, Tag 08B1](https://stacks.math.columbia.edu/tag/08B1)
* [Stacks Project, Tag 073K](https://stacks.math.columbia.edu/tag/073K)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite TensorProduct DCAG.Cohomology.SiteModules

attribute [local instance 5000] SheafOfModules.instAbelian

universe u v

namespace AlgebraicGeometry.Space

attribute [local instance] hasInjectiveResolutions_modules

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S} {X Y : AlgebraicSpaces B S hS}
  (f : X ⟶ Y) (y : GeometricPoint B S hS Y.1)
  (hY : HasEtaleLocalProperty B S hS Y.1 (fun V : Scheme.{u} ↦ IsLocallyNoetherian V))

/-- The projection `U₀ ×_Y X ⟶ U₀` over the affine neighbourhood `U₀` of `ȳ`. -/
abbrev geometricChartProjection :
    chartBaseChangeSpace B S hS f (affineEtaleNeighborhood Y y).chart ⟶
      schemeSpace ((SmallEtale.toOver B S hS Y.1).obj (affineEtaleNeighborhood Y y).chart) :=
  chartBaseChangeProjection B S hS f (affineEtaleNeighborhood Y y).chart

/-- The base change `X' = Spec 𝒪_{Y, ȳ} ×_Y X`. -/
abbrev geometricBaseChange : AlgebraicSpaces B S hS :=
  pullback (schemeSpaceMap (etaleLocalRingSpecToChart (y := y) hY)) (geometricChartProjection f y)

/-- The inverse image `F'` of `F` on `Spec 𝒪_{Y, ȳ} ×_Y X`. -/
abbrev geometricBaseChangeModule (F : Modules.{u, u} B S hS X.1 X.2) :
    Modules.{u, u} B S hS (geometricBaseChange f y hY).1 (geometricBaseChange f y hY).2 :=
  (modulePullback B S hS (pullback.snd _ _)).obj
    ((chartBaseChangeModulePullback B S hS f (affineEtaleNeighborhood Y y).chart).obj F)

/-- The ring of functions on `Spec 𝒪_{Y, ȳ}` is `𝒪_{Y, ȳ}`. -/
noncomputable irreducible_def etaleLocalRingSpecFunctionsEquiv :
    Γ((BigFppfOver.toScheme B S hS).obj (etaleLocalRingSpecObject (y := y) hY), ⊤) ≃+*
      etaleLocalRing B S hS Y.1 y :=
  (Scheme.ΓSpecIso (.of (etaleLocalRingModel Y y))).commRingCatIsoToRingEquiv.trans
    (etaleLocalRingModelEquiv Y y)

/-- The pullback of a function on `U₀` to `Spec 𝒪_{Y, ȳ}` is its germ at `ȳ`. -/
theorem etaleLocalRingSpecFunctionsEquiv_appTop
    (a : Γ((BigFppfOver.toScheme B S hS).obj
      ((SmallEtale.toOver B S hS Y.1).obj (affineEtaleNeighborhood Y y).chart), ⊤)) :
    etaleLocalRingSpecFunctionsEquiv y hY
        (((BigFppfOver.toScheme B S hS).map (etaleLocalRingSpecToChart (y := y) hY)).appTop a) =
      etaleLocalRingGerm B S hS Y.1 y (op (affineEtaleNeighborhood Y y)) a := by
  rw [etaleLocalRingSpecFunctionsEquiv_def]
  change etaleLocalRingModelEquiv Y y ((Scheme.ΓSpecIso (.of (etaleLocalRingModel Y y))).hom
    ((etaleLocalRingSpecToChartScheme Y y).appTop a)) = _
  rw [etaleLocalRingSpecToChartScheme_appTop, ← CommRingCat.comp_apply, Iso.inv_hom_id,
    CommRingCat.id_apply, etaleLocalRingModelEquiv_germ]

/-- For an isomorphism `θ : R ≅ R'` of `K`-algebras, the isomorphism `R ⊗[K] M ≅ R' ⊗[K] M` is
`θ`-semilinear. -/
theorem _root_.AlgEquiv.rTensor_smul {K R R' M : Type*} [CommRing K] [CommRing R] [CommRing R']
    [Algebra K R] [Algebra K R'] [AddCommGroup M] [Module K M] (θ : R ≃ₐ[K] R') (r : R)
    (z : R ⊗[K] M) :
    θ.toLinearEquiv.rTensor M (r • z) = θ r • θ.toLinearEquiv.rTensor M z := by
  induction z using TensorProduct.inductionOn with
  | add z w hz hw => rw [smul_add, map_add, hz, hw, map_add, smul_add]
  | tmul s m =>
    rw [TensorProduct.smul_tmul', LinearEquiv.rTensor_tmul, LinearEquiv.rTensor_tmul,
      TensorProduct.smul_tmul', AlgEquiv.toLinearEquiv_apply, AlgEquiv.toLinearEquiv_apply,
      smul_eq_mul, smul_eq_mul, map_mul]

/-- The composite of an `R`-linear, a `θ`-semilinear and two `O`-linear isomorphisms, as an
`R`-linear isomorphism to the restriction of scalars along `θ`. -/
def _root_.ModuleCat.restrictScalarsSemilinearCompositeEquiv {R O P Q Q' : Type*} [CommRing R]
    [CommRing O] (θ : R →+* O) {N : ModuleCat.{v} R} {M : ModuleCat.{v} O} {_ : AddCommGroup P}
    {_ : Module R P} {_ : AddCommGroup Q} {_ : Module O Q} {_ : AddCommGroup Q'} {_ : Module O Q'}
    (e₄ : P ≃ₗ[R] N) (e₃ : P ≃+ Q) (h₃ : ∀ (r : R) (x : P), e₃ (r • x) = θ r • e₃ x)
    (e₂ : Q ≃ₗ[O] Q') (e₁ : Q' ≃ₗ[O] M) :
    N ≃ₗ[R] (ModuleCat.restrictScalars θ).obj M :=
  AddEquiv.toLinearEquiv (M₂ := (ModuleCat.restrictScalars θ).obj M)
    (e₄.symm.toAddEquiv.trans (e₃.trans (e₂.toAddEquiv.trans e₁.toAddEquiv))) fun r z ↦ by
      change e₁ (e₂ (e₃ (e₄.symm (r • z)))) = θ r • e₁ (e₂ (e₃ (e₄.symm z)))
      rw [map_smul e₄.symm, h₃, map_smul, map_smul]

variable {f}

/-- For a quasi-compact and quasi-separated `f`, a locally Noetherian `Y` and a quasi-coherent `F`,
the isomorphism `(R ᵖ f_* F)_ȳ ≅ H ᵖ (X', F')`. -/
def geometricStalkCohomologyLinearEquiv (hfqc : IsQuasiCompact B S hS f.hom)
    (hfqs : IsQuasiSeparated B S hS f.hom) (F : Modules.{u, u} B S hS X.1 X.2)
    [F.IsQuasicoherentOnSite] (p : ℕ) :
    cohomologyRes (baseFunctionsToGlobalSections B S hS
        (pullback.fst (schemeSpaceMap (etaleLocalRingSpecToChart (y := y) hY))
          (geometricChartProjection f y))) p
        ((modulePullback B S hS
          (pullback.snd (schemeSpaceMap (etaleLocalRingSpecToChart (y := y) hY))
            (geometricChartProjection f y))).obj
          ((chartBaseChangeModulePullback B S hS f (affineEtaleNeighborhood Y y).chart).obj F))
      ≃ₗ[Γ((BigFppfOver.toScheme B S hS).obj (etaleLocalRingSpecObject (y := y) hY), ⊤)]
      (ModuleCat.restrictScalars (etaleLocalRingSpecFunctionsEquiv y hY).toRingHom).obj
        (geometricModuleStalk B S hS Y y (moduleHigherPushforward B S hS f F p)) :=
  have := hasInjectiveResolutions_modules B S hS X.1 X.2
  let N := affineEtaleNeighborhood Y y
  let V := (SmallEtale.toOver B S hS Y.1).obj N.chart
  let G := moduleHigherPushforward B S hS f F p
  have hG : G.IsQuasicoherentOnSite :=
    isQuasicoherentOnSite_rightDerived_modulePushforward' B S hS f
      hfqc hfqs F p
  haveI : ((chartBaseChangeModulePullback B S hS f N.chart).obj F).IsQuasicoherentOnSite :=
    isQuasicoherentOnSite_etaleModulePullback B S hS (chartBaseChangeInclusion B S hS f N.chart)
      (isEtale_chartBaseChangeInclusion B S hS f N.chart) F inferInstance
  letI : Algebra Γ((BigFppfOver.toScheme B S hS).obj V, ⊤) (etaleLocalRing B S hS Y.1 y) :=
    etaleLocalRingChartAlgebra Y y N
  letI :=
    ((BigFppfOver.toScheme B S hS).map (etaleLocalRingSpecToChart (y := y) hY)).appTop.hom.toAlgebra
  let θ : Γ((BigFppfOver.toScheme B S hS).obj (etaleLocalRingSpecObject (y := y) hY), ⊤) ≃ₐ[
      Γ((BigFppfOver.toScheme B S hS).obj V, ⊤)] etaleLocalRing B S hS Y.1 y :=
    AlgEquiv.ofRingEquiv (f := etaleLocalRingSpecFunctionsEquiv y hY)
      fun a ↦ etaleLocalRingSpecFunctionsEquiv_appTop y hY a
  let H := cohomologyRes (baseFunctionsToGlobalSections B S hS (geometricChartProjection f y)) p
    ((chartBaseChangeModulePullback B S hS f N.chart).obj F)
  let e₁ := geometricModuleStalkTensorEquiv Y y G hG N (isAffine_affineEtaleNeighborhood Y y)
  let e₂ := LinearEquiv.baseChange (Γ((BigFppfOver.toScheme B S hS).obj V, ⊤))
    (etaleLocalRing B S hS Y.1 y) _ _
    (chartSectionsHigherDirectImageLinearEquiv f hfqc hfqs F N.chart
      (isAffine_affineEtaleNeighborhood Y y) p)
  let e₃ := θ.toLinearEquiv.rTensor H
  let e₄ := cohomologyFlatBaseChangeEquiv B S hS (etaleLocalRingSpecToChart (y := y) hY)
    (geometricChartProjection f y)
    ((chartBaseChangeModulePullback B S hS f N.chart).obj F)
    (isQuasiCompact_chartBaseChangeProjection B S hS f N.chart hfqc)
    (isQuasiSeparated_chartBaseChangeProjection B S hS f N.chart hfqs) inferInstance p
  ModuleCat.restrictScalarsSemilinearCompositeEquiv
    (etaleLocalRingSpecFunctionsEquiv y hY).toRingHom e₄ e₃.toAddEquiv
    (fun r x ↦ (AlgEquiv.rTensor_smul θ r x).trans (congrArg (· • _)
      (by simp only [θ, AlgEquiv.ofRingEquiv_apply]; rfl))) e₂ e₁

end AlgebraicGeometry.Space
