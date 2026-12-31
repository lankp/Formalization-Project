/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/TorIndependenceChartModels.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names, statements and docstrings
revised.
-/
module

public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.GeometricEvaluationSections
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Spaces.TorIndependenceSchemeComparison
public import Preliminaries.MoreOnAlgebra.Tor.Independence

/-!
# Strict henselizations as models of étale local rings

The étale local ring of an algebraic space at a geometric point lives in `Type (u + 1)`, the rings
of sections of a scheme live in `Type u`.  For a representable algebraic space and its identity
chart the étale local ring is the strict henselization of the local ring of the chart, which is in
`Type u`.  This file transports the homomorphisms of étale local rings to these models and proves
that Tor independence of the étale local rings gives Tor independence of the models, and that the
models are flat over the rings of sections of affine opens.

## Main definitions

* `AlgebraicGeometry.Space.siteScheme`: the scheme underlying an object of the big fppf category
  over `S`.
* `AlgebraicGeometry.Space.yonedaChartLocalRing`, `AlgebraicGeometry.Space.yonedaChartSH`: the local
  ring of the identity chart at the point under a geometric point, and its strict henselization.
* `AlgebraicGeometry.Space.yonedaChartSHEquiv`: the strict henselization is the étale local ring.
* `AlgebraicGeometry.Space.yonedaChartSHAlgebra`,
  `AlgebraicGeometry.Space.yonedaChartSHAlgebraCongr`: the structure maps of the models over a
  morphism of the site, and over the second of two geometric points with the same image.

## Main results

* `AlgebraicGeometry.Space.torIndependent_yonedaChartSH`: Tor independence of the étale local rings
  at a compatible pair of geometric points gives Tor independence of the models.
* `AlgebraicGeometry.Space.flat_tensorProduct_lift_chart`,
  `AlgebraicGeometry.Space.flat_tensorProduct_lift_yonedaChart`: the map
  `Γ(U, U') ⊗_{Γ(W, W')} 𝒪^{sh}_{W, w̄} ⟶ 𝒪^{sh}_{U, ū}` is flat.
* `AlgebraicGeometry.Space.flat_algebraMap_yonedaChartSH`: the model is flat over the ring of
  sections of an affine open containing the point.

## References

* [Stacks Project, Tag 04KF](https://stacks.math.columbia.edu/tag/04KF)
* [Stacks Project, Tag 04NG](https://stacks.math.columbia.edu/tag/04NG)
* [Stacks Project, Tag 05VU](https://stacks.math.columbia.edu/tag/05VU)
* [Stacks Project, Tag 08HV](https://stacks.math.columbia.edu/tag/08HV)
* [Stacks Project, Tag 08IQ](https://stacks.math.columbia.edu/tag/08IQ)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits IsLocalRing Opposite

open scoped TensorProduct

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- The scheme underlying an object of the big fppf category over `S`. -/
abbrev siteScheme (X₀ : BigFppfOver B S hS) : Scheme.{u} :=
  (BigFppfOver.toScheme B S hS).obj X₀

/-- The local ring of the identity chart of a representable algebraic space at the point under a
geometric point. -/
abbrev yonedaChartLocalRing (U₀ : BigFppfOver B S hS)
    (x : GeometricPoint B S hS (yoneda.obj U₀)) : CommRingCat.{u} :=
  chartLocalRing B S hS (yoneda.obj U₀) (yonedaIdentityNeighborhood U₀ x)

/-- **The model in `Type u` of the étale local ring of a representable algebraic space at a
geometric point**: the strict henselization of the local ring of the identity chart. -/
abbrev yonedaChartSH (U₀ : BigFppfOver B S hS)
    (x : GeometricPoint B S hS (yoneda.obj U₀)) : Type u :=
  (chartHenselizationTower B S hS (yoneda.obj U₀)
    (yonedaIdentityNeighborhood U₀ x)).strictHenselization

/-- The model is the étale local ring [Stacks Project, Tag 04KF]. -/
abbrev yonedaChartSHEquiv (U₀ : BigFppfOver B S hS)
    (x : GeometricPoint B S hS (yoneda.obj U₀)) :
    yonedaChartSH B S hS U₀ x ≃+* ↥(etaleLocalRing B S hS (yoneda.obj U₀) x) :=
  chartStrictHenselizationEquiv B S hS (yoneda.obj U₀) (isAlgebraicSpace_yoneda B S hS U₀)
    (yonedaIdentityNeighborhood U₀ x)

/-- **The structure map of the models over a morphism of the site**: the canonical homomorphism of
étale local rings [Stacks Project, Tag 04NG], transported to the models. -/
@[instance_reducible]
def yonedaChartSHAlgebra {U₀ W₀ : BigFppfOver B S hS} (g : U₀ ⟶ W₀)
    (x : GeometricPoint B S hS (yoneda.obj U₀)) :
    Algebra (yonedaChartSH B S hS W₀ (geometricPointMap (yoneda.map g) x))
      (yonedaChartSH B S hS U₀ x) :=
  RingHom.toAlgebra
    ((yonedaChartSHEquiv B S hS U₀ x).symm.toRingHom.comp
      ((etaleLocalRingMap (isAlgebraicSpace_yoneda B S hS U₀) (yoneda.map g) x).comp
        (yonedaChartSHEquiv B S hS W₀ (geometricPointMap (yoneda.map g) x)).toRingHom))

/-- The square of the local ring of the chart of the base, its strict henselization, the local ring
of the chart of the source and its strict henselization commutes [Stacks Project, Tag 05VU]. -/
theorem algebraMap_yonedaChartSH_comp {U₀ W₀ : BigFppfOver B S hS} (g : U₀ ⟶ W₀)
    (x : GeometricPoint B S hS (yoneda.obj U₀))
    (s : ↥(yonedaChartLocalRing B S hS W₀ (geometricPointMap (yoneda.map g) x))) :
    letI := yonedaChartSHAlgebra B S hS g x
    algebraMap (yonedaChartSH B S hS W₀ (geometricPointMap (yoneda.map g) x))
        (yonedaChartSH B S hS U₀ x)
        (algebraMap ↥(yonedaChartLocalRing B S hS W₀ (geometricPointMap (yoneda.map g) x))
          (yonedaChartSH B S hS W₀ (geometricPointMap (yoneda.map g) x)) s) =
      algebraMap ↥(yonedaChartLocalRing B S hS U₀ x) (yonedaChartSH B S hS U₀ x)
        ((((BigFppfOver.toScheme B S hS).map g).stalkMap
          (chartPoint B S hS (yoneda.obj U₀) (yonedaIdentityNeighborhood U₀ x))).hom s) := by
  let := yonedaChartSHAlgebra B S hS g x
  let e := yonedaChartSHEquiv B S hS U₀ x
  exact e.injective ((e.apply_symm_apply _).trans (DFunLike.congr_fun
    (etaleLocalRingMap_comp_chartLocalRingToEtaleLocalRing_yoneda B S hS g x) s).symm)

/-- **The structure map of the models over the second morphism of a compatible pair of geometric
points**: the canonical homomorphism of étale local rings at the second point, precomposed with the
transport along the equality of the two images in the base, and transported to the models. -/
@[instance_reducible]
def yonedaChartSHAlgebraCongr {U₀ V₀ W₀ : BigFppfOver B S hS} (uw : U₀ ⟶ W₀) (vw : V₀ ⟶ W₀)
    {ubar : GeometricPoint B S hS (yoneda.obj U₀)}
    {vbar : GeometricPoint B S hS (yoneda.obj V₀)}
    (hpt : geometricPointMap (yoneda.map uw) ubar = geometricPointMap (yoneda.map vw) vbar) :
    Algebra (yonedaChartSH B S hS W₀ (geometricPointMap (yoneda.map uw) ubar))
      (yonedaChartSH B S hS V₀ vbar) :=
  RingHom.toAlgebra
    ((yonedaChartSHEquiv B S hS V₀ vbar).symm.toRingHom.comp
      (((etaleLocalRingMap (isAlgebraicSpace_yoneda B S hS V₀) (yoneda.map vw) vbar).comp
          (eqToHom (congrArg (etaleLocalRing B S hS (yoneda.obj W₀)) hpt)).hom).comp
        (yonedaChartSHEquiv B S hS W₀ (geometricPointMap (yoneda.map uw) ubar)).toRingHom))

/-- **The comparison of the two models of the étale local ring of the base** at the equal images of
a compatible pair of geometric points. -/
def yonedaChartSHCongrEquiv {U₀ V₀ W₀ : BigFppfOver B S hS} (uw : U₀ ⟶ W₀) (vw : V₀ ⟶ W₀)
    {ubar : GeometricPoint B S hS (yoneda.obj U₀)}
    {vbar : GeometricPoint B S hS (yoneda.obj V₀)}
    (hpt : geometricPointMap (yoneda.map uw) ubar = geometricPointMap (yoneda.map vw) vbar) :
    yonedaChartSH B S hS W₀ (geometricPointMap (yoneda.map uw) ubar) ≃+*
      yonedaChartSH B S hS W₀ (geometricPointMap (yoneda.map vw) vbar) :=
  ((yonedaChartSHEquiv B S hS W₀ (geometricPointMap (yoneda.map uw) ubar)).trans
    ((eqToIso (congrArg (etaleLocalRing B S hS (yoneda.obj W₀))
      hpt)).commRingCatIsoToRingEquiv)).trans
    (yonedaChartSHEquiv B S hS W₀ (geometricPointMap (yoneda.map vw) vbar)).symm

/-- The comparison of the two models of the étale local ring of the base carries the structure
map from the local ring of the chart to the structure map from the local ring of the chart at the
second point, up to the transport along the equality of the two chart local rings. -/
theorem yonedaChartSHCongrEquiv_algebraMap {U₀ V₀ W₀ : BigFppfOver B S hS}
    (uw : U₀ ⟶ W₀) (vw : V₀ ⟶ W₀)
    {ubar : GeometricPoint B S hS (yoneda.obj U₀)}
    {vbar : GeometricPoint B S hS (yoneda.obj V₀)}
    (hpt : geometricPointMap (yoneda.map uw) ubar = geometricPointMap (yoneda.map vw) vbar)
    (h₁ : yonedaChartLocalRing B S hS W₀ (geometricPointMap (yoneda.map uw) ubar) =
      yonedaChartLocalRing B S hS W₀ (geometricPointMap (yoneda.map vw) vbar))
    (s : ↥(yonedaChartLocalRing B S hS W₀ (geometricPointMap (yoneda.map uw) ubar))) :
    yonedaChartSHCongrEquiv B S hS uw vw hpt
        (algebraMap ↥(yonedaChartLocalRing B S hS W₀ (geometricPointMap (yoneda.map uw) ubar))
          (yonedaChartSH B S hS W₀ (geometricPointMap (yoneda.map uw) ubar)) s) =
      algebraMap ↥(yonedaChartLocalRing B S hS W₀ (geometricPointMap (yoneda.map vw) vbar))
        (yonedaChartSH B S hS W₀ (geometricPointMap (yoneda.map vw) vbar))
        ((eqToHom h₁).hom s) := by
  let e := yonedaChartSHEquiv B S hS W₀ (geometricPointMap (yoneda.map vw) vbar)
  exact e.injective ((e.apply_symm_apply _).trans <| DFunLike.congr_fun
    (chartLocalRingToEtaleLocalRing_yonedaIdentityNeighborhood_congr B S hS W₀ hpt h₁
      (congrArg (etaleLocalRing B S hS (yoneda.obj W₀)) hpt)) s)

/-- The comparison of the two models of the étale local ring of the base is compatible with the
two structure maps into the model at the second point. -/
theorem algebraMap_yonedaChartSHCongrEquiv {U₀ V₀ W₀ : BigFppfOver B S hS}
    (uw : U₀ ⟶ W₀) (vw : V₀ ⟶ W₀)
    {ubar : GeometricPoint B S hS (yoneda.obj U₀)}
    {vbar : GeometricPoint B S hS (yoneda.obj V₀)}
    (hpt : geometricPointMap (yoneda.map uw) ubar = geometricPointMap (yoneda.map vw) vbar)
    (t : yonedaChartSH B S hS W₀ (geometricPointMap (yoneda.map uw) ubar)) :
    letI := yonedaChartSHAlgebra B S hS vw vbar
    letI := yonedaChartSHAlgebraCongr B S hS uw vw hpt
    algebraMap (yonedaChartSH B S hS W₀ (geometricPointMap (yoneda.map vw) vbar))
        (yonedaChartSH B S hS V₀ vbar) (yonedaChartSHCongrEquiv B S hS uw vw hpt t) =
      algebraMap (yonedaChartSH B S hS W₀ (geometricPointMap (yoneda.map uw) ubar))
        (yonedaChartSH B S hS V₀ vbar) t :=
  congrArg (fun y ↦ (yonedaChartSHEquiv B S hS V₀ vbar).symm
      (etaleLocalRingMap (isAlgebraicSpace_yoneda B S hS V₀) (yoneda.map vw) vbar y))
    ((yonedaChartSHEquiv B S hS W₀
      (geometricPointMap (yoneda.map vw) vbar)).apply_symm_apply _)

/-- **Tor independence of the étale local rings gives Tor independence of the models.** If two
representable algebraic spaces are Tor independent over a third, then at every compatible pair of
geometric points the three models of the étale local rings are Tor independent. -/
theorem torIndependent_yonedaChartSH {U₀ V₀ W₀ : BigFppfOver B S hS} (uw : U₀ ⟶ W₀)
    (vw : V₀ ⟶ W₀)
    (h : TorIndependent (isAlgebraicSpace_yoneda B S hS U₀) (isAlgebraicSpace_yoneda B S hS V₀)
      (isAlgebraicSpace_yoneda B S hS W₀) (yoneda.map uw) (yoneda.map vw))
    (ubar : GeometricPoint B S hS (yoneda.obj U₀))
    (vbar : GeometricPoint B S hS (yoneda.obj V₀))
    (hpt : geometricPointMap (yoneda.map uw) ubar = geometricPointMap (yoneda.map vw) vbar) :
    letI := yonedaChartSHAlgebra B S hS uw ubar
    letI := yonedaChartSHAlgebraCongr B S hS uw vw hpt
    RingTheory.TorIndependence.TorIndependent
      (yonedaChartSH B S hS W₀ (geometricPointMap (yoneda.map uw) ubar))
      (yonedaChartSH B S hS U₀ ubar) (yonedaChartSH B S hS V₀ vbar) := by
  let := yonedaChartSHAlgebra B S hS uw ubar
  let := yonedaChartSHAlgebraCongr B S hS uw vw hpt
  obtain ⟨φ, ψ, hφ, hψ, htor⟩ := h ubar vbar hpt
  obtain rfl := eq_etaleLocalRingMap (isAlgebraicSpace_yoneda B S hS U₀) (yoneda.map uw) ubar hφ
  obtain rfl := eq_etaleLocalRingMap (isAlgebraicSpace_yoneda B S hS V₀) (yoneda.map vw) vbar hψ
  let : Algebra ↥(etaleLocalRing B S hS (yoneda.obj W₀)
        (geometricPointMap (yoneda.map uw) ubar))
      ↥(etaleLocalRing B S hS (yoneda.obj U₀) ubar) :=
    (etaleLocalRingMap (isAlgebraicSpace_yoneda B S hS U₀) (yoneda.map uw) ubar).toAlgebra
  let : Algebra ↥(etaleLocalRing B S hS (yoneda.obj W₀)
        (geometricPointMap (yoneda.map uw) ubar))
      ↥(etaleLocalRing B S hS (yoneda.obj V₀) vbar) :=
    ((eqToHom (congrArg (etaleLocalRing B S hS (yoneda.obj W₀)) hpt) ≫
      CommRingCat.ofHom (etaleLocalRingMap
        (isAlgebraicSpace_yoneda B S hS V₀) (yoneda.map vw) vbar)).hom).toAlgebra
  exact (RingTheory.TorIndependence.torIndependent_congr_universe.{u, u + 1}
    (yonedaChartSHEquiv B S hS W₀ (geometricPointMap (yoneda.map uw) ubar))
    (yonedaChartSHEquiv B S hS U₀ ubar) (yonedaChartSHEquiv B S hS V₀ vbar)
    (fun _ ↦ (yonedaChartSHEquiv B S hS U₀ ubar).apply_symm_apply _)
    (fun _ ↦ (yonedaChartSHEquiv B S hS V₀ vbar).apply_symm_apply _)).mp htor

/-- **Flatness of strict henselizations over a pair of affine opens** [Stacks Project, Tag 08HV].
Let `f : X ⟶ Y` be a morphism of schemes, let `W' ⊆ Y` and `U' ⊆ f ⁻¹ᵁ W'` be affine opens and let
`u ∈ U'`. Let `Rp`, `Sq` be the local rings of `Y` at `f u` and of `X` at `u`, as localizations of
the rings of sections, and let `Rsh`, `Ssh` be strict henselizations of them over a local
homomorphism. Then the induced map `Γ(X, U') ⊗_{Γ(Y, W')} Rsh ⟶ Ssh` is flat. -/
theorem flat_tensorProduct_lift_chart {X Y : Scheme.{u}} (f : X ⟶ Y)
    {W' : Y.Opens} (hW' : IsAffineOpen W') {U' : X.Opens} (hU' : IsAffineOpen U')
    (hUW : U' ≤ f ⁻¹ᵁ W') {u : X} (hu : u ∈ U')
    (Rp Sq Rsh Ssh : Type u)
    [CommRing Rp] [IsLocalRing Rp] [CommRing Sq] [IsLocalRing Sq]
    [CommRing Rsh] [IsLocalRing Rsh] [CommRing Ssh] [IsLocalRing Ssh]
    [Algebra ↥Γ(Y, W') ↥Γ(X, U')]
    [Algebra ↥Γ(Y, W') Rp] [Algebra ↥Γ(X, U') Sq] [Algebra ↥Γ(Y, W') Sq]
    [Algebra Rp Sq] [IsScalarTower ↥Γ(Y, W') ↥Γ(X, U') Sq]
    [IsScalarTower ↥Γ(Y, W') Rp Sq]
    [IsLocalization.AtPrime Rp (hW'.primeIdealOf ⟨f.base u, hUW hu⟩).asIdeal]
    [IsLocalization.AtPrime Sq (hU'.primeIdealOf ⟨u, hu⟩).asIdeal]
    [Algebra Rp Rsh] [Algebra ↥Γ(Y, W') Rsh] [IsScalarTower ↥Γ(Y, W') Rp Rsh]
    [Algebra Sq Ssh] [Algebra ↥Γ(X, U') Ssh] [IsScalarTower ↥Γ(X, U') Sq Ssh]
    [Algebra Rp Ssh] [IsScalarTower Rp Sq Ssh] [Algebra ↥Γ(Y, W') Ssh]
    [IsScalarTower ↥Γ(Y, W') Rp Ssh] [IsScalarTower ↥Γ(Y, W') ↥Γ(X, U') Ssh]
    [Algebra Rsh Ssh] [IsScalarTower ↥Γ(Y, W') Rsh Ssh]
    [IsLocalHom (algebraMap Rsh Ssh)]
    (halg : ∀ r, algebraMap ↥Γ(Y, W') ↥Γ(X, U') r = (f.appLE W' U' hUW).hom r)
    (LR LS : Type u)
    [Field LR] [Algebra (ResidueField Rp) LR] [IsSepClosure (ResidueField Rp) LR]
    [IsHenselization Rp LR Rsh]
    [Field LS] [Algebra (ResidueField Sq) LS] [IsSepClosure (ResidueField Sq) LS]
    [IsHenselization Sq LS Ssh] :
    RingHom.Flat (Algebra.TensorProduct.lift
      (IsScalarTower.toAlgHom ↥Γ(Y, W') ↥Γ(X, U') Ssh)
      (IsScalarTower.toAlgHom ↥Γ(Y, W') Rsh Ssh) fun _ _ ↦ Commute.all _ _).toRingHom := by
  have : (hU'.primeIdealOf ⟨u, hu⟩).asIdeal.LiesOver
      (hW'.primeIdealOf ⟨f.base u, hUW hu⟩).asIdeal := by
    refine ⟨?_⟩
    have hc := congrArg PrimeSpectrum.asIdeal
      (IsAffineOpen.comap_primeIdealOf_appLE (f := f) (x := u) W' hW' U' hU' hUW hu)
    have hmap : algebraMap ↥Γ(Y, W') ↥Γ(X, U') = (f.appLE W' U' hUW).hom :=
      RingHom.ext halg
    change (hW'.primeIdealOf ⟨f.base u, hUW hu⟩).asIdeal =
      Ideal.comap (algebraMap ↥Γ(Y, W') ↥Γ(X, U')) (hU'.primeIdealOf ⟨u, hu⟩).asIdeal
    rw [hmap]
    exact hc.symm
  exact IsLocalRing.IsHenselization.flat_tensorProduct_lift_atPrime
    (R := ↥Γ(Y, W')) (S := ↥Γ(X, U')) (Rp := Rp) (Sq := Sq)
    (Rsh := Rsh) (Ssh := Ssh) (LR := LR) (LS := LS)
    (hW'.primeIdealOf ⟨f.base u, hUW hu⟩).asIdeal (hU'.primeIdealOf ⟨u, hu⟩).asIdeal

/-- `AlgebraicGeometry.Space.flat_tensorProduct_lift_chart` with the maps `ρ : Γ(Y, W') ⟶ Rp`, `σ :
Γ(X, U') ⟶ Sq` and `φ : Rp ⟶ Sq` between the rings of sections and the local rings given as ring
homomorphisms. -/
private theorem flat_tensorProduct_lift_of_ringHom {X Y : Scheme.{u}} (f : X ⟶ Y) {W' : Y.Opens}
    (hW' : IsAffineOpen W') {U' : X.Opens} (hU' : IsAffineOpen U') (hUW : U' ≤ f ⁻¹ᵁ W') {u : X}
    (hu : u ∈ U') {Rp Sq Rsh Ssh : Type u} [CommRing Rp] [IsLocalRing Rp] [CommRing Sq]
    [IsLocalRing Sq] [CommRing Rsh] [IsLocalRing Rsh] [CommRing Ssh] [IsLocalRing Ssh]
    [Algebra Rp Rsh] [Algebra Sq Ssh] [Algebra ↥Γ(Y, W') ↥Γ(X, U')] [Algebra ↥Γ(Y, W') Rsh]
    [Algebra ↥Γ(X, U') Ssh] [Algebra ↥Γ(Y, W') Ssh] [IsScalarTower ↥Γ(Y, W') ↥Γ(X, U') Ssh]
    [Algebra Rsh Ssh] [IsScalarTower ↥Γ(Y, W') Rsh Ssh] [IsLocalHom (algebraMap Rsh Ssh)]
    (halg : ∀ r, algebraMap ↥Γ(Y, W') ↥Γ(X, U') r = (f.appLE W' U' hUW).hom r)
    (ρ : ↥Γ(Y, W') →+* Rp) (σ : ↥Γ(X, U') →+* Sq) (φ : Rp →+* Sq)
    (hφ : ∀ r, φ (ρ r) = σ ((f.appLE W' U' hUW).hom r))
    (hρ : letI := ρ.toAlgebra
      IsLocalization.AtPrime Rp (hW'.primeIdealOf ⟨f.base u, hUW hu⟩).asIdeal)
    (hσ : letI := σ.toAlgebra
      IsLocalization.AtPrime Sq (hU'.primeIdealOf ⟨u, hu⟩).asIdeal)
    (hRsh : ∀ r, algebraMap ↥Γ(Y, W') Rsh r = algebraMap Rp Rsh (ρ r))
    (hSsh : ∀ a, algebraMap ↥Γ(X, U') Ssh a = algebraMap Sq Ssh (σ a))
    (LR LS : Type u) [Field LR] [Algebra (ResidueField Rp) LR] [IsSepClosure (ResidueField Rp) LR]
    [IsHenselization Rp LR Rsh] [Field LS] [Algebra (ResidueField Sq) LS]
    [IsSepClosure (ResidueField Sq) LS] [IsHenselization Sq LS Ssh] :
    RingHom.Flat (Algebra.TensorProduct.lift
      (IsScalarTower.toAlgHom ↥Γ(Y, W') ↥Γ(X, U') Ssh)
      (IsScalarTower.toAlgHom ↥Γ(Y, W') Rsh Ssh) fun _ _ ↦ Commute.all _ _).toRingHom := by
  let := ρ.toAlgebra
  let := σ.toAlgebra
  let := φ.toAlgebra
  let : Algebra ↥Γ(Y, W') Sq := (φ.comp ρ).toAlgebra
  let : Algebra Rp Ssh := ((algebraMap Sq Ssh).comp φ).toAlgebra
  have : IsScalarTower ↥Γ(Y, W') Rp Sq := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have : IsScalarTower ↥Γ(Y, W') ↥Γ(X, U') Sq := IsScalarTower.of_algebraMap_eq fun r ↦
    (hφ r).trans (congrArg σ (halg r)).symm
  have : IsScalarTower Rp Sq Ssh := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have : IsScalarTower ↥Γ(X, U') Sq Ssh := IsScalarTower.of_algebraMap_eq hSsh
  have : IsScalarTower ↥Γ(Y, W') Rp Rsh := IsScalarTower.of_algebraMap_eq hRsh
  have : IsScalarTower ↥Γ(Y, W') Rp Ssh := IsScalarTower.of_algebraMap_eq fun r ↦ by
    rw [IsScalarTower.algebraMap_apply ↥Γ(Y, W') ↥Γ(X, U') Ssh, hSsh, halg]
    exact congrArg (algebraMap Sq Ssh) (hφ r).symm
  exact flat_tensorProduct_lift_chart f hW' hU' hUW hu Rp Sq Rsh Ssh halg LR LS

/-- **Flatness of strict henselizations at the identity charts of the site** [Stacks Project, Tag
08HV]. For a morphism `g : U ⟶ W` of the big fppf site of `S`, a geometric point `x̄` of the
algebraic space `U` represents, and affine opens `W' ⊆ W` and `U' ⊆ g ⁻¹ᵁ W'` with the point of the
chart of `U` in `U'`, the map `Γ(U, U') ⊗_{Γ(W, W')} 𝒪^{sh}_{W, w̄} ⟶ 𝒪^{sh}_{U, x̄}` of the models
is flat. -/
theorem flat_tensorProduct_lift_yonedaChart {U₀ W₀ : BigFppfOver B S hS} (g : U₀ ⟶ W₀)
    (x : GeometricPoint B S hS (yoneda.obj U₀))
    {U' : (siteScheme B S hS U₀).Opens} (hU' : IsAffineOpen U')
    {W' : (siteScheme B S hS W₀).Opens} (hW' : IsAffineOpen W')
    (hUW : U' ≤ (BigFppfOver.toScheme B S hS).map g ⁻¹ᵁ W')
    (hx : chartPoint B S hS (yoneda.obj U₀) (yonedaIdentityNeighborhood U₀ x) ∈ U')
    [Algebra ↥Γ(siteScheme B S hS W₀, W') ↥Γ(siteScheme B S hS U₀, U')]
    [Algebra ↥Γ(siteScheme B S hS W₀, W')
      (yonedaChartSH B S hS W₀ (geometricPointMap (yoneda.map g) x))]
    [Algebra ↥Γ(siteScheme B S hS U₀, U') (yonedaChartSH B S hS U₀ x)]
    [Algebra ↥Γ(siteScheme B S hS W₀, W') (yonedaChartSH B S hS U₀ x)]
    [IsScalarTower ↥Γ(siteScheme B S hS W₀, W') ↥Γ(siteScheme B S hS U₀, U')
      (yonedaChartSH B S hS U₀ x)]
    [Algebra (yonedaChartSH B S hS W₀ (geometricPointMap (yoneda.map g) x))
      (yonedaChartSH B S hS U₀ x)]
    [IsScalarTower ↥Γ(siteScheme B S hS W₀, W')
      (yonedaChartSH B S hS W₀ (geometricPointMap (yoneda.map g) x))
      (yonedaChartSH B S hS U₀ x)]
    [IsLocalHom (algebraMap (yonedaChartSH B S hS W₀ (geometricPointMap (yoneda.map g) x))
      (yonedaChartSH B S hS U₀ x))]
    (halg : ∀ r, algebraMap ↥Γ(siteScheme B S hS W₀, W')
        ↥Γ(siteScheme B S hS U₀, U') r =
      (((BigFppfOver.toScheme B S hS).map g).appLE W' U' hUW).hom r)
    (hRsh : ∀ r, algebraMap ↥Γ(siteScheme B S hS W₀, W')
        (yonedaChartSH B S hS W₀ (geometricPointMap (yoneda.map g) x)) r =
      algebraMap ↥(yonedaChartLocalRing B S hS W₀ (geometricPointMap (yoneda.map g) x))
        (yonedaChartSH B S hS W₀ (geometricPointMap (yoneda.map g) x))
        (((siteScheme B S hS W₀).presheaf.germ W' _ (hUW hx)).hom r))
    (hSsh : ∀ a, algebraMap ↥Γ(siteScheme B S hS U₀, U') (yonedaChartSH B S hS U₀ x) a =
      algebraMap ↥(yonedaChartLocalRing B S hS U₀ x) (yonedaChartSH B S hS U₀ x)
        (((siteScheme B S hS U₀).presheaf.germ U' _ hx).hom a)) :
    RingHom.Flat (Algebra.TensorProduct.lift
      (IsScalarTower.toAlgHom ↥Γ(siteScheme B S hS W₀, W') ↥Γ(siteScheme B S hS U₀, U')
        (yonedaChartSH B S hS U₀ x))
      (IsScalarTower.toAlgHom ↥Γ(siteScheme B S hS W₀, W')
        (yonedaChartSH B S hS W₀ (geometricPointMap (yoneda.map g) x))
        (yonedaChartSH B S hS U₀ x)) fun _ _ ↦ Commute.all _ _).toRingHom :=
  flat_tensorProduct_lift_of_ringHom ((BigFppfOver.toScheme B S hS).map g) hW' hU' hUW hx
    (Rp := ↥(yonedaChartLocalRing B S hS W₀ (geometricPointMap (yoneda.map g) x)))
    (Sq := ↥(yonedaChartLocalRing B S hS U₀ x)) halg
    ((siteScheme B S hS W₀).presheaf.germ W' _ (hUW hx)).hom
    ((siteScheme B S hS U₀).presheaf.germ U' _ hx).hom
    (((BigFppfOver.toScheme B S hS).map g).stalkMap
      (chartPoint B S hS (yoneda.obj U₀) (yonedaIdentityNeighborhood U₀ x))).hom
    (germ_stalkMap_appLE_apply ((BigFppfOver.toScheme B S hS).map g) hUW hx)
    (hW'.isLocalization_stalk ⟨_, hUW hx⟩) (hU'.isLocalization_stalk ⟨_, hx⟩) hRsh hSsh
    (separableClosure (ResidueField ↥(yonedaChartLocalRing B S hS W₀
        (geometricPointMap (yoneda.map g) x)))
      (chartGeometricPoint (yonedaIdentityNeighborhood W₀
        (geometricPointMap (yoneda.map g) x))).residueField)
    (separableClosure (ResidueField ↥(yonedaChartLocalRing B S hS U₀ x))
      (chartGeometricPoint (yonedaIdentityNeighborhood U₀ x)).residueField)

/-- **The model is flat over the ring of sections of an affine open through the point**: the map
`Γ(W, W') ⟶ 𝒪^{sh}_{W, z̄}` is a localization followed by a strict henselization. -/
theorem flat_algebraMap_yonedaChartSH (W₀ : BigFppfOver B S hS)
    (z : GeometricPoint B S hS (yoneda.obj W₀))
    {W' : (siteScheme B S hS W₀).Opens} (hW' : IsAffineOpen W')
    (hz : chartPoint B S hS (yoneda.obj W₀) (yonedaIdentityNeighborhood W₀ z) ∈ W')
    [Algebra ↥Γ(siteScheme B S hS W₀, W') (yonedaChartSH B S hS W₀ z)]
    (hRsh : ∀ r, algebraMap ↥Γ(siteScheme B S hS W₀, W') (yonedaChartSH B S hS W₀ z) r =
      algebraMap ↥(yonedaChartLocalRing B S hS W₀ z) (yonedaChartSH B S hS W₀ z)
        (((siteScheme B S hS W₀).presheaf.germ W' _ hz).hom r)) :
    RingHom.Flat (algebraMap ↥Γ(siteScheme B S hS W₀, W')
      (yonedaChartSH B S hS W₀ z)) := by
  let : Algebra ↥Γ(siteScheme B S hS W₀, W') ↥(yonedaChartLocalRing B S hS W₀ z) :=
    ((siteScheme B S hS W₀).presheaf.germ W'
      (chartPoint B S hS (yoneda.obj W₀) (yonedaIdentityNeighborhood W₀ z))
      hz).hom.toAlgebra
  have : IsLocalization.AtPrime ↥(yonedaChartLocalRing B S hS W₀ z)
      (hW'.primeIdealOf ⟨chartPoint B S hS (yoneda.obj W₀)
        (yonedaIdentityNeighborhood W₀ z), hz⟩).asIdeal :=
    hW'.isLocalization_stalk ⟨_, hz⟩
  have : IsScalarTower ↥Γ(siteScheme B S hS W₀, W')
      ↥(yonedaChartLocalRing B S hS W₀ z) (yonedaChartSH B S hS W₀ z) :=
    IsScalarTower.of_algebraMap_eq hRsh
  have : Module.Flat ↥Γ(siteScheme B S hS W₀, W')
      ↥(yonedaChartLocalRing B S hS W₀ z) :=
    IsLocalization.flat _ (hW'.primeIdealOf ⟨chartPoint B S hS (yoneda.obj W₀)
      (yonedaIdentityNeighborhood W₀ z), hz⟩).asIdeal.primeCompl
  have : Module.Flat ↥(yonedaChartLocalRing B S hS W₀ z) (yonedaChartSH B S hS W₀ z) :=
    IsLocalRing.IsHenselization.flat
      (L := separableClosure (ResidueField ↥(yonedaChartLocalRing B S hS W₀ z))
        (chartGeometricPoint (yonedaIdentityNeighborhood W₀ z)).residueField)
  exact RingHom.flat_algebraMap_iff.mpr
    (Module.Flat.trans ↥Γ(siteScheme B S hS W₀, W')
      ↥(yonedaChartLocalRing B S hS W₀ z) (yonedaChartSH B S hS W₀ z))

end AlgebraicGeometry.Space

end
