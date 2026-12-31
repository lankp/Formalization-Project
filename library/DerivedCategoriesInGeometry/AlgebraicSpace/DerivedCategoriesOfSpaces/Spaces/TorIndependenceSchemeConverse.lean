/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/TorIndependenceSchemeConverse.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; notation.
-/
module

public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.GeometricEvaluationRepresentable
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.TorIndependenceChartModels
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.QuasicoherentClosure
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SiteContainsSpec
public import Preliminaries.ModulesOnSites.Sheaf.GlobalPresentationOfPresentation
public import Preliminaries.ModulesOnSites.Sheaf.ToposPullbackProperties
public import Preliminaries.MoreOnAlgebra.Tor.IndependenceDescent
public import SchemeTheory.Schemes.PseudoCoherentRelative.TildeExact

/-!
# Tor independence of algebraic spaces gives Tor independence of a diagram of schemes

Let `X` and `Y` be algebraic spaces over an algebraic space `B`.  They are Tor independent over `B`
if at all geometric points their étale local rings have no higher Tor over that of `B`
(`AlgebraicGeometry.Space.TorIndependent`, [Stacks, Tag 08IP]).  A second condition asks for *one*
commutative diagram
```
U ⟶ W ⟵ V
↓    ↓    ↓
X ⟶ B ⟵ Y
```
with `U`, `V`, `W` schemes, étale vertical arrows, `W ⟶ B` surjective and `U`, `V` étale and
surjective over the fibre products, in which `U` and `V` are Tor independent over `W` as schemes,
that is on their ordinary local rings (`AlgebraicGeometry.TorIndependent`).  The diagram gives Tor
independence of `X` and `Y` over `B` by
`AlgebraicGeometry.Space.torIndependent_of_torIndependent_scheme_diagram`; this file proves the
converse ([Stacks, Tag 08IQ], (1) implies (4)).

The diagram is the atlas tower: a scheme chart `W ⟶ B` of the base, then scheme charts of the
two fibre products `X ×_B W` and `Y ×_B W`.

## Main results

* `AlgebraicGeometry.Space.torIndependent_scheme_of_torIndependent_yoneda`: Tor independence of two
  representable algebraic spaces over a third gives Tor independence of the schemes that represent
  them.  This is the converse of
  `AlgebraicGeometry.Space.torIndependent_yoneda_of_torIndependent_scheme`.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits IsLocalRing Opposite

open scoped TensorProduct

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- The geometric evaluation of the étale local ring of a representable space is compatible with
the map on étale local rings induced by a morphism of the site. -/
private theorem geometricEval_etaleLocalRingMap_yoneda {U₀ W₀ : BigFppfOver B S hS}
    (uw : U₀ ⟶ W₀) (ubar : GeometricPoint B S hS (yoneda.obj U₀)) (y) :
    geometricEval B S hS (yoneda.obj U₀) ubar
      (etaleLocalRingMap (isAlgebraicSpace_yoneda B S hS U₀) (yoneda.map uw) ubar y) =
      geometricEval B S hS (yoneda.obj W₀) (geometricPointMap (yoneda.map uw) ubar) y :=
  DFunLike.congr_fun (geometricEval_comp_yoneda B S hS uw ubar
    (etaleLocalRingMap_isEtaleLocalRingMap (isAlgebraicSpace_yoneda B S hS U₀)
      (yoneda.map uw) ubar)) y

section Sections

variable {U₀ V₀ W₀ : BigFppfOver B S hS}

/-- The map from the sections over an open neighborhood of a geometric point of a representable
space to the model of the étale local ring there. -/
private def sectionsToChartSH (x : GeometricPoint B S hS (yoneda.obj U₀))
    {U' : (siteScheme B S hS U₀).Opens}
    (hx : chartPoint B S hS (yoneda.obj U₀) (yonedaIdentityNeighborhood U₀ x) ∈ U') :
    ↥Γ(siteScheme B S hS U₀, U') →+* yonedaChartSH B S hS U₀ x :=
  (algebraMap ↥(yonedaChartLocalRing B S hS U₀ x) (yonedaChartSH B S hS U₀ x)).comp
    ((siteScheme B S hS U₀).presheaf.germ U' _ hx).hom

/-- The map of the models of the étale local rings along a morphism is local. -/
private theorem isLocalHom_algebraMap_yonedaChartSH (g : U₀ ⟶ W₀)
    (x : GeometricPoint B S hS (yoneda.obj U₀)) :
    letI := yonedaChartSHAlgebra B S hS g x
    IsLocalHom (algebraMap (yonedaChartSH B S hS W₀ (geometricPointMap (yoneda.map g) x))
      (yonedaChartSH B S hS U₀ x)) := by
  let := yonedaChartSHAlgebra B S hS g x
  have := isLocalRing_etaleLocalRing B S hS _ (isAlgebraicSpace_yoneda B S hS U₀) x
  have := isLocalRing_etaleLocalRing B S hS _ (isAlgebraicSpace_yoneda B S hS W₀)
    (geometricPointMap (yoneda.map g) x)
  have : IsLocalHom
      (yonedaChartSHEquiv B S hS W₀ (geometricPointMap (yoneda.map g) x)).toRingHom :=
    isLocalHom_toRingHom (yonedaChartSHEquiv B S hS W₀ (geometricPointMap (yoneda.map g) x))
  have : IsLocalHom (yonedaChartSHEquiv B S hS U₀ x).symm.toRingHom := 
    isLocalHom_toRingHom (yonedaChartSHEquiv B S hS U₀ x).symm
  have := isLocalHom_etaleLocalRingMap B S hS (isAlgebraicSpace_yoneda B S hS U₀)
    (isAlgebraicSpace_yoneda B S hS W₀) (yoneda.map g) x
  exact RingHom.isLocalHom_comp _ _

/-- The map from sections to the model of the étale local ring is flat. -/
private theorem flat_sectionsToChartSH (x : GeometricPoint B S hS (yoneda.obj U₀))
    {U' : (siteScheme B S hS U₀).Opens} (hU' : IsAffineOpen U')
    (hx : chartPoint B S hS (yoneda.obj U₀) (yonedaIdentityNeighborhood U₀ x) ∈ U') :
    (sectionsToChartSH B S hS x hx).Flat :=
  letI := (sectionsToChartSH B S hS x hx).toAlgebra
  flat_algebraMap_yonedaChartSH B S hS U₀ x hU' hx fun _ ↦ rfl

variable (g : U₀ ⟶ W₀) (x : GeometricPoint B S hS (yoneda.obj U₀))
  {U' : (siteScheme B S hS U₀).Opens} {W' : (siteScheme B S hS W₀).Opens}
  (hUW : U' ≤ (BigFppfOver.toScheme B S hS).map g ⁻¹ᵁ W')
  (hx : chartPoint B S hS (yoneda.obj U₀) (yonedaIdentityNeighborhood U₀ x) ∈ U')
  [Algebra ↥Γ(siteScheme B S hS W₀, W') ↥Γ(siteScheme B S hS U₀, U')]
  (halg : ∀ r, algebraMap ↥Γ(siteScheme B S hS W₀, W') ↥Γ(siteScheme B S hS U₀, U') r =
    (((BigFppfOver.toScheme B S hS).map g).appLE W' U' hUW).hom r)

include halg in
/-- The maps from sections to the models of the étale local rings commute with those along `g`. -/
private theorem algebraMap_sectionsToChartSH (r : ↥Γ(siteScheme B S hS W₀, W')) :
    letI := yonedaChartSHAlgebra B S hS g x
    sectionsToChartSH B S hS x hx (algebraMap ↥Γ(siteScheme B S hS W₀, W')
        ↥Γ(siteScheme B S hS U₀, U') r) =
      algebraMap (yonedaChartSH B S hS W₀ (geometricPointMap (yoneda.map g) x))
        (yonedaChartSH B S hS U₀ x) (sectionsToChartSH B S hS (geometricPointMap (yoneda.map g) x)
          (hUW hx) r) :=
  Eq.trans
    (congrArg (algebraMap ↥(yonedaChartLocalRing B S hS U₀ x) (yonedaChartSH B S hS U₀ x))
      ((congrArg ((siteScheme B S hS U₀).presheaf.germ U' _ hx).hom (halg r)).trans
        (germ_stalkMap_appLE_apply ((BigFppfOver.toScheme B S hS).map g) hUW hx r).symm))
    (algebraMap_yonedaChartSH_comp B S hS g x _).symm

include halg in
/-- **Flatness at a geometric point.** For `Γ(W, W') ⟶ Γ(U, U')`, the map from the tensor product of
`Γ(U, U')` with the model of the étale local ring of `W` to that of `U` is flat. -/
private theorem flat_lift_sectionsToChartSH (hU' : IsAffineOpen U') (hW' : IsAffineOpen W') :
    letI := yonedaChartSHAlgebra B S hS g x
    letI := (sectionsToChartSH B S hS (geometricPointMap (yoneda.map g) x) (hUW hx)).toAlgebra
    letI := (sectionsToChartSH B S hS x hx).toAlgebra
    letI := ((sectionsToChartSH B S hS x hx).comp (algebraMap ↥Γ(siteScheme B S hS W₀, W')
      ↥Γ(siteScheme B S hS U₀, U'))).toAlgebra
    haveI : IsScalarTower ↥Γ(siteScheme B S hS W₀, W') ↥Γ(siteScheme B S hS U₀, U')
      (yonedaChartSH B S hS U₀ x) := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
    haveI : IsScalarTower ↥Γ(siteScheme B S hS W₀, W')
        (yonedaChartSH B S hS W₀ (geometricPointMap (yoneda.map g) x))
        (yonedaChartSH B S hS U₀ x) :=
      IsScalarTower.of_algebraMap_eq (algebraMap_sectionsToChartSH B S hS g x hUW hx halg)
    RingHom.Flat (Algebra.TensorProduct.lift
      (IsScalarTower.toAlgHom ↥Γ(siteScheme B S hS W₀, W') ↥Γ(siteScheme B S hS U₀, U')
        (yonedaChartSH B S hS U₀ x))
      (IsScalarTower.toAlgHom ↥Γ(siteScheme B S hS W₀, W')
        (yonedaChartSH B S hS W₀ (geometricPointMap (yoneda.map g) x))
        (yonedaChartSH B S hS U₀ x)) fun _ _ ↦ Commute.all _ _).toRingHom := by
  have := isLocalHom_algebraMap_yonedaChartSH B S hS g x
  let := yonedaChartSHAlgebra B S hS g x
  let := (sectionsToChartSH B S hS (geometricPointMap (yoneda.map g) x) (hUW hx)).toAlgebra
  let := (sectionsToChartSH B S hS x hx).toAlgebra
  let := ((sectionsToChartSH B S hS x hx).comp (algebraMap ↥Γ(siteScheme B S hS W₀, W')
    ↥Γ(siteScheme B S hS U₀, U'))).toAlgebra
  have : IsScalarTower ↥Γ(siteScheme B S hS W₀, W') ↥Γ(siteScheme B S hS U₀, U')
    (yonedaChartSH B S hS U₀ x) := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have : IsScalarTower ↥Γ(siteScheme B S hS W₀, W')
      (yonedaChartSH B S hS W₀ (geometricPointMap (yoneda.map g) x))
      (yonedaChartSH B S hS U₀ x) :=
    IsScalarTower.of_algebraMap_eq (algebraMap_sectionsToChartSH B S hS g x hUW hx halg)
  exact flat_tensorProduct_lift_yonedaChart B S hS g x hU' hW' hUW hx halg (fun _ ↦ rfl)
    (fun _ ↦ rfl)

end Sections

section Points

variable {U₀ V₀ W₀ : BigFppfOver B S hS} (uw : U₀ ⟶ W₀) (vw : V₀ ⟶ W₀)
  {ubar : GeometricPoint B S hS (yoneda.obj U₀)} {vbar : GeometricPoint B S hS (yoneda.obj V₀)}
  (hpt : geometricPointMap (yoneda.map uw) ubar = geometricPointMap (yoneda.map vw) vbar)
  {U' : (siteScheme B S hS U₀).Opens} {V' : (siteScheme B S hS V₀).Opens}
  {W' : (siteScheme B S hS W₀).Opens}
  (hUW : U' ≤ (BigFppfOver.toScheme B S hS).map uw ⁻¹ᵁ W')
  (hVW : V' ≤ (BigFppfOver.toScheme B S hS).map vw ⁻¹ᵁ W')
  (hu : chartPoint B S hS (yoneda.obj U₀) (yonedaIdentityNeighborhood U₀ ubar) ∈ U')
  (hv : chartPoint B S hS (yoneda.obj V₀) (yonedaIdentityNeighborhood V₀ vbar) ∈ V')
  [Algebra ↥Γ(siteScheme B S hS W₀, W') ↥Γ(siteScheme B S hS V₀, V')]
  (halgV : ∀ r, algebraMap ↥Γ(siteScheme B S hS W₀, W') ↥Γ(siteScheme B S hS V₀, V') r =
    (((BigFppfOver.toScheme B S hS).map vw).appLE W' V' hVW).hom r)

omit [Algebra ↥Γ(siteScheme B S hS W₀, W') ↥Γ(siteScheme B S hS V₀, V')] in
/-- The maps from sections to the two models of the étale local ring at one point agree. -/
private theorem yonedaChartSHCongrEquiv_sectionsToChartSH (r : ↥Γ(siteScheme B S hS W₀, W')) :
    yonedaChartSHCongrEquiv B S hS uw vw hpt
        (sectionsToChartSH B S hS (geometricPointMap (yoneda.map uw) ubar) (hUW hu) r) =
      sectionsToChartSH B S hS (geometricPointMap (yoneda.map vw) vbar) (hVW hv) r := by
  have h₁ : yonedaChartLocalRing B S hS W₀ (geometricPointMap (yoneda.map uw) ubar) =
      yonedaChartLocalRing B S hS W₀ (geometricPointMap (yoneda.map vw) vbar) :=
    congrArg (fun z : GeometricPoint B S hS (yoneda.obj W₀) ↦
      (show CommRingCat.{u} from yonedaChartLocalRing B S hS W₀ z)) hpt
  have h₂ : ((BigFppfOver.toScheme B S hS).map uw).base
        (chartPoint B S hS (yoneda.obj U₀) (yonedaIdentityNeighborhood U₀ ubar)) =
      ((BigFppfOver.toScheme B S hS).map vw).base
        (chartPoint B S hS (yoneda.obj V₀) (yonedaIdentityNeighborhood V₀ vbar)) :=
    congrArg (fun z : GeometricPoint B S hS (yoneda.obj W₀) ↦
      (show ↥(siteScheme B S hS W₀) from
        chartPoint B S hS (yoneda.obj W₀) (yonedaIdentityNeighborhood W₀ z))) hpt
  exact (yonedaChartSHCongrEquiv_algebraMap B S hS uw vw hpt h₁
    (((siteScheme B S hS W₀).presheaf.germ W' _ (hUW hu)).hom r)).trans
      (congrArg (algebraMap
        ↥(yonedaChartLocalRing B S hS W₀ (geometricPointMap (yoneda.map vw) vbar))
        (yonedaChartSH B S hS W₀ (geometricPointMap (yoneda.map vw) vbar)))
        (eqToHom_stalk_germ h₂ (hUW hu) (hVW hv) r))

include halgV in
/-- `algebraMap_sectionsToChartSH` for `vw`, with the étale local ring of `W` taken at the image of
the geometric point of `U`. -/
private theorem algebraMap_sectionsToChartSH_congr (r : ↥Γ(siteScheme B S hS W₀, W')) :
    letI := yonedaChartSHAlgebraCongr B S hS uw vw hpt
    sectionsToChartSH B S hS vbar hv (algebraMap ↥Γ(siteScheme B S hS W₀, W')
        ↥Γ(siteScheme B S hS V₀, V') r) =
      algebraMap (yonedaChartSH B S hS W₀ (geometricPointMap (yoneda.map uw) ubar))
        (yonedaChartSH B S hS V₀ vbar)
        (sectionsToChartSH B S hS (geometricPointMap (yoneda.map uw) ubar) (hUW hu) r) :=
  (algebraMap_sectionsToChartSH B S hS vw vbar hVW hv halgV r).trans
    ((congrArg (_ : _ →+* _) (yonedaChartSHCongrEquiv_sectionsToChartSH B S hS uw vw hpt hUW hVW hu
      hv r).symm).trans (algebraMap_yonedaChartSHCongrEquiv B S hS uw vw hpt _))

include halgV in
/-- `flat_lift_sectionsToChartSH` for `vw`, with the étale local ring of `W` taken at the image of
the geometric point of `U`. -/
private theorem flat_lift_sectionsToChartSH_congr (hV' : IsAffineOpen V') (hW' : IsAffineOpen W') :
    letI := yonedaChartSHAlgebraCongr B S hS uw vw hpt
    letI := (sectionsToChartSH B S hS (geometricPointMap (yoneda.map uw) ubar) (hUW hu)).toAlgebra
    letI := (sectionsToChartSH B S hS vbar hv).toAlgebra
    letI := ((sectionsToChartSH B S hS vbar hv).comp (algebraMap ↥Γ(siteScheme B S hS W₀, W')
      ↥Γ(siteScheme B S hS V₀, V'))).toAlgebra
    haveI : IsScalarTower ↥Γ(siteScheme B S hS W₀, W') ↥Γ(siteScheme B S hS V₀, V')
      (yonedaChartSH B S hS V₀ vbar) := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
    haveI : IsScalarTower ↥Γ(siteScheme B S hS W₀, W')
        (yonedaChartSH B S hS W₀ (geometricPointMap (yoneda.map uw) ubar))
        (yonedaChartSH B S hS V₀ vbar) := IsScalarTower.of_algebraMap_eq
      (algebraMap_sectionsToChartSH_congr B S hS uw vw hpt hUW hVW hu hv halgV)
    RingHom.Flat (Algebra.TensorProduct.lift
      (IsScalarTower.toAlgHom ↥Γ(siteScheme B S hS W₀, W') ↥Γ(siteScheme B S hS V₀, V')
        (yonedaChartSH B S hS V₀ vbar))
      (IsScalarTower.toAlgHom ↥Γ(siteScheme B S hS W₀, W')
        (yonedaChartSH B S hS W₀ (geometricPointMap (yoneda.map uw) ubar))
        (yonedaChartSH B S hS V₀ vbar)) fun _ _ ↦ Commute.all _ _).toRingHom := by
  let := yonedaChartSHAlgebra B S hS vw vbar
  let := (sectionsToChartSH B S hS (geometricPointMap (yoneda.map vw) vbar) (hVW hv)).toAlgebra
  let := (sectionsToChartSH B S hS vbar hv).toAlgebra
  let := ((sectionsToChartSH B S hS vbar hv).comp (algebraMap ↥Γ(siteScheme B S hS W₀, W')
    ↥Γ(siteScheme B S hS V₀, V'))).toAlgebra
  have : IsScalarTower ↥Γ(siteScheme B S hS W₀, W')
      (yonedaChartSH B S hS W₀ (geometricPointMap (yoneda.map vw) vbar))
      (yonedaChartSH B S hS V₀ vbar) :=
    IsScalarTower.of_algebraMap_eq (algebraMap_sectionsToChartSH B S hS vw vbar hVW hv halgV)
  have : IsScalarTower ↥Γ(siteScheme B S hS W₀, W') ↥Γ(siteScheme B S hS V₀, V')
    (yonedaChartSH B S hS V₀ vbar) := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  let := yonedaChartSHAlgebraCongr B S hS uw vw hpt
  let := (sectionsToChartSH B S hS (geometricPointMap (yoneda.map uw) ubar) (hUW hu)).toAlgebra
  have : IsScalarTower ↥Γ(siteScheme B S hS W₀, W')
      (yonedaChartSH B S hS W₀ (geometricPointMap (yoneda.map uw) ubar))
      (yonedaChartSH B S hS V₀ vbar) := IsScalarTower.of_algebraMap_eq
    (algebraMap_sectionsToChartSH_congr B S hS uw vw hpt hUW hVW hu hv halgV)
  exact RingHom.Flat.tensorProduct_lift_congr_base (yonedaChartSHCongrEquiv B S hS uw vw hpt)
    (yonedaChartSHCongrEquiv_sectionsToChartSH B S hS uw vw hpt hUW hVW hu hv)
    (algebraMap_yonedaChartSHCongrEquiv B S hS uw vw hpt)
    (flat_lift_sectionsToChartSH B S hS vw vbar hVW hv halgV hV' hW')

end Points

/-- `RingTheory.TorIndependence.subsingleton_localizedModule_torObj_of_eval` for ring maps
`ρ : R ⟶ R'`, `α : A ⟶ A'` and `γ : C ⟶ C'` and two evaluations which agree on `R'`. -/
private theorem subsingleton_localizedModule_torObj_of_ringHom {R A C R' A' C' Ω : Type u}
    [CommRing R] [CommRing A] [CommRing C] [CommRing R'] [CommRing A'] [CommRing C'] [Field Ω]
    [Algebra R A] [Algebra R C] [Algebra R' A'] [Algebra R' C'] (ρ : R →+* R') (α : A →+* A')
    (γ : C →+* C') (hα : ∀ r, α (algebraMap R A r) = algebraMap R' A' (ρ r))
    (hγ : ∀ r, γ (algebraMap R C r) = algebraMap R' C' (ρ r)) (hρ : ρ.Flat)
    (hA : letI := ρ.toAlgebra; letI := α.toAlgebra; letI := (α.comp (algebraMap R A)).toAlgebra
      haveI : IsScalarTower R A A' := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
      haveI : IsScalarTower R R' A' := IsScalarTower.of_algebraMap_eq hα
      RingHom.Flat (Algebra.TensorProduct.lift (IsScalarTower.toAlgHom R A A')
        (IsScalarTower.toAlgHom R R' A') fun _ _ ↦ Commute.all _ _).toRingHom)
    (hC : letI := ρ.toAlgebra; letI := γ.toAlgebra; letI := (γ.comp (algebraMap R C)).toAlgebra
      haveI : IsScalarTower R C C' := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
      haveI : IsScalarTower R R' C' := IsScalarTower.of_algebraMap_eq hγ
      RingHom.Flat (Algebra.TensorProduct.lift (IsScalarTower.toAlgHom R C C')
        (IsScalarTower.toAlgHom R R' C') fun _ _ ↦ Commute.all _ _).toRingHom)
    (hTor : RingTheory.TorIndependence.TorIndependent R' A' C') (ε : A ⊗[R] C →+* Ω)
    [(RingHom.ker ε).IsPrime] (eA : A' →+* Ω) (eC : C' →+* Ω)
    (he : ∀ r, eC (algebraMap R' C' r) = eA (algebraMap R' A' r))
    (heA : ∀ a, eA (α a) = ε (a ⊗ₜ[R] (1 : C))) (heC : ∀ c, eC (γ c) = ε ((1 : A) ⊗ₜ[R] c))
    (i : ℕ) (hi : 0 < i) :
    letI := TorChangeOfRings.moduleStructure R A C i
    Subsingleton (LocalizedModule (RingHom.ker ε).primeCompl
      (TorChangeOfRings.torObj R i A C)) := by
  let := ρ.toAlgebra
  let := α.toAlgebra
  let := γ.toAlgebra
  let := (α.comp (algebraMap R A)).toAlgebra
  let := (γ.comp (algebraMap R C)).toAlgebra
  have : IsScalarTower R A A' := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have : IsScalarTower R C C' := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have : IsScalarTower R R' A' := IsScalarTower.of_algebraMap_eq hα
  have : IsScalarTower R R' C' := IsScalarTower.of_algebraMap_eq hγ
  let := (eA.comp (algebraMap R' A')).toAlgebra
  exact RingTheory.TorIndependence.subsingleton_localizedModule_torObj_of_eval R A C R' A' C' hρ hA
    hC hTor ε { eA with commutes' := fun _ ↦ rfl } { eC with commutes' := he } heA heC i hi

section Evaluation

variable {U₀ V₀ W₀ : BigFppfOver B S hS} (uw : U₀ ⟶ W₀) (vw : V₀ ⟶ W₀)
  {Ω : Type u} [Field Ω] [IsAlgClosed Ω] (hΩ : B.Contains (Spec (.of Ω))) (tb : Spec (.of Ω) ⟶ S)
  {σU : Spec (.of Ω) ⟶ siteScheme B S hS U₀} {σV : Spec (.of Ω) ⟶ siteScheme B S hS V₀}
  (hσU : σU ≫ B.inclusion.map U₀.hom = tb) (hσV : σV ≫ B.inclusion.map V₀.hom = tb)
  (hpt : geometricPointMap (yoneda.map uw) (geometricPointOfSpecHom B S hS U₀ hΩ tb σU hσU) =
    geometricPointMap (yoneda.map vw) (geometricPointOfSpecHom B S hS V₀ hΩ tb σV hσV))

/-- The geometric evaluations at geometric points of `U` and `V` with one image in `W` agree on the
model of the étale local ring of `W`. -/
private theorem geometricEval_algebraMap_yonedaChartSH_congr (r : yonedaChartSH B S hS W₀
      (geometricPointMap (yoneda.map uw) (geometricPointOfSpecHom B S hS U₀ hΩ tb σU hσU))) :
    let ubar := geometricPointOfSpecHom B S hS U₀ hΩ tb σU hσU
    let vbar := geometricPointOfSpecHom B S hS V₀ hΩ tb σV hσV
    letI := yonedaChartSHAlgebra B S hS uw ubar
    letI := yonedaChartSHAlgebraCongr B S hS uw vw hpt
    (geometricEval B S hS (yoneda.obj V₀) vbar (yonedaChartSHEquiv B S hS V₀ vbar
        (algebraMap _ (yonedaChartSH B S hS V₀ vbar) r)) : Ω) =
      geometricEval B S hS (yoneda.obj U₀) ubar (yonedaChartSHEquiv B S hS U₀ ubar
        (algebraMap _ (yonedaChartSH B S hS U₀ ubar) r)) := by
  intro ubar vbar
  refine Eq.trans (congrArg (geometricEval B S hS (yoneda.obj V₀) vbar)
    ((yonedaChartSHEquiv B S hS V₀ vbar).apply_symm_apply _)) ?_
  refine Eq.trans (geometricEval_etaleLocalRingMap_yoneda B S hS vw vbar _) ?_
  refine Eq.trans (geometricEval_eqToHom_cast B S hS hpt
    (yonedaChartSHEquiv B S hS W₀ (geometricPointMap (yoneda.map uw) ubar) r) Ω rfl rfl) ?_
  exact ((congrArg (geometricEval B S hS (yoneda.obj U₀) ubar)
    ((yonedaChartSHEquiv B S hS U₀ ubar).apply_symm_apply _)).trans
      (geometricEval_etaleLocalRingMap_yoneda B S hS uw ubar _)).symm

end Evaluation

/-- **The Tor modules of the coordinate rings vanish at a prime realized by a pair of geometric
points** (compare [Stacks, Tag 08HX]). Given morphisms of schemes `σU : Spec Ω ⟶ U`,
`σV : Spec Ω ⟶ V` over a common structure morphism to the base whose composites into `W` agree,
landing in the three affine opens and restricting sections to the two halves of an evaluation `ε` of
the tensor product, the localization of `Tor_i^{Γ(W, W')}(Γ(U, U'), Γ(V, V'))` at the kernel of `ε`
vanishes.
-/
private theorem subsingleton_localizedModule_torObj_of_evalHoms
    {U₀ V₀ W₀ : BigFppfOver B S hS} (uw : U₀ ⟶ W₀) (vw : V₀ ⟶ W₀)
    (h : TorIndependent (isAlgebraicSpace_yoneda B S hS U₀) (isAlgebraicSpace_yoneda B S hS V₀)
      (isAlgebraicSpace_yoneda B S hS W₀) (yoneda.map uw) (yoneda.map vw))
    {U' : (siteScheme B S hS U₀).Opens} (hU' : IsAffineOpen U')
    {V' : (siteScheme B S hS V₀).Opens} (hV' : IsAffineOpen V')
    {W' : (siteScheme B S hS W₀).Opens} (hW' : IsAffineOpen W')
    (hUW : U' ≤ (BigFppfOver.toScheme B S hS).map uw ⁻¹ᵁ W')
    (hVW : V' ≤ (BigFppfOver.toScheme B S hS).map vw ⁻¹ᵁ W')
    [Algebra ↥Γ(siteScheme B S hS W₀, W') ↥Γ(siteScheme B S hS U₀, U')]
    [Algebra ↥Γ(siteScheme B S hS W₀, W') ↥Γ(siteScheme B S hS V₀, V')]
    (halgU : ∀ r, algebraMap ↥Γ(siteScheme B S hS W₀, W')
        ↥Γ(siteScheme B S hS U₀, U') r =
      (((BigFppfOver.toScheme B S hS).map uw).appLE W' U' hUW).hom r)
    (halgV : ∀ r, algebraMap ↥Γ(siteScheme B S hS W₀, W')
        ↥Γ(siteScheme B S hS V₀, V') r =
      (((BigFppfOver.toScheme B S hS).map vw).appLE W' V' hVW).hom r)
    {Ω : Type u} [Field Ω] [IsAlgClosed Ω] (hΩ : B.Contains (Spec (.of Ω)))
    (ε : ↥Γ(siteScheme B S hS U₀, U') ⊗[↥Γ(siteScheme B S hS W₀, W')]
      ↥Γ(siteScheme B S hS V₀, V') →+* Ω)
    (tb : Spec (.of Ω) ⟶ S)
    (σU : Spec (.of Ω) ⟶ siteScheme B S hS U₀)
    (σV : Spec (.of Ω) ⟶ siteScheme B S hS V₀)
    (σW : Spec (.of Ω) ⟶ siteScheme B S hS W₀)
    (hσU : σU ≫ B.inclusion.map U₀.hom = tb)
    (hσV : σV ≫ B.inclusion.map V₀.hom = tb)
    (hσW : σW ≫ B.inclusion.map W₀.hom = tb)
    (hUeq : σU ≫ (BigFppfOver.toScheme B S hS).map uw = σW)
    (hVeq : σV ≫ (BigFppfOver.toScheme B S hS).map vw = σW)
    (hleU : (⊤ : (Spec (CommRingCat.of Ω)).Opens) ≤ σU ⁻¹ᵁ U')
    (hleV : (⊤ : (Spec (CommRingCat.of Ω)).Opens) ≤ σV ⁻¹ᵁ V')
    (hevU : ∀ a, (Scheme.ΓSpecIso (CommRingCat.of Ω)).hom.hom
        ((σU.appLE U' ⊤ hleU).hom a) =
      ε (a ⊗ₜ[↥Γ(siteScheme B S hS W₀, W')] (1 : ↥Γ(siteScheme B S hS V₀, V'))))
    (hevV : ∀ c, (Scheme.ΓSpecIso (CommRingCat.of Ω)).hom.hom
        ((σV.appLE V' ⊤ hleV).hom c) =
      ε ((1 : ↥Γ(siteScheme B S hS U₀, U')) ⊗ₜ[↥Γ(siteScheme B S hS W₀, W')] c))
    (i : ℕ) (hi : 0 < i)
    (sp : Ideal (↥Γ(siteScheme B S hS U₀, U') ⊗[↥Γ(siteScheme B S hS W₀, W')]
      ↥Γ(siteScheme B S hS V₀, V'))) [sp.IsPrime] (hsp : sp = RingHom.ker ε) :
    letI := TorChangeOfRings.moduleStructure
      ↥Γ(siteScheme B S hS W₀, W') ↥Γ(siteScheme B S hS U₀, U')
      ↥Γ(siteScheme B S hS V₀, V') i
    Subsingleton (LocalizedModule sp.primeCompl
      (TorChangeOfRings.torObj ↥Γ(siteScheme B S hS W₀, W') i
        ↥Γ(siteScheme B S hS U₀, U') ↥Γ(siteScheme B S hS V₀, V'))) := by
  subst hsp
  have hpt := (geometricPointMap_geometricPointOfSpecHom_of_eq B S hS uw hΩ tb σU hσU σW hUeq
    hσW).trans (geometricPointMap_geometricPointOfSpecHom_of_eq B S hS vw hΩ tb σV hσV σW hVeq
      hσW).symm
  let ubar := geometricPointOfSpecHom B S hS U₀ hΩ tb σU hσU
  let vbar := geometricPointOfSpecHom B S hS V₀ hΩ tb σV hσV
  have hu : chartPoint B S hS (yoneda.obj U₀) (yonedaIdentityNeighborhood U₀ ubar) ∈ U' :=
    hleU trivial
  have hv : chartPoint B S hS (yoneda.obj V₀) (yonedaIdentityNeighborhood V₀ vbar) ∈ V' :=
    hleV trivial
  let := yonedaChartSHAlgebra B S hS uw ubar
  let := yonedaChartSHAlgebraCongr B S hS uw vw hpt
  exact subsingleton_localizedModule_torObj_of_ringHom
    (sectionsToChartSH B S hS (geometricPointMap (yoneda.map uw) ubar) (hUW hu))
    (sectionsToChartSH B S hS ubar hu) (sectionsToChartSH B S hS vbar hv)
    (algebraMap_sectionsToChartSH B S hS uw ubar hUW hu halgU)
    (algebraMap_sectionsToChartSH_congr B S hS uw vw hpt hUW hVW hu hv halgV)
    (flat_sectionsToChartSH B S hS (geometricPointMap (yoneda.map uw) ubar) hW' (hUW hu))
    (flat_lift_sectionsToChartSH B S hS uw ubar hUW hu halgU hU' hW')
    (flat_lift_sectionsToChartSH_congr B S hS uw vw hpt hUW hVW hu hv halgV hV' hW')
    (torIndependent_yonedaChartSH B S hS uw vw h ubar vbar hpt) ε
    ((geometricEval B S hS (yoneda.obj U₀) ubar).comp (yonedaChartSHEquiv B S hS U₀ ubar).toRingHom)
    ((geometricEval B S hS (yoneda.obj V₀) vbar).comp (yonedaChartSHEquiv B S hS V₀ vbar).toRingHom)
    (geometricEval_algebraMap_yonedaChartSH_congr B S hS uw vw hΩ tb hσU hσV hpt)
    (fun a ↦ (geometricEval_chartLocalRingToEtaleLocalRing_germ B S hS
      (isAlgebraicSpace_yoneda B S hS U₀) (yonedaIdentityNeighborhood U₀ ubar) U' hu hleU a).trans
        (hevU a))
    (fun c ↦ (geometricEval_chartLocalRingToEtaleLocalRing_germ B S hS
      (isAlgebraicSpace_yoneda B S hS V₀) (yonedaIdentityNeighborhood V₀ vbar) V' hv hleV c).trans
        (hevV c)) i hi

/-- The evaluation of the sections over an affine open of `X` along a morphism out of a spectrum
composes with `f` to the evaluation of the sections over an affine open of `Y`. -/
private theorem spec_comp_fromSpec_comp_map {X Y : Scheme.{u}} (f : X ⟶ Y) {U : X.Opens}
    (hU : IsAffineOpen U) {W : Y.Opens} (hW : IsAffineOpen W) (hUW : U ≤ f ⁻¹ᵁ W)
    {R : CommRingCat.{u}} (εA : Γ(X, U) ⟶ R) (εR : Γ(Y, W) ⟶ R)
    (hmap : f.appLE W U hUW ≫ εA = εR) :
    Spec.map εA ≫ hU.fromSpec ≫ f = Spec.map εR ≫ hW.fromSpec := by
  rw [← IsAffineOpen.SpecMap_appLE_fromSpec f hW hU hUW, ← Category.assoc, ← Spec.map_comp, hmap]

/-- A morphism of the big fppf site over `S` is compatible with the structure maps to `S`. -/
private theorem comp_inclusion_map_eq_of_comp_eq {U₀ W₀ : BigFppfOver B S hS} (uw : U₀ ⟶ W₀)
    {T : Scheme.{u}} {σU : T ⟶ siteScheme B S hS U₀} {σW : T ⟶ siteScheme B S hS W₀}
    (hUeq : σU ≫ (BigFppfOver.toScheme B S hS).map uw = σW) :
    σU ≫ B.inclusion.map U₀.hom = σW ≫ B.inclusion.map W₀.hom := by
  have : (BigFppfOver.toScheme B S hS).map uw ≫ B.inclusion.map W₀.hom =
      B.inclusion.map U₀.hom := by
    rw [show (BigFppfOver.toScheme B S hS).map uw = B.inclusion.map uw.left from rfl,
      ← B.inclusion.map_comp]
    exact congrArg B.inclusion.map (Over.w uw)
  rw [← hUeq, Category.assoc, this]

/-- **The Tor modules of the coordinate rings vanish at a prime presented as the kernel of an
evaluation.** The same statement with the three morphisms of schemes constructed from the
evaluation. -/
private theorem subsingleton_localizedModule_torObj_of_evalRingHom
    {U₀ V₀ W₀ : BigFppfOver B S hS} (uw : U₀ ⟶ W₀) (vw : V₀ ⟶ W₀)
    (h : TorIndependent (isAlgebraicSpace_yoneda B S hS U₀) (isAlgebraicSpace_yoneda B S hS V₀)
      (isAlgebraicSpace_yoneda B S hS W₀) (yoneda.map uw) (yoneda.map vw))
    {U' : (siteScheme B S hS U₀).Opens} (hU' : IsAffineOpen U')
    {V' : (siteScheme B S hS V₀).Opens} (hV' : IsAffineOpen V')
    {W' : (siteScheme B S hS W₀).Opens} (hW' : IsAffineOpen W')
    (hUW : U' ≤ (BigFppfOver.toScheme B S hS).map uw ⁻¹ᵁ W')
    (hVW : V' ≤ (BigFppfOver.toScheme B S hS).map vw ⁻¹ᵁ W')
    [Algebra ↥Γ(siteScheme B S hS W₀, W') ↥Γ(siteScheme B S hS U₀, U')]
    [Algebra ↥Γ(siteScheme B S hS W₀, W') ↥Γ(siteScheme B S hS V₀, V')]
    (halgU : ∀ r, algebraMap ↥Γ(siteScheme B S hS W₀, W')
        ↥Γ(siteScheme B S hS U₀, U') r =
      (((BigFppfOver.toScheme B S hS).map uw).appLE W' U' hUW).hom r)
    (halgV : ∀ r, algebraMap ↥Γ(siteScheme B S hS W₀, W')
        ↥Γ(siteScheme B S hS V₀, V') r =
      (((BigFppfOver.toScheme B S hS).map vw).appLE W' V' hVW).hom r)
    {Ω : Type u} [Field Ω] [IsAlgClosed Ω] (hΩ : B.Contains (Spec (.of Ω)))
    (ε : ↥Γ(siteScheme B S hS U₀, U') ⊗[↥Γ(siteScheme B S hS W₀, W')]
      ↥Γ(siteScheme B S hS V₀, V') →+* Ω)
    (i : ℕ) (hi : 0 < i)
    (sp : Ideal (↥Γ(siteScheme B S hS U₀, U') ⊗[↥Γ(siteScheme B S hS W₀, W')]
      ↥Γ(siteScheme B S hS V₀, V'))) [sp.IsPrime] (hsp : sp = RingHom.ker ε) :
    letI := TorChangeOfRings.moduleStructure
      ↥Γ(siteScheme B S hS W₀, W') ↥Γ(siteScheme B S hS U₀, U')
      ↥Γ(siteScheme B S hS V₀, V') i
    Subsingleton (LocalizedModule sp.primeCompl
      (TorChangeOfRings.torObj ↥Γ(siteScheme B S hS W₀, W') i
        ↥Γ(siteScheme B S hS U₀, U') ↥Γ(siteScheme B S hS V₀, V'))) := by
  let εA : ↥Γ(siteScheme B S hS U₀, U') →+* Ω :=
    ε.comp Algebra.TensorProduct.includeLeftRingHom
  let εC : ↥Γ(siteScheme B S hS V₀, V') →+* Ω :=
    ε.comp (Algebra.TensorProduct.includeRight :
      ↥Γ(siteScheme B S hS V₀, V') →ₐ[↥Γ(siteScheme B S hS W₀, W')] _).toRingHom
  let εR : ↥Γ(siteScheme B S hS W₀, W') →+* Ω :=
    ε.comp (algebraMap ↥Γ(siteScheme B S hS W₀, W')
      (↥Γ(siteScheme B S hS U₀, U') ⊗[↥Γ(siteScheme B S hS W₀, W')]
        ↥Γ(siteScheme B S hS V₀, V')))
  let σU := Spec.map (CommRingCat.ofHom εA) ≫ hU'.fromSpec
  let σV := Spec.map (CommRingCat.ofHom εC) ≫ hV'.fromSpec
  let σW := Spec.map (CommRingCat.ofHom εR) ≫ hW'.fromSpec
  have hUeq : σU ≫ (BigFppfOver.toScheme B S hS).map uw = σW :=
    spec_comp_fromSpec_comp_map _ hU' hW' hUW _ _ (CommRingCat.hom_ext (RingHom.ext fun r ↦
      (congrArg εA (halgU r).symm).trans
        (congrArg ε (Algebra.TensorProduct.algebraMap_apply r).symm)))
  have hVeq : σV ≫ (BigFppfOver.toScheme B S hS).map vw = σW :=
    spec_comp_fromSpec_comp_map _ hV' hW' hVW _ _ (CommRingCat.hom_ext (RingHom.ext fun r ↦
      (congrArg εC (halgV r).symm).trans (congrArg ε ((Algebra.TensorProduct.includeRight :
        ↥Γ(siteScheme B S hS V₀, V') →ₐ[↥Γ(siteScheme B S hS W₀, W')] _).commutes r))))
  exact subsingleton_localizedModule_torObj_of_evalHoms B S hS uw vw h hU' hV' hW' hUW hVW
    halgU halgV hΩ ε (σW ≫ B.inclusion.map W₀.hom) σU σV σW
    (comp_inclusion_map_eq_of_comp_eq B S hS uw hUeq)
    (comp_inclusion_map_eq_of_comp_eq B S hS vw hVeq) rfl
    hUeq hVeq (le_preimage_of_comp_fromSpec hU' _)
    (le_preimage_of_comp_fromSpec hV' _)
    (fun a ↦ ΓSpecIso_hom_appLE_fromSpec hU' (CommRingCat.ofHom εA) a)
    (fun c ↦ ΓSpecIso_hom_appLE_fromSpec hV' (CommRingCat.ofHom εC) c) i hi
    sp hsp

/-- The kernel of the map from a ring to an algebraic closure of the residue field of a prime `p` is
`p`. -/
private theorem ker_algebraMap_algebraicClosure_residueField {R : Type*} [CommRing R] (p : Ideal R)
    [p.IsPrime] : RingHom.ker ((algebraMap p.ResidueField (AlgebraicClosure p.ResidueField)).comp
      (algebraMap R p.ResidueField)) = p := by
  ext x
  rw [RingHom.mem_ker, RingHom.comp_apply, map_eq_zero_iff _
    (algebraMap p.ResidueField (AlgebraicClosure p.ResidueField)).injective,
    Ideal.algebraMap_residueField_eq_zero]

/-- **Tor independence of representable algebraic spaces gives Tor independence of the schemes.**
Let `U ⟶ W ⟵ V` be morphisms of the big fppf site of `S`.  If the algebraic spaces they represent
are Tor independent over the one `W` represents, a condition on their étale local rings, then the
schemes underlying `U` and `V` are Tor independent over the scheme underlying `W`, a condition on
their ordinary local rings.

This is the converse of
`AlgebraicGeometry.Space.torIndependent_yoneda_of_torIndependent_scheme`. -/
theorem torIndependent_scheme_of_torIndependent_yoneda
    {U₀ V₀ W₀ : BigFppfOver B S hS} (uw : U₀ ⟶ W₀) (vw : V₀ ⟶ W₀)
    (h : TorIndependent (isAlgebraicSpace_yoneda B S hS U₀) (isAlgebraicSpace_yoneda B S hS V₀)
      (isAlgebraicSpace_yoneda B S hS W₀) (yoneda.map uw) (yoneda.map vw)) :
    AlgebraicGeometry.TorIndependent ((BigFppfOver.toScheme B S hS).map uw)
      ((BigFppfOver.toScheme B S hS).map vw) := by
  refine ((AlgebraicGeometry.torIndependent_tfae _ _).out 2 1).mp ?_
  intro U' hU' V' hV' W' hW' hUW hVW
  let : Algebra ↥Γ(siteScheme B S hS W₀, W') ↥Γ(siteScheme B S hS U₀, U') :=
    (((BigFppfOver.toScheme B S hS).map uw).appLE W' U' hUW).hom.toAlgebra
  let : Algebra ↥Γ(siteScheme B S hS W₀, W') ↥Γ(siteScheme B S hS V₀, V') :=
    (((BigFppfOver.toScheme B S hS).map vw).appLE W' V' hVW).hom.toAlgebra
  change Algebra.TorIndependent ↥Γ(siteScheme B S hS W₀, W')
    ↥Γ(siteScheme B S hS U₀, U') ↥Γ(siteScheme B S hS V₀, V')
  refine (RingTheory.TorIndependence.torIndependent_iff_isZero_tor _ _ _).mp ?_
  refine ((RingTheory.TorIndependence.torIndependent_localizations_tfae
    ↥Γ(siteScheme B S hS W₀, W') ↥Γ(siteScheme B S hS U₀, U')
    ↥Γ(siteScheme B S hS V₀, V')).out 3 1).mp ?_
  intro i hi sp
  -- the algebraically closed field realizing the prime
  have hΩ := BigFppfSite.contains_spec_algebraicClosure_residueField_tensorProduct B
    (BigFppfSite.contains_spec_of_mk_lt_cutoff B
      (((siteScheme B S hS U₀).mk_sections_le_size ⟨U', hU'⟩).trans_lt U₀.left.property))
    (BigFppfSite.contains_spec_of_mk_lt_cutoff B
      (((siteScheme B S hS V₀).mk_sections_le_size ⟨V', hV'⟩).trans_lt V₀.left.property))
    sp.asIdeal
  exact subsingleton_localizedModule_torObj_of_evalRingHom B S hS uw vw h hU' hV' hW' hUW hVW
    (fun _ ↦ rfl) (fun _ ↦ rfl) hΩ ((algebraMap sp.asIdeal.ResidueField
      (AlgebraicClosure sp.asIdeal.ResidueField)).comp (algebraMap _ sp.asIdeal.ResidueField))
    i hi sp.asIdeal (ker_algebraMap_algebraicClosure_residueField _).symm

end AlgebraicGeometry.Space

end
