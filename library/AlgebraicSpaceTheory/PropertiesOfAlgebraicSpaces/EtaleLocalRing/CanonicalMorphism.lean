/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import AlgebraicSpaceTheory.AlgebraicSpaces.Descent.AffineBaseCoveringSieveStepOne
public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.EffectiveCartierEtaleEquiv.IdealDescent
public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.EffectiveCartierPullbackCriteria
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.EtaleLocalRing.Defs
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Localization.Defs
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.AffineEtaleSheafifySections
public import Preliminaries.ModulesOnSites.ExtensionByZeroExactnessEssentiallySmall
public import Preliminaries.ModulesOnSites.Sheaf.InvertibleRankOne.Unconditional
public import Preliminaries.SitesAndSheaves.DenseSubsiteSheafifySections
public import Preliminaries.SitesAndSheaves.QuasiCompact.CoveringSetOfObjects
public import SchemeTheory.Descent.AffineFlatChartCandidate
public import SchemeTheory.TopologiesOnSchemes.Fpqc.Subcanonical
import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.HigherDirectImageVanishingOnCoveringChart
import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.FittingIdealChain
import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.GeometricPointNeighborhoodLift
import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.EtaleLocalRing.StrictHenselization
import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Localization.Flat
import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.GeometricModuleStalkQuasicoherent
import Preliminaries.SheavesOfModules.EvaluationZero
import Preliminaries.SheavesOnSpaces.RingedSpace.ModulePullbackUnit
import SchemeTheory.ChowHomologyAndChernClasses.FieldSituation
import SchemeTheory.ChowHomologyAndChernClasses.OrderOfVanishing
import SchemeTheory.MorphismsOfSchemes.Affine.MorphismRestrictAppTop
import SchemeTheory.MorphismsOfSchemes.Conormal.ModulePushforwardIso
import SchemeTheory.MorphismsOfSchemes.ConormalOpenFactorizations.Basic

/-!
# The canonical morphism from the spectrum of the étale local ring

Let `X` be an algebraic space and `x` a geometric point of `X`.  AxiomMath's
`AlgebraicGeometry.Space.strictHenselizationSpaceHom` is the canonical morphism
`c : Spec 𝒪_{X,x} ⟶ X`, computed on one étale neighborhood of `x`.  For every étale morphism
`a : U ⟶ X` from a scheme and every point `u` of `U` below `x` it is the composite
`Spec 𝒪_{U,u}^{sh} ⟶ Spec 𝒪_{U,u} ⟶ U ⟶ X` for a strict henselization of `𝒪_{U,u}`.

The morphism `c` is flat and maps the closed point to the image of `x`; the sections of `c^*F` are
the stalk of `F` at `x`; and the support of an object of `D_qc(X)` is detected by the stalks of its
cohomology sheaves, and by its pullbacks along the morphisms `c`.

## Main results

* `DCAG.AlgebraicSpace.exists_isHenselization_strictHenselizationSpaceHom_eq`: the
  description of `c` on every étale neighborhood.
* `DCAG.AlgebraicSpace.isFlatHom_and_ptsMap_strictHenselizationSpaceHom`: `c` is flat and
  maps the closed point to the image of `x`.
* `DCAG.AlgebraicSpace.exists_ringEquiv_addEquiv_geometricModuleStalk`: the sections of
  `c^*F` are the stalk.

## References

* [Lan26m] P. Lank, *Bondal–Orlov localization for klt type singularities*, Lemma 2.18 (2), (3),
  (4).
* [Stacks Project](https://stacks.math.columbia.edu), Tags 04KF, 04KG, 05VP and 07TZ.

## Tags

étale local ring, strict henselization, geometric point, stalk, support
-/

public section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Space IsLocalRing
open AlgebraicGeometry (yonedaSpace)

open scoped TensorProduct

universe u v

attribute [local instance 10000] HasDerivedCategory.standard

namespace DCAG.AlgebraicSpace

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S} {X : AlgebraicSpaces B S hS}

/-- The ring `strictHenselizationRing X x` is isomorphic to the étale local ring `𝒪_{X,x}`. -/
theorem nonempty_ringEquiv_strictHenselizationRing (x : GeometricPoint B S hS X.1) :
    Nonempty (etaleLocalRing B S hS X.1 x ≃+* strictHenselizationRing X x) :=
  ⟨(etaleLocalRingEquivChart X.2 (strictHenselizationNbhd X.2 x) (strictHenselizationSite X.2 x)
    (contains_strictHenselizationSite X.2 x)).1⟩

/-- A morphism `t` to an object `N` over `F` gives the same morphism to `F` through every object to
which `N` maps. -/
private theorem yoneda_map_comp_hom_eq {C : Type*} [Category* C] {F : Cᵒᵖ ⥤ Type _}
    {V₀ V N : CostructuredArrow yoneda F} (n₀ : N ⟶ V₀) (n : N ⟶ V) {T : C} {t : T ⟶ N.left}
    {s : T ⟶ V₀.left} (h : t ≫ n₀.left = s) :
    yoneda.map (t ≫ n.left) ≫ V.hom = yoneda.map s ≫ V₀.hom := by
  rw [← h, yoneda.map_comp, yoneda.map_comp, Category.assoc, Category.assoc, CostructuredArrow.w,
    CostructuredArrow.w]

/-- For every étale neighborhood `V` of `x`, the canonical morphism `Spec 𝒪_{X,x} ⟶ X` factors
through `V`, compatibly with the lifts of `x`. -/
theorem exists_strictHenselizationToSpace_eq (x : GeometricPoint B S hS X.1)
    (V : SmallEtaleNeighborhood x) :
    ∃ j : strictHenselizationObj X.2 x ⟶ V.chart.obj.left,
      strictHenselizationLift X.2 x ≫ j = V.point ∧
        yoneda.map j ≫ V.chart.obj.hom = strictHenselizationToSpace X.2 x := by
  have := isCofiltered_smallEtaleNeighborhood B S hS X.1 X.2 x
  let V₀ := strictHenselizationNbhd X.2 x
  let N := IsCofiltered.min V₀ V
  let n₀ : N ⟶ V₀ := IsCofiltered.minToLeft V₀ V
  let n : N ⟶ V := IsCofiltered.minToRight V₀ V
  have hn₀ : Etale ((BigFppfOver.toScheme B S hS).map n₀.hom.hom.left) :=
    etale_toScheme_toOver_map B S hS _ n₀.hom
  obtain ⟨t, ht, htp⟩ := exists_hom_of_strictlyHenselian (strictHenselizationChartPoint X.2 x)
    (strictHenselizationSchemeToChart X.2 x)
    (geometricPointToStrictHenselization _ _ (contains_strictHenselizationSite X.2 x) _)
    (geometricPointToStrictHenselization_comp _ _ _ _)
    (geometricPointToStrictHenselization_base_default _ _ _ _)
    ((BigFppfOver.toScheme B S hS).map n₀.hom.hom.left)
    ((BigFppfOver.toScheme B S hS).map N.point) (by
      rw [← Functor.map_comp]
      exact congrArg _ n₀.point_comp)
  let t' : strictHenselizationObj X.2 x ⟶ N.chart.obj.left := siteHomMk B S hS t
    (((congrArg (t ≫ ·) ((congrArg B.inclusion.map (Over.w n₀.hom.hom.left)).symm.trans
      (B.inclusion.map_comp _ _))).trans (Category.assoc _ _ _).symm).trans
        (congrArg (· ≫ B.inclusion.map V₀.chart.obj.left.hom) ht))
  have ht' : t' ≫ n₀.hom.hom.left = strictHenselizationToChart X.2 x :=
    Over.OverMorphism.ext (ObjectProperty.hom_ext _ ht)
  have hp' : strictHenselizationLift X.2 x ≫ t' = N.point :=
    Over.OverMorphism.ext (ObjectProperty.hom_ext _ htp)
  refine ⟨t' ≫ n.hom.hom.left, ?_, ?_⟩
  · rw [← Category.assoc, hp']
    exact n.point_comp
  · exact yoneda_map_comp_hom_eq n₀.hom.hom n.hom.hom ht'

/-- Let `R` be a local ring, `f : Spec R ⟶ Z` a morphism of schemes and `q` the closed point of
`Spec R`.  If a homomorphism `φ` from the local ring of `Z` at `f(q)` is isomorphic to the
homomorphism of local rings of `f` at `q`, then `f` is the composite of the morphism of spectra of
`φ`, up to an isomorphism with `R`, and the canonical morphism to `Z`. -/
theorem exists_ringEquiv_eq_specMap_comp_fromSpecStalk {R : Type u} [CommRing R] [IsLocalRing R]
    {A A' : Type v} [CommRing A] [CommRing A'] {Z : Scheme.{u}} (f : Spec (.of R) ⟶ Z)
    {q : Spec (.of R)} (hq : q = closedPoint R) (e₁ : (Spec (.of R)).presheaf.stalk q ≃+* A)
    (e₂ : A' ≃+* A) (φ : Z.presheaf.stalk (f q) →+* A')
    (h : e₁.toRingHom.comp (f.stalkMap q).hom = e₂.toRingHom.comp φ) :
    ∃ e : A' ≃+* R,
      f = Spec.map (CommRingCat.ofHom (e.toRingHom.comp φ)) ≫ Z.fromSpecStalk (f q) := by
  subst hq
  let e := (e₂.trans e₁.symm).trans (stalkClosedPointIso (.of R)).commRingCatIsoToRingEquiv
  have h : CommRingCat.ofHom (e.toRingHom.comp φ) = Scheme.stalkClosedPointTo f := by
    ext z
    exact congrArg (stalkClosedPointIso (.of R)).commRingCatIsoToRingEquiv
      (e₁.symm_apply_eq.2 (RingHom.congr_fun h z).symm)
  exact ⟨e, by rw [h]; exact (Scheme.Spec_stalkClosedPointTo_fromSpecStalk f).symm⟩

/-- The local ring of `Spec 𝒪_{X,x}` at the closed point is its étale local ring. -/
theorem bijective_chartLocalRingToEtaleLocalRing_strictHenselization
    (x : GeometricPoint B S hS X.1) :
    Function.Bijective (chartLocalRingToEtaleLocalRing B S hS _
      (isAlgebraicSpace_yoneda B S hS (strictHenselizationObj X.2 x))
      (strictHenselizationIdNeighborhood X.2 x)) := by
  refine ⟨injective_chartLocalRingToEtaleLocalRing B S hS _ _ _, fun z ↦ ?_⟩
  obtain ⟨b, rfl⟩ := (bijective_etaleLocalRingGerm_of_isInitial B S hS _
    (isInitialStrictHenselizationIdNeighborhood X.2 x)).2 z
  exact ⟨_, chartLocalRingToEtaleLocalRing_germ B S hS _
    (isAlgebraicSpace_yoneda B S hS _) (strictHenselizationIdNeighborhood X.2 x) b⟩

/-- The point of `Spec 𝒪_{X,x}` below its canonical geometric point is the closed point. -/
theorem chartPoint_strictHenselizationIdNeighborhood (x : GeometricPoint B S hS X.1) :
    chartPoint B S hS _ (strictHenselizationIdNeighborhood X.2 x) =
      closedPoint (strictHenselizationRing X x) :=
  (congrArg (fun f ↦ f.base (closedPoint x.val.carrier))
    (toScheme_map_strictHenselizationLift X.2 x)).trans
    ((congrArg (strictHenselizationSchemePoint X.2 x).hom (Subsingleton.elim _ _)).trans
      (strictHenselizationSchemePoint_default X.2 x))

/-- A factorization of a morphism of spectra through a canonical homomorphism to the étale local
ring at a geometric point is one at every equal geometric point. -/
theorem exists_isCanonicalStalkHom_of_eq {R : Type u} [CommRing R] {U : BigFppfOver B S hS}
    {a : yonedaSpace B S hS U ⟶ X} {ha : Space.IsEtale B S hS a.hom}
    {u : (BigFppfOver.toScheme B S hS).obj U}
    {f : Spec (.of R) ⟶ (BigFppfOver.toScheme B S hS).obj U}
    {y x : GeometricPoint B S hS X.1} (h : y = x)
    (hy : ∃ (e : etaleLocalRing B S hS X.1 y ≃+* R) (φ : _ →+* etaleLocalRing B S hS X.1 y),
      IsCanonicalStalkHom ha (u := u) y φ ∧
        f = Spec.map (CommRingCat.ofHom (e.toRingHom.comp φ)) ≫ Scheme.fromSpecStalk _ u) :
    ∃ (e : etaleLocalRing B S hS X.1 x ≃+* R) (φ : _ →+* etaleLocalRing B S hS X.1 x),
      IsCanonicalStalkHom ha (u := u) x φ ∧
        f = Spec.map (CommRingCat.ofHom (e.toRingHom.comp φ)) ≫ Scheme.fromSpecStalk _ u := by
  subst h
  exact hy

/-- Let `a : U ⟶ X` be étale and `j : Spec 𝒪_{X,x} ⟶ U` a morphism with `a ∘ j` the canonical
morphism, which maps the closed point to `u`.  Then `j` is the composite of the isomorphism of
`𝒪_{X,x}` with the ring whose spectrum is the source, the canonical homomorphism
`𝒪_{U,u} ⟶ 𝒪_{X,x}`, and `Spec 𝒪_{U,u} ⟶ U`. -/
theorem exists_isCanonicalStalkHom_map_eq (x : GeometricPoint B S hS X.1) {U : BigFppfOver B S hS}
    {a : yonedaSpace B S hS U ⟶ X} (ha : Space.IsEtale B S hS a.hom)
    (j : strictHenselizationObj X.2 x ⟶ U)
    (hj : yoneda.map j ≫ a.hom = strictHenselizationToSpace X.2 x)
    {u : (BigFppfOver.toScheme B S hS).obj U}
    (hu : (BigFppfOver.toScheme B S hS).map j (chartPoint B S hS _
      (strictHenselizationIdNeighborhood X.2 x)) = u) :
    ∃ (e : etaleLocalRing B S hS X.1 x ≃+* strictHenselizationRing X x)
      (φ : _ →+* etaleLocalRing B S hS X.1 x), IsCanonicalStalkHom ha (u := u) x φ ∧
        (BigFppfOver.toScheme B S hS).map j =
          Spec.map (CommRingCat.ofHom (e.toRingHom.comp φ)) ≫ Scheme.fromSpecStalk _ u := by
  subst hu
  refine exists_isCanonicalStalkHom_of_eq
    (geometricPointMap_strictHenselizationGeometricPoint X.2 x) ?_
  let t := strictHenselizationGeometricPoint X.2 x
  let N := strictHenselizationIdNeighborhood X.2 x
  let W : SmallEtale B S hS X.1 :=
    ⟨CostructuredArrow.mk a.hom, (isEtale_iff_presheaf_of_yoneda B S hS _).1 ha⟩
  have hc : N.chart.obj.hom ≫ (strictHenselizationSpaceHom X x).hom =
      yoneda.map j ≫ W.obj.hom := (Category.id_comp _).trans hj.symm
  let V := targetNeighborhood B S hS N W j hc
  obtain ⟨e, he⟩ := exists_ringEquiv_eq_specMap_comp_fromSpecStalk
    (R := strictHenselizationRing X x) ((BigFppfOver.toScheme B S hS).map j)
    (chartPoint_strictHenselizationIdNeighborhood x)
    (.ofBijective _ (bijective_chartLocalRingToEtaleLocalRing_strictHenselization x))
    (.ofBijective _ (bijective_etaleLocalRingMap_strictHenselizationToSpace X.2 x))
    (chartLocalRingToEtaleLocalRing B S hS X.1 X.2 V)
    (etaleLocalRingMap_comp_chartLocalRingToEtaleLocalRing B S hS
      (strictHenselizationSpaceHom X x) t N W j hc)
  exact ⟨e, chartLocalRingToEtaleLocalRing B S hS X.1 X.2 V, ⟨V.point, V.point_comp, rfl,
    fun W' _ hW s ↦ chartLocalRingToEtaleLocalRing_germ_open B S hS X.2 V W' hW s⟩, he⟩

/-- **Lemma 2.18** (`lem:preliminaries-etale-local-ring`), (2), the morphism `c`: let `a : U ⟶ X` be
an étale morphism from a scheme, `u` a point of `U`, `x` a geometric point of `X` over the image of
`u`, and `k` a separable closure of `κ(u)`. The canonical morphism `c : Spec 𝒪_{X,x} ⟶ X` is the
composite of `Spec 𝒪_{X,x} ⟶ Spec 𝒪_{U,u} ⟶ U` and `a`, where the first morphism is that of the
canonical homomorphism `φ : 𝒪_{U,u} ⟶ 𝒪_{X,x}`, a strict henselization with residue field `k`. The
isomorphism `e` identifies `𝒪_{X,x}` with the ring whose spectrum is the source of `c`, a ring in
the universe of the schemes. In particular `c` does not depend on `U` and `u`.

Source statement: "Denote by $c\colon \operatorname{Spec}(\mathcal{O}_{X,\overline{x}}) \to X$ the
composite of the isomorphism of [(1)] with the morphisms
$$\operatorname{Spec}(\mathcal{O}_{U,u}^{\textrm{sh}}) \to \operatorname{Spec}(\mathcal{O}_{U,u})
\to U \xrightarrow{a} X.$$" -/
@[paper Lan26m "lem:preliminaries-etale-local-ring-flat" "(construction)"]
theorem exists_isHenselization_strictHenselizationSpaceHom_eq {U : BigFppfOver B S hS}
    {a : yonedaSpace B S hS U ⟶ X} (ha : Space.IsEtale B S hS a.hom)
    {u : (BigFppfOver.toScheme B S hS).obj U} (x : GeometricPoint B S hS X.1)
    (hu : ptsMap a ((pointsEquivScheme B S hS U).symm u) = x.image) (k : Type v) [Field k]
    [algk : Algebra (ResidueField (((BigFppfOver.toScheme B S hS).obj U).presheaf.stalk u)) k]
    [sepk : IsSepClosure
      (ResidueField (((BigFppfOver.toScheme B S hS).obj U).presheaf.stalk u)) k] :
    ∃ (φ : ((BigFppfOver.toScheme B S hS).obj U).presheaf.stalk u →+* etaleLocalRing B S hS X.1 x)
      (e : etaleLocalRing B S hS X.1 x ≃+* strictHenselizationRing X x)
      (j : strictHenselizationObj X.2 x ⟶ U),
      IsCanonicalStalkHom ha x φ ∧
      (letI := φ.toAlgebra
       IsHenselization (((BigFppfOver.toScheme B S hS).obj U).presheaf.stalk u) k
        (etaleLocalRing B S hS X.1 x)) ∧
      (BigFppfOver.toScheme B S hS).map j = Spec.map (CommRingCat.ofHom (e.toRingHom.comp φ)) ≫
        ((BigFppfOver.toScheme B S hS).obj U).fromSpecStalk u ∧
      strictHenselizationSpaceHom X x = (ObjectProperty.homMk (yoneda.map j) :
        strictHenselizationSpace X x ⟶ yonedaSpace B S hS U) ≫ a := by
  obtain ⟨p, hp, hpu⟩ := exists_hom_app_eq_and_map_closedPoint_eq ha x hu
  obtain ⟨(j : strictHenselizationObj X.2 x ⟶ U), hjp, hj⟩ :=
    exists_strictHenselizationToSpace_eq x (etaleNeighborhood ha p hp)
  have hju : (BigFppfOver.toScheme B S hS).map j (chartPoint B S hS _
      (strictHenselizationIdNeighborhood X.2 x)) = u :=
    (congrArg (fun f : x.val.siteObject ⟶ U ↦
      (BigFppfOver.toScheme B S hS).map f (closedPoint x.val.carrier)) hjp).trans hpu
  obtain ⟨e, φ, hφ, hjφ⟩ := exists_isCanonicalStalkHom_map_eq x ha j hj hju
  exact ⟨φ, e, j, hφ, hφ.isHenselization k, hjφ, ObjectProperty.hom_ext _ hj.symm⟩

/-- The canonical morphism `Spec 𝒪_{X,x} ⟶ X` is flat. -/
theorem isFlatHom_strictHenselizationSpaceHom (x : GeometricPoint B S hS X.1) :
    IsFlatHom (strictHenselizationSpaceHom X x) :=
  isFlat_strictHenselizationToSpace X.2 x

/-- **Lemma 2.18** (`lem:preliminaries-etale-local-ring`), (2): the canonical morphism
`c : Spec 𝒪_{X,x} ⟶ X` is flat and maps the closed point to the image of the geometric point `x`.

Source statement: "Then $c$ is flat and maps the closed point to $x$." -/
@[paper Lan26m "lem:preliminaries-etale-local-ring-flat"]
theorem isFlatHom_and_ptsMap_strictHenselizationSpaceHom (x : GeometricPoint B S hS X.1) :
    IsFlatHom (strictHenselizationSpaceHom X x) ∧
      ptsMap (strictHenselizationSpaceHom X x) (strictHenselizationClosedPoint X.2 x) = x.image :=
  ⟨isFlatHom_strictHenselizationSpaceHom x,
    pointsMap_strictHenselizationToSpace_closedPoint X.2 x rfl⟩

/-- **Lemma 2.18** (`lem:preliminaries-etale-local-ring`), (2), for a scheme `T` and a point `p`:
the canonical morphism `Spec 𝒪_{T,p} ⟶ T` is flat and maps the closed point to `p`.

Source statement: "If $X$ is a scheme, the same holds for the canonical morphism
$\operatorname{Spec}(\mathcal{O}_{X,x}) \to X$." -/
@[paper Lan26m "lem:preliminaries-etale-local-ring-flat" "(schemes)"]
theorem isFlatHom_and_ptsMap_stalkHom (T : BigFppfOver B S hS)
    (p : (BigFppfOver.toScheme B S hS).obj T) :
    IsFlatHom (stalkHom T p) ∧
      ptsMap (stalkHom T p) (stalkClosedPoint p) = (pointsEquivScheme B S hS T).symm p :=
  ⟨isFlat_stalkHom T p, (pointsEquivScheme_symm_map B S hS (stalkObjectHom T p) _).symm.trans
    (congrArg _ (Scheme.fromSpecStalk_closedPoint (X := (BigFppfOver.toScheme B S hS).obj T)))⟩

/-- An isomorphism of `R`-algebras induces a semilinear isomorphism of the base changes of a
module. -/
theorem exists_addEquiv_tensorProduct {R A A' : Type*} [CommRing R] [CommRing A] [CommRing A']
    [Algebra R A] [Algebra R A'] (σ : A ≃ₐ[R] A') (M : Type*) [AddCommGroup M] [Module R M] :
    ∃ e : A ⊗[R] M ≃+ A' ⊗[R] M, ∀ r m, e (r • m) = σ r • e m := by
  refine ⟨(LinearEquiv.rTensor M σ.toLinearEquiv).toAddEquiv, fun r m ↦ ?_⟩
  induction m with
  | add m m' h h' => rw [smul_add, map_add, map_add, smul_add, h, h']
  | tmul a m => simp [TensorProduct.smul_tmul']

/-- The canonical morphism `c : Spec 𝒪_{X,x} ⟶ X` factors through every étale neighborhood `V` of
the image of the closed point, and the homomorphism from the functions on `V` to those on
`Spec 𝒪_{X,x}` is the homomorphism to the étale local ring. -/
theorem exists_chartDiagram_strictHenselizationSpaceHom (x : GeometricPoint B S hS X.1)
    (V : SmallEtaleNeighborhood (geometricPointMap (strictHenselizationSpaceHom X x).hom
      (strictHenselizationGeometricPoint X.2 x))) :
    ∃ g : strictHenselizationObj X.2 x ⟶ V.chart.obj.left,
      (strictHenselizationIdNeighborhood X.2 x).chart.obj.hom ≫
          (strictHenselizationSpaceHom X x).hom = yoneda.map g ≫ V.chart.obj.hom ∧
        (etaleLocalRingGerm B S hS _ _ (.op (strictHenselizationIdNeighborhood X.2 x))).comp
            (Scheme.Γ.map ((BigFppfOver.toScheme B S hS).map g).op).hom =
          (etaleLocalRingMap (strictHenselizationSpace X x).2 (strictHenselizationSpaceHom X x).hom
            (strictHenselizationGeometricPoint X.2 x)).comp
              (etaleLocalRingGerm B S hS X.1 _ (.op V)) := by
  obtain ⟨U, -, g, hc, hp⟩ := exists_smallEtaleNeighborhood_lift
    (strictHenselizationSpaceHom X x).hom (strictHenselizationIdNeighborhood X.2 x) V
  let m := (isInitialStrictHenselizationIdNeighborhood X.2 x).to U
  have hm : yoneda.map m.hom.hom.left ≫ U.chart.obj.hom =
    (strictHenselizationIdNeighborhood X.2 x).chart.obj.hom := m.hom.hom.w
  have hc' : (strictHenselizationIdNeighborhood X.2 x).chart.obj.hom ≫
      (strictHenselizationSpaceHom X x).hom =
        yoneda.map (m.hom.hom.left ≫ g) ≫ V.chart.obj.hom := by
    rw [← hm, Category.assoc, hc, Functor.map_comp, Category.assoc]
  refine ⟨m.hom.hom.left ≫ g, hc', etaleLocalRingMap_isEtaleLocalRingMap _ _ _
    (strictHenselizationIdNeighborhood X.2 x) V _ hc' ?_⟩
  exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ g) m.point_comp).trans hp)

/-- A semilinear isomorphism with the stalk at a geometric point is one with the stalk at every
equal geometric point. -/
theorem exists_ringEquiv_addEquiv_geometricModuleStalk_of_eq {Γ M : Type*} [Ring Γ]
    [AddCommGroup M] [Module Γ M] {y z : GeometricPoint B S hS X.1} (h : y = z)
    (F : Space.Modules.{u, u} B S hS X.1 X.2)
    (hy : ∃ (σ : Γ ≃+* etaleLocalRing B S hS X.1 y) (e : M ≃+ geometricModuleStalk B S hS X y F),
      ∀ r m, e (r • m) = σ r • e m) :
    ∃ (σ : Γ ≃+* etaleLocalRing B S hS X.1 z) (e : M ≃+ geometricModuleStalk B S hS X z F),
      ∀ r m, e (r • m) = σ r • e m := by
  subst h
  exact hy

/-- **Lemma 2.18** (`lem:preliminaries-etale-local-ring`), (3): let `F` be a quasi-coherent
`𝒪_X`-module, `x` a geometric point of `X` and `c : Spec 𝒪_{X,x} ⟶ X` the canonical morphism. The
sections of `c^*F` over `Spec 𝒪_{X,x}` are the stalk of `F` at `x`: there are an isomorphism of the
ring of functions on `Spec 𝒪_{X,x}` with `𝒪_{X,x}` and an additive isomorphism of the sections with
the stalk which is semilinear along it.

Source statement: "For a quasi-coherent $\mathcal{O}_X$-module $\mathcal{F}$, we have
$\Gamma(\operatorname{Spec}(\mathcal{O}_{X,\overline{x}}), c^\ast\mathcal{F}) \cong
\mathcal{F}_{\overline{x}}$."

For an affine étale neighborhood `Spec B` of `x` and `M = F(Spec B)`, both sides are
`M ⊗_B 𝒪_{X,x}`: the stalk by [Stacks, Tag 05VP]
(`AlgebraicGeometry.Space.geometricModuleStalkTensorEquiv`), the sections because `c` factors
through `Spec B`
(`AlgebraicGeometry.Space.isCartesianOnAffineChartDiagrams_of_isQuasicoherentOnSite`). -/
@[paper Lan26m "lem:preliminaries-etale-local-ring-stalk"]
theorem exists_ringEquiv_addEquiv_geometricModuleStalk (x : GeometricPoint B S hS X.1)
    (F : Space.Modules.{u, u} B S hS X.1 X.2) (hF : F.IsQuasicoherentOnSite) :
    ∃ (σ : ((DCAG.SheafOfModules.Tensor.ringSheaf (smallEtaleRingedSite B S hS
          (strictHenselizationSpace X x).1 (strictHenselizationSpace X x).2).O)).obj.obj
            (.op (idChart B S hS (strictHenselizationObj X.2 x))) ≃+* etaleLocalRing B S hS X.1 x)
      (e : ((modulePullback B S hS (strictHenselizationSpaceHom X x)).obj F).val.obj
          (.op (idChart B S hS (strictHenselizationObj X.2 x))) ≃+
        geometricModuleStalk B S hS X x F), ∀ r m, e (r • m) = σ r • e m := by
  let f := strictHenselizationSpaceHom X x
  let t := strictHenselizationGeometricPoint X.2 x
  let N := strictHenselizationIdNeighborhood X.2 x
  refine exists_ringEquiv_addEquiv_geometricModuleStalk_of_eq
    (geometricPointMap_strictHenselizationGeometricPoint X.2 x) F ?_
  obtain ⟨V₀⟩ := nonempty_smallEtaleNeighborhood X.2 (geometricPointMap f.hom t)
  obtain ⟨V, -, hV⟩ := exists_smallEtaleNeighborhoodHom_isAffine B S hS X _ V₀
  obtain ⟨g, hg, hσ⟩ := exists_chartDiagram_strictHenselizationSpaceHom x V
  let d : ChartDiagram B S hS _ X.1 f.hom := ⟨N.chart, V.chart, g, hg⟩
  let := chartDiagramAlgebra B S hS f d
  let := etaleLocalRingChartAlgebra X _ V
  let σ₁ := RingEquiv.ofBijective _ (bijective_etaleLocalRingGerm_of_isInitial B S hS t
    (isInitialStrictHenselizationIdNeighborhood X.2 x))
  let σ₂ := RingEquiv.ofBijective _
    (bijective_etaleLocalRingMap_strictHenselizationToSpace X.2 x)
  let σ : chartRing B S hS _ (strictHenselizationSpace X x).2 N.chart ≃ₐ[
      chartRing B S hS X.1 X.2 V.chart] etaleLocalRing B S hS X.1 (geometricPointMap f.hom t) :=
    AlgEquiv.ofRingEquiv (f := σ₁.trans σ₂.symm) fun b ↦
      σ₂.symm_apply_eq.2 (RingHom.congr_fun hσ b)
  obtain ⟨e₁⟩ := isCartesianOnAffineChartDiagrams_of_isQuasicoherentOnSite B S hS f F hF d
    (inferInstanceAs (IsAffine (Spec _))) hV
  obtain ⟨e₂, h₂⟩ := exists_addEquiv_tensorProduct σ (F.val.obj (.op V.chart))
  let e₃ := geometricModuleStalkTensorEquiv X _ F hF V hV
  refine ⟨σ.toRingEquiv, (e₁.symm.toAddEquiv.trans e₂).trans e₃.toAddEquiv, fun r m ↦ ?_⟩
  exact (congrArg (fun z ↦ e₃ (e₂ z)) (e₁.symm.map_smul r m)).trans
    ((congrArg e₃ (h₂ r _)).trans (e₃.map_smul _ _))

/-- For a quasi-coherent module `F` on `X` and the canonical morphism `c : Spec 𝒪_{X,x} ⟶ X`, the
module `c^*F` is zero if and only if the stalk of `F` at `x` is. -/
theorem isZero_modulePullback_strictHenselizationSpaceHom_iff (x : GeometricPoint B S hS X.1)
    (F : Space.Modules.{u, u} B S hS X.1 X.2) (hF : F.IsQuasicoherentOnSite) :
    Limits.IsZero ((modulePullback B S hS (strictHenselizationSpaceHom X x)).obj F) ↔
      Limits.IsZero (geometricModuleStalk B S hS X x F) := by
  obtain ⟨-, e, -⟩ := exists_ringEquiv_addEquiv_geometricModuleStalk x F hF
  rw [ModuleCat.isZero_iff_subsingleton, ← e.toEquiv.subsingleton_congr]
  refine ⟨fun h ↦ ModuleCat.subsingleton_of_isZero
    ((_root_.SheafOfModules.evaluation _ _).map_isZero h),
    fun h ↦ isZero_of_isAffineSpace_of_isZero_globalSections B S hS _
      (isAffineSpace_yoneda B S hS _ (inferInstanceAs (IsAffine (Spec _)))) _
      (isQuasicoherentOnSite_modulePullback_of_isQuasicoherentOnSite B S hS _ F hF) ?_⟩
  refine Limits.IsZero.of_iso ?_ ((DCAG.Cohomology.SiteModules.globalSectionsIsoEvaluation _
    (idChartIsTerminal B S hS (strictHenselizationObj X.2 x))).app _)
  exact ModuleCat.isZero_iff_subsingleton.2 ⟨fun a b ↦ congrArg ULift.up (h.elim a.down b.down)⟩

end DCAG.AlgebraicSpace
