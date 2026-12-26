/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import FourierMukai.ForStacks.AlgebraicGeometry.Perfect.RelativeTorAmplitudeTests
public import FourierMukai.Tags.Attribute
public import StacksFrontier.AlgebraicGeometry.Duality.DerivedTilde.AffineDualizingPair
public import StacksFrontier.AlgebraicGeometry.Duality.DerivedTilde.AffinePullbackComparison
public import StacksFrontier.AlgebraicGeometry.Duality.DerivedTilde.QuasiCoherentDerivedPullback
public import StacksFrontier.AlgebraicGeometry.Duality.DerivedTilde.QuasiCoherentDerivedTensor
public import StacksFrontier.AlgebraicGeometry.FormalGeometry.CompletionCriteria.OpenExtension
public import StacksFrontier.AlgebraicGeometry.Perfect.PerfectApproximation.Affine
public import StacksFrontier.AlgebraicGeometry.Perfect.RelativeTorAmplitudeDerivedSections
public import StacksFrontier.CategoryTheory.Sites.Cohomology.Monoidal.InterfaceDerivedTensorComparison
public import StacksFrontier.Homology.DerivedComplete.AdicKoszulCompletion.LiftReflection
public import StacksFrontier.Topology.Sheaves.Cohomology.DerivedPullback.OpenImmersionSingleIso
public import StacksFrontier.Topology.Sheaves.Cohomology.DerivedPullback.PullbackTensorComparison
public import StacksFrontier.Topology.Sheaves.Cohomology.DerivedPushforward.InternalHomPullbackPseudoCoherent
public import StacksFrontier.Topology.Sheaves.Cohomology.DerivedPushforward.ProjectionFormulaBaseChange

/-!
# Relative Tor amplitude tested on quasi-coherent modules

Let `f : Y ⟶ X` be a morphism of schemes with `X` quasi-separated and `E` an object of `D(𝒪_Y)` with
quasi-coherent cohomology.  Görtz and Wedhorn show that `E` has Tor amplitude in `[a, b]` relative
to `f`, that is, the cohomology of `E ⊗^L Lf^*M` vanishes outside `[a, b]` for every `𝒪_X`-module
`M`, as soon as this holds for every quasi-coherent `M`.

## Main results

* `AlgebraicGeometry.Scheme.Hom.forall_isZero_homology_tensorPullbackSingle_iff_quasicoherent`:
  [GW23, Lemma 22.51].
* `AlgebraicGeometry.isZero_homology_tensorPullbackSingle_tilde_iff`: for a morphism of affine
  schemes, the cohomology of `E ⊗^L Lf^*M` in terms of modules.

## Implementation notes

Relative Tor amplitude is a condition on stalks
(`AlgebraicGeometry.Scheme.Hom.forall_isZero_homology_tensorPullbackSingle_iff`), so it is checked
on affine opens `U` of `Y` and `V` of `X` with `f(U) ⊆ V`.  A quasi-coherent module on `V` is the
restriction of a quasi-coherent module on `X` because `V ⟶ X` is quasi-compact (Stacks 01PE,
AxiomMath's `AlgebraicGeometry.exists_quasicoherent_restrict_iso`).  On `U ⟶ V`, given by a
ring map `R ⟶ A`, the functor `M ↦ M^~` commutes with derived tensor products and derived pullbacks,
and the condition for quasi-coherent modules is that the complex of `A`-modules of `E` has Tor
amplitude in `[a, b]` over `R`; this passes to stalks by Stacks 0DHY (AxiomMath's
`AlgebraicGeometry.AffineRelativeTorAmplitude.hasTorAmplitudeOver_tildeComplex_iff`).

## References

* [GW23] Lemmas 21.171, 22.41, 22.44, 22.51
* [Stacks Project, Tag 01PE](https://stacks.math.columbia.edu/tag/01PE)
* [Stacks Project, Tag 079U](https://stacks.math.columbia.edu/tag/079U)
* [Stacks Project, Tag 08DW](https://stacks.math.columbia.edu/tag/08DW)
* [Stacks Project, Tag 08DX](https://stacks.math.columbia.edu/tag/08DX)
* [Stacks Project, Tag 0B6B](https://stacks.math.columbia.edu/tag/0B6B)
* [Stacks Project, Tag 0DHY](https://stacks.math.columbia.edu/tag/0DHY)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CochainComplex.DerivedTensor StacksDraft.TorAmplitude
  StrictlyPerfect

universe u

namespace AlgebraicGeometry

attribute [local instance 10000] HasDerivedCategory.standard

/-- For complexes `M` and `K` of modules over a ring `R`, the derived tensor product of the
associated complexes on `Spec R` is the complex associated with `M ⊗^L_R K` ([GW23, Lemma 22.41
(1)], Stacks 08DX (2)). -/
def tildeDerivedTensorObjIso (R : CommRingCat.{u}) (M K : DerivedCategory (ModuleCat.{u} R)) :
    ((Stacks.DerivedTensor.RingedSite.derivedTensorProductFunctor (Spec R).toRingedSpace.sheaf).obj
      ((tilde.functor R).mapDerivedCategory.obj M)).obj
        ((tilde.functor R).mapDerivedCategory.obj K) ≅
      (tilde.functor R).mapDerivedCategory.obj
        (((canonicalDerivedTensorProduct (R : Type u)).tensor.obj M).obj K) :=
  (((Stacks.SheafOfModules.DerivedMonoidal.interfaceTensorCanonicalIso
      (Stacks.SheafOfModules.ringedSite (Spec R).sheaf)).app _).app _).symm ≪≫
    affineDerivedTensorIsoStandard R M K

/-- For a ring map `φ : R ⟶ A` and a K-flat complex `P` of `R`-modules, the derived pullback along
`Spec φ` of the complex associated with `P` is the one associated with `P ⊗_R A`
([GW23, Lemma 22.41 (2)], Stacks 08DW (2)). -/
def derivedPullbackTildeOfKFlatIso {R A : CommRingCat.{u}} (φ : R ⟶ A)
    (P : CochainComplex (ModuleCat.{u} R) ℤ) (hP : P.KFlat) :
    (Stacks.Cohomology.DerivedAdjunctionOnRingedSpaces.derivedPullback
        (Spec.map φ).toLRSHom.toShHom).obj
          ((tilde.functor R).mapDerivedCategory.obj (DerivedCategory.Q.obj P)) ≅
      (tilde.functor A).mapDerivedCategory.obj
        (DerivedCategory.Q.obj ((CochainComplex.extendScalarsLarge.{u, u, u} φ.hom).obj P)) :=
  (Stacks.Cohomology.DerivedAdjunctionOnRingedSpaces.derivedPullback
        (Spec.map φ).toLRSHom.toShHom).mapIso ((tilde.functor R).mapDerivedCategoryFactors.app P) ≪≫
    Stacks.Cohomology.derivedPullbackIsoPullbackOfKFlat (Spec.map φ).toLRSHom.toShHom _
      (Stacks.TildeStalk.kFlatTilde R P hP) ≪≫
    DerivedCategory.Q.mapIso ((tildePullbackComplexIso R A φ).app P) ≪≫
    ((tilde.functor A).mapDerivedCategoryFactors.app _).symm

/-- The cohomology sheaf in degree `j` of the complex associated with `K ∈ D(R)` is zero if and only
if `H^j(K)` is. -/
theorem isZero_homology_mapDerivedCategory_tilde_iff (R : CommRingCat.{u})
    (K : DerivedCategory (ModuleCat.{u} R)) (j : ℤ) :
    IsZero ((DerivedCategory.homologyFunctor (Spec R).Modules j).obj
      ((tilde.functor R).mapDerivedCategory.obj K)) ↔
      IsZero ((DerivedCategory.homologyFunctor _ j).obj K) :=
  KoszulLiftReflectionAudit.isZero_homology_mapDerivedCategory_iff (tilde.functor R) K j

/-- For a ring map `φ : R ⟶ A`, `M ∈ D(A)` and an `R`-module `N`, with associated complex `M^~` and
module `N^~`, the cohomology sheaf `H^j(M^~ ⊗^L L(Spec φ)^*N^~)` is zero if and only if
`H^j(M ⊗^L_R N)` is. -/
theorem isZero_homology_tensorPullbackSingle_tilde_iff {R A : CommRingCat.{u}} (φ : R ⟶ A)
    (M : DerivedCategory (ModuleCat.{u} A)) (N : ModuleCat.{u} R) (j : ℤ) :
    IsZero ((DerivedCategory.homologyFunctor (Spec A).Modules j).obj
      ((Spec.map φ).tensorPullbackSingle ((tilde.functor A).mapDerivedCategory.obj M)
        ((tilde.functor R).obj N))) ↔
    IsZero ((DerivedCategory.homologyFunctor _ j).obj
      (((canonicalDerivedTensorProduct (R : Type u)).tensor.obj
        ((ModuleCat.restrictScalars φ.hom).mapDerivedCategory.obj M)).obj
          ((DerivedCategory.singleFunctor _ 0).obj N))) := by
  obtain ⟨P, hP, ⟨eP⟩⟩ := Stacks.Duality.exists_kFlat_module_complex_iso R
    ((DerivedCategory.singleFunctor (ModuleCat.{u} R) 0).obj N)
  obtain ⟨L, hL, ⟨eL⟩⟩ := Stacks.Duality.exists_kFlat_module_complex_iso A M
  let T := Stacks.DerivedTensor.RingedSite.derivedTensorProductFunctor (Spec A).toRingedSpace.sheaf
  let Lp := Stacks.Cohomology.DerivedAdjunctionOnRingedSpaces.derivedPullback
        (Spec.map φ).toLRSHom.toShHom
  let e₁ : (Spec.map φ).tensorPullbackSingle ((tilde.functor A).mapDerivedCategory.obj M)
        ((tilde.functor R).obj N) ≅
      (tilde.functor A).mapDerivedCategory.obj
        (((canonicalDerivedTensorProduct (A : Type u)).tensor.obj (DerivedCategory.Q.obj L)).obj
          (DerivedCategory.Q.obj ((CochainComplex.extendScalarsLarge.{u, u, u} φ.hom).obj P))) :=
    (T.obj _).mapIso (Lp.mapIso
      (((tilde.functor R).mapDerivedCategorySingleFunctor 0).app N).symm ≪≫
        Lp.mapIso ((tilde.functor R).mapDerivedCategory.mapIso eP.symm) ≪≫
          derivedPullbackTildeOfKFlatIso φ P hP) ≪≫
      (T.mapIso ((tilde.functor A).mapDerivedCategory.mapIso eL.symm)).app _ ≪≫
      tildeDerivedTensorObjIso A _ _
  let e₂ := restrictScalarsTensorExtendScalarsIso φ.hom L hL P hP ≪≫
    ((canonicalDerivedTensorProduct (R : Type u)).tensor.mapIso
      ((ModuleCat.restrictScalars φ.hom).mapDerivedCategory.mapIso eL)).app _ ≪≫
    ((canonicalDerivedTensorProduct (R : Type u)).tensor.obj _).mapIso eP
  refine (((DerivedCategory.homologyFunctor _ j).mapIso e₁).isZero_iff.trans
    (isZero_homology_mapDerivedCategory_tilde_iff A _ j)).trans
      (Iff.trans ?_ ((DerivedCategory.homologyFunctor _ j).mapIso e₂).isZero_iff)
  exact (KoszulLiftReflectionAudit.isZero_homology_mapDerivedCategory_iff
    (ModuleCat.restrictScalars φ.hom) _ j).symm

/-- **[GW23, Lemma 22.51] for affine schemes.**  Let `φ : R ⟶ A` be a ring map and
`F ∈ D_qc(Spec A)`. If the cohomology of `F ⊗^L L(Spec φ)^*N^~` vanishes outside `[a, b]` for every
`R`-module `N`, then every stalk of `F` has Tor amplitude in `[a, b]` over the local ring of
`Spec R`. -/
theorem hasTorAmplitudeAtPoint_SpecMap_of_forall_tilde {R A : CommRingCat.{u}} (φ : R ⟶ A)
    {F : DerivedCategory (Spec A).Modules}
    (hF : ∀ j, ((DerivedCategory.homologyFunctor (Spec A).Modules j).obj F).IsQuasicoherent)
    {a b : ℤ} (h : ∀ N : ModuleCat.{u} R, ∀ j ∉ Set.Icc a b,
      IsZero ((DerivedCategory.homologyFunctor (Spec A).Modules j).obj
        ((Spec.map φ).tensorPullbackSingle F ((tilde.functor R).obj N)))) (w : Spec A) :
    (Spec.map φ).HasTorAmplitudeAtPoint F w a b := by
  let : Algebra R A := φ.hom.toAlgebra
  obtain ⟨M, ⟨e⟩⟩ :=
    Stacks.AffineTilde.exists_iso_mapDerivedCategory_tilde_of_isQuasicoherent_standard F hF
  let K := DerivedCategory.Q.objPreimage M
  let eK : DerivedCategory.Q.obj K ≅ M := DerivedCategory.Q.objObjPreimageIso M
  have hM : HasTorAmplitudeCanonical R
      ((ModuleCat.restrictScalars φ.hom).mapDerivedCategory.obj M) a b := by
    refine (hasTorAmplitudeIn_canonicalDerivedTensorProduct_iff _ _ a b).1 fun N j hj ↦ ?_
    refine (isZero_homology_tensorPullbackSingle_tilde_iff φ M N j).1 ((h N j hj).of_iso ?_)
    exact (DerivedCategory.homologyFunctor (Spec A).Modules j).mapIso
      (((Stacks.DerivedTensor.RingedSite.derivedTensorProductFunctor
        (Spec A).toRingedSpace.sheaf).mapIso e).app _)
  have hK := BaseChangeTorAmplitude.hasTorAmplitudeCanonical_of_iso
    ((ModuleCat.restrictScalars φ.hom).mapDerivedCategory.mapIso eK.symm ≪≫
      (ModuleCat.restrictScalars φ.hom).mapDerivedCategoryFactors.app K) a b hM
  have hO := (AffineRelativeTorAmplitude.hasTorAmplitudeOver_tildeComplex_iff R A K a b).2 hK
  refine Scheme.Hom.HasTorAmplitudeAtPoint.of_iso _ (?_ : _ ≅ F)
    ((Scheme.Hom.hasTorAmplitudeOver_iff_forall_hasTorAmplitudeAtPoint _ _ a b).1 hO w)
  exact ((tilde.functor A).mapDerivedCategoryFactors.app K).symm ≪≫
    (tilde.functor A).mapDerivedCategory.mapIso eK ≪≫ e

namespace Scheme.Hom

open Stacks.Cohomology.DerivedAdjunctionOnRingedSpaces

/-- Relative Tor amplitude at a point is unchanged by restriction to an open subscheme of the
source. -/
theorem hasTorAmplitudeAtPoint_derivedPullback_iff {X Y V : Scheme.{u}} (f : Y ⟶ X) (j : V ⟶ Y)
    [IsOpenImmersion j] (E : DerivedCategory Y.Modules) (y : V) (a b : ℤ) :
    (j ≫ f).HasTorAmplitudeAtPoint ((derivedPullback j.toLRSHom.toShHom).obj E) y a b ↔
      f.HasTorAmplitudeAtPoint E (j.base y) a b :=
  ⟨BaseChangeTorAmplitude.hasTorAmplitudeCanonical_of_iso
      (derivedStalkOverBaseDerivedPullbackIso f j E y) a b,
    BaseChangeTorAmplitude.hasTorAmplitudeCanonical_of_iso
      (derivedStalkOverBaseDerivedPullbackIso f j E y).symm a b⟩

/-- Derived pullback along `ι` commutes with derived tensor products (Stacks 079U). -/
def derivedPullbackTensorObjIso {U Y : Scheme.{u}} (ι : U ⟶ Y)
    (E K : DerivedCategory (OXMod.{u, u} Y.toRingedSpace)) :
    (derivedPullback ι.toLRSHom.toShHom).obj
        (((Stacks.DerivedTensor.RingedSite.derivedTensorProductFunctor
          Y.toRingedSpace.sheaf).obj E).obj K) ≅
      ((Stacks.DerivedTensor.RingedSite.derivedTensorProductFunctor U.toRingedSpace.sheaf).obj
        ((derivedPullback ι.toLRSHom.toShHom).obj E)).obj
          ((derivedPullback ι.toLRSHom.toShHom).obj K) :=
  (Stacks.Cohomology.DerivedPullbackTensor.derivedPullbackTensorIso ι.toLRSHom.toShHom).app (E, K)

/-- For a commutative square `g ≫ κ = ι ≫ f` of schemes with `κ` an open immersion, `E ∈ D(𝒪_Y)` and
an `𝒪_X`-module `M`, there is an isomorphism `Lι^*(E ⊗^L Lf^*M) ≅ Lι^*E ⊗^L Lg^*(κ^*M)`. -/
def derivedPullbackTensorPullbackSingleIso {X Y U V : Scheme.{u}} {f : Y ⟶ X} {ι : U ⟶ Y}
    {κ : V ⟶ X} {g : U ⟶ V} (w : g ≫ κ = ι ≫ f) [IsOpenImmersion κ]
    (E : DerivedCategory Y.Modules) (M : X.Modules) :
    (derivedPullback ι.toLRSHom.toShHom).obj (f.tensorPullbackSingle E M) ≅
      g.tensorPullbackSingle ((derivedPullback ι.toLRSHom.toShHom).obj E)
        ((Scheme.Modules.pullback κ).obj M) :=
  derivedPullbackTensorObjIso ι E _ ≪≫
    ((Stacks.DerivedTensor.RingedSite.derivedTensorProductFunctor U.toRingedSpace.sheaf).obj
      ((derivedPullback ι.toLRSHom.toShHom).obj E)).mapIso
      ((Stacks.Cohomology.DerivedProjectionFormula.derivedPullbackSquareIso g.toLRSHom.toShHom
          ι.toLRSHom.toShHom κ.toLRSHom.toShHom f.toLRSHom.toShHom
            (congrArg (fun k : U ⟶ X ↦ k.toLRSHom.toShHom) w)).app _ ≪≫
        (derivedPullback g.toLRSHom.toShHom).mapIso
          (Stacks.Cohomology.DerivedOpenImmersion.derivedPullbackOpenImmersionSingleIso
            κ.toLRSHom.toShHom 0 M))

/-- **[GW23, Lemma 22.51], on stalks.**  Let `f : Y ⟶ X` be a morphism of schemes with `X`
quasi-separated and `E ∈ D_qc(Y)`.  If the cohomology of `E ⊗^L Lf^*M` vanishes outside `[a, b]` for
every quasi-coherent `𝒪_X`-module `M`, then every stalk `E_y` has Tor amplitude in `[a, b]` over
`𝒪_{X, f(y)}`. -/
theorem forall_hasTorAmplitudeAtPoint_of_forall_isQuasicoherent {X Y : Scheme.{u}} (f : Y ⟶ X)
    [QuasiSeparatedSpace X] {E : DerivedCategory Y.Modules}
    (hE : ∀ j, ((DerivedCategory.homologyFunctor Y.Modules j).obj E).IsQuasicoherent) {a b : ℤ}
    (h : ∀ M : X.Modules, M.IsQuasicoherent → ∀ j ∉ Set.Icc a b,
      IsZero ((DerivedCategory.homologyFunctor Y.Modules j).obj (f.tensorPullbackSingle E M)))
    (y : Y) : f.HasTorAmplitudeAtPoint E y a b := by
  obtain ⟨V, hV, hyV, -⟩ := exists_isAffineOpen_mem_and_subset (x := f.base y)
    (U := (⊤ : X.Opens)) trivial
  obtain ⟨U, hU, hyU, hUV⟩ := exists_isAffineOpen_mem_and_subset (x := y) (U := f ⁻¹ᵁ V) hyV
  let φ := f.appLE V U hUV
  have w : Spec.map φ ≫ hV.fromSpec = hU.fromSpec ≫ f :=
    IsAffineOpen.SpecMap_appLE_fromSpec f hV hU hUV
  obtain ⟨z, rfl⟩ : y ∈ Set.range hU.fromSpec.base := by rw [hU.range_fromSpec]; exact hyU
  refine (hasTorAmplitudeAtPoint_derivedPullback_iff f hU.fromSpec E z a b).1 ?_
  rw [← w]
  refine (hasTorAmplitudeAtPoint_comp_iff (Spec.map φ) hV.fromSpec _ z a b).2 ?_
  refine hasTorAmplitudeAtPoint_SpecMap_of_forall_tilde φ
    (Stacks.Duality.isQuasicoherent_homology_derivedPullback_anyModel hU.fromSpec E hE)
    (fun N j hj ↦ ?_) z
  have : ((tilde.functor _).obj N).IsQuasicoherent := inferInstanceAs
    (SheafOfModules.IsQuasicoherent (R := (Spec Γ(X, V)).ringCatSheaf) (tilde N))
  obtain ⟨M, hM, ⟨e'⟩⟩ := exists_quasicoherent_restrict_iso hV.fromSpec ((tilde.functor _).obj N)
  let e : (Scheme.Modules.pullback hV.fromSpec).obj M ≅ (tilde.functor _).obj N :=
    ((Scheme.Modules.restrictFunctorIsoPullback hV.fromSpec).app M).symm ≪≫ e'
  refine (Stacks.Cohomology.DerivedInternalHomPullback.isZero_homology_derivedPullback_obj_of_isFlat
    hU.fromSpec.toLRSHom.toShHom (fun x ↦ Flat.stalkMap hU.fromSpec x) _ j (h M hM j hj)).of_iso ?_
  let G := DerivedCategory.singleFunctor (OXMod.{u, u} (Spec Γ(X, V)).toRingedSpace) 0 ⋙
    derivedPullback (Spec.map φ).toLRSHom.toShHom ⋙
      (Stacks.DerivedTensor.RingedSite.derivedTensorProductFunctor
        (Spec Γ(Y, U)).toRingedSpace.sheaf).obj
          ((derivedPullback hU.fromSpec.toLRSHom.toShHom).obj E)
  exact (DerivedCategory.homologyFunctor (Spec Γ(Y, U)).Modules j).mapIso
    (G.mapIso e.symm ≪≫ (derivedPullbackTensorPullbackSingleIso w E M).symm)

/-- **Lemma 22.51** ([GW23]): let `f : Y ⟶ X` be a morphism of schemes with `X` quasi-separated and
`E ∈ D_qc(Y)`.  The cohomology of `E ⊗^L Lf^*M` vanishes outside `[a, b]` for every `𝒪_X`-module `M`
if and only if it does for every quasi-coherent `𝒪_X`-module `M`.

Source statement: "Let $f\colon X\to Y$ be a morphism of schemes and let $a\le b$ be integers.
Suppose that $Y$ is quasi-separated (e.g., if $Y$ is locally noetherian). Then a complex $E$ in
$D_{\operatorname{qcoh}}(X)$ is of tor-amplitude in $[a,b]$ relative to $f$ if and only if for all
quasi-coherent $\mathcal{O}_Y$-modules $\mathcal{G}$ and for all $p\notin[a,b]$ one has
$H^p(E\otimes^{\mathbf L}_{\mathcal{O}_X}\mathbf{L}f^*\mathcal{G})=0$."

The names of `X` and `Y` are exchanged, and Tor amplitude relative to `f` is written out as the
condition for all `𝒪_X`-modules. -/
@[paper GW23 "22.51"]
theorem forall_isZero_homology_tensorPullbackSingle_iff_quasicoherent {X Y : Scheme.{u}}
    (f : Y ⟶ X) [QuasiSeparatedSpace X] {E : DerivedCategory Y.Modules}
    (hE : ∀ j, ((DerivedCategory.homologyFunctor Y.Modules j).obj E).IsQuasicoherent) (a b : ℤ) :
    (∀ M : X.Modules, ∀ j ∉ Set.Icc a b,
      IsZero ((DerivedCategory.homologyFunctor Y.Modules j).obj (f.tensorPullbackSingle E M))) ↔
    ∀ M : X.Modules, M.IsQuasicoherent → ∀ j ∉ Set.Icc a b,
      IsZero ((DerivedCategory.homologyFunctor Y.Modules j).obj (f.tensorPullbackSingle E M)) :=
  ⟨fun h M _ ↦ h M, fun h ↦ (forall_isZero_homology_tensorPullbackSingle_iff f E a b).2
    (forall_hasTorAmplitudeAtPoint_of_forall_isQuasicoherent f hE h)⟩

end Scheme.Hom

end AlgebraicGeometry
