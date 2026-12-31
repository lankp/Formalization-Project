/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/ClosedSubspaceIdealCartesian.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.ClosedSubspaceIdealBijection
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ChartSectionsKernel
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleBaseChangePasting

/-!
# The ideal sheaf of a closed subspace is cartesian on affine charts

Let `Z` be a closed subspace of an algebraic space `X` and `V ⟶ U` a morphism of affine étale charts
of `X`. Then `𝒪_X(V) ⊗ 𝓘_Z(U) ⟶ 𝓘_Z(V)` is bijective.

## Main definitions

* `AlgebraicGeometry.Space.subspaceInclusion`: the inclusion of a closed subspace.

## Main results

* `AlgebraicGeometry.Space.isCartesianOnAffineCharts_unit`: the structure sheaf is cartesian on
  affine charts.
* `AlgebraicGeometry.Space.isPushout_appTop_representablePullback`: the global functions of the base
  change of an affine chart are a tensor product.
* `AlgebraicGeometry.Space.bijective_sectionsBaseChange_kerSubmodule_of_isPushout`: base change for
  an ideal sheaf which is the kernel of a map of rings.
* `AlgebraicGeometry.Space.definingIdealSheaf_isCartesianOnAffineCharts`: `𝓘_Z` is cartesian on
  affine charts.

## References

* [Stacks Project, Tag 03DX](https://stacks.math.columbia.edu/tag/03DX)
* [Stacks Project, Tag 03G2](https://stacks.math.columbia.edu/tag/03G2)
* [Stacks Project, Tag 03MB](https://stacks.math.columbia.edu/tag/03MB)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- `LinearMap.liftBaseChange` is bijective if it agrees on pure tensors with an additive
equivalence. -/
private theorem bijective_liftBaseChange_of_addEquiv {R A P Q : Type*} [CommRing R] [CommRing A]
    [Algebra R A] [AddCommMonoid P] [Module R P] [AddCommMonoid Q] [Module R Q] [Module A Q]
    [IsScalarTower R A Q] (φ : P →ₗ[R] Q) (e : TensorProduct R A P ≃+ Q)
    (he : ∀ a x, e (a ⊗ₜ x) = a • φ x) : Function.Bijective (LinearMap.liftBaseChange A φ) := by
  have hfun : (⇑(LinearMap.liftBaseChange A φ) : TensorProduct R A P → Q) = ⇑e := by
    refine funext fun z ↦ ?_
    induction z using TensorProduct.inductionOn with
    | tmul a x => rw [LinearMap.liftBaseChange_tmul, he]
    | add z w hz hw => rw [map_add, map_add, hz, hw]
  rw [hfun]
  exact e.bijective

/-- The map `A ⊗[R] R → A` is bijective. -/
theorem bijective_liftBaseChange_of_eq_algebraMap {R : Type*} [CommRing R] {A : Type*}
    [CommRing A] [Algebra R A] (φ : R →ₗ[R] A) (hφ : ∀ r, φ r = algebraMap R A r) :
    Function.Bijective (LinearMap.liftBaseChange A φ) := by
  refine bijective_liftBaseChange_of_addEquiv φ (TensorProduct.rid R A).toAddEquiv fun a r ↦ ?_
  change TensorProduct.rid R A (a ⊗ₜ r) = _
  rw [TensorProduct.rid_tmul, hφ, Algebra.smul_def, mul_comm, smul_eq_mul]

/-- For a pushout square of commutative rings `R → A`, `R → P`, `A → Q`, `P → Q` the map `A ⊗[R] P →
Q` is bijective. -/
theorem bijective_liftBaseChange_of_isPushout {R A P Q : Type u} [CommRing R] [CommRing A]
    [CommRing P] [CommRing Q] [Algebra R A] [Algebra R P] [Algebra A Q] [Algebra P Q]
    [Algebra R Q] [IsScalarTower R A Q] [IsScalarTower R P Q]
    (H : IsPushout (CommRingCat.ofHom (algebraMap R A))
      (CommRingCat.ofHom (algebraMap R P)) (CommRingCat.ofHom (algebraMap A Q))
      (CommRingCat.ofHom (algebraMap P Q)))
    (ψ : P →ₗ[R] Q) (hψ : ∀ x, ψ x = algebraMap P Q x) :
    Function.Bijective (LinearMap.liftBaseChange A ψ) := by
  have hpo : Algebra.IsPushout R A P Q := CommRingCat.isPushout_iff_isPushout.1 H
  refine bijective_liftBaseChange_of_addEquiv ψ (Algebra.IsPushout.equiv R A P Q).toAddEquiv
    fun b x ↦ ?_
  change Algebra.IsPushout.equiv R A P Q (b ⊗ₜ x) = _
  rw [Algebra.IsPushout.equiv_tmul, hψ, Algebra.smul_def]

/-- For a commutative square of rings `R → A`, `R → P`, `A → Q`, `P → Q` the maps
`A ⊗[R] R → A → Q` and `A ⊗[R] R → A ⊗[R] P → Q` agree. -/
private theorem linearMap_liftBaseChange {R A P Q : Type*} [CommRing R] [CommRing A] [CommRing P]
    [CommRing Q] [Algebra R A] [Algebra R P] [Algebra A Q] [Algebra P Q] [Algebra R Q]
    [IsScalarTower R A Q] [IsScalarTower R P Q] (φ : R →ₗ[R] A) (hφ : ∀ r, φ r = algebraMap R A r)
    (z : TensorProduct R A R) :
    Algebra.linearMap A Q (LinearMap.liftBaseChange A φ z) =
      LinearMap.liftBaseChange A (IsScalarTower.toAlgHom R P Q).toLinearMap
        (LinearMap.lTensor A (Algebra.linearMap R P) z) := by
  induction z using TensorProduct.inductionOn with
  | tmul b x =>
    rw [LinearMap.lTensor_tmul, LinearMap.liftBaseChange_tmul, LinearMap.liftBaseChange_tmul,
      map_smul, hφ]
    exact congrArg (b • ·) ((IsScalarTower.algebraMap_apply R A Q x).symm.trans
      (IsScalarTower.algebraMap_apply R P Q x))
  | add z w hz hw => simp only [map_add, hz, hw]

variable {B S hS}

/-- For every morphism `V ⟶ U` of étale charts the map `𝒪_F(V) ⊗ 𝒪_F(U) ⟶ 𝒪_F(V)` over `𝒪_F(U)` is
bijective. -/
theorem bijective_sectionsBaseChange_unit {F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    {hF : IsAlgebraicSpace B S hS F} {U V : SmallEtale B S hS F} (f : V ⟶ U) :
    Function.Bijective (sectionsBaseChange (SheafOfModules.unit
      ((DCAG.SheafOfModules.Tensor.ringSheaf (smallEtaleRingedSite B S hS F hF).O))) f) := by
  let _ := chartAlgebra (hF := hF) f
  exact bijective_liftBaseChange_of_eq_algebraMap
    (R := chartRing B S hS F hF U) (A := chartRing B S hS F hF V) _ (fun _ ↦ rfl)

/-- The structure sheaf of an algebraic space is cartesian on affine charts. -/
theorem isCartesianOnAffineCharts_unit {F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    {hF : IsAlgebraicSpace B S hS F} :
    IsCartesianOnAffineCharts (SheafOfModules.unit
      ((DCAG.SheafOfModules.Tensor.ringSheaf (smallEtaleRingedSite B S hS F hF).O))) :=
  fun _ _ _ _ f ↦ bijective_sectionsBaseChange_unit f

variable (B S hS)

/-- The inclusion of a closed subspace, as a morphism of algebraic spaces. -/
noncomputable abbrev subspaceInclusion (X : AlgebraicSpaces B S hS)
    (Z : ClosedSubspaces B S hS X.1) :
    (⟨Z.1.toFunctor, Z.2.1⟩ : AlgebraicSpaces B S hS) ⟶ X :=
  ObjectProperty.homMk Z.1.ι

/-- Let `f : X ⟶ Y` be representable and `k : V ⟶ W` a morphism of étale charts of `Y` such that
`V`, `W` and `X ×_Y W` are affine. Then `Γ(X ×_Y V)` is the pushout of `Γ(X ×_Y W)` and `Γ(V)` over
`Γ(W)`. -/
theorem isPushout_appTop_representablePullback {X Y : AlgebraicSpaces B S hS} (f : X ⟶ Y)
    (hf : yoneda.relativelyRepresentable f.hom) {V W : SmallEtale B S hS Y.1} (k : V ⟶ W)
    (hXW : IsAffine ((BigFppfOver.toScheme B S hS).obj (hf.pullback W.1.hom)))
    (hV : IsAffine ((BigFppfOver.toScheme B S hS).obj V.1.left))
    (hW : IsAffine ((BigFppfOver.toScheme B S hS).obj W.1.left)) :
    IsPushout ((BigFppfOver.toScheme B S hS).map (hf.snd W.1.hom)).appTop
      ((BigFppfOver.toScheme B S hS).map k.hom.left).appTop
      ((BigFppfOver.toScheme B S hS).map (hf.lift (hf.fst V.1.hom)
        (hf.snd V.1.hom ≫ k.hom.left) (representablePullback_lift_cond B S hS f hf k))).appTop
      ((BigFppfOver.toScheme B S hS).map (hf.snd V.1.hom)).appTop :=
  isPushout_appTop_of_isPullback (representablePullbackMap_isPullback_scheme B S hS f hf k)

/-- The base change of a closed immersion to an affine étale chart is affine. -/
theorem isAffine_representablePullback {X Y : AlgebraicSpaces B S hS} (f : X ⟶ Y)
    (hf : yoneda.relativelyRepresentable f.hom) (W : SmallEtale B S hS Y.1)
    (hci : _root_.AlgebraicGeometry.IsClosedImmersion
      ((BigFppfOver.toScheme B S hS).map (hf.snd W.1.hom)))
    (hW : IsAffine ((BigFppfOver.toScheme B S hS).obj W.1.left)) :
    IsAffine ((BigFppfOver.toScheme B S hS).obj (hf.pullback W.1.hom)) :=
  isAffine_of_isAffineHom ((BigFppfOver.toScheme B S hS).map (hf.snd W.1.hom))

variable {B S hS}

/-- Let `N ⊆ 𝒪_F` be an ideal sheaf whose sections over the charts `U` and `V` are the kernels of
`𝒪_F(U) → P` and `𝒪_F(V) → Q`. If `𝒪_F(U) → 𝒪_F(V)` is flat and `Q` is the pushout of `P` and
`𝒪_F(V)` over `𝒪_F(U)`, then `𝒪_F(V) ⊗ N(U) ⟶ N(V)` is bijective. -/
theorem bijective_sectionsBaseChange_kerSubmodule_of_isPushout
    {F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} {hF : IsAlgebraicSpace B S hS F}
    (N : (SheafOfModules.unit
      ((DCAG.SheafOfModules.Tensor.ringSheaf (smallEtaleRingedSite B S hS F hF).O))).Submodule)
    {U V : SmallEtale B S hS F} (f : V ⟶ U) {P Q : Type u} [CommRing P] [CommRing Q]
    (pU : chartRing B S hS F hF U →+* P) (pV : chartRing B S hS F hF V →+* Q) (q : P →+* Q)
    (hsq : q.comp pU = pV.comp (chartRestrict (hF := hF) f))
    (hNU : ∀ a : chartRing B S hS F hF U, a ∈ N.obj (op U) ↔ pU a = 0)
    (hNV : ∀ a : chartRing B S hS F hF V, a ∈ N.obj (op V) ↔ pV a = 0)
    (hflat : RingHom.Flat (chartRestrict (hF := hF) f))
    (hpo : IsPushout (CommRingCat.ofHom (chartRestrict (hF := hF) f))
      (CommRingCat.ofHom pU) (CommRingCat.ofHom pV) (CommRingCat.ofHom q)) :
    Function.Bijective (sectionsBaseChange N.toSheafOfModules f) := by
  let _algA : Algebra (chartRing B S hS F hF U) (chartRing B S hS F hF V) :=
    chartAlgebra (hF := hF) f
  let _algP : Algebra (chartRing B S hS F hF U) P := pU.toAlgebra
  let _algQ : Algebra (chartRing B S hS F hF V) Q := pV.toAlgebra
  let _algPQ : Algebra P Q := q.toAlgebra
  let _algRQ : Algebra (chartRing B S hS F hF U) Q :=
    (pV.comp (chartRestrict (hF := hF) f)).toAlgebra
  have _tower₁ : IsScalarTower (chartRing B S hS F hF U) (chartRing B S hS F hF V) Q :=
    IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have _tower₂ : IsScalarTower (chartRing B S hS F hF U) P Q :=
    IsScalarTower.of_algebraMap_eq fun r ↦ (RingHom.congr_fun hsq r).symm
  have _flat : Module.Flat (chartRing B S hS F hF U) (chartRing B S hS F hF V) := hflat
  have hex : ∀ (W : SmallEtale B S hS F) (T : Type u) [CommRing T]
      [Algebra (chartRing B S hS F hF W) T],
      (∀ a : chartRing B S hS F hF W, a ∈ N.obj (op W) ↔ algebraMap _ T a = 0) →
      Function.Exact ((N.ι.val.app (op W)).hom) (Algebra.linearMap (chartRing B S hS F hF W) T) :=
    fun W T _ _ hN b ↦
      ⟨fun hb ↦ ⟨⟨b, (hN b).2 hb⟩, rfl⟩, by rintro ⟨a, rfl⟩; exact (hN _).1 a.2⟩
  exact bijective_baseChange_of_exact (φU := Algebra.linearMap _ P) (φV := Algebra.linearMap _ Q)
    (cK := sectionsBaseChange N.toSheafOfModules f)
    (cG := sectionsBaseChange (SheafOfModules.unit _) f)
    (fun _ _ h ↦ Subtype.ext h) (hex U P hNU) (fun _ _ h ↦ Subtype.ext h) (hex V Q hNV)
    (app_sectionsBaseChange N.ι f) (linearMap_liftBaseChange (P := P) _ fun _ ↦ rfl)
    (bijective_sectionsBaseChange_unit f)
    (bijective_liftBaseChange_of_isPushout hpo
      (IsScalarTower.toAlgHom (chartRing B S hS F hF U) P Q).toLinearMap fun _ ↦ rfl)

variable (B S hS)

/-- For a morphism `V ⟶ U` of affine étale charts the map `𝒪_X(V) ⊗ 𝓘_Z(U) ⟶ 𝓘_Z(V)` is bijective.
-/
theorem bijective_sectionsBaseChange_definingIdealSheaf (X : AlgebraicSpaces B S hS)
    (Z : ClosedSubspaces B S hS X.1) {U V : SmallEtale B S hS X.1} (f : V ⟶ U)
    (hU : IsAffine ((SmallEtale.toOver B S hS X.1 ⋙ BigFppfOver.toScheme B S hS).obj U))
    (hV : IsAffine ((SmallEtale.toOver B S hS X.1 ⋙ BigFppfOver.toScheme B S hS).obj V)) :
    Function.Bijective (sectionsBaseChange
      (definingIdealSheaf B S hS X Z).toSheafOfModules f) := by
  let T := BigFppfOver.toScheme B S hS
  let i := subspaceInclusion B S hS X Z
  have hmem (W : SmallEtale B S hS X.1) (a : chartRing B S hS X.1 X.2 W) :
      a ∈ (definingIdealSheaf B S hS X Z).obj (op W) ↔ _ :=
    (Iff.of_eq (congrArg (a ∈ ·) (definingIdealAt_eq_ker B S hS X Z W))).trans RingHom.mem_ker
  have hw : (T.map (Z.2.2.rep.snd U.1.hom)).appTop ≫
        (T.map (representablePullbackMap B S hS i Z.2.2.rep f)).appTop =
      (T.map f.hom.left).appTop ≫ (T.map (Z.2.2.rep.snd V.1.hom)).appTop := by
    simpa only [Scheme.Hom.comp_appTop] using congrArg (fun m ↦ m.appTop)
      (representablePullbackMap_isPullback_scheme B S hS i Z.2.2.rep f).w
  exact bijective_sectionsBaseChange_kerSubmodule_of_isPushout _ f
    (T.map (Z.2.2.rep.snd U.1.hom)).appTop.hom (T.map (Z.2.2.rep.snd V.1.hom)).appTop.hom
    (T.map (representablePullbackMap B S hS i Z.2.2.rep f)).appTop.hom
    (RingHom.ext fun x ↦ ConcreteCategory.congr_hom hw x) (hmem U) (hmem V)
    (flat_chartRestrict_of_isAffine f hU hV)
    (isPushout_appTop_representablePullback B S hS i Z.2.2.rep f
      (isAffine_representablePullback B S hS i Z.2.2.rep U (Z.2.2.property_snd U.1.hom) hU)
      hV hU).flip

/-- The ideal sheaf of a closed subspace is cartesian on affine charts. -/
theorem definingIdealSheaf_isCartesianOnAffineCharts (X : AlgebraicSpaces B S hS)
    (Z : ClosedSubspaces B S hS X.1) :
    IsCartesianOnAffineCharts (definingIdealSheaf B S hS X Z).toSheafOfModules :=
  fun _ _ hU hV f ↦ bijective_sectionsBaseChange_definingIdealSheaf B S hS X Z f hU hV

end AlgebraicGeometry.Space

end
