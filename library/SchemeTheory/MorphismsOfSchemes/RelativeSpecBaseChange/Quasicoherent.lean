/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/RelativeSpecBaseChange/Quasicoherent.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import SchemeTheory.ConstructionsOfSchemes.AffineAlgebraEquivalence2.RelativeSpec
public import SchemeTheory.ConstructionsOfSchemes.RelativeSpecEssSurj.Basic
public import SchemeTheory.MorphismsOfSchemes.AffineAlgebraEquivalence.UniversalProperty
public import SchemeTheory.MorphismsOfSchemes.RelativeSpecBaseChange.BaseChange
public import SchemeTheory.PropertiesOfSchemes.AlgebraSheafModuleFunctor.Basic

/-!
# Base change and quasi-coherence of the pullback of algebras

Let `g : T ⟶ S` be a morphism of schemes and `X` affine over `S`. The homomorphism from the pullback
of `p_* 𝒪_X` to the algebra of `X ×_S T` is an isomorphism if and only if the pullback is
quasi-coherent.

## Main definitions

* `DCAG.AffineAlgebraEquivalence.baseChangeAlgebraHomEquiv`: composition with
  `baseChangeAlgebraHom`, as a bijection on homomorphisms to the algebra of a scheme over `T`.

## Main results

* `DCAG.AffineAlgebraEquivalence.algebraPushforward_map_pushforwardAlgebraMap_overMap`: the direct
  image of the homomorphism of algebras of a morphism over `T` is that of the same morphism over
  `S`.
* `DCAG.AffineAlgebraEquivalence.isIso_baseChangeAlgebraHom_of_isQuasicoherent`,
  `DCAG.AffineAlgebraEquivalence.isQuasicoherent_algebraPullback`: the two implications.

## References

* [Stacks Project, Tag 01LX](https://stacks.math.columbia.edu/tag/01LX)
* [Stacks Project, Tag 01SA](https://stacks.math.columbia.edu/tag/01SA)
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite

universe u

namespace DCAG.AffineAlgebraEquivalence

variable {T S : Scheme.{u}} (g : T ⟶ S)

/-- The base change of a scheme affine over `S` is affine over `T`. -/
instance isAffineHom_overPullback_hom (X : Over S) [IsAffineHom X.hom] :
    IsAffineHom ((Over.pullback g).obj X).hom :=
  isAffineHom_isStableUnderBaseChange.of_isPullback
    (IsPullback.of_hasPullback X.hom g) ‹_›

/-! ### Direct image of algebra sheaves and the canonical maps -/

/-- On sections over `U`, the direct image of a homomorphism of algebras is the homomorphism on
sections over `g⁻¹U`. -/
theorem algebraPushforward_map_right_app {B B' : DCAG.RelativeSpec.AlgebraSheaf T}
    (ψ : B ⟶ B') (U : S.Opens) :
    ((algebraPushforward g).map ψ).right.hom.app (op U) =
      ψ.right.hom.app (op (g ⁻¹ᵁ U)) := rfl

/-- The direct image along `g : T ⟶ S` of the homomorphism of algebras of a morphism over `T` is the
homomorphism of the same morphism over `S`. -/
theorem algebraPushforward_map_pushforwardAlgebraMap_overMap {W V : Over T} (w : W ⟶ V) :
    ((algebraPushforward g).map (pushforwardAlgebraMap w) :
        pushforwardAlgebra ((Over.map g).obj V).hom ⟶
          pushforwardAlgebra ((Over.map g).obj W).hom) =
      pushforwardAlgebraMap ((Over.map g).map w) := by
  ext1
  apply Sheaf.hom_ext
  refine NatTrans.ext (funext fun Uop ↦ ?_)
  obtain ⟨U⟩ := Uop
  exact (pushforwardAlgebraMap_app w (g ⁻¹ᵁ U) (preimage_le_preimage_preimage _ _)).trans
    (pushforwardAlgebraMap_app ((Over.map g).map w) U (preimage_le_preimage_preimage _ _)).symm

/-- The bijection from morphisms `W ⟶ X ×_S T` over `T` to morphisms `W ⟶ X` over `S` is composition
with the projection. -/
theorem mapPullbackAdj_homEquiv_symm_eq (X : Over S) (W : Over T)
    (w : W ⟶ (Over.pullback g).obj X) :
    ((Over.mapPullbackAdj g).homEquiv W X).symm w =
      (Over.map g).map w ≫ baseChangeProjection g X :=
  Adjunction.homEquiv_counit _ _ _ _

/-- A morphism `W ⟶ X ×_S T` over `T` is the one of its composite with the projection to `X`. -/
theorem mapPullbackAdj_homEquiv_eq (X : Over S) (W : Over T)
    (w : W ⟶ (Over.pullback g).obj X) :
    (Over.mapPullbackAdj g).homEquiv W X
        ((Over.map g).map w ≫ baseChangeProjection g X) = w :=
  ((((Over.mapPullbackAdj g).homEquiv W X).symm_apply_eq).mp
    (mapPullbackAdj_homEquiv_symm_eq g X W w)).symm

/-! ### The adjunct of the base-change morphism -/

/-- For a morphism `w : W ⟶ X ×_S T` over `T`, the composite of `baseChangeAlgebraHom g X` with the
homomorphism of `w` is adjoint to the homomorphism of `W ⟶ X ×_S T ⟶ X`. -/
theorem homEquiv_baseChangeAlgebraHom_comp (X : Over S) {W : Over T}
    (w : W ⟶ (Over.pullback g).obj X) :
    (algebraPullbackPushforwardAdjunction g).homEquiv (pushforwardAlgebra X.hom)
        (pushforwardAlgebra W.hom) (baseChangeAlgebraHom g X ≫ pushforwardAlgebraMap w) =
      pushforwardAlgebraMap ((Over.map g).map w ≫ baseChangeProjection g X) := by
  refine Eq.trans (Adjunction.homEquiv_naturality_right _ _ _) (Eq.trans
    (congrArg (fun k ↦ k ≫ (algebraPushforward g).map (pushforwardAlgebraMap w))
      (((algebraPullbackPushforwardAdjunction g).homEquiv (pushforwardAlgebra X.hom)
        (pushforwardAlgebra (Over.mk (pullback.snd X.hom g)).hom)).apply_symm_apply
          (pushforwardAlgebraMap (baseChangeProjection g X)))) ?_)
  exact Eq.trans (congrArg (fun k ↦ pushforwardAlgebraMap (baseChangeProjection g X) ≫ k)
      (algebraPushforward_map_pushforwardAlgebraMap_overMap g w))
    (pushforwardAlgebraMap_comp ((Over.map g).map w) (baseChangeProjection g X)).symm

/-! ### The Yoneda half of the base-change assertion -/

/-- The inverse of the bijection `overHomEquivAlgebraHom` sends the homomorphism of `u` to `u`. -/
theorem overHomEquivAlgebraHom_symm_pushforwardAlgebraMap {X Y : Over S}
    [IsAffineHom Y.hom] (u : X ⟶ Y) :
    (overHomEquivAlgebraHom X Y).symm (pushforwardAlgebraMap u) = u :=
  (overHomEquivAlgebraHom X Y).symm_apply_eq.mpr (overHomEquivAlgebraHom_apply u).symm

/-- For `X` affine over `S` and any scheme `W` over `T`, composition with `baseChangeAlgebraHom g X`
is a bijection on homomorphisms to the algebra of `W`. -/
noncomputable def baseChangeAlgebraHomEquiv (X : Over S) [IsAffineHom X.hom]
    (W : Over T) :
    (pushforwardAlgebra ((Over.pullback g).obj X).hom ⟶ pushforwardAlgebra W.hom) ≃
      ((algebraPullback g).obj (pushforwardAlgebra X.hom) ⟶ pushforwardAlgebra W.hom) where
  toFun u := baseChangeAlgebraHom g X ≫ u
  invFun v := pushforwardAlgebraMap ((Over.mapPullbackAdj g).homEquiv W X
      ((overHomEquivAlgebraHom ((Over.map g).obj W) X).symm
        ((algebraPullbackPushforwardAdjunction g).homEquiv (pushforwardAlgebra X.hom)
          (pushforwardAlgebra W.hom) v)))
  left_inv u := by
    obtain ⟨w, rfl⟩ := (overHomEquivAlgebraHom W ((Over.pullback g).obj X)).surjective u
    rw [overHomEquivAlgebraHom_apply]
    refine Eq.trans (congrArg (fun z ↦ pushforwardAlgebraMap
        ((Over.mapPullbackAdj g).homEquiv W X
          ((overHomEquivAlgebraHom ((Over.map g).obj W) X).symm z)))
      (homEquiv_baseChangeAlgebraHom_comp g X w)) ?_
    refine Eq.trans (congrArg (fun z ↦ pushforwardAlgebraMap
        ((Over.mapPullbackAdj g).homEquiv W X z))
      (overHomEquivAlgebraHom_symm_pushforwardAlgebraMap
        ((Over.map g).map w ≫ baseChangeProjection g X))) ?_
    exact congrArg pushforwardAlgebraMap (mapPullbackAdj_homEquiv_eq g X W w)
  right_inv v := by
    refine ((algebraPullbackPushforwardAdjunction g).homEquiv (pushforwardAlgebra X.hom)
      (pushforwardAlgebra W.hom)).injective ?_
    refine Eq.trans (homEquiv_baseChangeAlgebraHom_comp g X _) ?_
    refine Eq.trans (congrArg pushforwardAlgebraMap
      (Eq.trans (mapPullbackAdj_homEquiv_symm_eq g X W _).symm
        (((Over.mapPullbackAdj g).homEquiv W X).symm_apply_apply _))) ?_
    exact (overHomEquivAlgebraHom_apply _).symm.trans
      ((overHomEquivAlgebraHom ((Over.map g).obj W) X).apply_symm_apply _)

/-- For `X` affine over `S`, composition with `baseChangeAlgebraHom g X` is bijective on
homomorphisms to the algebra of a scheme over `T`. -/
theorem bijective_comp_baseChangeAlgebraHom (X : Over S) [IsAffineHom X.hom]
    (W : Over T) :
    Function.Bijective (fun u : pushforwardAlgebra ((Over.pullback g).obj X).hom ⟶
        pushforwardAlgebra W.hom ↦ baseChangeAlgebraHom g X ≫ u) :=
  (baseChangeAlgebraHomEquiv g X W).bijective

/-! ### Quasi-coherence of the base change and the base-change assertion -/

/-- If the pullback of `p_* 𝒪_X` is quasi-coherent, for `X` affine over `S`, then
`baseChangeAlgebraHom g X` is an isomorphism. -/
theorem isIso_baseChangeAlgebraHom_of_isQuasicoherent (X : Over S) [IsAffineHom X.hom]
    (h : DCAG.RelativeSpec.AlgebraSheaf.IsQuasicoherent
      ((algebraPullback g).obj (pushforwardAlgebra X.hom))) :
    IsIso (baseChangeAlgebraHom g X) := by
  have := h
  let e := pushforwardAlgebraIso ((algebraPullback g).obj (pushforwardAlgebra X.hom))
  obtain ⟨u, hu⟩ : ∃ u, baseChangeAlgebraHom g X ≫ u = e.inv :=
    (bijective_comp_baseChangeAlgebraHom g X (Over.mk (relativeSpecToBase
      ((algebraPullback g).obj (pushforwardAlgebra X.hom))))).surjective e.inv
  refine ⟨u ≫ e.hom, ?_, ?_⟩
  · rw [← Category.assoc, hu, Iso.inv_hom_id]
  · refine (bijective_comp_baseChangeAlgebraHom g X ((Over.pullback g).obj X)).injective ?_
    rw [Category.comp_id, ← Category.assoc, ← Category.assoc, hu, Iso.inv_hom_id,
      Category.id_comp]

/-- If `baseChangeAlgebraHom g X` is an isomorphism, for `X` affine over `S`, then the pullback of
`p_* 𝒪_X` is quasi-coherent. -/
theorem isQuasicoherent_algebraPullback_pushforwardAlgebra (X : Over S)
    [IsAffineHom X.hom] (h : IsIso (baseChangeAlgebraHom g X)) :
    DCAG.RelativeSpec.AlgebraSheaf.IsQuasicoherent
      ((algebraPullback g).obj (pushforwardAlgebra X.hom)) :=
  DCAG.RelativeSpec.AlgebraSheaf.isQuasicoherent_of_iso (@asIso _ _ _ _ _ h).symm
    (isQuasicoherent_pushforwardAlgebra ((Over.pullback g).obj X).hom)

/-- The pullback of a quasi-coherent algebra `A` is quasi-coherent if and only if
`baseChangeAlgebraHom` is an isomorphism at the relative spectrum of `A`. -/
private theorem isQuasicoherent_algebraPullback_iff_isIso
    (A : DCAG.RelativeSpec.AlgebraSheaf S)
    [DCAG.RelativeSpec.AlgebraSheaf.IsQuasicoherent A] :
    DCAG.RelativeSpec.AlgebraSheaf.IsQuasicoherent ((algebraPullback g).obj A) ↔
      IsIso (baseChangeAlgebraHom g (Over.mk (relativeSpecToBase A))) := by
  have : IsAffineHom (Over.mk (relativeSpecToBase A)).hom := isAffineHom_relativeSpecToBase A
  exact ⟨fun h ↦ isIso_baseChangeAlgebraHom_of_isQuasicoherent g
      (Over.mk (relativeSpecToBase A))
      (DCAG.RelativeSpec.AlgebraSheaf.isQuasicoherent_of_iso
        ((algebraPullback g).mapIso (pushforwardAlgebraIso A)).symm h),
    fun h ↦ DCAG.RelativeSpec.AlgebraSheaf.isQuasicoherent_of_iso
      ((algebraPullback g).mapIso (pushforwardAlgebraIso A))
      (isQuasicoherent_algebraPullback_pushforwardAlgebra g (Over.mk (relativeSpecToBase A)) h)⟩

/-- The pullback of a quasi-coherent algebra `A` is quasi-coherent if `baseChangeAlgebraHom` is an
isomorphism at the relative spectrum of `A`. -/
theorem isQuasicoherent_algebraPullback (A : DCAG.RelativeSpec.AlgebraSheaf S)
    [DCAG.RelativeSpec.AlgebraSheaf.IsQuasicoherent A]
    (h : IsIso (baseChangeAlgebraHom g (Over.mk (relativeSpecToBase A)))) :
    DCAG.RelativeSpec.AlgebraSheaf.IsQuasicoherent ((algebraPullback g).obj A) :=
  (isQuasicoherent_algebraPullback_iff_isIso g A).mpr h

end DCAG.AffineAlgebraEquivalence
