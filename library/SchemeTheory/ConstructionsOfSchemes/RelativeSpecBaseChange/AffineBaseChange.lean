/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/RelativeSpecBaseChange/AffineBaseChange.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs.
-/
module

public import SchemeTheory.ConstructionsOfSchemes.RelativeSpecBaseChange.AffineAlgebraHom
public import SchemeTheory.MorphismsOfSchemes.RelativeSpecBaseChange.Quasicoherent

/-!
# Base change of affine morphisms between affine schemes

Let `h : T ⟶ S` be a morphism of affine schemes and `X` affine over `S`.  The comparison
from the base change of the algebra of `X` along `h` to the algebra of `X ×[S] T` is an
isomorphism.  So the base change along `h` of a quasi-coherent algebra is quasi-coherent.

## Main definitions

* `DCAG.AffineAlgebraEquivalence.algebraPullbackComp`: base change of algebras along `j ≫ g` is base
  change along `g` and then `j`.

## Main results

* `DCAG.AffineAlgebraEquivalence.isPushout_pushforwardBaseChangeMap`: the algebra of `X ×[S] T` is
  the pushout.
* `DCAG.AffineAlgebraEquivalence.isIso_baseChangeAlgebraHom_of_isAffine`: the comparison is an
  isomorphism.
* `DCAG.AffineAlgebraEquivalence.isQuasicoherent_algebraPullback_of_isAffine`: the base change of a
  quasi-coherent algebra is quasi-coherent.

## References

* [Stacks Project, Tag 01LX](https://stacks.math.columbia.edu/tag/01LX)
* [Stacks Project, Tag 01SA](https://stacks.math.columbia.edu/tag/01SA)
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open DCAG.RelativeSpec.AlgebraSheaf

universe u

namespace DCAG.AffineAlgebraEquivalence

variable {T S : Scheme.{u}} (h : T ⟶ S)

/-- A sheaf of rings `B` with a map from `𝒪_T`, as an algebra. -/
noncomputable abbrev coconeAlgebra {B : TopCat.Sheaf CommRingCat.{u} T}
    (v : T.sheaf ⟶ B) : DCAG.RelativeSpec.AlgebraSheaf.{u} T :=
  Under.mk v

section

variable (X : Over S)

/-- The map of algebras attached to the projection `X ×[S] T ⟶ X` is, on global sections, the
pullback of functions. -/
theorem pushforwardAlgebraMap_baseChangeProjection_app_top :
    (pushforwardAlgebraMap (baseChangeProjection h X)).right.hom.app (op ⊤) =
      (pullback.fst X.hom h).appTop := by
  rw [pushforwardAlgebraMap_app (baseChangeProjection h X) ⊤
    (preimage_le_preimage_preimage _ _)]
  exact (pullback.fst X.hom h).appLE_eq_app

/-- The adjunct of the comparison map is the map of algebras attached to the projection
`X ×[S] T ⟶ X`. -/
theorem homEquiv_pushforwardBaseChangeMap :
    (TopCat.Sheaf.pullbackPushforwardAdjunction CommRingCat h.base).homEquiv
        (pushforwardAlgebra X.hom).right
        (pushforwardAlgebra ((Over.pullback h).obj X).hom).right
        (pushforwardBaseChangeMap h X) =
      (pushforwardAlgebraMap (baseChangeProjection h X)).right :=
  ((TopCat.Sheaf.pullbackPushforwardAdjunction CommRingCat h.base).homEquiv _ _).apply_symm_apply _

variable {B : TopCat.Sheaf CommRingCat.{u} T}
  (u : (TopCat.Sheaf.pullback CommRingCat h.base).obj (pushforwardAlgebra X.hom).right ⟶ B)

/-- The adjunct `X.hom _* 𝒪_X ⟶ h_*B` of a map `u` from the inverse image of `X.hom _* 𝒪_X` to `B`.
-/
noncomputable def coconeAdjunct :
    (pushforwardAlgebra X.hom).right ⟶ (TopCat.Sheaf.pushforward CommRingCat h.base).obj B :=
  (TopCat.Sheaf.pullbackPushforwardAdjunction CommRingCat h.base).homEquiv
    (pushforwardAlgebra X.hom).right B u

/-- If `u` and `v` agree on `h⁻¹𝒪_S`, the adjunct of `u` is a map of `𝒪_S`-algebras, with `h_*B` an
algebra through `v`. -/
theorem hom_comp_coconeAdjunct (v : T.sheaf ⟶ B)
    (huv : (TopCat.Sheaf.pullback CommRingCat h.base).map (pushforwardAlgebra X.hom).hom ≫ u =
      inverseImageStructureMap h ≫ v) :
    (pushforwardAlgebra X.hom).hom ≫ coconeAdjunct h X u =
      ((algebraPushforward h).obj (coconeAlgebra v)).hom := by
  refine Eq.trans (Adjunction.homEquiv_naturality_left
    (TopCat.Sheaf.pullbackPushforwardAdjunction CommRingCat h.base)
    (pushforwardAlgebra X.hom).hom u).symm ?_
  refine Eq.trans (congrArg
    ((TopCat.Sheaf.pullbackPushforwardAdjunction CommRingCat h.base).homEquiv S.sheaf B) huv) ?_
  rw [Adjunction.homEquiv_unit, Functor.map_comp, ← Category.assoc,
    unit_comp_map_inverseImageStructureMap h]
  rfl

/-- If `u` and `v` agree on `h⁻¹𝒪_S`, the two maps they give on global sections agree on
`Γ(S, 𝒪_S)`. -/
theorem appTop_comp_coconeAdjunct (v : T.sheaf ⟶ B)
    (huv : (TopCat.Sheaf.pullback CommRingCat h.base).map (pushforwardAlgebra X.hom).hom ≫ u =
      inverseImageStructureMap h ≫ v) :
    X.hom.appTop ≫ (coconeAdjunct h X u).hom.app (op ⊤) =
      h.appTop ≫ (coconeAlgebra v).unitTop :=
  congrArg (fun k : S.sheaf ⟶ (TopCat.Sheaf.pushforward CommRingCat h.base).obj B ↦
    k.hom.app (op ⊤)) (hom_comp_coconeAdjunct h X u v huv)

/-- The adjunct of the comparison map followed by `m` is the map attached to the projection
`X ×[S] T ⟶ X` followed by `h_*m`. -/
theorem homEquiv_pushforwardBaseChangeMap_comp
    (m : (pushforwardAlgebra ((Over.pullback h).obj X).hom).right ⟶ B) :
    (TopCat.Sheaf.pullbackPushforwardAdjunction CommRingCat h.base).homEquiv
        (pushforwardAlgebra X.hom).right B (pushforwardBaseChangeMap h X ≫ m) =
      (pushforwardAlgebraMap (baseChangeProjection h X)).right ≫
        (TopCat.Sheaf.pushforward CommRingCat h.base).map m :=
  Eq.trans (Adjunction.homEquiv_naturality_right
      (TopCat.Sheaf.pullbackPushforwardAdjunction CommRingCat h.base)
      (pushforwardBaseChangeMap h X) m)
    (congrArg (fun k ↦ k ≫ (TopCat.Sheaf.pushforward CommRingCat h.base).map m)
      (homEquiv_pushforwardBaseChangeMap h X))

/-- If the comparison map followed by `m` is `u`, then `m` on global sections, after the pullback of
functions from `X`, is the adjunct of `u`. -/
theorem appTop_of_pushforwardBaseChangeMap_comp_eq
    (m : (pushforwardAlgebra ((Over.pullback h).obj X).hom).right ⟶ B)
    (hm : pushforwardBaseChangeMap h X ≫ m = u) :
    (pullback.fst X.hom h).appTop ≫ m.hom.app (op ⊤) =
      (coconeAdjunct h X u).hom.app (op ⊤) := by
  have key : (pushforwardAlgebraMap (baseChangeProjection h X)).right ≫
      (TopCat.Sheaf.pushforward CommRingCat h.base).map m = coconeAdjunct h X u :=
    Eq.trans (homEquiv_pushforwardBaseChangeMap_comp h X m).symm
      (congrArg ((TopCat.Sheaf.pullbackPushforwardAdjunction CommRingCat h.base).homEquiv
        (pushforwardAlgebra X.hom).right B) hm)
  refine Eq.trans ?_ (congrArg (fun k : (pushforwardAlgebra X.hom).right ⟶
    (TopCat.Sheaf.pushforward CommRingCat h.base).obj B ↦ k.hom.app (op ⊤)) key)
  exact congrArg (fun k ↦ k ≫ m.hom.app (op ⊤))
    (pushforwardAlgebraMap_baseChangeProjection_app_top h X).symm

/-- The converse of `appTop_of_pushforwardBaseChangeMap_comp_eq`, for `S` affine and `X` affine over
`S`. -/
theorem pushforwardBaseChangeMap_comp_eq_of_appTop [IsAffine S] [IsAffineHom X.hom]
    (m : (pushforwardAlgebra ((Over.pullback h).obj X).hom).right ⟶ B)
    (hm : (pullback.fst X.hom h).appTop ≫ m.hom.app (op ⊤) =
      (coconeAdjunct h X u).hom.app (op ⊤)) :
    pushforwardBaseChangeMap h X ≫ m = u := by
  have := isQuasicoherent_pushforwardAlgebra X.hom
  refine ((TopCat.Sheaf.pullbackPushforwardAdjunction CommRingCat h.base).homEquiv
    (pushforwardAlgebra X.hom).right B).injective ?_
  refine Eq.trans (homEquiv_pushforwardBaseChangeMap_comp h X m)
    (Sheaf.hom_ext (hom_ext_app_top (pushforwardAlgebra X.hom) ?_))
  exact Eq.trans (congrArg (fun k ↦ k ≫ m.hom.app (op ⊤))
    (pushforwardAlgebraMap_baseChangeProjection_app_top h X)) hm

end

section

variable [IsAffine S] [IsAffine T] (X : Over S) [IsAffineHom X.hom]

/-- The ring of functions on `X ×[S] T` is the pushout of those of `X` and `T` over that of `S`. -/
theorem isPushout_appTop_pullback :
    IsPushout X.hom.appTop h.appTop (pullback.fst X.hom h).appTop
      (pullback.snd X.hom h).appTop :=
  have := isAffine_of_isAffineHom X.hom
  isPushout_appTop_of_isPullback (IsPullback.of_hasPullback X.hom h)

section

variable {B : TopCat.Sheaf CommRingCat.{u} T}
  (u : (TopCat.Sheaf.pullback CommRingCat h.base).obj (pushforwardAlgebra X.hom).right ⟶ B)
  (v : T.sheaf ⟶ B)
  (huv : (TopCat.Sheaf.pullback CommRingCat h.base).map (pushforwardAlgebra X.hom).hom ≫ u =
    inverseImageStructureMap h ≫ v)

/-- The map from the functions on `X ×[S] T` to the global sections of `B` given by `u` and `v`. -/
noncomputable def affineDescRingHom :
    (pushforwardAlgebra ((Over.pullback h).obj X).hom).sections ⊤ ⟶
      (coconeAlgebra v).sections ⊤ :=
  (isPushout_appTop_pullback h X).desc ((coconeAdjunct h X u).hom.app (op ⊤))
    ((coconeAlgebra v).unitTop) (appTop_comp_coconeAdjunct h X u v huv)

/-- The map `affineDescRingHom` is compatible with the maps from `Γ(T, 𝒪_T)`. -/
theorem unitTop_comp_affineDescRingHom :
    (pushforwardAlgebra ((Over.pullback h).obj X).hom).unitTop ≫
        affineDescRingHom h X u v huv = (coconeAlgebra v).unitTop :=
  (isPushout_appTop_pullback h X).inr_desc _ _ _

/-- The morphism of algebras from the algebra of `X ×[S] T` to `B` given by `u` and `v`. -/
noncomputable def affineDescHom :
    pushforwardAlgebra ((Over.pullback h).obj X).hom ⟶ coconeAlgebra v :=
  haveI := isQuasicoherent_pushforwardAlgebra ((Over.pullback h).obj X).hom
  algebraHom (pushforwardAlgebra ((Over.pullback h).obj X).hom) (coconeAlgebra v)
    (unitTop_comp_affineDescRingHom h X u v huv)

/-- The morphism `affineDescHom` is `affineDescRingHom` on global sections. -/
theorem affineDescHom_right_app_top :
    (affineDescHom h X u v huv).right.hom.app (op ⊤) = affineDescRingHom h X u v huv :=
  have := isQuasicoherent_pushforwardAlgebra ((Over.pullback h).obj X).hom
  algebraHom_right_app_top (pushforwardAlgebra ((Over.pullback h).obj X).hom) (coconeAlgebra v)
    (unitTop_comp_affineDescRingHom h X u v huv)

end

/-- For affine schemes `S`, `T` and `X` affine over `S`, the algebra of `X ×[S] T` on `T` is the
pushout of `h⁻¹(X.hom _* 𝒪_X)` and `𝒪_T` over `h⁻¹𝒪_S`. -/
theorem isPushout_pushforwardBaseChangeMap :
    IsPushout ((TopCat.Sheaf.pullback CommRingCat h.base).map (pushforwardAlgebra X.hom).hom)
      (inverseImageStructureMap h) (pushforwardBaseChangeMap h X)
      (pushforwardAlgebra ((Over.pullback h).obj X).hom).hom := by
  have hw : (TopCat.Sheaf.pullback CommRingCat h.base).map (pushforwardAlgebra X.hom).hom ≫
      pushforwardBaseChangeMap h X = inverseImageStructureMap h ≫
        (pushforwardAlgebra ((Over.pullback h).obj X).hom).hom := by
    refine Eq.trans (congrArg (fun k ↦ (TopCat.Sheaf.pullback CommRingCat h.base).map
      (pushforwardAlgebra X.hom).hom ≫ k)
      (algebraPullbackMap_comp_baseChangeAlgebraHom h X).symm) ?_
    refine Eq.trans (Category.assoc _ _ _).symm ?_
    refine Eq.trans (congrArg (fun k ↦ k ≫ (baseChangeAlgebraHom h X).right)
      (algebraPullback_isPushout h (pushforwardAlgebra X.hom)).w) ?_
    exact Eq.trans (Category.assoc _ _ _) (congrArg (fun k ↦ inverseImageStructureMap h ≫ k)
      (Under.w (baseChangeAlgebraHom h X)))
  refine IsPushout.of_isColimit' ⟨hw⟩ (PushoutCocone.IsColimit.mk hw
    (fun s ↦ (affineDescHom h X s.inl s.inr s.condition).right) (fun s ↦ ?_) (fun s ↦ ?_)
    (fun s m hl hr ↦ ?_))
  · refine pushforwardBaseChangeMap_comp_eq_of_appTop h X s.inl _ ?_
    exact Eq.trans (congrArg (fun k ↦ (pullback.fst X.hom h).appTop ≫ k)
      (affineDescHom_right_app_top h X s.inl s.inr s.condition))
      ((isPushout_appTop_pullback h X).inl_desc _ _ _)
  · exact Under.w (affineDescHom h X s.inl s.inr s.condition)
  · have := isQuasicoherent_pushforwardAlgebra ((Over.pullback h).obj X).hom
    refine Sheaf.hom_ext (hom_ext_app_top
      (pushforwardAlgebra ((Over.pullback h).obj X).hom) ?_)
    refine Eq.trans ?_ (affineDescHom_right_app_top h X s.inl s.inr s.condition).symm
    refine (isPushout_appTop_pullback h X).hom_ext ?_ ?_
    · exact Eq.trans (appTop_of_pushforwardBaseChangeMap_comp_eq h X s.inl m hl)
        ((isPushout_appTop_pullback h X).inl_desc _ _ _).symm
    · refine Eq.trans (congrArg (fun k : T.sheaf ⟶ s.pt ↦ k.hom.app (op ⊤)) hr) ?_
      exact ((isPushout_appTop_pullback h X).inr_desc _ _ _).symm

/-- The inverse of the comparison map, given by the pushout property of the algebra of `X ×[S] T`.
-/
noncomputable def baseChangeAlgebraInv :
    (pushforwardAlgebra ((Over.pullback h).obj X).hom).right ⟶
      ((algebraPullback h).obj (pushforwardAlgebra X.hom)).right :=
  (isPushout_pushforwardBaseChangeMap h X).desc
    ((algebraPullbackMap h).app (pushforwardAlgebra X.hom))
    ((algebraPullback h).obj (pushforwardAlgebra X.hom)).hom
    (algebraPullback_isPushout h (pushforwardAlgebra X.hom)).w

/-- If `w ≫ f = g` and `g ≫ i = w`, then `w ≫ f ≫ i = w ≫ 𝟙 _`. -/
private theorem comp_comp_eq_comp_id {C : Type*} [Category C] {X Y Z : C} (w : X ⟶ Y)
    (f : Y ⟶ Z) (i : Z ⟶ Y) {g : X ⟶ Z} (h₁ : w ≫ f = g) (h₂ : g ≫ i = w) :
    w ≫ f ≫ i = w ≫ 𝟙 Y := by
  rw [← Category.assoc, h₁, h₂, Category.comp_id]

/-- For affine schemes `S`, `T` and `X` affine over `S`, the comparison from the base change of the
algebra of `X` to the algebra of `X ×[S] T` is an isomorphism ([Stacks, Tag 01SA]). -/
theorem isIso_baseChangeAlgebraHom_of_isAffine : IsIso (baseChangeAlgebraHom h X) := by
  have hl : pushforwardBaseChangeMap h X ≫ baseChangeAlgebraInv h X =
      (algebraPullbackMap h).app (pushforwardAlgebra X.hom) :=
    (isPushout_pushforwardBaseChangeMap h X).inl_desc _ _ _
  have hr : (pushforwardAlgebra ((Over.pullback h).obj X).hom).hom ≫
      baseChangeAlgebraInv h X = ((algebraPullback h).obj (pushforwardAlgebra X.hom)).hom :=
    (isPushout_pushforwardBaseChangeMap h X).inr_desc _ _ _
  refine ⟨Under.homMk (baseChangeAlgebraInv h X) hr, Under.UnderMorphism.ext ?_,
    Under.UnderMorphism.ext ?_⟩
  · change (baseChangeAlgebraHom h X).right ≫ baseChangeAlgebraInv h X = 𝟙 _
    refine (algebraPullback_isPushout h (pushforwardAlgebra X.hom)).hom_ext ?_ ?_
    · exact comp_comp_eq_comp_id _ _ _ (algebraPullbackMap_comp_baseChangeAlgebraHom h X) hl
    · exact comp_comp_eq_comp_id _ _ _ (Under.w (baseChangeAlgebraHom h X)) hr
  · change baseChangeAlgebraInv h X ≫ (baseChangeAlgebraHom h X).right = 𝟙 _
    refine (isPushout_pushforwardBaseChangeMap h X).hom_ext ?_ ?_
    · exact comp_comp_eq_comp_id _ _ _ hl (algebraPullbackMap_comp_baseChangeAlgebraHom h X)
    · exact comp_comp_eq_comp_id _ _ _ hr (Under.w (baseChangeAlgebraHom h X))

end

/-- Base change of algebras along `j ≫ g` is base change along `g` followed by base change along
`j`. -/
noncomputable def algebraPullbackComp {U T S : Scheme.{u}} (j : U ⟶ T) (g : T ⟶ S) :
    algebraPullback (j ≫ g) ≅ algebraPullback g ⋙ algebraPullback j :=
  Adjunction.leftAdjointUniq (algebraPullbackPushforwardAdjunction (j ≫ g))
    ((algebraPullbackPushforwardAdjunction g).comp (algebraPullbackPushforwardAdjunction j))

/-- The base change of a quasi-coherent algebra along a morphism of affine schemes is quasi-coherent
([Stacks, Tag 01LX], part (2)). -/
theorem isQuasicoherent_algebraPullback_of_isAffine [IsAffine S] [IsAffine T]
    (A : DCAG.RelativeSpec.AlgebraSheaf.{u} S)
    [DCAG.RelativeSpec.AlgebraSheaf.IsQuasicoherent A] :
    DCAG.RelativeSpec.AlgebraSheaf.IsQuasicoherent ((algebraPullback h).obj A) :=
  have : IsAffineHom (Over.mk (relativeSpecToBase A)).hom := isAffineHom_relativeSpecToBase A
  isQuasicoherent_algebraPullback h A
    (isIso_baseChangeAlgebraHom_of_isAffine h (Over.mk (relativeSpecToBase A)))

end DCAG.AffineAlgebraEquivalence
