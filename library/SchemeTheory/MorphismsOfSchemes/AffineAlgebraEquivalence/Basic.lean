/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/AffineAlgebraEquivalence/Basic.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Category.Ring.Constructions
public import Mathlib.AlgebraicGeometry.Morphisms.Affine
public import Mathlib.AlgebraicGeometry.Pullbacks
public import Mathlib.CategoryTheory.Comma.Over.Pullback
public import Mathlib.CategoryTheory.Sites.Limits
public import Mathlib.Topology.Sheaves.Functors
public import Preliminaries.Tags.StacksAttribute
public import SchemeTheory.ConstructionsOfSchemes.RelativeSpec.QuasicoherentSquare
public import SchemeTheory.MorphismsOfSchemes.Affine.Over

/-!
# The algebra of a morphism of schemes and pullback of algebras

A morphism of schemes `f : X ⟶ S` gives the sheaf of `𝒪_S`-algebras `f_* 𝒪_X`, contravariantly in
`X`. Sheaves of algebras are pulled back along a morphism `g : T ⟶ S` by extension of scalars.

## Main definitions

* `DCAG.AffineAlgebraEquivalence.QuasicoherentAlgebra`: the category of quasi-coherent sheaves of
  algebras.
* `DCAG.AffineAlgebraEquivalence.pushforwardAlgebra`: the sheaf of algebras `f_* 𝒪_X`.
* `DCAG.AffineAlgebraEquivalence.pushforwardAlgebraFunctor`,
  `DCAG.AffineAlgebraEquivalence.affinePushforwardAlgebraFunctor`: the functor `X ↦ f_* 𝒪_X` on
  schemes over `S` and on schemes affine over `S`.
* `DCAG.AffineAlgebraEquivalence.algebraPullback`: the pullback of sheaves of algebras.
* `DCAG.AffineAlgebraEquivalence.pushforwardBaseChangeMap`: the morphism from the inverse image of
  `f_* 𝒪_X` to the direct image along the base change of `f`.

## Main results

* `DCAG.AffineAlgebraEquivalence.pushforwardAlgebraMap_id`,
  `DCAG.AffineAlgebraEquivalence.pushforwardAlgebraMap_comp`: functoriality.
* `DCAG.AffineAlgebraEquivalence.algebraPullback_isPushout`: the pullback of an algebra is a
  pushout.

## References

* [Stacks Project, Tag 01SA](https://stacks.math.columbia.edu/tag/01SA)
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite

universe u

namespace DCAG.AffineAlgebraEquivalence

/-! ### The two categories -/

/-- Quasi-coherence as a property of sheaves of algebras. -/
public abbrev IsQuasicoherentAlgebra (S : Scheme.{u}) :
    ObjectProperty (DCAG.RelativeSpec.AlgebraSheaf S) :=
  DCAG.RelativeSpec.AlgebraSheaf.IsQuasicoherent

/-- The category of quasi-coherent sheaves of commutative `𝒪_S`-algebras. -/
public abbrev QuasicoherentAlgebra (S : Scheme.{u}) :=
  (IsQuasicoherentAlgebra S).FullSubcategory

/-! ### Pushforward of structure sheaves -/

/-- The sheaf of `𝒪_S`-algebras `f_* 𝒪_X` of a morphism `f : X ⟶ S`. -/
public noncomputable def pushforwardAlgebra {X S : Scheme.{u}} (f : X ⟶ S) :
    DCAG.RelativeSpec.AlgebraSheaf S :=
  Under.mk (Y := (TopCat.Sheaf.pushforward CommRingCat f.base).obj X.sheaf) ⟨f.c⟩

/-- The homomorphism of `𝒪_S`-algebras `p_* 𝒪_Y ⟶ (u ≫ p)_* 𝒪_X` of morphisms `u : X ⟶ Y` and `p : Y
⟶ S`. -/
public noncomputable def pushforwardAlgebraMapAux {X Y S : Scheme.{u}} (p : Y ⟶ S)
    (u : X ⟶ Y) : pushforwardAlgebra p ⟶ pushforwardAlgebra (u ≫ p) :=
  Under.homMk ((TopCat.Sheaf.pushforward CommRingCat p.base).map
    (⟨u.c⟩ : Y.sheaf ⟶ (TopCat.Sheaf.pushforward CommRingCat u.base).obj X.sheaf)) (by rfl)

/-- The homomorphism of `𝒪_S`-algebras from the algebra of `Y` to the algebra of `X` of a morphism
`X ⟶ Y` over `S`. -/
public noncomputable def pushforwardAlgebraMap {S : Scheme.{u}} {X Y : Over S}
    (f : X ⟶ Y) : pushforwardAlgebra Y.hom ⟶ pushforwardAlgebra X.hom :=
  pushforwardAlgebraMapAux Y.hom f.left ≫ eqToHom (congrArg pushforwardAlgebra (Over.w f))

/-- On sections over an open `U` of `S`, the homomorphism of algebras of `u : X ⟶ Y` is the map
`Γ(Y, p⁻¹U) ⟶ Γ(X, q⁻¹U)` for `q = u ≫ p`. -/
public theorem pushforwardAlgebraMapAux_app {X Y S : Scheme.{u}} (p : Y ⟶ S) (u : X ⟶ Y)
    (q : X ⟶ S) (h : u ≫ p = q) (U : S.Opens) (hle : q ⁻¹ᵁ U ≤ u ⁻¹ᵁ (p ⁻¹ᵁ U)) :
    (pushforwardAlgebraMapAux p u ≫
        eqToHom (congrArg pushforwardAlgebra h)).right.hom.app (op U) =
      u.appLE (p ⁻¹ᵁ U) (q ⁻¹ᵁ U) hle := by
  subst h
  exact u.appLE_eq_app.symm

/-- For a morphism `f : X ⟶ Y` over `S`, the preimage in `X` of an open of `S` is contained in the
preimage under `f` of its preimage in `Y`. -/
public theorem preimage_le_preimage_preimage {S : Scheme.{u}} {X Y : Over S} (f : X ⟶ Y)
    (U : S.Opens) : X.hom ⁻¹ᵁ U ≤ f.left ⁻¹ᵁ (Y.hom ⁻¹ᵁ U) := by
  rw [← Over.w f]; exact le_rfl

/-- On sections over an open of `S`, the homomorphism of algebras of a morphism `f` over `S` is the
map of sections of `f`. -/
public theorem pushforwardAlgebraMap_app {S : Scheme.{u}} {X Y : Over S} (f : X ⟶ Y)
    (U : S.Opens) (hle : X.hom ⁻¹ᵁ U ≤ f.left ⁻¹ᵁ (Y.hom ⁻¹ᵁ U)) :
    (pushforwardAlgebraMap f).right.hom.app (op U)
      = f.left.appLE (Y.hom ⁻¹ᵁ U) (X.hom ⁻¹ᵁ U) hle :=
  pushforwardAlgebraMapAux_app Y.hom f.left X.hom (Over.w f) U hle

/-- The homomorphism of algebras of an identity is the identity. -/
public theorem pushforwardAlgebraMap_id {S : Scheme.{u}} (X : Over S) :
    pushforwardAlgebraMap (𝟙 X) = 𝟙 (pushforwardAlgebra X.hom) := by
  ext1
  apply Sheaf.hom_ext
  refine NatTrans.ext (funext fun V => ?_)
  obtain ⟨U⟩ := V
  rw [pushforwardAlgebraMap_app (𝟙 X) U (preimage_le_preimage_preimage _ _)]
  simp only [Scheme.Hom.appLE, Over.id_left, AlgebraicGeometry.Scheme.Hom.id_app]
  exact X.left.presheaf.map_id _

/-- The homomorphism of algebras of a composite is the composite of the homomorphisms in the reverse
order. -/
public theorem pushforwardAlgebraMap_comp {S : Scheme.{u}} {X Y Z : Over S} (f : X ⟶ Y)
    (g : Y ⟶ Z) :
    pushforwardAlgebraMap (f ≫ g) = pushforwardAlgebraMap g ≫ pushforwardAlgebraMap f := by
  ext1
  apply Sheaf.hom_ext
  refine NatTrans.ext (funext fun V => ?_)
  obtain ⟨U⟩ := V
  have h1 : ((pushforwardAlgebraMap g ≫ pushforwardAlgebraMap f).right.hom.app (op U))
      = (pushforwardAlgebraMap g).right.hom.app (op U) ≫
        (pushforwardAlgebraMap f).right.hom.app (op U) := rfl
  rw [pushforwardAlgebraMap_app (f ≫ g) U (preimage_le_preimage_preimage _ _), h1,
    pushforwardAlgebraMap_app g U (preimage_le_preimage_preimage _ _),
    pushforwardAlgebraMap_app f U (preimage_le_preimage_preimage _ _)]
  exact (Scheme.Hom.appLE_comp_appLE f.left g.left _ _ _ _ _).symm

/-- The contravariant functor `X ↦ f_* 𝒪_X` from schemes over `S` to sheaves of `𝒪_S`-algebras. -/
public noncomputable def pushforwardAlgebraFunctor (S : Scheme.{u}) :
    (Over S)ᵒᵖ ⥤ DCAG.RelativeSpec.AlgebraSheaf S where
  obj X := pushforwardAlgebra X.unop.hom
  map f := pushforwardAlgebraMap f.unop
  map_id X := pushforwardAlgebraMap_id X.unop
  map_comp f g := pushforwardAlgebraMap_comp g.unop f.unop

/-- The contravariant functor `X ↦ f_* 𝒪_X` on schemes affine over `S`. -/
public noncomputable def affinePushforwardAlgebraFunctor (S : Scheme.{u}) :
    (AffineOver S)ᵒᵖ ⥤ DCAG.RelativeSpec.AlgebraSheaf S :=
  (IsAffineHomOver S).ι.op ⋙ pushforwardAlgebraFunctor S

/-! ### Inverse image and pullback of algebra sheaves -/

/-- The category of sheaves of commutative rings on a topological space has pushouts. -/
public noncomputable instance hasPushouts_topCatSheafCommRingCat (X : TopCat.{u}) :
    HasPushouts (TopCat.Sheaf CommRingCat.{u} X) :=
  inferInstanceAs
    (HasPushouts (Sheaf (_root_.Opens.grothendieckTopology X) CommRingCat.{u}))

/-- The pullback of sheaves of algebras along a morphism of schemes `g : T ⟶ S`: the `𝒪_T`-algebra
`g⁻¹A ⊗_{g⁻¹𝒪_S} 𝒪_T`. -/
public noncomputable def algebraPullback {T S : Scheme.{u}} (g : T ⟶ S) :
    DCAG.RelativeSpec.AlgebraSheaf S ⥤ DCAG.RelativeSpec.AlgebraSheaf T :=
  Under.post (TopCat.Sheaf.pullback CommRingCat g.base) ⋙
    Under.pushout (inverseImageStructureMap g)

/-- The canonical morphism from the inverse image of a sheaf of algebras to its pullback. -/
public noncomputable def algebraPullbackMap {T S : Scheme.{u}} (g : T ⟶ S) :
    Under.post (TopCat.Sheaf.pullback CommRingCat g.base) ⋙ Under.forget _ ⟶
      algebraPullback g ⋙ Under.forget _ where
  app _ := Limits.pushout.inl _ _
  naturality _ _ _ := (Limits.pushout.inl_desc _ _ _).symm

/-- The pullback of a sheaf of algebras `A` along `g` is the pushout of `g⁻¹A` and `𝒪_T` over
`g⁻¹𝒪_S`. -/
public theorem algebraPullback_isPushout {T S : Scheme.{u}} (g : T ⟶ S)
    (A : DCAG.RelativeSpec.AlgebraSheaf S) :
    IsPushout
      ((TopCat.Sheaf.pullback CommRingCat g.base).map A.hom)
      (inverseImageStructureMap g)
      ((algebraPullbackMap g).app A)
      ((algebraPullback g).obj A).hom :=
  IsPushout.of_hasPushout _ _

/-- The morphism `g⁻¹(f_* 𝒪_X) ⟶ f'_* 𝒪_{X ×_S T}` for the base change `f'` of `f` along `g`. It is
adjoint to the morphism of structure sheaves of the projection to `X`. -/
public noncomputable def pushforwardBaseChangeMap {T S : Scheme.{u}} (g : T ⟶ S)
    (X : Over S) :
    (TopCat.Sheaf.pullback CommRingCat g.base).obj (pushforwardAlgebra X.hom).right ⟶
      (pushforwardAlgebra ((Over.pullback g).obj X).hom).right :=
  ((TopCat.Sheaf.pullbackPushforwardAdjunction CommRingCat g.base).homEquiv
    (pushforwardAlgebra X.hom).right
    (pushforwardAlgebra ((Over.pullback g).obj X).hom).right).symm
      (pushforwardAlgebraMap
        (Over.homMk (V := X) (U := Over.mk (Limits.pullback.snd X.hom g ≫ g))
          (Limits.pullback.fst X.hom g) Limits.pullback.condition)).right

end DCAG.AffineAlgebraEquivalence

end
