/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Mathlib.CategoryTheory.Shift.CommShift
public import Mathlib.CategoryTheory.Whiskering

/-!
# The transform with a kernel of a bifunctor

For a bifunctor `T : C ⥤ C ⥤ C`, a functor `P : B ⥤ C` and a functor `G : C ⥤ E`, the bifunctor
`(N, K) ↦ G (T (K, P N))`: the shape of an integral transform, for `T` a tensor product, `P` a
pullback and `G` a direct image.  A functor `L : C ⥤ D` compatible with the data on `C` and on `D`
identifies the transform with kernel `K` with the one with kernel `L K`.

## Main definitions

* `CategoryTheory.Functor.bifunctorTransform`: the bifunctor.
* `CategoryTheory.Functor.bifunctorTransformIso`: the comparison along `L`.
* `CategoryTheory.Functor.kernelTransformHom`: the comparison for a fixed kernel, natural in `N`.

## Main results

* `CategoryTheory.Functor.bifunctorTransformIso_naturality`: naturality in `N`.
-/

@[expose] public section

namespace CategoryTheory.Functor

variable {B C D E : Type*} [Category* B] [Category* C] [Category* D] [Category* E]

/-- The bifunctor `(N, K) ↦ G (T (K, P N))`. -/
def bifunctorTransform (P : B ⥤ C) (T : C ⥤ C ⥤ C) (G : C ⥤ E) : B ⥤ C ⥤ E :=
  P ⋙ T.flip ⋙ (whiskeringRight _ _ _).obj G

/-- The functor `K ↦ G (T (K, P N))`, the value of `bifunctorTransform P T G` at `N`, is the
composite of `T (-, P N)` and `G`. -/
@[simp]
lemma bifunctorTransform_obj (P : B ⥤ C) (T : C ⥤ C ⥤ C) (G : C ⥤ E) (N : B) :
    (bifunctorTransform P T G).obj N = T.flip.obj (P.obj N) ⋙ G :=
  rfl

/-- The natural transformation that a morphism `g : N ⟶ N'` induces between the functors
`K ↦ G (T (K, P N))` and `K ↦ G (T (K, P N'))` is `G (T (K, P g))` at `K`. -/
@[simp]
lemma bifunctorTransform_map_app (P : B ⥤ C) (T : C ⥤ C ⥤ C) (G : C ⥤ E) {N N' : B} (g : N ⟶ N')
    (K : C) : ((bifunctorTransform P T G).map g).app K = G.map ((T.obj K).map (P.map g)) :=
  rfl

variable {P : B ⥤ C} {T : C ⥤ C ⥤ C} {G : C ⥤ E} {P' : B ⥤ D} {T' : D ⥤ D ⥤ D} {F : D ⥤ E}
  {L : C ⥤ D} (π : G ≅ L ⋙ F) (τ : ∀ M, T.flip.obj M ⋙ L ≅ L ⋙ T'.flip.obj (L.obj M))
  (ρ : P ⋙ L ≅ P')

/-- The comparison `G (T (K, P N)) ≅ F (T' (L K, P' N))`, natural in `K`, for `G ≅ L ⋙ F`,
`L (T (K, M)) ≅ T' (L K, L M)` and `L (P N) ≅ P' N`. -/
def bifunctorTransformIso (N : B) :
    (bifunctorTransform P T G).obj N ≅ L ⋙ (bifunctorTransform P' T' F).obj N :=
  isoWhiskerLeft (T.flip.obj (P.obj N)) π ≪≫ (associator _ _ _).symm ≪≫
    isoWhiskerRight (τ (P.obj N) ≪≫ isoWhiskerLeft L (T'.flip.mapIso (ρ.app N))) F ≪≫
      associator _ _ _

/-- The comparison `G (T (K, P N)) ≅ F (T' (L K, P' N))` at `K` is the component of `π : G ≅ L ⋙ F`
at `T (K, P N)`, followed by the image under `F` of the composite
`L (T (K, P N)) ⟶ T' (L K, L (P N)) ⟶ T' (L K, P' N)` of the components of `τ` and `ρ`. -/
lemma bifunctorTransformIso_hom_app (N : B) (K : C) :
    (bifunctorTransformIso π τ ρ N).hom.app K =
      π.hom.app ((T.obj K).obj (P.obj N)) ≫ F.map ((τ (P.obj N)).hom.app K ≫
        (T'.obj (L.obj K)).map (ρ.hom.app N)) := by
  simp [bifunctorTransformIso]

/-- The diagram chase in the proof of `bifunctorTransformIso_naturality`. -/
private lemma bifunctorTransformIso_naturality_diagram {C₁ C₂ C₃ : Type*} [Category* C₁]
    [Category* C₂] [Category* C₃] (F : C₂ ⥤ C₃) (H : C₁ ⥤ C₂) {X X' : C₃} {Y Y' : C₂}
    {Z Z' W W' : C₁} {t : X ⟶ X'} {p : X ⟶ F.obj Y} {p' : X' ⟶ F.obj Y'} {y : Y ⟶ Y'}
    {a : Y ⟶ H.obj Z} {a' : Y' ⟶ H.obj Z'} {z : Z ⟶ Z'} {b : Z ⟶ W} {b' : Z' ⟶ W'} {w : W ⟶ W'}
    (h₁ : t ≫ p' = p ≫ F.map y) (h₂ : y ≫ a' = a ≫ H.map z) (h₃ : z ≫ b' = b ≫ w) :
    t ≫ p' ≫ F.map (a' ≫ H.map b') = (p ≫ F.map (a ≫ H.map b)) ≫ F.map (H.map w) := by
  rw [reassoc_of% h₁, ← F.map_comp, reassoc_of% h₂, ← H.map_comp, h₃]
  simp

/-- The comparison `bifunctorTransformIso` is natural in `N`, if `τ` is natural in `M`. -/
lemma bifunctorTransformIso_naturality
    (hτ : ∀ {M M' : C} (g : M ⟶ M') (K : C),
      L.map ((T.obj K).map g) ≫ (τ M').hom.app K =
        (τ M).hom.app K ≫ (T'.obj (L.obj K)).map (L.map g))
    {N N' : B} (g : N ⟶ N') :
    (bifunctorTransform P T G).map g ≫ (bifunctorTransformIso π τ ρ N').hom =
      (bifunctorTransformIso π τ ρ N).hom ≫
        whiskerLeft L ((bifunctorTransform P' T' F).map g) := by
  refine NatTrans.ext (funext fun K ↦ ?_)
  rw [NatTrans.comp_app, NatTrans.comp_app, bifunctorTransformIso_hom_app,
    bifunctorTransformIso_hom_app]
  exact bifunctorTransformIso_naturality_diagram F (T'.obj (L.obj K)) (π.hom.naturality _)
    (hτ (P.map g) K) (ρ.hom.naturality g)

/-! ### A fixed kernel -/

section Kernel

variable {A A' B₁ B₂ E₁ E₂ : Type*} [Category* A] [Category* A'] [Category* B₁] [Category* B₂]
  [Category* E₁] [Category* E₂] {F : A ⥤ A'} {S : A' ⥤ E₂} {L : A ⥤ B₁} {T : B₁ ⥤ B₁} {r : B₁ ⥤ A'}
  {S' : B₁ ⥤ B₂} {D : B₂ ⥤ E₂} {T' : B₂ ⥤ B₂} {S₁ : A ⥤ E₁} {p : E₁ ⥤ B₂}
  (i : F ⟶ L ⋙ T ⋙ r) (a : r ⋙ S ⟶ S' ⋙ D) (b : T ⋙ S' ⟶ S' ⋙ T') (c : L ⋙ S' ⟶ S₁ ⋙ p)

/-- For a transform `F ⟶ L ⋙ T ⋙ r` and functors `S`, `S'`, `S₁` that exchange `r` with `D`, `T`
with `T'` and `L` with `p`, the comparison `F ⋙ S ⟶ S₁ ⋙ p ⋙ T' ⋙ D` of transforms. -/
def kernelTransformHom : F ⋙ S ⟶ S₁ ⋙ p ⋙ T' ⋙ D :=
  whiskerRight i S ≫ (associator _ _ _).hom ≫ whiskerLeft L ((associator _ _ _).hom ≫
      whiskerLeft T a ≫ (associator _ _ _).inv ≫ whiskerRight b D ≫ (associator _ _ _).hom) ≫
    (associator _ _ _).inv ≫ whiskerRight c (T' ⋙ D) ≫ (associator _ _ _).hom

/-- The comparison `S (F X) ⟶ D (T' (p (S₁ X)))` of transforms at `X`: the image under `S` of
`i : F X ⟶ r (T (L X))`, followed by the components of `a`, `b` and `c`, which exchange `r` with
`D`, `T` with `T'` and `L` with `p`. -/
lemma kernelTransformHom_app (X : A) :
    (kernelTransformHom i a b c).app X = S.map (i.app X) ≫ a.app (T.obj (L.obj X)) ≫
      D.map (b.app (L.obj X)) ≫ D.map (T'.map (c.app X)) := by
  simp [kernelTransformHom]

instance instCommShiftKernelTransformHom {M : Type*} [AddMonoid M] [HasShift A M] [HasShift A' M]
    [HasShift B₁ M] [HasShift B₂ M] [HasShift E₁ M] [HasShift E₂ M] [F.CommShift M] [S.CommShift M]
    [L.CommShift M] [T.CommShift M] [r.CommShift M] [S'.CommShift M] [D.CommShift M]
    [T'.CommShift M] [S₁.CommShift M] [p.CommShift M] [NatTrans.CommShift i M]
    [NatTrans.CommShift a M] [NatTrans.CommShift b M] [NatTrans.CommShift c M] :
    NatTrans.CommShift (kernelTransformHom i a b c) M := by
  dsimp only [kernelTransformHom]
  infer_instance

end Kernel

end CategoryTheory.Functor
