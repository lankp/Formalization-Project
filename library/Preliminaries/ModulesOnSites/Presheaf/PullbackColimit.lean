/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Category/ModuleCat/Presheaf/PullbackColimit.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Presheaf.Pullback
public import Preliminaries.ModulesOnSites.Presheaf.PullbackModel
public import Preliminaries.ModulesOnSites.Presheaf.Tensor

/-!
# The pullback of presheaves of modules as a colimit

Let `F : C ⥤ D` be a functor and `R` a presheaf of commutative rings on `D`. The left adjoint of the
restriction of presheaves of modules along `F` sends `A` to the presheaf `U ↦ colim R(U) ⊗ A(V)`,
the colimit over the morphisms `U ⟶ F(V)` and the tensor products over `R(F(V))`.

## Main definitions

* `DCAG.PullbackColimit.colimitPullback`: this functor.
* `DCAG.PullbackColimit.colimitPullbackAdjunction`: the adjunction.
* `DCAG.PullbackColimit.pullbackIso`: the pullback of presheaves of modules is extension of scalars,
  followed by this functor.

## References

* [Stacks Project, Tag 01CD](https://stacks.math.columbia.edu/tag/01CD)
* [Stacks Project, Tag 008T](https://stacks.math.columbia.edu/tag/008T)
* [Stacks Project, Tag 0GMW](https://stacks.math.columbia.edu/tag/0GMW)
-/

@[expose] public section

open CategoryTheory Limits Opposite TopologicalSpace
open scoped TensorProduct ChangeOfRings

universe w u

namespace DCAG.PullbackColimit

open PresheafOfModules DCAG.PullbackModel

/-! ### Base change along a commuting triangle -/

section BaseChange

variable {A A' B : Type u} [CommRing A] [CommRing A'] [CommRing B]

/-- The morphism `r ⊗ m ↦ r ⊗ φ(m)` of base changes of a semilinear map `φ`. -/
noncomputable def baseChangeHom (αV : A →+* B) (αW : A' →+* B) {ρ : A →+* A'}
    (hα : ∀ r, αV r = αW (ρ r)) {M : ModuleCat.{u} A} {M' : ModuleCat.{u} A'}
    (φ : ↑M →ₛₗ[ρ] ↑M') :
    (ModuleCat.extendScalars αV).obj M ⟶ (ModuleCat.extendScalars αW).obj M' :=
  baseChangeMap αV αW (σ := RingHom.id B) hα φ ≫
    (ModuleCat.restrictScalarsId'App (RingHom.id B) rfl _).hom

/-- A pure tensor is a scalar multiple of one with first factor `1`. -/
lemma tmul_eq_smul (f : A →+* B) {M : ModuleCat.{u} A} (b : B) (m : M) :
    tmul f b m = b • tmul f 1 m := by
  rw [smul_tmul, mul_one]

/-- The pure tensor `1 ⊗ m` is additive in `m`. -/
lemma tmul_one_add (f : A →+* B) {M : ModuleCat.{u} A} (m m' : M) :
    tmul f 1 (m + m') = tmul f 1 m + tmul f 1 m' :=
  map_add (ModuleCat.Hom.hom ((ModuleCat.extendRestrictScalarsAdj f).unit.app M)) m m'

/-- A scalar `s` in the second factor of `1 ⊗ (s • m)` moves to the first as `f s`. -/
lemma tmul_one_smul (f : A →+* B) {M : ModuleCat.{u} A} (s : A) (m : M) :
    tmul f 1 (s • m) = tmul f (f s) m := by
  have h : tmul f 1 (s • m) = f s • tmul f 1 m :=
    map_smul (ModuleCat.Hom.hom ((ModuleCat.extendRestrictScalarsAdj f).unit.app M)) s m
  rw [h, smul_tmul, mul_one]

/-- A pure tensor `b ⊗ m` is additive in `m`. -/
lemma tmul_add (f : A →+* B) {M : ModuleCat.{u} A} (b : B) (m m' : M) :
    tmul f b (m + m') = tmul f b m + tmul f b m' := by
  rw [tmul_eq_smul f b (m + m'), tmul_eq_smul f b m, tmul_eq_smul f b m', tmul_one_add,
    smul_add]

/-- `b ⊗ (s • m) = (b * f s) ⊗ m`. -/
lemma tmul_smul_right (f : A →+* B) {M : ModuleCat.{u} A} (b : B) (s : A) (m : M) :
    tmul f b (s • m) = tmul f (b * f s) m := by
  rw [tmul_eq_smul f b (s • m), tmul_one_smul, smul_tmul]

end BaseChange

/-! ### The diagram -/

section Diagram

variable {C D : Type u} [SmallCategory C] [SmallCategory D]
  (F : C ⥤ D) (R : Dᵒᵖ ⥤ CommRingCat.{w})
  (A : PresheafOfModules.{w} ((F.op ⋙ R) ⋙ forget₂ CommRingCat RingCat))
  [hUL : UnivLE.{u, w}]

include hUL

omit hUL in
/-- The restriction map of `R` along an identity is the identity, on elements. -/
lemma map_id_hom_apply (U : Dᵒᵖ) (s : ↑(R.obj U)) : (R.map (𝟙 U)).hom s = s := by
  simp

omit hUL in
/-- The scalars of two terms of the diagram are compatible: a morphism `ψ : T ⟶ T'` of the
index category factors `R(U)` through `R(F T')`. -/
lemma scalars_comm {U : Dᵒᵖ} {T T' : CostructuredArrow F.op U} (ψ : T ⟶ T')
    (r : ↑(R.obj (F.op.obj T.left))) :
    (R.map T.hom).hom r = (R.map T'.hom).hom ((R.map (F.op.map ψ.left)).hom r) := by
  conv_lhs => rw [← CostructuredArrow.w ψ, R.map_comp]
  rfl

omit hUL in
/-- The scalars of the terms of the diagram are compatible with a restriction in `U`. -/
lemma scalars_comm_restrict {U U' : Dᵒᵖ} (g : U ⟶ U') (T : CostructuredArrow F.op U)
    (r : ↑(R.obj (F.op.obj T.left))) :
    (R.map g).hom ((R.map T.hom).hom r) = (R.map (T.hom ≫ g)).hom r := by
  simp

/-- The term `R(U) ⊗_{R(F V)} A(V)` of the colimit, at the object `T = (V, U ⟶ F V)` of the
index category. -/
noncomputable abbrev diagramObj {U : Dᵒᵖ} (T : CostructuredArrow F.op U) :
    ModuleCat.{w} ↑(R.obj U) :=
  (ModuleCat.extendScalars (R.map T.hom).hom).obj (A.obj T.left)

/-- The transition map of the colimit along a morphism of the index category: the base change
of a restriction map of `A`. -/
noncomputable def diagramMap {U : Dᵒᵖ} {T T' : CostructuredArrow F.op U} (ψ : T ⟶ T') :
    diagramObj F R A T ⟶ diagramObj F R A T' :=
  baseChangeHom (R.map T.hom).hom (R.map T'.hom).hom (scalars_comm F R ψ)
    (A.restrictₛₗ ψ.left)

omit hUL in
/-- `diagramMap ψ` sends `r ⊗ m` to `r ⊗ m|_ψ`, the restriction of `m` along `ψ.left`. -/
lemma diagramMap_tmul {U : Dᵒᵖ} {T T' : CostructuredArrow F.op U} (ψ : T ⟶ T')
    (r : ↑(R.obj U)) (m : A.obj T.left) :
    diagramMap F R A ψ (tmul (R.map T.hom).hom r m)
      = tmul (R.map T'.hom).hom r (A.restrictₛₗ ψ.left m) := rfl

/-- The diagram `(V, U ⟶ F V) ↦ R(U) ⊗_{R(F V)} A(V)` over the index category
`CostructuredArrow F.op U`, whose colimit is the value at `U` of the left adjoint of
`PresheafOfModules.pushforward₀ F R`. -/
noncomputable def diagram (U : Dᵒᵖ) :
    CostructuredArrow F.op U ⥤ ModuleCat.{w} ↑(R.obj U) where
  obj T := diagramObj F R A T
  map ψ := diagramMap F R A ψ
  map_id T := by
    refine extendScalars_hom_ext _ fun m => ?_
    change tmul (R.map T.hom).hom 1 (A.restrictₛₗ (𝟙 T.left) m)
        = tmul (R.map T.hom).hom 1 m
    rw [restrictₛₗ_id_apply]
  map_comp {T T' T''} ψ χ := by
    refine extendScalars_hom_ext _ fun m => ?_
    change tmul (R.map T''.hom).hom 1 (A.restrictₛₗ (ψ.left ≫ χ.left) m)
        = diagramMap F R A χ (diagramMap F R A ψ (tmul (R.map T.hom).hom 1 m))
    rw [diagramMap_tmul, diagramMap_tmul, restrictₛₗ_comp_apply]

/-! ### Germs -/

/-- The image of the pure tensor `r ⊗ a` in the colimit. -/
noncomputable def germ {U : Dᵒᵖ} (T : CostructuredArrow F.op U) (r : ↑(R.obj U))
    (a : A.obj T.left) : ↑(colimit (diagram F R A U)) :=
  colimit.ι (diagram F R A U) T (tmul (R.map T.hom).hom r a)

/-- Scalar multiplication of a germ multiplies its first factor:
`r • germ r' a = germ (r * r') a`. -/
lemma germ_smul {U : Dᵒᵖ} (T : CostructuredArrow F.op U) (r r' : ↑(R.obj U))
    (a : A.obj T.left) : r • germ F R A T r' a = germ F R A T (r * r') a :=
  (map_smul (ModuleCat.Hom.hom (colimit.ι (diagram F R A U) T)) r
    (tmul (R.map T.hom).hom r' a)).symm

/-- A germ is additive in its second factor. -/
lemma germ_add_right {U : Dᵒᵖ} (T : CostructuredArrow F.op U) (r : ↑(R.obj U))
    (a a' : A.obj T.left) :
    germ F R A T r (a + a') = germ F R A T r a + germ F R A T r a' :=
  (congrArg (ModuleCat.Hom.hom (colimit.ι (diagram F R A U) T))
      (tmul_add (R.map T.hom).hom r a a')).trans
    (map_add (ModuleCat.Hom.hom (colimit.ι (diagram F R A U) T)) _ _)

/-- A scalar `s` of `R(F V)` in the second factor of a germ moves to the first factor as its
image in `R(U)`. -/
lemma germ_smul_right {U : Dᵒᵖ} (T : CostructuredArrow F.op U) (r : ↑(R.obj U))
    (s : ↑(R.obj (F.op.obj T.left))) (a : A.obj T.left) :
    germ F R A T r (s • a) = germ F R A T (r * (R.map T.hom).hom s) a :=
  congrArg (ModuleCat.Hom.hom (colimit.ι (diagram F R A U) T))
    (tmul_smul_right (R.map T.hom).hom r s a)

/-- A germ may be re-indexed along any morphism of the index category. -/
lemma germ_map {U : Dᵒᵖ} {T T' : CostructuredArrow F.op U} (ψ : T ⟶ T') (r : ↑(R.obj U))
    (a : A.obj T.left) : germ F R A T r a = germ F R A T' r (A.restrictₛₗ ψ.left a) :=
  (ConcreteCategory.congr_hom (colimit.w (diagram F R A U) ψ)
    (tmul (R.map T.hom).hom r a)).symm

/-- Germs indexed by equal arrows agree. -/
lemma germ_congr {U : Dᵒᵖ} {V : Cᵒᵖ} {h h' : F.op.obj V ⟶ U} (e : h = h') (r : ↑(R.obj U))
    (a : A.obj V) :
    germ F R A (CostructuredArrow.mk h) r a = germ F R A (CostructuredArrow.mk h') r a := by
  subst e
  rfl

/-- A morphism out of the colimit is determined by its values on the germs `1 ⊗ a`. -/
lemma hom_ext {U : Dᵒᵖ} {N : ModuleCat.{w} ↑(R.obj U)}
    {x y : colimit (diagram F R A U) ⟶ N}
    (h : ∀ (T : CostructuredArrow F.op U) (a : A.obj T.left),
      x (germ F R A T 1 a) = y (germ F R A T 1 a)) : x = y := by
  refine colimit.hom_ext fun T => extendScalars_hom_ext _ fun a => ?_
  exact h T a

/-! ### The colimit as a presheaf of modules -/

/-- The cocone defining the restriction map of the colimit presheaf along `g : U ⟶ U'`. -/
noncomputable def restrictionCocone {U U' : Dᵒᵖ} (g : U ⟶ U') : Cocone (diagram F R A U) where
  pt := (ModuleCat.restrictScalars (R.map g).hom).obj (colimit (diagram F R A U'))
  ι :=
    { app T :=
        baseChangeMap (R.map T.hom).hom (R.map (T.hom ≫ g)).hom (σ := (R.map g).hom)
            (ρ := RingHom.id _) (scalars_comm_restrict F R g T) LinearMap.id ≫
          (ModuleCat.restrictScalars (R.map g).hom).map
            (colimit.ι (diagram F R A U') (CostructuredArrow.mk (T.hom ≫ g)))
      naturality {T T'} ψ := by
        refine extendScalars_hom_ext _ fun a => ?_
        change germ F R A (CostructuredArrow.mk (T'.hom ≫ g)) ((R.map g).hom 1)
              (A.restrictₛₗ ψ.left a)
            = germ F R A (CostructuredArrow.mk (T.hom ≫ g)) ((R.map g).hom 1) a
        exact (germ_map F R A
          (CostructuredArrow.homMk (f := CostructuredArrow.mk (T.hom ≫ g))
            (f' := CostructuredArrow.mk (T'.hom ≫ g)) ψ.left
            (by
              change F.op.map ψ.left ≫ T'.hom ≫ g = T.hom ≫ g
              rw [← Category.assoc, CostructuredArrow.w ψ])) _ a).symm }

/-- The restriction map of the colimit presheaf along `g : U ⟶ U'`. -/
noncomputable def restrictionMap {U U' : Dᵒᵖ} (g : U ⟶ U') :
    colimit (diagram F R A U) ⟶
      (ModuleCat.restrictScalars (R.map g).hom).obj (colimit (diagram F R A U')) :=
  colimit.desc _ (restrictionCocone F R A g)

/-- The restriction map along `g` sends the germ of `r ⊗ a` at `(V, h)` to the germ of
`g(r) ⊗ a` at `(V, h ≫ g)`. -/
lemma restrictionMap_germ {U U' : Dᵒᵖ} (g : U ⟶ U') (T : CostructuredArrow F.op U)
    (r : ↑(R.obj U)) (a : A.obj T.left) :
    restrictionMap F R A g (germ F R A T r a)
      = germ F R A (CostructuredArrow.mk (T.hom ≫ g)) ((R.map g).hom r) a :=
  ConcreteCategory.congr_hom (colimit.ι_desc (restrictionCocone F R A g) T)
    (tmul (R.map T.hom).hom r a)

/-- The value of `L₀` on an object: the presheaf of `R`-modules whose sections over `U` are the
colimit `colim_{V, U ⟶ F V} R(U) ⊗_{R(F V)} A(V)`. -/
noncomputable def obj : PresheafOfModules.{w} (R ⋙ forget₂ CommRingCat RingCat) where
  obj U := colimit (diagram F R A U)
  map g := restrictionMap F R A g
  map_id U := by
    refine hom_ext F R A fun T a => ?_
    rw [restrictionMap_germ, map_one]
    exact germ_congr F R A (Category.comp_id T.hom) 1 a
  map_comp {U U' U''} g h := by
    refine hom_ext F R A fun T a => ?_
    change restrictionMap F R A (g ≫ h) (germ F R A T 1 a)
        = restrictionMap F R A h (restrictionMap F R A g (germ F R A T 1 a))
    rw [restrictionMap_germ, restrictionMap_germ, restrictionMap_germ, map_one, map_one,
      map_one]
    exact germ_congr F R A (Category.assoc T.hom g h).symm 1 a

/-- The restriction maps of `obj` send the germ of `r ⊗ a` at `(V, h)` to the germ of
`g(r) ⊗ a` at `(V, h ≫ g)`. -/
lemma obj_map_germ {U U' : Dᵒᵖ} (g : U ⟶ U') (T : CostructuredArrow F.op U) (r : ↑(R.obj U))
    (a : A.obj T.left) :
    (obj F R A).map g (germ F R A T r a)
      = germ F R A (CostructuredArrow.mk (T.hom ≫ g)) ((R.map g).hom r) a :=
  restrictionMap_germ F R A g T r a

end Diagram

/-! ### The adjunction -/

section Adjunction

variable {C D : Type u} [SmallCategory C] [SmallCategory D]
  (F : C ⥤ D) (R : Dᵒᵖ ⥤ CommRingCat.{w})
  {A : PresheafOfModules.{w} ((F.op ⋙ R) ⋙ forget₂ CommRingCat RingCat)}
  {M : PresheafOfModules.{w} (R ⋙ forget₂ CommRingCat RingCat)}
  [hUL : UnivLE.{u, w}]

include hUL

/-- The unit of the adjunction on sections: a section of `A` over `V`, read as a section of
`L₀ A` over `F V`. -/
noncomputable def unit (A : PresheafOfModules.{w} ((F.op ⋙ R) ⋙ forget₂ CommRingCat RingCat))
    (V : Cᵒᵖ) (a : A.obj V) : ↑(colimit (diagram F R A (F.op.obj V))) :=
  germ F R A (CostructuredArrow.mk (𝟙 (F.op.obj V))) 1 a

/-- `unit` is additive. -/
lemma unit_add (V : Cᵒᵖ) (a a' : A.obj V) :
    unit F R A V (a + a') = unit F R A V a + unit F R A V a' :=
  germ_add_right F R A (CostructuredArrow.mk (𝟙 (F.op.obj V))) 1 a a'

/-- `unit` is `R(F V)`-linear. -/
lemma unit_smul (V : Cᵒᵖ) (s : ↑(R.obj (F.op.obj V))) (a : A.obj V) :
    unit F R A V (s • a) = s • unit F R A V a := by
  have h1 : unit F R A V (s • a)
      = germ F R A (CostructuredArrow.mk (𝟙 (F.op.obj V)))
        (1 * (R.map (𝟙 (F.op.obj V))).hom s) a :=
    germ_smul_right F R A (CostructuredArrow.mk (𝟙 (F.op.obj V))) 1 s a
  have h2 : (1 * (R.map (𝟙 (F.op.obj V))).hom s : ↑(R.obj (F.op.obj V))) = s * 1 := by
    rw [map_id_hom_apply, one_mul, mul_one]
  rw [h1, h2]
  exact (germ_smul F R A (CostructuredArrow.mk (𝟙 (F.op.obj V))) s 1 a).symm

/-- `unit` commutes with restriction: restricting `unit a` along `F g` is `unit` of the
restriction of `a` along `g`. -/
lemma unit_restrict {V V' : Cᵒᵖ} (g : V ⟶ V') (a : A.obj V) :
    (obj F R A).map (F.op.map g) (unit F R A V a) = unit F R A V' (A.restrictₛₗ g a) := by
  rw [unit, obj_map_germ, map_one]
  exact germ_map F R A
    (CostructuredArrow.homMk (f := CostructuredArrow.mk (𝟙 (F.op.obj V) ≫ F.op.map g))
      (f' := CostructuredArrow.mk (𝟙 (F.op.obj V'))) g
      (by
        change F.op.map g ≫ 𝟙 (F.op.obj V') = 𝟙 (F.op.obj V) ≫ F.op.map g
        rw [Category.comp_id, Category.id_comp])) 1 a

/-- The adjoint transpose of a morphism `L₀ A ⟶ M`. -/
noncomputable def toPushforward (x : obj F R A ⟶ M) :
    A ⟶ (pushforward₀OfCommRingCat F R).obj M where
  app V := ModuleCat.ofHom
    { toFun a := Hom.app x (F.op.obj V) (unit F R A V a)
      map_add' a a' := by rw [unit_add]; exact map_add _ _ _
      map_smul' s a := by rw [unit_smul]; exact map_smul _ _ _ }
  naturality {V V'} g := by
    ext a
    change Hom.app x (F.op.obj V') (unit F R A V' (A.restrictₛₗ g a))
        = M.restrictₛₗ (F.op.map g) (Hom.app x (F.op.obj V) (unit F R A V a))
    rw [← unit_restrict]
    exact naturality_apply x (F.op.map g) (unit F R A V a)

/-- The component at `V` of a morphism from `A` to the restriction of `M` along `F`, as a map `A(V)
⟶ M(F(V))`. -/
noncomputable def pushforwardApp (u : A ⟶ (pushforward₀OfCommRingCat F R).obj M) (V : Cᵒᵖ)
    (a : A.obj V) : M.obj (F.op.obj V) :=
  Hom.app u V a

omit hUL in
/-- `pushforwardApp u` commutes with restriction along `g` and `F g`. -/
lemma pushforwardApp_restrict (u : A ⟶ (pushforward₀OfCommRingCat F R).obj M) {V V' : Cᵒᵖ}
    (g : V ⟶ V') (a : A.obj V) :
    pushforwardApp F R u V' (A.restrictₛₗ g a)
      = M.restrictₛₗ (F.op.map g) (pushforwardApp F R u V a) :=
  naturality_apply u g a

/-- The leg at `T` of the cocone defining the inverse adjoint transpose: the base change of
`u` over `V = T.left`, followed by restriction to `U`. -/
noncomputable def descLeg (u : A ⟶ (pushforward₀OfCommRingCat F R).obj M) {U : Dᵒᵖ}
    (T : CostructuredArrow F.op U) : diagramObj F R A T ⟶ M.obj U :=
  ((ModuleCat.extendRestrictScalarsAdj (R.map T.hom).hom).homEquiv (A.obj T.left)
    (M.obj U)).symm (Hom.app u T.left ≫ M.map T.hom)

omit hUL in
/-- `descLeg u T` sends `1 ⊗ a` to the restriction of `u a` along `T.hom`. -/
lemma descLeg_tmul (u : A ⟶ (pushforward₀OfCommRingCat F R).obj M) {U : Dᵒᵖ}
    (T : CostructuredArrow F.op U) (a : A.obj T.left) :
    descLeg F R u T (tmul (R.map T.hom).hom 1 a)
      = M.restrictₛₗ T.hom (pushforwardApp F R u T.left a) :=
  homEquiv_symm_apply_tmul _ _ _

/-- The cocone out of which the inverse adjoint transpose is built: on the term
`R(U) ⊗_{R(F V)} A(V)` it is `r ⊗ a ↦ r • (u a)|_U`. -/
noncomputable def descCocone (u : A ⟶ (pushforward₀OfCommRingCat F R).obj M) (U : Dᵒᵖ) :
    Cocone (diagram F R A U) where
  pt := M.obj U
  ι :=
    { app T := descLeg F R u T
      naturality {T T'} ψ := by
        refine extendScalars_hom_ext _ fun a => ?_
        change descLeg F R u T' (diagramMap F R A ψ (tmul (R.map T.hom).hom 1 a))
            = descLeg F R u T (tmul (R.map T.hom).hom 1 a)
        rw [diagramMap_tmul, descLeg_tmul, descLeg_tmul, pushforwardApp_restrict,
          ← restrictₛₗ_comp_apply, CostructuredArrow.w ψ] }

/-- The inverse adjoint transpose, objectwise. -/
noncomputable def descMap (u : A ⟶ (pushforward₀OfCommRingCat F R).obj M) (U : Dᵒᵖ) :
    colimit (diagram F R A U) ⟶ M.obj U :=
  colimit.desc _ (descCocone F R u U)

/-- `descMap u U` sends the germ of `1 ⊗ a` at `T` to the restriction of `u a` along `T.hom`. -/
lemma descMap_germ (u : A ⟶ (pushforward₀OfCommRingCat F R).obj M) (U : Dᵒᵖ)
    (T : CostructuredArrow F.op U) (a : A.obj T.left) :
    descMap F R u U (germ F R A T 1 a)
      = M.restrictₛₗ T.hom (pushforwardApp F R u T.left a) :=
  (ConcreteCategory.congr_hom (colimit.ι_desc (descCocone F R u U) T)
    (tmul (R.map T.hom).hom 1 a)).trans (descLeg_tmul F R u T a)

/-- The inverse adjoint transpose of a morphism `A ⟶ pushforward₀ F R M`. -/
noncomputable def fromPushforward (u : A ⟶ (pushforward₀OfCommRingCat F R).obj M) :
    obj F R A ⟶ M where
  app U := descMap F R u U
  naturality {U U'} g := by
    refine hom_ext F R A fun T a => ?_
    change descMap F R u U' ((obj F R A).map g (germ F R A T 1 a))
        = M.restrictₛₗ g (descMap F R u U (germ F R A T 1 a))
    rw [obj_map_germ, map_one, descMap_germ, descMap_germ]
    change M.restrictₛₗ (T.hom ≫ g) (pushforwardApp F R u T.left a)
        = M.restrictₛₗ g (M.restrictₛₗ T.hom (pushforwardApp F R u T.left a))
    rw [restrictₛₗ_comp_apply]

/-- Extension of scalars and the filtered colimit are left adjoint to the pushforward of presheaves
of modules, on hom sets: the bijection of the adjunction `L₀ ⊣ pushforward₀`. -/
noncomputable def homEquiv (A : PresheafOfModules.{w} ((F.op ⋙ R) ⋙ forget₂ _ _))
    (M : PresheafOfModules.{w} (R ⋙ forget₂ CommRingCat RingCat)) :
    (obj F R A ⟶ M) ≃ (A ⟶ (pushforward₀OfCommRingCat F R).obj M) where
  toFun x := toPushforward F R x
  invFun u := fromPushforward F R u
  left_inv x := by
    refine PresheafOfModules.hom_ext fun U => hom_ext F R A fun T a => ?_
    change descMap F R (toPushforward F R x) U (germ F R A T 1 a) = Hom.app x U (germ F R A T 1 a)
    rw [descMap_germ]
    change M.restrictₛₗ T.hom (Hom.app x (F.op.obj T.left) (unit F R A T.left a))
        = Hom.app x U (germ F R A T 1 a)
    rw [show M.restrictₛₗ T.hom (Hom.app x (F.op.obj T.left) (unit F R A T.left a))
          = Hom.app x U ((obj F R A).map T.hom (unit F R A T.left a)) from
        (naturality_apply x T.hom (unit F R A T.left a)).symm,
      unit, obj_map_germ, map_one]
    exact congrArg (Hom.app x U) (germ_congr F R A (Category.id_comp T.hom) 1 a)
  right_inv u := by
    refine PresheafOfModules.hom_ext fun V => ?_
    ext a
    change descMap F R u (F.op.obj V) (germ F R A (CostructuredArrow.mk (𝟙 (F.op.obj V))) 1 a)
        = pushforwardApp F R u V a
    rw [descMap_germ]
    change M.restrictₛₗ (𝟙 (F.op.obj V)) (pushforwardApp F R u V a)
        = pushforwardApp F R u V a
    rw [restrictₛₗ_id_apply]

/-- `homEquiv` is natural in the target module `M`. -/
lemma homEquiv_naturality (A : PresheafOfModules.{w} ((F.op ⋙ R) ⋙ forget₂ _ _))
    (M M' : PresheafOfModules.{w} (R ⋙ forget₂ CommRingCat RingCat)) (g : M ⟶ M')
    (x : obj F R A ⟶ M) :
    homEquiv F R A M' (x ≫ g) = homEquiv F R A M x ≫ (pushforward₀OfCommRingCat F R).map g := by
  refine PresheafOfModules.hom_ext fun V => ?_
  rfl

/-- `L₀`: the left adjoint of `PresheafOfModules.pushforward₀ F R`, as the objectwise filtered
colimit `U ↦ colim_{V, U ⟶ F V} R(U) ⊗_{R(F V)} A(V)`. -/
noncomputable def colimitPullback :
    PresheafOfModules.{w} ((F.op ⋙ R) ⋙ forget₂ CommRingCat RingCat) ⥤
      PresheafOfModules.{w} (R ⋙ forget₂ CommRingCat RingCat) :=
  Adjunction.leftAdjointOfEquiv (G := pushforward₀OfCommRingCat F R) (homEquiv F R)
    (homEquiv_naturality F R)

/-- The functor `colimitPullback F R` is left adjoint to the restriction along `F`. -/
noncomputable def colimitPullbackAdjunction :
    colimitPullback F R ⊣ pushforward₀OfCommRingCat F R :=
  Adjunction.adjunctionOfEquivLeft (G := pushforward₀OfCommRingCat F R) (homEquiv F R)
    (homEquiv_naturality F R)

/-- `colimitPullback F R` is a left adjoint. -/
instance : (colimitPullback F R).IsLeftAdjoint :=
  (colimitPullbackAdjunction F R).isLeftAdjoint

/-- `PresheafOfModules.pushforward₀ F R` is a right adjoint, with left adjoint
`colimitPullback F R`. -/
instance isRightAdjoint_pushforward₀ :
    (pushforward₀OfCommRingCat F R :
      PresheafOfModules.{w} (R ⋙ forget₂ CommRingCat RingCat) ⥤
        PresheafOfModules.{w} ((F.op ⋙ R) ⋙ forget₂ CommRingCat RingCat)).IsRightAdjoint :=
  (colimitPullbackAdjunction F R).isRightAdjoint

end Adjunction

/-! ### The concrete model for `PresheafOfModules.pullback` -/

section Pullback

variable {C D : Type u} [SmallCategory C] [SmallCategory D]
  {F : C ⥤ D} {S : Cᵒᵖ ⥤ CommRingCat.{w}} {R : Dᵒᵖ ⥤ CommRingCat.{w}}
  (α : S ⟶ F.op ⋙ R) [hUL : UnivLE.{u, w}]

include hUL

/-- `α`, read as a morphism of presheaves of not necessarily commutative rings: the shape
`PresheafOfModules.pushforward` and `PresheafOfModules.pullback` expect. -/
abbrev toRingCatPullback : (S ⋙ forget₂ CommRingCat RingCat) ⟶
    F.op ⋙ (R ⋙ forget₂ CommRingCat RingCat) :=
  toRingCat α

/-- Extension of scalars followed by the objectwise colimit is left adjoint to the pushforward: the
concrete model for `PresheafOfModules.pullback`. -/
noncomputable def modelAdjunction :
    extendScalars α ⋙ colimitPullback F R ⊣ PresheafOfModules.pushforward.{w}
      (toRingCatPullback α) :=
  (extendScalarsAdjunction α).comp (colimitPullbackAdjunction F R)

/-- The pushforward of presheaves of modules along `α` is a right adjoint. -/
instance isRightAdjoint_pushforward :
    (PresheafOfModules.pushforward.{w} (toRingCatPullback α)).IsRightAdjoint :=
  (modelAdjunction α).isRightAdjoint

/-- The pullback of presheaves of modules is extension of scalars, followed by `colimitPullback F
R`. -/
noncomputable def pullbackIso :
    PresheafOfModules.pullback.{w} (toRingCatPullback α) ≅
      extendScalars α ⋙ colimitPullback F R :=
  Adjunction.leftAdjointUniq
    (PresheafOfModules.pullbackPushforwardAdjunction.{w} (toRingCatPullback α))
    (modelAdjunction α)

end Pullback

/-! ### The case of a continuous map of topological spaces -/

section Topology

variable {X Y : TopCat.{u}} (f : X ⟶ Y)

end Topology

end DCAG.PullbackColimit
