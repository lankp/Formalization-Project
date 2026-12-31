/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/Modules/CartesianLocalOnCover.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Mathlib.RingTheory.TensorProduct.Pi
public import Mathlib.CategoryTheory.Sites.IsSheafFor
public import Mathlib.RingTheory.RingHom.Flat
public import Preliminaries.CommutativeAlgebra.Category.Ring.PushoutTensorComparison
public import Preliminaries.CommutativeAlgebra.Descent.PushoutBaseChange
public import Preliminaries.ModulesOnSites.Presheaf.CartesianRestriction

/-!
# Cartesian presheaves of modules: locality on a finite flat cover

Let `R` be a presheaf of commutative rings on a category with pullbacks and `M` a presheaf of
`R`-modules. Then `M` is cartesian over `f : U ⟶ V` if `R(U) ⊗ M(V) ⟶ M(U)` is an isomorphism. This
can be checked on a finite cover of `V` if `R(V) ⟶ R(U)` is flat.

## Main definitions

* `DCAG.PresheafOfModules.restrictionBaseChangeOfSquare`: the map `R(U) ⊗ M(W) ⟶ M(T)` of a
  commutative square.

## Main results

* `DCAG.PresheafOfModules.bijective_restrictionBaseChangeOfSquare`: this map is bijective if the
  square of rings is a pushout and `M` is cartesian over `T ⟶ W`.
* `DCAG.PresheafOfModules.isIso_restrictionBaseChange_of_cover`: being cartesian over `f` is local
  on a finite cover of the target.

## References

* [Stacks Project, Tag 03DX](https://stacks.math.columbia.edu/tag/03DX)
* [Stacks Project, Tag 0H04](https://stacks.math.columbia.edu/tag/0H04)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits TensorProduct

universe u v r m w

namespace DCAG.PresheafOfModules

variable {C : Type u} [Category.{v} C] {R : Cᵒᵖ ⥤ CommRingCat.{r}}
    (M : PresheafOfModules.{max m r} (R ⋙ forget₂ CommRingCat RingCat))

/-- The sections `M(X)` as a module over a ring `R₀`, along `R₀ ⟶ R(X)`. -/
noncomputable abbrev moduleOfRingHom {R₀ : CommRingCat.{r}} {X : C}
    (φ : R₀ ⟶ R.obj (.op X)) : Module R₀ (M.obj (.op X)) :=
  Module.compHom _ φ.hom

/-- The ring of sections `R(X)` as an algebra over `R₀`, along `R₀ ⟶ R(X)`. -/
noncomputable abbrev algebraOfRingHom {R₀ : CommRingCat.{r}} {X : C}
    (φ : R₀ ⟶ R.obj (.op X)) : Algebra R₀ (R.obj (.op X)) :=
  φ.hom.toAlgebra

/-- For a commutative square with `U` and `W` over `V` and `T` over both, the `R(V)`-linear map
`R(U) ⊗ M(W) ⟶ M(T)` that sends `b ⊗ₜ x` to `b • x|_T`. -/
noncomputable def restrictionBaseChangeOfSquare
    {V U W T : C} (f : U ⟶ V) (gw : W ⟶ V) (qt : T ⟶ U) (pt : T ⟶ W)
    (hcomm : R.map f.op ≫ R.map qt.op = R.map gw.op ≫ R.map pt.op) :
    letI := algebraOfRingHom (R := R) (R.map f.op)
    letI := moduleOfRingHom M (R.map gw.op)
    letI := moduleOfRingHom M (R.map f.op ≫ R.map qt.op)
    (R.obj (.op U)) ⊗[R.obj (.op V)] (M.obj (.op W)) →ₗ[R.obj (.op V)] M.obj (.op T) := by
  letI := algebraOfRingHom (R := R) (R.map f.op)
  letI := moduleOfRingHom M (R.map gw.op)
  letI := moduleOfRingHom M (R.map f.op ≫ R.map qt.op)
  refine TensorProduct.lift (LinearMap.mk₂ (R.obj (.op V))
    (fun (b : R.obj (.op U)) (x : M.obj (.op W)) ↦
      ((R.map qt.op).hom b • M.map pt.op x : M.obj (.op T)))
    (fun b b' x ↦ (congrArg (· • M.map pt.op x) (map_add _ b b')).trans (add_smul _ _ _))
    (fun c b x ↦ (congrArg (· • M.map pt.op x) (map_mul _ _ b)).trans (mul_smul _ _ _))
    (fun b x y ↦ (congrArg ((R.map qt.op).hom b • ·) (map_add (M.map pt.op).hom x y)).trans
      (smul_add _ _ _)) fun c b x ↦ ?_)
  change (R.map qt.op).hom b • (M.map pt.op ((R.map gw.op).hom c • x) : M.obj (.op T)) =
    (R.map f.op ≫ R.map qt.op).hom c • ((R.map qt.op).hom b • (M.map pt.op x : M.obj (.op T)))
  rw [M.map_smul, smul_smul, smul_smul, hcomm, mul_comm]
  exact congrArg (· • M.map pt.op x) (congrArg (· * _) (CommRingCat.comp_apply _ _ c).symm)

/-- `DCAG.PresheafOfModules.restrictionBaseChangeOfSquare` on a pure tensor. -/
@[simp] theorem restrictionBaseChangeOfSquare_tmul
    {V U W T : C} (f : U ⟶ V) (gw : W ⟶ V) (qt : T ⟶ U) (pt : T ⟶ W)
    (hcomm : R.map f.op ≫ R.map qt.op = R.map gw.op ≫ R.map pt.op)
    (b : R.obj (.op U)) (x : M.obj (.op W)) :
    letI := algebraOfRingHom (R := R) (R.map f.op)
    letI := moduleOfRingHom M (R.map gw.op)
    letI := moduleOfRingHom M (R.map f.op ≫ R.map qt.op)
    restrictionBaseChangeOfSquare M f gw qt pt hcomm (b ⊗ₜ x) =
      (R.map qt.op).hom b • (M.map pt.op x : M.obj (.op T)) := rfl

/-- The map `restrictionBaseChangeOfSquare` is bijective if the square of rings is a pushout and `M`
is cartesian over `T ⟶ W`. -/
theorem bijective_restrictionBaseChangeOfSquare
    {V U W T : C} (f : U ⟶ V) (gw : W ⟶ V) (qt : T ⟶ U) (pt : T ⟶ W)
    (hcomm : R.map f.op ≫ R.map qt.op = R.map gw.op ≫ R.map pt.op)
    (hpo : IsPushout (R.map f.op) (R.map gw.op) (R.map qt.op) (R.map pt.op))
    (hiso : IsIso (restrictionBaseChange M pt.op)) :
    letI := algebraOfRingHom (R := R) (R.map f.op)
    letI := moduleOfRingHom M (R.map gw.op)
    letI := moduleOfRingHom M (R.map f.op ≫ R.map qt.op)
    Function.Bijective (restrictionBaseChangeOfSquare M f gw qt pt hcomm) := by
  let algB := algebraOfRingHom (R := R) (R.map f.op)
  let algA := algebraOfRingHom (R := R) (R.map gw.op)
  let algD := algebraOfRingHom (R := R) (R.map f.op ≫ R.map qt.op)
  let algAD : Algebra (R.obj (.op W)) (R.obj (.op T)) := (R.map pt.op).hom.toAlgebra
  let algBD : Algebra (R.obj (.op U)) (R.obj (.op T)) := (R.map qt.op).hom.toAlgebra
  let modW := moduleOfRingHom M (R.map gw.op)
  let modT := moduleOfRingHom M (R.map f.op ≫ R.map qt.op)
  let : IsScalarTower (R.obj (.op V)) (R.obj (.op W)) (R.obj (.op T)) :=
    IsScalarTower.of_algebraMap_eq (ConcreteCategory.congr_hom hcomm)
  let : IsScalarTower (R.obj (.op V)) (R.obj (.op U)) (R.obj (.op T)) :=
    IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  let : IsScalarTower (R.obj (.op V)) (R.obj (.op W)) (M.obj (.op W)) :=
    ⟨fun x y z => mul_smul _ _ _⟩
  let : IsScalarTower (R.obj (.op V)) (R.obj (.op T)) (M.obj (.op T)) :=
    ⟨fun x y z => mul_smul _ _ _⟩
  let e : (R.obj (.op W)) ⊗[R.obj (.op V)] (R.obj (.op U)) ≃ₗ[R.obj (.op V)] R.obj (.op T) :=
    (TensorProduct.comm _ _ _).trans
      (CommRingCat.pushoutTensorLinearEquiv _ _ _ _ (R.map f.op) (R.map gw.op) (R.map qt.op)
        (R.map pt.op) hpo)
  have he (a : R.obj (.op W)) (b : R.obj (.op U)) :
      e (a ⊗ₜ b) = algebraMap (R.obj (.op W)) (R.obj (.op T)) a *
        algebraMap (R.obj (.op U)) (R.obj (.op T)) b :=
    (CommRingCat.pushoutTensorLinearEquiv_tmul ..).trans (mul_comm _ _)
  refine Module.Descent.bijective_pushout_comparison e he (restrictionBaseChange M pt.op).hom
    (ConcreteCategory.bijective_of_isIso (restrictionBaseChange M pt.op))
    (restrictionBaseChangeOfSquare M f gw qt pt hcomm) fun b x ↦ ?_
  exact congrArg ((R.map qt.op).hom b • ·) (restrictionBaseChange_one_tmul M pt.op x).symm

/-- The restriction `M(V) ⟶ M(X)` as an `R(V)`-linear map. -/
noncomputable def restrictionLinear {V X : C} (a : X ⟶ V) :
    letI := moduleOfRingHom M (R.map a.op)
    M.obj (.op V) →ₗ[R.obj (.op V)] M.obj (.op X) :=
  let := moduleOfRingHom M (R.map a.op)
  { toFun := fun x => M.map a.op x
    map_add' := fun x y => map_add (M.map a.op).hom x y
    map_smul' := fun c x => M.map_smul a.op c x }

/-- `DCAG.PresheafOfModules.restrictionLinear` acts by restriction of sections. -/
@[simp] theorem restrictionLinear_apply {V X : C} (a : X ⟶ V) (x : M.obj (.op V)) :
    letI := moduleOfRingHom M (R.map a.op)
    restrictionLinear M a x = M.map a.op x := rfl

/-- The restriction `M(Y) ⟶ M(X)` as an `R(V)`-linear map, for compatible ring maps from `R(V)` to
`R(X)` and `R(Y)`. -/
noncomputable def restrictionLinearOf {V X Y : C} (φX : R.obj (.op V) ⟶ R.obj (.op X))
    (φY : R.obj (.op V) ⟶ R.obj (.op Y)) (a : X ⟶ Y) (hφ : φX = φY ≫ R.map a.op) :
    letI := moduleOfRingHom M φX
    letI := moduleOfRingHom M φY
    M.obj (.op Y) →ₗ[R.obj (.op V)] M.obj (.op X) :=
  let := moduleOfRingHom M φX
  let := moduleOfRingHom M φY
  { toFun := fun x => M.map a.op x
    map_add' := fun x y => map_add (M.map a.op).hom x y
    map_smul' := fun c x => by
      change M.map a.op (φY.hom c • x) = φX.hom c • M.map a.op x
      rw [M.map_smul]
      congr 1
      change (φY ≫ R.map a.op).hom c = φX.hom c
      rw [hφ] }

/-- `DCAG.PresheafOfModules.restrictionLinearOf` acts by restriction of sections. -/
@[simp] theorem restrictionLinearOf_apply {V X Y : C}
    (φX : R.obj (.op V) ⟶ R.obj (.op X))
    (φY : R.obj (.op V) ⟶ R.obj (.op Y)) (a : X ⟶ Y) (hφ : φX = φY ≫ R.map a.op)
    (x : M.obj (.op Y)) :
    letI := moduleOfRingHom M φX
    letI := moduleOfRingHom M φY
    restrictionLinearOf M φX φY a hφ x = M.map a.op x := rfl

variable {M} in
/-- Restriction along two compositions that agree. -/
private theorem map_map_eq {X Y Y' Z : C} {a : X ⟶ Y} {b : Y ⟶ Z} {a' : X ⟶ Y'} {b' : Y' ⟶ Z}
    (h : a ≫ b = a' ≫ b') (x : M.obj (.op Z)) :
    (M.map a.op (M.map b.op x) : M.obj (.op X)) = M.map a'.op (M.map b'.op x) := by
  rw [← M.map_comp_apply, ← M.map_comp_apply, ← op_comp, ← op_comp, h]

/-- Restriction is semilinear, with the scalars written in the presheaf of commutative rings. -/
private theorem map_smul_eq {X Y : C} (a : X ⟶ Y) (b : R.obj (.op Y)) (x : M.obj (.op Y)) :
    (M.map a.op (b • x) : M.obj (.op X)) =
      (R.map a.op).hom b • (M.map a.op x : M.obj (.op X)) :=
  M.map_smul a.op b x

/-- The map `restrictionBaseChangeOfSquare` commutes with restriction, on a pure tensor. -/
private theorem map_smul_map_eq {X Y A B Z : C} {a : X ⟶ Y} {q : Y ⟶ A} {q' : X ⟶ A}
    (hq : a ≫ q = q') {p : Y ⟶ B} {p' : X ⟶ Z} {w : Z ⟶ B} (hp : a ≫ p = p' ≫ w)
    (b : R.obj (.op A)) (x : M.obj (.op B)) :
    (R.map q'.op).hom b • (M.map p'.op (M.map w.op x) : M.obj (.op X)) =
      M.map a.op ((R.map q.op).hom b • (M.map p.op x : M.obj (.op Y))) := by
  have h : (R.map q'.op).hom b = (R.map a.op).hom ((R.map q.op).hom b) := by
    rw [← hq, op_comp, R.map_comp, CommRingCat.comp_apply]
  exact (congrArg₂ (fun (r : R.obj (.op X)) (y : M.obj (.op X)) ↦ r • y) h
    (map_map_eq hp x).symm).trans (map_smul_eq M a _ _).symm

/-- The restriction of rings along a composition. -/
private theorem map_op_eq_comp {X Y Z : C} {a : X ⟶ Y} {b : Y ⟶ Z} {c : X ⟶ Z} (h : a ≫ b = c) :
    R.map c.op = R.map b.op ≫ R.map a.op := by
  rw [← h, op_comp, R.map_comp]

/-- A morphism of rings followed by the restriction along a composition. -/
private theorem comp_map_op_eq_comp {X Y Z : C} {a : X ⟶ Y} {b : Y ⟶ Z} {c : X ⟶ Z}
    (h : a ≫ b = c) {A : CommRingCat} (φ : A ⟶ R.obj (.op Z)) :
    φ ≫ R.map c.op = (φ ≫ R.map b.op) ≫ R.map a.op := by
  rw [map_op_eq_comp h, Category.assoc]

/-- The comparison `restrictionBaseChange M f.op` as an `R(V)`-linear map. -/
private noncomputable def restrictionBaseChangeLinear {U V : C} (f : U ⟶ V) :
    letI := algebraOfRingHom (R := R) (R.map f.op)
    letI := moduleOfRingHom M (R.map f.op)
    R.obj (.op U) ⊗[R.obj (.op V)] M.obj (.op V) →ₗ[R.obj (.op V)] M.obj (.op U) :=
  letI := algebraOfRingHom (R := R) (R.map f.op)
  letI := moduleOfRingHom M (R.map f.op)
  haveI : IsScalarTower (R.obj (.op V)) (R.obj (.op U)) (M.obj (.op U)) :=
    ⟨fun _ _ _ ↦ mul_smul _ _ _⟩
  { toFun := fun z ↦ restrictionBaseChange M f.op z
    map_add' := fun z z' ↦ map_add (restrictionBaseChange M f.op).hom z z'
    map_smul' := fun c z ↦ by
      have h := (restrictionBaseChange M f.op).hom.map_smul
        (algebraMap (R.obj (.op V)) (R.obj (.op U)) c) z
      rwa [algebraMap_smul] at h }

variable {M} in
/-- Two sections agree if their restrictions to a family that satisfies the sheaf axiom agree. -/
private theorem eq_of_forall_map_eq {I : Type w} {Y : C} {X : I → C} {a : ∀ i, X i ⟶ Y}
    (h : Presieve.IsSheafFor (M.presheaf ⋙ forget AddCommGrpCat) (Presieve.ofArrows X a))
    {x y : M.obj (.op Y)} (hxy : ∀ i, M.map (a i).op x = M.map (a i).op y) : x = y :=
  h.isSeparatedFor.ext fun _ _ ⟨i⟩ ↦ hxy i

/-- The descent of `IsIso (restrictionBaseChange M f.op)` along a finite family `g i : W i ⟶ V`,
with squares over `f` on the `W i` and on objects `W' c` over `W c.1` and `W c.2`. -/
private theorem isIso_restrictionBaseChange_of_squares {U V : C} {f : U ⟶ V} {I : Type w} [Finite I]
    {W T : I → C} {g : ∀ i, W i ⟶ V} {q : ∀ i, T i ⟶ U} {p : ∀ i, T i ⟶ W i}
    {W' T' : I × I → C} {g' : ∀ c, W' c ⟶ V} {q' : ∀ c, T' c ⟶ U} {p' : ∀ c, T' c ⟶ W' c}
    {w₁ : ∀ c, W' c ⟶ W c.1} {w₂ : ∀ c, W' c ⟶ W c.2} {t₁ : ∀ c, T' c ⟶ T c.1}
    {t₂ : ∀ c, T' c ⟶ T c.2} (hw₁ : ∀ c, w₁ c ≫ g c.1 = g' c) (hw₂ : ∀ c, w₂ c ≫ g c.2 = g' c)
    (ht₁ : ∀ c, t₁ c ≫ q c.1 = q' c) (ht₂ : ∀ c, t₂ c ≫ q c.2 = q' c)
    (hp₁ : ∀ c, t₁ c ≫ p c.1 = p' c ≫ w₁ c) (hp₂ : ∀ c, t₂ c ≫ p c.2 = p' c ≫ w₂ c)
    (hw : ∀ i, q i ≫ f = p i ≫ g i) (hflat : (R.map f.op).hom.Flat)
    (hV : ∀ x y : M.obj (.op V), (∀ i, M.map (g i).op x = M.map (g i).op y) → x = y)
    (hU : ∀ x y : M.obj (.op U), (∀ i, M.map (q i).op x = M.map (q i).op y) → x = y)
    (hglue : ∀ m : ∀ i, M.obj (.op (W i)),
      (∀ c, (M.map (w₁ c).op (m c.1) : M.obj (.op (W' c))) = M.map (w₂ c).op (m c.2)) →
        ∃ t : M.obj (.op V), ∀ i, M.map (g i).op t = m i)
    (hpo : ∀ i, IsPushout (R.map f.op) (R.map (g i).op) (R.map (q i).op) (R.map (p i).op))
    (hpo' : ∀ c, IsPushout (R.map f.op) (R.map (g' c).op) (R.map (q' c).op) (R.map (p' c).op))
    (hcart : ∀ i, IsIso (restrictionBaseChange M (p i).op))
    (hcart' : ∀ c, IsIso (restrictionBaseChange M (p' c).op)) :
    IsIso (restrictionBaseChange M f.op) := by
  let := algebraOfRingHom (R := R) (R.map f.op)
  have : Module.Flat (R.obj (.op V)) (R.obj (.op U)) := hflat
  let (i : I) := moduleOfRingHom M (R.map (g i).op)
  let (c : I × I) := moduleOfRingHom M (R.map (g' c).op)
  let (i : I) := moduleOfRingHom M (R.map f.op ≫ R.map (q i).op)
  let (c : I × I) := moduleOfRingHom M (R.map f.op ≫ R.map (q' c).op)
  let := moduleOfRingHom M (R.map f.op)
  let δ₁ (c : I × I) := restrictionLinearOf M _ _ (w₁ c) (map_op_eq_comp (R := R) (hw₁ c))
  let δ₂ (c : I × I) := restrictionLinearOf M _ _ (w₂ c) (map_op_eq_comp (R := R) (hw₂ c))
  refine (ConcreteCategory.isIso_iff_bijective _).2 (Module.Descent.bijective_of_flat_descent
    (LinearMap.pi fun i ↦ restrictionLinear M (g i)) (fun x y h ↦ hV x y (congrFun h)) δ₁ δ₂
    (LinearMap.pi fun c ↦ δ₁ c ∘ₗ LinearMap.proj c.1 - δ₂ c ∘ₗ LinearMap.proj c.2)
    (fun _ _ ↦ rfl) (fun m ↦ ⟨fun h ↦ ?_, ?_⟩)
    (LinearMap.pi fun i ↦ restrictionLinearOf M _ (R.map f.op) (q i) rfl)
    (fun x y h ↦ hU x y (congrFun h))
    (fun c ↦ restrictionLinearOf M _ _ (t₁ c) (comp_map_op_eq_comp (ht₁ c) (R.map f.op)))
    (fun c ↦ restrictionLinearOf M _ _ (t₂ c) (comp_map_op_eq_comp (ht₂ c) (R.map f.op)))
    (fun t c ↦ map_map_eq ((ht₁ c).trans (ht₂ c).symm) t)
    (fun i ↦ LinearEquiv.ofBijective _
      (bijective_restrictionBaseChangeOfSquare M f _ _ _ (hpo i).w (hpo i) (hcart i)))
    (fun c ↦ LinearEquiv.ofBijective _
      (bijective_restrictionBaseChangeOfSquare M f _ _ _ (hpo' c).w (hpo' c) (hcart' c)))
    (fun c ↦ map_smul_map_eq M (ht₁ c) (hp₁ c)) (fun c ↦ map_smul_map_eq M (ht₂ c) (hp₂ c))
    (restrictionBaseChangeLinear M f) fun b n i ↦ ?_)
  · exact (hglue m fun c ↦ sub_eq_zero.mp (congrFun h c)).imp fun _ ↦ funext
  · exact fun ⟨t, ht⟩ ↦ ht ▸ funext fun c ↦
      sub_eq_zero.mpr (map_map_eq ((hw₁ c).trans (hw₂ c).symm) t)
  · exact (congrArg (M.map (q i).op) (restrictionBaseChange_tmul M f.op b n)).trans
      ((map_smul_eq M (q i) b _).trans
        (congrArg ((R.map (q i).op).hom b • ·) (map_map_eq (hw i) n)))

/-- Let `R(V) ⟶ R(U)` be flat along `f : U ⟶ V`, and let `W i ⟶ V` be a finite family such that `M`
satisfies the sheaf axiom for it and for its base change to `U`. If the base changes along `f` of
the `W i` and of their fibre products are pushouts of rings and `M` is cartesian over their
projections to the `W i` and the fibre products, then `M` is cartesian over `f`. -/
theorem isIso_restrictionBaseChange_of_cover
    [HasPullbacks C] {U V : C} (f : U ⟶ V)
    {I : Type w} [Finite I]
    (W : I → C) (g : ∀ i, W i ⟶ V)
    (hflat : (R.map f.op).hom.Flat)
    (hsfV : Presieve.IsSheafFor (M.presheaf ⋙ forget AddCommGrpCat) (Presieve.ofArrows W g))
    (hsfU : Presieve.IsSheafFor (M.presheaf ⋙ forget AddCommGrpCat)
      (Presieve.ofArrows (fun i => pullback f (g i)) (fun i => pullback.fst f (g i))))
    (hpo : ∀ i, IsPushout (R.map f.op) (R.map (g i).op)
      (R.map (pullback.fst f (g i)).op) (R.map (pullback.snd f (g i)).op))
    (hpo' : ∀ c : I × I,
      IsPushout (R.map f.op) (R.map (pullback.fst (g c.1) (g c.2) ≫ g c.1).op)
        (R.map (pullback.fst f (pullback.fst (g c.1) (g c.2) ≫ g c.1)).op)
        (R.map (pullback.snd f (pullback.fst (g c.1) (g c.2) ≫ g c.1)).op))
    (hcart : ∀ i, IsIso (restrictionBaseChange M (pullback.snd f (g i)).op))
    (hcart' : ∀ c : I × I, IsIso (restrictionBaseChange M
      (pullback.snd f (pullback.fst (g c.1) (g c.2) ≫ g c.1)).op)) :
    IsIso (restrictionBaseChange M f.op) := by
  have hV := (Presieve.isSheafFor_arrows_iff_pullbacks _ _).mp hsfV
  have hw (c : I × I) : pullback.snd (g c.1) (g c.2) ≫ g c.2 =
      pullback.fst (g c.1) (g c.2) ≫ g c.1 := pullback.condition.symm
  refine isIso_restrictionBaseChange_of_squares M (q := fun i ↦ pullback.fst f (g i))
    (p := fun i ↦ pullback.snd f (g i)) (w₁ := fun c ↦ pullback.fst (g c.1) (g c.2))
    (w₂ := fun c ↦ pullback.snd (g c.1) (g c.2))
    (t₁ := fun c ↦ pullback.lift (pullback.fst f _)
      (pullback.snd f _ ≫ pullback.fst (g c.1) (g c.2))
        (pullback.condition.trans (Category.assoc _ _ _).symm))
    (t₂ := fun c ↦ pullback.lift (pullback.fst f _)
      (pullback.snd f _ ≫ pullback.snd (g c.1) (g c.2))
        (pullback.condition.trans
          ((congrArg (_ ≫ ·) (hw c).symm).trans (Category.assoc _ _ _).symm)))
    (fun _ ↦ rfl) hw (fun _ ↦ pullback.lift_fst _ _ _) (fun _ ↦ pullback.lift_fst _ _ _)
    (fun _ ↦ pullback.lift_snd _ _ _) (fun _ ↦ pullback.lift_snd _ _ _)
    (fun _ ↦ pullback.condition) hflat (fun _ _ ↦ eq_of_forall_map_eq hsfV)
    (fun _ _ ↦ eq_of_forall_map_eq hsfU) (fun m hm ↦ ?_) hpo hpo' hcart hcart'
  obtain ⟨t, ht, -⟩ := hV m fun i j ↦ hm (i, j)
  exact ⟨t, ht⟩

end DCAG.PresheafOfModules

end
