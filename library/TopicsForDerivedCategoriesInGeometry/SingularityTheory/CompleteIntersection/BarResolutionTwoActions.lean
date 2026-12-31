/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import TopicsForDerivedCategoriesInGeometry.SingularityTheory.CompleteIntersection.ConormalTriangleCharacterization
public import TopicsForDerivedCategoriesInGeometry.SingularityTheory.CompleteIntersection.DiagonalBaseChangeSwap
public import TopicsForDerivedCategoriesInGeometry.SingularityTheory.CompleteIntersection.ExtensionBarHomotopy

/-!
# The two-sided bar resolution and the derived tensor product with its two actions

Let `k` be a commutative ring and `A → R` a surjection of commutative `k`-algebras, given as an
extension `P : Algebra.Extension k R`, with `A = P.Ring` and `R` free over `k`, for example `k` a
field.  Let `K` be the two-sided bar resolution of `A`.  Tensored over its right `A`-action with `R`
it is a resolution `K'` of `R` by free left `A`-modules with a compatible right action of `R`, and
`K'` tensored over its left `A`-action with `R` is the complex `L` of `R ⊗[k] R`-modules computing
$\mathcal T_{R/A}$.  So `L` realizes $R \otimes^{\mathbf L}_A R$ in `D(R ⊗[k] R)`, with both actions
of `R` ([Lan26l, Remark 4.3]).

## Main definitions

* `DCAG.CompleteIntersection.derivedExtendExtensionModuleIso`: the derived base change of
  the `A ⊗[k] R`-module `R` along `A ⊗[k] R → R ⊗[k] R` is `L`.

## Main results

* `DCAG.CompleteIntersection.exists_barComplex_twoActions`: the statement above.

## References

* [Lan26l] P. Lank, *Local complete intersections are derived invariant*, Remark 4.3.
* [Wei94] C. A. Weibel, *An introduction to homological algebra*, §8.6.12.
-/

@[expose] public section

open CategoryTheory TensorPower

open scoped TensorProduct

universe u

noncomputable section

namespace DCAG.CompleteIntersection

open ModuleCat CochainComplex.DerivedExtensionScalars RingTheory.TorIndependence

-- the standard model of the derived category, above AxiomMath's global instances
attribute [local instance 10000] HasDerivedCategory.standard

variable {k R : Type u} [CommRing k] [CommRing R] [Algebra k R] (P : Algebra.Extension.{u} k R)

set_option quotPrecheck false in
/-- The second inclusion `A → A ⊗[k] A`. -/
local notation "ι₂" =>
  (Algebra.TensorProduct.includeRight (R := k) (A := P.Ring) (B := P.Ring)).toRingHom

set_option quotPrecheck false in
/-- The first inclusion `A → A ⊗[k] R`. -/
local notation "j₁" => (Algebra.TensorProduct.includeLeftRingHom : P.Ring →+* P.Ring ⊗[k] R)

set_option quotPrecheck false in
/-- The second inclusion `R → A ⊗[k] R`. -/
local notation "j₂" =>
  (Algebra.TensorProduct.includeRight (R := k) (A := P.Ring) (B := R)).toRingHom

set_option quotPrecheck false in
/-- The first inclusion `R → R ⊗[k] R`. -/
local notation "i₁" => (Algebra.TensorProduct.includeLeftRingHom : R →+* R ⊗[k] R)

set_option quotPrecheck false in
/-- The second inclusion `R → R ⊗[k] R`. -/
local notation "i₂" => (Algebra.TensorProduct.includeRight (R := k) (A := R) (B := R)).toRingHom

/-! ### The derived tensor product with its two actions -/

variable [Module.Projective k P.Ring]

/-- The derived base change along `A ⊗[k] R → R ⊗[k] R` of the `A ⊗[k] R`-module `R` is the tensored
bar complex computing $\mathcal T_{R/A}$: the bar resolution of `R` over `A ⊗[k] R` computes it. -/
def derivedExtendExtensionModuleIso :
    (totalDerivedExtensionScalars.{u, u, u} (extensionTensorLeft P)).functor.obj
        ((DerivedCategory.singleFunctor _ 0).obj (extensionModule P)) ≅
      DerivedCategory.Q.obj
        ((((extendScalars.{u, u, u} (extensionTensorMap P)).mapHomologicalComplex _).obj
          (diagonalBarResolution k P.Ring).complex).extend ComplexShape.embeddingDownNat) :=
  let e := ComplexShape.embeddingDownNat
  (totalDerivedExtensionScalars.{u, u, u} (extensionTensorLeft P)).functor.mapIso
      (projectiveResolutionIsoSingle (extensionBarResolution P)).symm ≪≫
    derivedExtensionComparisonIso (extensionTensorLeft P)
      ((extensionBarResolution P).complex.extend e) ≪≫
    DerivedCategory.Q.mapIso ((HomologicalComplex.mapHomologicalComplexExtendIso
        (extendScalars.{u, u, u} (extensionTensorLeft P)) (extensionBarResolution P).complex e).symm
      ≪≫ (e.extendFunctor _).mapIso ((NatIso.mapHomologicalComplex
        (extendScalarsComp' (extensionTensorLeft_comp_extensionTensorRight P))
          (ComplexShape.down ℕ)).app (diagonalBarResolution k P.Ring).complex))

/-! ### The augmentation and the homotopy in degree zero -/

/-- The augmentation of the bar resolution of `R`, as a morphism of complexes of `A`-modules. -/
def extensionBarAugmentation [Module.Projective k R] :
    ((restrictScalars.{u, u, u} j₁).mapHomologicalComplex _).obj
        (extensionBarResolution P).complex ⟶
      (ChainComplex.single₀ _).obj (ModuleCat.of P.Ring R) :=
  (extensionBarResolutionRestrict P).π ≫
    (ChainComplex.single₀ _).map (extensionModuleRestrictIso P).hom

/-- In degree zero, `extensionBarAugmentation` is the augmentation of
`extensionBarResolutionRestrict` followed by the isomorphism of its target with the `A`-module
`R`. -/
lemma extensionBarAugmentation_f_zero [Module.Projective k R] :
    (extensionBarAugmentation P).f 0 =
      (extensionBarResolutionRestrict P).π.f 0 ≫ (extensionModuleRestrictIso P).hom :=
  (HomologicalComplex.comp_f _ _ 0).trans
    (congrArg (_ ≫ ·) (ChainComplex.single₀_map_f_zero _))

instance instQuasiIsoExtensionBarAugmentation [Module.Projective k R] :
    QuasiIso (extensionBarAugmentation P) :=
  (quasiIso_iff_comp_right _ _).2 (extensionBarResolutionRestrict P).quasiIso

/-- In degree zero, `extensionBarAugmentation` is the augmentation of the bar resolution over
`A ⊗[k] R`, with values in the module `R`. -/
lemma extensionBarAugmentation_f_zero_eq_extensionModuleEquiv [Module.Projective k R]
    (x : (extensionBarResolution P).complex.X 0) :
    (show R from (extensionBarAugmentation P).f 0 x) =
      extensionModuleEquiv P ((extensionBarResolution P).π.f 0 x) := by
  have h := congrArg (fun ψ ↦ (show R from ψ.hom x)) (extensionBarAugmentation_f_zero P)
  refine h.trans ?_
  exact extensionModuleRestrictIso_hom_apply P ((extensionBarResolution P).π.f 0 x)

/-- The augmentation of the bar resolution of `R` is that of the bar resolution of `A`, tensored
with `R`, followed by the isomorphism `(A ⊗[k] R) ⊗[A ⊗[k] A] A ≅ R`. -/
lemma extensionBarAugmentation_f_zero_apply [Module.Projective k R]
    (x : (extensionBarResolution P).complex.X 0) :
    (show R from (extensionBarAugmentation P).f 0 x) = extensionModuleEquiv P
      (extendScalarsDiagonalModuleToExtensionModule P
        ((extendScalars.{u, u, u} (extensionTensorRight P)).map
          ((extendRestrictScalarsAdj.{u, u, u} ι₂).barD (diagonalModule k P.Ring) 0) x)) :=
  (extensionBarAugmentation_f_zero_eq_extensionModuleEquiv P x).trans <|
    congrArg (fun ψ ↦ extensionModuleEquiv P (extendScalarsDiagonalModuleToExtensionModule P
      ((extendScalars.{u, u, u} (extensionTensorRight P)).map ψ x)))
        (barResolutionAugmentation_f_zero ι₂ (diagonalModule k P.Ring))

/-- The augmentation sends the image of an element `z` of the bar resolution of `A` to the image of
its augmentation. -/
lemma extensionBarAugmentation_f_zero_mk [Module.Projective k R]
    (z : (diagonalBarResolution k P.Ring).complex.X 0) :
    (show R from (extensionBarAugmentation P).f 0
        (ExtendScalars.mk (extensionTensorRight P) 1 z)) =
      algebraMap P.Ring R (diagonalModuleEquiv k P.Ring
        ((diagonalBarResolution k P.Ring).π.f 0 z)) := by
  refine (extensionBarAugmentation_f_zero_eq_extensionModuleEquiv P _).trans <|
    (congrArg (fun y ↦ extensionModuleEquiv P
      (extendScalarsDiagonalModuleToExtensionModule P y)) (ExtendScalars.map_mk
        (extensionTensorRight P) ((diagonalBarResolution k P.Ring).π.f 0) 1 z)).trans
          ((extendScalarsDiagonalModuleToExtensionModule_mk P 1 _).trans ?_)
  rw [map_one, map_one, _root_.one_mul]

/-- The augmentation is linear for the right action of `R`. -/
lemma extensionBarAugmentation_f_zero_smul [Module.Projective k R] (r : R)
    (x : (extensionBarResolution P).complex.X 0) :
    (show R from (extensionBarAugmentation P).f 0 (((1 : P.Ring) ⊗ₜ[k] r) • x)) =
      r * (show R from (extensionBarAugmentation P).f 0 x) := by
  refine (extensionBarAugmentation_f_zero_eq_extensionModuleEquiv P _).trans <|
    (congrArg (extensionModuleEquiv P) (map_smul ((extensionBarResolution P).π.f 0).hom
      ((1 : P.Ring) ⊗ₜ[k] r) x)).trans ((extensionModuleEquiv_smul P _ _).trans ?_)
  rw [extensionTensorLeft_tmul, map_one, Algebra.TensorProduct.lmul'_apply_tmul, _root_.one_mul]
  exact congrArg (r * ·) (extensionBarAugmentation_f_zero_eq_extensionModuleEquiv P x).symm

omit [Module.Projective k P.Ring] in
/-- The inverse of the isomorphism `(A ⊗[k] R) ⊗[A ⊗[k] A] A ≅ R` sends `r` to
`(1 ⊗ r) ⊗ 1`. -/
lemma inv_extendScalarsDiagonalModuleToExtensionModule_apply (r : R) :
    inv (extendScalarsDiagonalModuleToExtensionModule P) ((extensionModuleEquiv P).symm r) =
      ExtendScalars.mk (extensionTensorRight P) ((1 : P.Ring) ⊗ₜ[k] r)
        ((diagonalModuleEquiv k P.Ring).symm 1) := by
  have h : extendScalarsDiagonalModuleToExtensionModule P
      (ExtendScalars.mk (extensionTensorRight P) ((1 : P.Ring) ⊗ₜ[k] r)
        ((diagonalModuleEquiv k P.Ring).symm 1)) = (extensionModuleEquiv P).symm r := by
    apply (extensionModuleEquiv P).injective
    rw [extendScalarsDiagonalModuleToExtensionModule_mk, AddEquiv.apply_symm_apply,
      AddEquiv.apply_symm_apply, extensionTensorLeft_tmul, map_one,
      Algebra.TensorProduct.lmul'_apply_tmul, _root_.one_mul, _root_.mul_one]
  rw [← h]
  exact ConcreteCategory.congr_hom
    (IsIso.hom_inv_id (extendScalarsDiagonalModuleToExtensionModule P)) _

/-- The first step of the contracting homotopy of the bar resolution of `R`: the additive map
$r \mapsto 1 \otimes r$ from `R` to the term $A \otimes_k R$ of degree zero. -/
def extensionBarSection : R →+ (extensionBarResolution P).complex.X 0 :=
  ((extensionBarHomotopy P 0).hom.toAddMonoidHom.comp
    (inv (extendScalarsDiagonalModuleToExtensionModule P)).hom.toAddMonoidHom).comp
      (extensionModuleEquiv P).symm.toAddMonoidHom

/-- For a presentation `A → R` with `A` projective over `k`, the value of `extensionBarSection P` at
`r` is the element `1 ⊗ r` of the term of degree zero of the bar resolution, whose bar part is the
empty tensor. -/
lemma extensionBarSection_apply (r : R) :
    extensionBarSection P r =
      (extensionBarTermEquiv P 0).symm ((1 ⊗ₜ[k] PiTensorProduct.tprod k ![]) ⊗ₜ[k] r) := by
  refine (congrArg (extensionBarHomotopy P 0).hom
    (inv_extendScalarsDiagonalModuleToExtensionModule_apply P r)).trans
      ((extensionBarHomotopy_mk P 0 r _).trans
        (Eq.trans ?_ (extensionBarTermEquiv_symm_tmul_tprod_tmul P 0 1 ![] r).symm))
  refine congrArg (ExtendScalars.mk (extensionTensorRight P) ((1 : P.Ring) ⊗ₜ[k] r)) ?_
  have h : (Fin.cons 1 (Fin.snoc ![] 1 : Fin 1 → P.Ring) : Fin 2 → P.Ring) = ![1, 1] := by
    ext i
    fin_cases i <;> rfl
  rw [h]
  exact (barTermEquiv_symm_tprod_pair (1 : P.Ring) 1).symm

/-- The augmentation followed by the section `r ↦ 1 ⊗ r` is the augmentation of the bar resolution
of `A`, extended to `A ⊗[k] R`, followed by the homotopy `extensionBarHomotopy P 0`. -/
lemma extensionBarSection_augmentation [Module.Projective k R]
    (x : (extensionBarResolution P).complex.X 0) :
    extensionBarSection P ((extensionBarAugmentation P).f 0 x : R) =
      extensionBarHomotopy P 0 ((extendScalars.{u, u, u} (extensionTensorRight P)).map
        ((extendRestrictScalarsAdj.{u, u, u} ι₂).barD (diagonalModule k P.Ring) 0) x) := by
  refine (congrArg (extensionBarSection P) (extensionBarAugmentation_f_zero_apply P x)).trans ?_
  refine congrArg (extensionBarHomotopy P 0).hom ((congrArg
    (inv (extendScalarsDiagonalModuleToExtensionModule P)).hom
      ((extensionModuleEquiv P).symm_apply_apply _)).trans ?_)
  exact ConcreteCategory.congr_hom
    (IsIso.hom_inv_id (extendScalarsDiagonalModuleToExtensionModule P)) _

/-- The section is a section of the augmentation. -/
lemma extensionBarAugmentation_f_zero_extensionBarSection [Module.Projective k R] (r : R) :
    (show R from (extensionBarAugmentation P).f 0 (extensionBarSection P r)) = r := by
  refine (extensionBarAugmentation_f_zero_apply P _).trans ?_
  have h := ConcreteCategory.congr_hom (extensionBarHomotopy_comp_d_zero P)
    (inv (extendScalarsDiagonalModuleToExtensionModule P) ((extensionModuleEquiv P).symm r))
  refine (congrArg (fun y ↦ extensionModuleEquiv P
    (extendScalarsDiagonalModuleToExtensionModule P y)) h).trans ?_
  exact (congrArg (extensionModuleEquiv P) (ConcreteCategory.congr_hom
    (IsIso.inv_hom_id (extendScalarsDiagonalModuleToExtensionModule P)) _)).trans
      (AddEquiv.apply_symm_apply _ _)

/-- The differential of the bar resolution of `R`. -/
lemma extensionBarResolution_complex_d (n : ℕ) :
    (extensionBarResolution P).complex.d (n + 1) n =
      (extendScalars.{u, u, u} (extensionTensorRight P)).map
        ((extendRestrictScalarsAdj.{u, u, u} ι₂).barD (diagonalModule k P.Ring) (n + 1)) :=
  congrArg (extendScalars.{u, u, u} (extensionTensorRight P)).map
    (barResolution_d ι₂ (diagonalModule k P.Ring) n)

/-- The homotopy `s` of the bar resolution of `R` satisfies `d s + s d = 1`, in each degree. -/
lemma d_extensionBarHomotopy_add (n : ℕ)
    (x : (extendScalars.{u, u, u} (extensionTensorRight P)).obj
      (barResolutionObj ι₂ (diagonalModule k P.Ring) (n + 1))) :
    (extensionBarResolution P).complex.d (n + 1) n (extensionBarHomotopy P (n + 1) x) +
      (show (extensionBarResolution P).complex.X n from extensionBarHomotopy P n
        ((extendScalars.{u, u, u} (extensionTensorRight P)).map
          ((extendRestrictScalarsAdj.{u, u, u} ι₂).barD (diagonalModule k P.Ring) n) x)) = x := by
  have h := ConcreteCategory.congr_hom (extensionBarHomotopy_comp_d_succ P n) x
  have h' := congrArg (fun ψ ↦ ψ.hom (extensionBarHomotopy P (n + 1) x))
    (extensionBarResolution_complex_d P n)
  exact (congrArg (fun z : (extensionBarResolution P).complex.X n ↦ z + _) (h'.trans h)).trans
    (sub_add_cancel x _)

/-- The homotopy `s` of the bar resolution of `R` in degree zero: `d s = 1 - s₀ π`, for the
augmentation `π` and its section `s₀`. -/
lemma d_extensionBarHomotopy_add_extensionBarSection [Module.Projective k R]
    (x : (extensionBarResolution P).complex.X 0) :
    (extensionBarResolution P).complex.d 1 0 (extensionBarHomotopy P 1 x) +
      extensionBarSection P ((extensionBarAugmentation P).f 0 x : R) = x :=
  (congrArg ((extensionBarResolution P).complex.d 1 0 (extensionBarHomotopy P 1 x) + ·)
    (extensionBarSection_augmentation P x)).trans (d_extensionBarHomotopy_add P 0 x)

/-- The homotopy `s` of the bar resolution of `R` in positive degrees: `d s + s d = 1`. -/
lemma d_extensionBarHomotopy_add_d (n : ℕ) (x : (extensionBarResolution P).complex.X (n + 1)) :
    (extensionBarResolution P).complex.d (n + 2) (n + 1) (extensionBarHomotopy P (n + 2) x) +
      (show (extensionBarResolution P).complex.X (n + 1) from extensionBarHomotopy P (n + 1)
        ((extensionBarResolution P).complex.d (n + 1) n x)) = x := by
  rw [extensionBarResolution_complex_d P n]
  exact d_extensionBarHomotopy_add P (n + 1) x

/-- The section `s₀` is linear for the right action of `R`. -/
lemma extensionBarSection_mul (r r' : R) :
    extensionBarSection P (r * r') = ((1 : P.Ring) ⊗ₜ[k] r) • extensionBarSection P r' := by
  rw [extensionBarSection_apply, extensionBarSection_apply,
    tmul_smul_extensionBarTermEquiv_symm, _root_.mul_one]

/-- The homotopy is linear for the right action of `R`. -/
lemma extensionBarHomotopy_smul (n : ℕ) (r : R) (x : (extensionBarResolution P).complex.X n) :
    (show (extensionBarResolution P).complex.X (n + 1) from
      extensionBarHomotopy P (n + 1) (((1 : P.Ring) ⊗ₜ[k] r) • x)) =
        ((1 : P.Ring) ⊗ₜ[k] r) • (show (extensionBarResolution P).complex.X (n + 1) from
          extensionBarHomotopy P (n + 1) x) :=
  (extensionBarHomotopy P (n + 1)).hom.map_smul r x

/-! ### The theorem -/

omit [Module.Projective k P.Ring] in
/-- **Remark 4.3** (`rmk:bar_notation`), the resolution of `R` and the derived tensor product
$R \otimes^{\mathbf L}_A R$ with its two actions.  Let `A → R` be a surjection of `k`-algebras.
Let `K` be the two-sided bar resolution of `A`, with terms $A^{\otimes_k (n + 2)}$, let `K'` be its
base change along `A ⊗[k] A → A ⊗[k] R` and `L` its base change along `A ⊗[k] A → R ⊗[k] R`.  Then:

* `K'` is `K` tensored over its right `A`-action with `R`;
* the terms of `K'` are $A \otimes_k A^{\otimes_k n} \otimes_k R$, with `A` and `R` acting on the
  outer factors, and are free over `A`; `K'` is a resolution of `R` whose augmentation is linear for
  the right action of `R`, and $a \otimes v \otimes r \mapsto 1 \otimes a \otimes v \otimes r$ is a
  contracting homotopy of the augmented complex which is linear for this action;
* `L` is `K'` tensored over its left `A`-action with `R`, for both actions of `R`;
* in `D(R ⊗[k] R)`, `L` is isomorphic to $\mathcal T_{R/A}$ and to the derived base change along
  `A ⊗[k] R → R ⊗[k] R` of the `A ⊗[k] R`-module `R`; and the object of `D(R)` underlying
  $\mathcal T_{R/A}$, for either of the two actions, is the derived base change
  $R \otimes^{\mathbf L}_A R$ of the `A`-module `R` along `A → R`.

Source statement: "To identify it with $R\otimes_A^{\mathbf{L}}R$, tensor the bar resolution of $A$
over its right $A$-action with $R$.  The resulting complex is a resolution of $R$ by free left
$A$-modules with a compatible right $R$-action: its terms are
$A\otimes_k A^{\otimes_k n}\otimes_k R$, and the usual contracting homotopy of the augmented bar
complex is right $R$-linear.  Tensoring this resolution over the left $A$-action with $R$ gives the
above complex of $R\otimes_k R$-modules. […] The use of the two-sided bar resolution allows us to
retain the two $R$-actions arising from the two tensor factors.  In particular,
$R\otimes_A^{\mathbf{L}}R$ is realized in $D(R\otimes_k R)$ by this complex".

The derived base change along `A ⊗[k] R → R ⊗[k] R` is $R \otimes^{\mathbf L}_A R$ with both actions
because `R ⊗[k] R` is the pushout of `R` and `A ⊗[k] R` over `A` and `A ⊗[k] R` is flat over `A`:
tensoring an `A ⊗[k] R`-module with `R ⊗[k] R` is tensoring it over its left `A`-action with `R`,
and keeps the right action of `R`; the last two clauses check this for each action.  Here `k` is a
commutative ring over which `A` and `R` are free, for example a field. -/
@[paper Lan26l "rmk:bar_notation" "(two actions)"]
theorem exists_barComplex_twoActions [Module.Free k P.Ring] [Module.Free k R] :
    ∃ (K : ChainComplex (ModuleCat.{u} (P.Ring ⊗[k] P.Ring)) ℕ)
      (e : ∀ n, K.X n ≃+ ⨂[k]^(n + 2) P.Ring)
      (π : K ⟶ (ChainComplex.single₀ _).obj (diagonalModule k P.Ring)),
      (∀ (n : ℕ) (a b x y : P.Ring) (v : Fin n → P.Ring),
        (a ⊗ₜ[k] b) • (e n).symm (PiTensorProduct.tprod k
            (Fin.cons x (Fin.snoc v y : Fin (n + 1) → P.Ring) : Fin (n + 2) → P.Ring)) =
          (e n).symm (PiTensorProduct.tprod k
            (Fin.cons (a * x) (Fin.snoc v (b * y) : Fin (n + 1) → P.Ring) :
              Fin (n + 2) → P.Ring))) ∧
      (∀ (n : ℕ) (v : Fin (n + 3) → P.Ring),
        e n (K.d (n + 1) n ((e (n + 1)).symm (PiTensorProduct.tprod k v))) =
          ∑ j : Fin (n + 2), (-1 : ℤ) ^ (j : ℕ) •
            PiTensorProduct.tprod k (Fin.contractNth j.castSucc (· * ·) v)) ∧
      (∀ a b : P.Ring, (π.f 0 ((e 0).symm (PiTensorProduct.tprod k ![a, b])) : P.Ring) = a * b) ∧
      QuasiIso π ∧ (∀ n, Module.Free (P.Ring ⊗[k] P.Ring) (K.X n)) ∧
      let K' := ((extendScalars.{u, u, u} (extensionTensorRight P)).mapHomologicalComplex
        (ComplexShape.down ℕ)).obj K
      let L := ((extendScalars.{u, u, u} (extensionTensorMap P)).mapHomologicalComplex
        (ComplexShape.down ℕ)).obj K
      (∃ c : ((restrictScalars.{u, u, u} ι₂ ⋙ extendScalars.{u, u, u}
          (algebraMap P.Ring R)).mapHomologicalComplex _).obj K ≅
            ((restrictScalars.{u, u, u} j₂).mapHomologicalComplex _).obj K',
        ∀ (n : ℕ) (z : K.X n), c.hom.f n ((extendRestrictScalarsAdj.{u, u, u}
            (algebraMap P.Ring R)).unit.app ((restrictScalars.{u, u, u} ι₂).obj (K.X n)) z) =
          (extendRestrictScalarsAdj.{u, u, u} (extensionTensorRight P)).unit.app (K.X n) z) ∧
      (∃ (f : ∀ n, K'.X n ≃+ (P.Ring ⊗[k] ⨂[k]^n P.Ring) ⊗[k] R)
        (π' : ((restrictScalars.{u, u, u} j₁).mapHomologicalComplex _).obj K' ⟶
          (ChainComplex.single₀ _).obj (ModuleCat.of P.Ring R))
        (s₀ : R →+ K'.X 0) (s : ∀ n, K'.X n →+ K'.X (n + 1)),
        (∀ (n : ℕ) (x y : P.Ring) (v : Fin n → P.Ring),
          f n ((extendRestrictScalarsAdj.{u, u, u} (extensionTensorRight P)).unit.app (K.X n)
              ((e n).symm (PiTensorProduct.tprod k
                (Fin.cons x (Fin.snoc v y : Fin (n + 1) → P.Ring) : Fin (n + 2) → P.Ring)))) =
            (x ⊗ₜ[k] PiTensorProduct.tprod k v) ⊗ₜ[k] algebraMap P.Ring R y) ∧
        (∀ (n : ℕ) (b x : P.Ring) (c y : R) (w : ⨂[k]^n P.Ring),
          (b ⊗ₜ[k] c) • (f n).symm ((x ⊗ₜ[k] w) ⊗ₜ[k] y) =
            (f n).symm (((b * x) ⊗ₜ[k] w) ⊗ₜ[k] (c * y))) ∧
        (∀ n, Module.Free P.Ring ((restrictScalars.{u, u, u} j₁).obj (K'.X n))) ∧
        QuasiIso π' ∧
        (∀ z : K.X 0, (show R from π'.f 0 ((extendRestrictScalarsAdj.{u, u, u}
            (extensionTensorRight P)).unit.app (K.X 0) z)) =
          algebraMap P.Ring R (show P.Ring from π.f 0 z)) ∧
        (∀ (r : R) (x : K'.X 0), (show R from π'.f 0 (((1 : P.Ring) ⊗ₜ[k] r) • x)) =
          r * (show R from π'.f 0 x)) ∧
        (∀ r : R, s₀ r = (f 0).symm ((1 ⊗ₜ[k] PiTensorProduct.tprod k ![]) ⊗ₜ[k] r)) ∧
        (∀ (n : ℕ) (a : P.Ring) (v : Fin n → P.Ring) (r : R),
          s n ((f n).symm ((a ⊗ₜ[k] PiTensorProduct.tprod k v) ⊗ₜ[k] r)) = (f (n + 1)).symm
            ((1 ⊗ₜ[k] PiTensorProduct.tprod k (Fin.cons a v : Fin (n + 1) → P.Ring)) ⊗ₜ[k] r)) ∧
        (∀ r : R, (show R from π'.f 0 (s₀ r)) = r) ∧
        (∀ x : K'.X 0, K'.d 1 0 (s 0 x) + s₀ (show R from π'.f 0 x) = x) ∧
        (∀ (n : ℕ) (x : K'.X (n + 1)),
          K'.d (n + 2) (n + 1) (s (n + 1) x) + s n (K'.d (n + 1) n x) = x) ∧
        (∀ r r' : R, s₀ (r * r') = ((1 : P.Ring) ⊗ₜ[k] r) • s₀ r') ∧
        ∀ (n : ℕ) (r : R) (x : K'.X n),
          s n (((1 : P.Ring) ⊗ₜ[k] r) • x) = ((1 : P.Ring) ⊗ₜ[k] r) • s n x) ∧
      (∃ c : ((restrictScalars.{u, u, u} j₁ ⋙ extendScalars.{u, u, u}
          (algebraMap P.Ring R)).mapHomologicalComplex _).obj K' ≅
            ((restrictScalars.{u, u, u} i₁).mapHomologicalComplex _).obj L,
        (∀ (n : ℕ) (z : K.X n), c.hom.f n ((extendRestrictScalarsAdj.{u, u, u}
            (algebraMap P.Ring R)).unit.app ((restrictScalars.{u, u, u} j₁).obj (K'.X n))
              ((extendRestrictScalarsAdj.{u, u, u} (extensionTensorRight P)).unit.app (K.X n) z)) =
          (extendRestrictScalarsAdj.{u, u, u} (extensionTensorMap P)).unit.app (K.X n) z) ∧
        ∀ (n : ℕ) (r : R) (x : K'.X n), c.hom.f n ((extendRestrictScalarsAdj.{u, u, u}
            (algebraMap P.Ring R)).unit.app ((restrictScalars.{u, u, u} j₁).obj (K'.X n))
              (((1 : P.Ring) ⊗ₜ[k] r) • x)) =
          ((1 : R) ⊗ₜ[k] r) • (show L.X n from c.hom.f n ((extendRestrictScalarsAdj.{u, u, u}
            (algebraMap P.Ring R)).unit.app ((restrictScalars.{u, u, u} j₁).obj (K'.X n)) x))) ∧
      Nonempty (diagonalBaseChange P ≅
        DerivedCategory.Q.obj (L.extend ComplexShape.embeddingDownNat)) ∧
      Nonempty ((totalDerivedExtensionScalars.{u, u, u} (extensionTensorLeft P)).functor.obj
          ((DerivedCategory.singleFunctor _ 0).obj
            ((restrictScalars.{u, u, u} (extensionTensorLeft P)).obj (diagonalModule k R))) ≅
        DerivedCategory.Q.obj (L.extend ComplexShape.embeddingDownNat)) ∧
      Nonempty ((restrictScalars.{u, u, u} i₁).mapDerivedCategory.obj (diagonalBaseChange P) ≅
        (totalDerivedExtensionScalars.{u, u, u} (algebraMap P.Ring R)).functor.obj
          ((DerivedCategory.singleFunctor _ 0).obj (ModuleCat.of P.Ring R))) ∧
      Nonempty ((restrictScalars.{u, u, u} i₂).mapDerivedCategory.obj (diagonalBaseChange P) ≅
        (totalDerivedExtensionScalars.{u, u, u} (algebraMap P.Ring R)).functor.obj
          ((DerivedCategory.singleFunctor _ 0).obj (ModuleCat.of P.Ring R))) := by
  refine ⟨(diagonalBarResolution k P.Ring).complex, fun n ↦ barTermEquiv k P.Ring (n + 1),
    (diagonalBarResolution k P.Ring).π, tmul_smul_barTermEquiv_symm,
    barTermEquiv_diagonalBarResolution_d P, diagonalBarResolution_π_f_zero_tprod P,
    (diagonalBarResolution k P.Ring).quasiIso, free_diagonalBarResolution_X k P.Ring,
    ⟨(NatIso.mapHomologicalComplex (barRightTensorIso P) (ComplexShape.down ℕ)).app _, fun n z ↦
      barRightTensorIso_hom_app_mk P ((diagonalBarResolution k P.Ring).complex.X n) 1 z⟩,
    ⟨extensionBarTermEquiv P, extensionBarAugmentation P, extensionBarSection P,
      fun n ↦ (extensionBarHomotopy P (n + 1)).hom.toAddMonoidHom, extensionBarTermEquiv_mk P,
      tmul_smul_extensionBarTermEquiv_symm P, free_extensionBarResolution_X P,
      instQuasiIsoExtensionBarAugmentation P,
      extensionBarAugmentation_f_zero_mk P, extensionBarAugmentation_f_zero_smul P,
      extensionBarSection_apply P, extensionBarHomotopy_extensionBarTermEquiv_symm P, ?_, ?_, ?_,
      ?_, ?_⟩,
    ⟨extendExtensionBarIso P, fun n z ↦ ?_, fun n r x ↦ ?_⟩,
    ⟨diagonalBaseChangeIsoExtend P⟩, ⟨derivedExtendExtensionModuleIso P⟩,
    ⟨diagonalBaseChangeRestrictIso P⟩, ⟨diagonalBaseChangeRestrictRightIso P⟩⟩
  · exact extensionBarAugmentation_f_zero_extensionBarSection P
  · exact d_extensionBarHomotopy_add_extensionBarSection P
  · exact d_extensionBarHomotopy_add_d P
  · exact extensionBarSection_mul P
  · exact extensionBarHomotopy_smul P
  · exact hom_app_mk_mk_of_eq_extendScalarsCompBaseChangeIso (α := extendScalarsExtensionIso P) rfl
      _ rfl rfl z
  · exact hom_app_mk_smul_of_eq_extendScalarsCompBaseChangeIso (α := extendScalarsExtensionIso P)
      rfl _ ((extensionTensorLeft_tmul P 1 r).trans
        (congrArg (· ⊗ₜ[k] r) (map_one (algebraMap P.Ring R)))) x

end DCAG.CompleteIntersection
