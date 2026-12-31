/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Preliminaries.DerivedCategories.HomologyFunctorLinear
public import Preliminaries.Tags.Attribute
public import TopicsForDerivedCategoriesInGeometry.SingularityTheory.CompleteIntersection.DiagonalBaseChangeTor

/-!
# The two actions on the cohomology of the base change of the diagonal bimodule

Let `k` be a commutative ring and `A → R` a surjection of commutative `k`-algebras, given as an
extension `P : Algebra.Extension k R` with `A = P.Ring`, with `A` and `R` projective over `k`.
The isomorphism $H^{-n}(\mathcal T_{R/A}) \cong \operatorname{Tor}^A_n(R, R)$ of
`DCAG.CompleteIntersection.diagonalBaseChangeHomologyIsoTor` is an isomorphism of
`R ⊗[k] R`-modules, where the two actions of `R` on $\operatorname{Tor}^A_n(R, R)$ are induced by
the two arguments: [Lan26l, Remark 4.3].

## Main results

* `DCAG.CompleteIntersection.diagonalBaseChangeHomologyIsoTor_hom_tmul_smul`: the
  compatibility with the two actions.

## References

* [Lan26l] P. Lank, *Local complete intersections are derived invariant*, Remark 4.3.
-/

@[expose] public section

open CategoryTheory MonoidalCategory

open scoped TensorProduct

universe u

noncomputable section

namespace DCAG.CompleteIntersection

-- the standard model of the derived category, above AxiomMath's global instances
attribute [local instance 10000] HasDerivedCategory.standard

open ModuleCat

variable {k R : Type u} [CommRing k] [CommRing R] [Algebra k R] (P : Algebra.Extension.{u} k R)

/-- Multiplication by a scalar is natural. -/
private lemma smul_id_comp_eq_comp_smul_id {C S : Type*} [Category* C] [Preadditive C]
    [Semiring S] [Linear S C] {X Y : C} (s : S) (f : X ⟶ Y) :
    (s • 𝟙 X) ≫ f = f ≫ (s • 𝟙 Y) := by
  simp

/-- Under `extendScalarsTensorLeftIso`, multiplication by `r` on the first factor of
`R ⊗[A] ((A ⊗[k] R) ⊗[A ⊗[k] A] X)` is multiplication by `r ⊗ 1`. -/
lemma tensoringLeft_map_comp_extendScalarsTensorLeftIso (r : R)
    (X : ModuleCat.{u} (P.Ring ⊗[k] P.Ring)) :
    ((tensoringLeft (ModuleCat.{u} P.Ring)).map (mulLeftHom P.Ring r)).app
        ((restrictScalars.{u, u, u} (Algebra.TensorProduct.includeLeftRingHom :
          P.Ring →+* P.Ring ⊗[k] R)).obj
            ((extendScalars.{u, u, u} (extensionTensorRight P)).obj X)) ≫
      (extendScalarsTensorLeftIso P).hom.app X =
    (extendScalarsTensorLeftIso P).hom.app X ≫
      (restrictScalars.{u, u, u} (algebraMap P.Ring (R ⊗[k] R))).map
        ((r ⊗ₜ[k] (1 : R)) • 𝟙 ((extendScalars.{u, u, u} (extensionTensorMap P)).obj X)) :=
  tensoringLeft_map_mulLeftHom_comp_of_eq_extendScalarsTensorLeftIso
    (Algebra.TensorProduct.includeLeftRingHom : P.Ring →+* P.Ring ⊗[k] R) (extensionTensorLeft P)
    (Algebra.TensorProduct.includeLeftRingHom : R →+* R ⊗[k] R) (extensionTensorRight P)
    (extensionTensorLeft_comp_extensionTensorRight P)
    (isPushout_extensionTensorLeft P)
    Algebra.TensorProduct.algebraMap_def (extendScalarsTensorLeftIso P)
    (extendScalarsTensorLeftIso_eq P) r rfl X

/-- Under `extendScalarsTensorLeftIso`, multiplication by `1 ⊗ r` on the second factor of
`R ⊗[A] ((A ⊗[k] R) ⊗[A ⊗[k] A] X)` is multiplication by `1 ⊗ r`. -/
lemma tensoringLeft_obj_map_comp_extendScalarsTensorLeftIso (r : R)
    (X : ModuleCat.{u} (P.Ring ⊗[k] P.Ring)) :
    ((tensoringLeft (ModuleCat.{u} P.Ring)).obj (ModuleCat.of P.Ring R)).map
        ((restrictScalars.{u, u, u} (Algebra.TensorProduct.includeLeftRingHom :
          P.Ring →+* P.Ring ⊗[k] R)).map (((1 : P.Ring) ⊗ₜ[k] r) •
            𝟙 ((extendScalars.{u, u, u} (extensionTensorRight P)).obj X))) ≫
      (extendScalarsTensorLeftIso P).hom.app X =
    (extendScalarsTensorLeftIso P).hom.app X ≫
      (restrictScalars.{u, u, u} (algebraMap P.Ring (R ⊗[k] R))).map
        (((1 : R) ⊗ₜ[k] r) • 𝟙 ((extendScalars.{u, u, u} (extensionTensorMap P)).obj X)) :=
  tensoringLeft_obj_map_smul_comp_of_eq_extendScalarsTensorLeftIso
    (Algebra.TensorProduct.includeLeftRingHom : P.Ring →+* P.Ring ⊗[k] R) (extensionTensorLeft P)
    (Algebra.TensorProduct.includeLeftRingHom : R →+* R ⊗[k] R) (extensionTensorRight P)
    (extensionTensorLeft_comp_extensionTensorRight P)
    (isPushout_extensionTensorLeft P)
    Algebra.TensorProduct.algebraMap_def (extendScalarsTensorLeftIso P)
    (extendScalarsTensorLeftIso_eq P) _
    ((extensionTensorLeft_tmul P 1 r).trans (congrArg (· ⊗ₜ[k] r) (map_one _))) X

/-! ### The two actions on the tensored bar complex -/

section Complex

variable [Module.Projective k P.Ring] [Module.Projective k R]

/-- Multiplication by `r` on the first factor of `R ⊗[A] Q`, for `Q` the bar resolution of `R`, is
multiplication by `r ⊗ 1` on the tensored bar complex. -/
lemma mapHomologicalComplex_mulLeftHom_comp_tensorBarComplexIso (r : R) :
    (NatTrans.mapHomologicalComplex ((tensoringLeft (ModuleCat.{u} P.Ring)).map
        (mulLeftHom P.Ring r)) (ComplexShape.down ℕ)).app
          (extensionBarResolutionRestrict P).complex ≫ (tensorBarComplexIso P).hom =
      (tensorBarComplexIso P).hom ≫
        ((restrictScalars.{u, u, u} (algebraMap P.Ring (R ⊗[k] R))).mapHomologicalComplex _).map
          ((r ⊗ₜ[k] (1 : R)) • 𝟙 (diagonalBaseChangeBarComplex P)) :=
  HomologicalComplex.hom_ext _ _ fun _ ↦ tensoringLeft_map_comp_extendScalarsTensorLeftIso P r _

/-- Multiplication by `1 ⊗ r` on the bar resolution `Q` of `R`, which is a complex of
`A ⊗[k] R`-modules, as an endomorphism of a complex of `A`-modules. -/
def extensionBarMul (r : R) :
    (extensionBarResolutionRestrict P).complex ⟶ (extensionBarResolutionRestrict P).complex :=
  ((restrictScalars.{u, u, u} (Algebra.TensorProduct.includeLeftRingHom :
    P.Ring →+* P.Ring ⊗[k] R)).mapHomologicalComplex _).map
      (((1 : P.Ring) ⊗ₜ[k] r) • 𝟙 (extensionBarResolution P).complex)

/-- Multiplication by `1 ⊗ r` on `Q` in `R ⊗[A] Q` is multiplication by `1 ⊗ r` on the tensored bar
complex. -/
lemma map_extensionBarMul_comp_tensorBarComplexIso (r : R) :
    (((tensoringLeft (ModuleCat.{u} P.Ring)).obj (ModuleCat.of P.Ring R)).mapHomologicalComplex
        (ComplexShape.down ℕ)).map (extensionBarMul P r) ≫ (tensorBarComplexIso P).hom =
      (tensorBarComplexIso P).hom ≫
        ((restrictScalars.{u, u, u} (algebraMap P.Ring (R ⊗[k] R))).mapHomologicalComplex _).map
          (((1 : R) ⊗ₜ[k] r) • 𝟙 (diagonalBaseChangeBarComplex P)) :=
  HomologicalComplex.hom_ext _ _ fun _ ↦
    tensoringLeft_obj_map_comp_extendScalarsTensorLeftIso P r _

/-- The augmentation of the bar resolution of `R` is compatible with multiplication by `1 ⊗ r`. -/
lemma extensionBarMul_f_zero_comp_π (r : R) :
    (extensionBarMul P r).f 0 ≫ (extensionBarResolutionRestrict P).π.f 0 =
      (extensionBarResolutionRestrict P).π.f 0 ≫
        (restrictScalars.{u, u, u} (Algebra.TensorProduct.includeLeftRingHom :
          P.Ring →+* P.Ring ⊗[k] R)).map (((1 : P.Ring) ⊗ₜ[k] r) • 𝟙 (extensionModule P)) :=
  have := preservesProjectiveObjects_restrictScalars
    (Algebra.TensorProduct.includeLeftRingHom : P.Ring →+* P.Ring ⊗[k] R)
  ProjectiveResolution.mapHomologicalComplex_map_f_zero_comp_π (extensionBarResolution P) _
    (smul_id_comp_eq_comp_smul_id _ _)

omit [Module.Projective k P.Ring] [Module.Projective k R] in
/-- Multiplication by `1 ⊗ r` on `R`, as a module over `A ⊗[k] R`, is multiplication by `r`. -/
lemma map_smul_comp_extensionModuleRestrictIso (r : R) :
    (restrictScalars.{u, u, u} (Algebra.TensorProduct.includeLeftRingHom :
        P.Ring →+* P.Ring ⊗[k] R)).map (((1 : P.Ring) ⊗ₜ[k] r) • 𝟙 (extensionModule P)) ≫
          (extensionModuleRestrictIso P).hom =
      (extensionModuleRestrictIso P).hom ≫ mulLeftHom P.Ring r := by
  refine ModuleCat.hom_ext (LinearMap.ext fun m ↦ ?_)
  refine (extensionModuleRestrictIso_hom_apply P _).trans
    ((extensionModuleEquiv_smul P ((1 : P.Ring) ⊗ₜ[k] r) m).trans ?_)
  rw [extensionTensorLeft_tmul, map_one, Algebra.TensorProduct.lmul'_apply_tmul, one_mul]
  exact congrArg (r * ·) (extensionModuleRestrictIso_hom_apply P m).symm

end Complex

/-! ### The two actions on the cohomology -/

section Homology

variable [Module.Projective k P.Ring] [Module.Projective k R] (n : ℕ)

omit [Module.Projective k R] in
/-- Multiplication by `z` on the cohomology of $\mathcal T_{R/A}$ is induced by multiplication by
`z` on the tensored bar complex: that multiplication by a scalar on a complex induces the same on
its homology is AxiomMath's `HomologicalComplex.homologyMap_smul_id_of_linear`. -/
lemma smul_id_comp_diagonalBaseChangeHomologyIsoBarComplex (z : R ⊗[k] R) :
    (z • 𝟙 ((DerivedCategory.homologyFunctor _ (-(n : ℤ))).obj (diagonalBaseChange P))) ≫
        (diagonalBaseChangeHomologyIsoBarComplex P n).hom =
      (diagonalBaseChangeHomologyIsoBarComplex P n).hom ≫
        HomologicalComplex.homologyMap (z • 𝟙 (diagonalBaseChangeBarComplex P)) n := by
  rw [HomologicalComplex.homologyMap_smul_id_of_linear]
  exact smul_id_comp_eq_comp_smul_id z _

/-- A diagram chase: an exact functor `F` and a composite `F p ≫ q ≫ s` of morphisms which
intertwine endomorphisms. -/
private lemma map_comp_comp_comp_eq {C D : Type*} [Category* C] [Category* D] (F : C ⥤ D) {X Y : C}
    {Z W : D} {a : X ⟶ X} {p : X ⟶ Y} {b : Y ⟶ Y} (h₁ : a ≫ p = p ≫ b) {q : F.obj Y ⟶ Z}
    {c : Z ⟶ Z} (h₂ : F.map b ≫ q = q ≫ c) {s : Z ⟶ W} {d : W ⟶ W} (h₃ : c ≫ s = s ≫ d) :
    F.map a ≫ F.map p ≫ q ≫ s = (F.map p ≫ q ≫ s) ≫ d := by
  rw [← F.map_comp_assoc, h₁, F.map_comp_assoc, reassoc_of% h₂, h₃, Category.assoc,
    Category.assoc]

/-- Under $H^{-n}(\mathcal T_{R/A}) \cong \operatorname{Tor}^A_n(R, R)$, multiplication by
`r ⊗ 1` is the endomorphism of Tor induced by multiplication by `r` on the first argument. -/
lemma map_smul_comp_diagonalBaseChangeHomologyIsoTor_left (r : R) :
    (restrictScalars.{u, u, u} (algebraMap P.Ring (R ⊗[k] R))).map ((r ⊗ₜ[k] (1 : R)) •
        𝟙 ((DerivedCategory.homologyFunctor _ (-(n : ℤ))).obj (diagonalBaseChange P))) ≫
          (diagonalBaseChangeHomologyIsoTor P n).hom =
      (diagonalBaseChangeHomologyIsoTor P n).hom ≫
        ((Tor (ModuleCat.{u} P.Ring) n).map (mulLeftHom P.Ring r)).app (ModuleCat.of P.Ring R) := by
  rw [diagonalBaseChangeHomologyIsoTor_hom]
  exact map_comp_comp_comp_eq _
    (smul_id_comp_diagonalBaseChangeHomologyIsoBarComplex P n (r ⊗ₜ[k] (1 : R)))
    ((extensionBarResolutionRestrict P).map_homologyMap_comp_mapHomologyIsoLeftDerivedObj_hom _
      (mapHomologicalComplex_mulLeftHom_comp_tensorBarComplexIso P r) n)
    (((Tor (ModuleCat.{u} P.Ring) n).map (mulLeftHom P.Ring r)).naturality
      (extensionModuleRestrictIso P).hom).symm

/-- Under $H^{-n}(\mathcal T_{R/A}) \cong \operatorname{Tor}^A_n(R, R)$, multiplication by
`1 ⊗ r` is the endomorphism of Tor induced by multiplication by `r` on the second argument. -/
lemma map_smul_comp_diagonalBaseChangeHomologyIsoTor_right (r : R) :
    (restrictScalars.{u, u, u} (algebraMap P.Ring (R ⊗[k] R))).map (((1 : R) ⊗ₜ[k] r) •
        𝟙 ((DerivedCategory.homologyFunctor _ (-(n : ℤ))).obj (diagonalBaseChange P))) ≫
          (diagonalBaseChangeHomologyIsoTor P n).hom =
      (diagonalBaseChangeHomologyIsoTor P n).hom ≫
        ((Tor (ModuleCat.{u} P.Ring) n).obj (ModuleCat.of P.Ring R)).map (mulLeftHom P.Ring r) := by
  rw [diagonalBaseChangeHomologyIsoTor_hom]
  exact map_comp_comp_comp_eq _
    (smul_id_comp_diagonalBaseChangeHomologyIsoBarComplex P n ((1 : R) ⊗ₜ[k] r))
    ((extensionBarResolutionRestrict P).map_homologyMap_comp_mapHomologyIsoLeftDerivedObj_of_lift
      _ (extensionBarMul P r) (extensionBarMul_f_zero_comp_π P r)
        (map_extensionBarMul_comp_tensorBarComplexIso P r) n)
    ((Functor.map_comp _ _ _).symm.trans ((congrArg
      ((Tor (ModuleCat.{u} P.Ring) n).obj (ModuleCat.of P.Ring R)).map
        (map_smul_comp_extensionModuleRestrictIso P r)).trans (Functor.map_comp _ _ _)))

/-- **Remark 4.3** (`rmk:bar_notation`), the cohomology as Tor: for a surjection `A → R` of
`k`-algebras and `n ≥ 0`, the isomorphism
$H^{-n}(\mathcal T_{R/A}) \cong \operatorname{Tor}^A_n(R, R)$ is an isomorphism of
`R ⊗[k] R`-modules, where the two actions of `R` on Tor are induced by the two arguments: it sends
the product by `r ⊗ s` to the endomorphism of $\operatorname{Tor}^A_n(R, R)$ induced by
multiplication by `r` on the first argument and by `s` on the second.

Source statement: "for every $n\geq 0$ there is an isomorphism
$H^{-n}(\mathcal{T}_{R/A})\cong\operatorname{Tor}^A_n(R,R)$ of $R\otimes_k R$-modules.  Here the
two actions on Tor are induced by the two arguments."

The isomorphism is `diagonalBaseChangeHomologyIsoTor`, an isomorphism of `A`-modules; Tor is
Mathlib's `CategoryTheory.Tor`.  Here `k` is a commutative ring and `A`, `R` are projective over
`k`, which holds over a field. -/
@[paper Lan26l "rmk:bar_notation" "(Tor)"]
theorem diagonalBaseChangeHomologyIsoTor_hom_tmul_smul (r s : R)
    (x : (DerivedCategory.homologyFunctor (ModuleCat.{u} (R ⊗[k] R)) (-(n : ℤ))).obj
      (diagonalBaseChange P)) :
    (diagonalBaseChangeHomologyIsoTor P n).hom ((r ⊗ₜ[k] s) • x) =
      ((Tor (ModuleCat.{u} P.Ring) n).map (mulLeftHom P.Ring r)).app (ModuleCat.of P.Ring R)
        (((Tor (ModuleCat.{u} P.Ring) n).obj (ModuleCat.of P.Ring R)).map (mulLeftHom P.Ring s)
          ((diagonalBaseChangeHomologyIsoTor P n).hom x)) := by
  have h₁ : (r ⊗ₜ[k] s) • x = (r ⊗ₜ[k] (1 : R)) • ((1 : R) ⊗ₜ[k] s) • x := by
    rw [smul_smul, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
  have h₂ := ConcreteCategory.congr_hom (map_smul_comp_diagonalBaseChangeHomologyIsoTor_left P n r)
    (((1 : R) ⊗ₜ[k] s) • x)
  have h₃ := ConcreteCategory.congr_hom (map_smul_comp_diagonalBaseChangeHomologyIsoTor_right P n s)
    x
  rw [h₁]
  exact h₂.trans (congrArg _ h₃)

end Homology

end DCAG.CompleteIntersection
