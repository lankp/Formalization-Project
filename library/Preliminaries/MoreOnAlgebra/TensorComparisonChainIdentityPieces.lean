/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/Dualizing/BaseChangeComparison/TensorComparisonChainIdentityPieces.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names, proofs, docstrings.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DualizingComplexes.Dualizing.BaseChangeComparison.AlgebraBaseChangeResolution
public import Preliminaries.Categories.Adjunction.BaseChangeSquare
public import Preliminaries.Categories.Adjunction.UniqueCompApp
public import Preliminaries.MoreOnAlgebra.BaseChangeSquareModels
public import Preliminaries.MoreOnAlgebra.ComparisonSquareOfProjection
public import Preliminaries.MoreOnAlgebra.HomRestrictScalarsComponent
public import Preliminaries.MoreOnAlgebra.KFlatKInjectiveJoin
public import Preliminaries.MoreOnAlgebra.TensorBaseChangeIdentification
public import Preliminaries.MoreOnAlgebra.TensorBaseChangeUnitChainValue
public import Preliminaries.MoreOnAlgebra.Tor.InDegree

/-!
# Values on pure tensors for the base change of a derived tensor product

Let `R → A` and `R → R'` be homomorphisms of commutative rings, and `P` a K-flat resolution of `A`
over `R`. The compatibility of derived tensor products with base change comes down to an equation
between two chain maps of complexes of `R'`-modules. This file computes the maps that compose the
two sides on pure tensors.

## Main definitions

* `Dualizing.bcTmul`, `Dualizing.bcTmulC`: a pure tensor as an element of an extension of scalars.
* `Dualizing.chainBaseChangeComparison`: the map `R' ⊗_R X ⟶ (A ⊗_R R') ⊗_A X` for a complex `X`.
* `Dualizing.chainExtendScalarsSwap`: the isomorphism
  `(A ⊗_R R') ⊗_A (A ⊗_R K) ≅ (A ⊗_R R') ⊗_{R'} (R' ⊗_R K)`.

## Main results

* `Dualizing.extendScalars_tensor_hom_ext`: a map out of a tensor product of extensions of scalars
  is determined by its values on `(1 ⊗ m) ⊗ (1 ⊗ n)`.
* `Dualizing.chainIdentity_piece₁`, `Dualizing.chainIdentity_piece₂`,
  `Dualizing.chainIdentity_piece₄`, `Dualizing.chainIdentity_rhs`: the values of the maps in the
  equation.

## References

* [Stacks Project, Tag 0E2A](https://stacks.math.columbia.edu/tag/0E2A)
* [Stacks Project, Tag 0661](https://stacks.math.columbia.edu/tag/0661)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Functor CategoryTheory.Limits DCAG.DerivedHom
open CochainComplex.DerivedExtensionScalars CochainComplex.DerivedTensor
open scoped ChangeOfRings

attribute [local instance] HasDerivedCategory.standard

namespace Dualizing

universe uR uA uRp v

attribute [local instance] Algebra.TensorProduct.rightAlgebra
attribute [local instance] extendScalarsAdditiveOfRingHom

variable {R : Type uR} {A : Type uA} {R' : Type uRp} [CommRing R] [CommRing A] [CommRing R']
  [Algebra R A] [Algebra R R']
  (hTor : RingTheory.TorIndependence.TorIndependent R A R')
  (baseChangeR :
    DerivedCategory (ModuleCat.{max v uR uA uRp} R) ⥤
      DerivedCategory (ModuleCat.{max v uR uA uRp} R'))
  (comparisonR :
    DerivedCategory.Q ⋙ baseChangeR ⟶
      (ModuleCat.extendScalars.{uR, uRp, max v uR uA uRp}
        (algebraMap R R')).mapHomologicalComplex (ComplexShape.up ℤ) ⋙ DerivedCategory.Q)
  (baseChangeA :
    DerivedCategory (ModuleCat.{max v uR uA uRp} A) ⥤
      DerivedCategory (ModuleCat.{max v uR uA uRp} (TensorProduct R A R')))
  (comparisonA :
    DerivedCategory.Q ⋙ baseChangeA ⟶
      (ModuleCat.extendScalars.{uA, max uA uRp, max v uR uA uRp}
        (algebraMap A (TensorProduct R A R'))).mapHomologicalComplex
          (ComplexShape.up ℤ) ⋙ DerivedCategory.Q)

variable [hA : baseChangeA.IsLeftDerivedFunctor comparisonA
    (HomologicalComplex.quasiIso (ModuleCat.{max v uR uA uRp} A) (ComplexShape.up ℤ))]
  [hR : baseChangeR.IsLeftDerivedFunctor comparisonR
    (HomologicalComplex.quasiIso (ModuleCat.{max v uR uA uRp} R) (ComplexShape.up ℤ))]

variable (P : CochainComplex (ModuleCat.{max v uR uA uRp} R) ℤ)
  (hP : CochainComplex.KFlat.{uR, max v uA uRp} P)
  (p : P ⟶ algebraComplex.{max v uRp} (algebraMap R A)) [QuasiIso p]

/-- The value of a composition of two homomorphisms of modules on an element, from the values of the
two. -/
theorem hom_comp_apply_eq_of_eq {T : Type*} [Ring T] {X₀ X₁ X₂ : ModuleCat T}
    {f₀ : X₀ ⟶ X₁} {f₁ : X₁ ⟶ X₂} {y : X₀} {w₁ : X₁} {w₂ : X₂}
    (h₁ : f₀.hom y = w₁) (h₂ : f₁.hom w₁ = w₂) :
    (f₀ ≫ f₁).hom y = w₂ := by
  subst h₁ h₂
  rfl

section ExtendScalarsComp

/-- The pure tensor `t ⊗ m`, as an element of the extension of scalars of `M`. -/
def bcTmul {S : Type uR} {T : Type uA} [CommRing S] [CommRing T] (f : S →+* T)
    {M : ModuleCat.{v} S} (t : T) (m : M) :
    (ModuleCat.extendScalars.{uR, uA, v} f).obj M :=
  t ⊗ₜ[S, f] m

section BcTmul

variable {S : Type uR} {T : Type uA} [CommRing S] [CommRing T] (f : S →+* T)
  {M : ModuleCat.{v} S}

/-- Scalar multiplication by `T` on a pure tensor: `t • (t' ⊗ m) = (t * t') ⊗ m`. -/
theorem bcTmul_smul (t t' : T) (m : M) :
    t • bcTmul.{uR, uA, v} f t' m = bcTmul.{uR, uA, v} f (t * t') m :=
  rfl

/-- A scalar `s : S` moves across a pure tensor: `t ⊗ (s • m) = (f s * t) ⊗ m`. -/
theorem bcTmul_smul_right (t : T) (s : S) (m : M) :
    bcTmul.{uR, uA, v} f t (s • m) = bcTmul.{uR, uA, v} f (f s * t) m := by
  have key : ∀ (t' : (ModuleCat.restrictScalars.{uA, uR, uA} f).obj (ModuleCat.of T T))
      (x : M), (t' ⊗ₜ[S] (s • x) : TensorProduct S _ _) = (s • t') ⊗ₜ[S] x :=
    fun t' x ↦ TensorProduct.tmul_smul s t' x
  exact key t m

/-- A pure tensor `t ⊗ m` equals `t • (1 ⊗ m)`. -/
theorem bcTmul_eq_smul (t : T) (m : M) :
    bcTmul.{uR, uA, v} f t m = t • bcTmul.{uR, uA, v} f 1 m := by
  rw [bcTmul_smul, mul_one]

/-- The base change of a linear map `g : M ⟶ N` carries `t ⊗ m` to `t ⊗ g m`. -/
theorem extendScalars_map_bcTmul {N : ModuleCat.{v} S} (g : M ⟶ N) (t : T) (m : M) :
    ((ModuleCat.extendScalars.{uR, uA, v} f).map g).hom (bcTmul.{uR, uA, v} f t m) =
      bcTmul.{uR, uA, v} f t (g.hom m) :=
  rfl

end BcTmul

/-- The pure tensor `t ⊗ m`, as an element of a term of the extension of scalars of a complex. -/
def bcTmulC {S : Type uR} {T : Type uA} [CommRing S] [CommRing T] (f : S →+* T)
    (X : CochainComplex (ModuleCat.{v} S) ℤ) (i : ℤ) (t : T) (m : X.X i) :
    (((ModuleCat.extendScalars.{uR, uA, v} f).mapHomologicalComplex
      (ComplexShape.up ℤ)).obj X).X i :=
  bcTmul.{uR, uA, v} f t m

/-- The termwise base change of a chain map `φ` carries `t ⊗ m` in degree `i` to `t ⊗ φ.f i m`. -/
theorem mapHomologicalComplex_map_f_bcTmulC {S : Type uR} {T : Type uA} [CommRing S] [CommRing T]
    (f : S →+* T) {X Y : CochainComplex (ModuleCat.{v} S) ℤ} (φ : X ⟶ Y) (i : ℤ) (t : T)
    (m : X.X i) :
    ((((ModuleCat.extendScalars.{uR, uA, v} f).mapHomologicalComplex (ComplexShape.up ℤ)).map
        φ).f i).hom (bcTmulC.{uR, uA, v} f X i t m) =
      bcTmulC.{uR, uA, v} f Y i t ((φ.f i).hom m) :=
  rfl

variable {R₀ : Type uR} {A₀ : Type uA} {B₀ : Type uRp} [CommRing R₀] [CommRing A₀] [CommRing B₀]

/-- The composition isomorphism of extensions of scalars on a pure tensor:
`x ⊗ m ↦ x ⊗ (1 ⊗ m)`. -/
theorem extendScalarsComp_hom_app_bcTmul (f : R₀ →+* A₀) (g : A₀ →+* B₀)
    (M : ModuleCat.{max v uR uA uRp} R₀) (x : B₀) (m : M) :
    ((ModuleCat.extendScalarsCompLarge.{uR, uA, uRp, v} f g).hom.app
        M).hom (bcTmul.{uR, uRp, max v uR uA uRp} (g.comp f) x m) =
      bcTmul.{uA, uRp, max v uR uA uRp} g x (bcTmul.{uR, uA, max v uR uA uRp} f 1 m) := by
  have h₁ := ConcreteCategory.congr_hom
    (ModuleCat.unit_extendScalarsCompLarge.{uR, uA, uRp, v} f g M) m
  have h₂ : ((ModuleCat.extendScalarsCompLarge.{uR, uA, uRp, v}
      f g).hom.app M).hom (bcTmul.{uR, uRp, max v uR uA uRp} (g.comp f) 1 m) =
      bcTmul.{uA, uRp, max v uR uA uRp} g 1 (bcTmul.{uR, uA, max v uR uA uRp} f 1 m) := h₁
  rw [bcTmul_eq_smul, _root_.map_smul, h₂, bcTmul_smul, mul_one]

/-- The inverse of the composition isomorphism on a pure tensor: `x ⊗ (a ⊗ m) ↦ x g(a) ⊗ m`. -/
theorem extendScalarsComp_inv_app_bcTmul (f : R₀ →+* A₀) (g : A₀ →+* B₀)
    (M : ModuleCat.{max v uR uA uRp} R₀) (x : B₀) (a : A₀) (m : M) :
    ((ModuleCat.extendScalarsCompLarge.{uR, uA, uRp, v} f g).inv.app
        M).hom (bcTmul.{uA, uRp, max v uR uA uRp} g x (bcTmul.{uR, uA, max v uR uA uRp} f a m)) =
      bcTmul.{uR, uRp, max v uR uA uRp} (g.comp f) (x * g a) m := by
  have h : ((ModuleCat.extendScalarsCompLarge.{uR, uA, uRp, v}
      f g).hom.app M).hom (bcTmul.{uR, uRp, max v uR uA uRp} (g.comp f) (x * g a) m) =
      bcTmul.{uA, uRp, max v uR uA uRp} g x (bcTmul.{uR, uA, max v uR uA uRp} f a m) := by
    rw [extendScalarsComp_hom_app_bcTmul, bcTmul_eq_smul f a, bcTmul_smul_right, mul_comm]
  rw [← h]
  exact ConcreteCategory.congr_hom
    (((ModuleCat.extendScalarsCompLarge.{uR, uA, uRp, v}
      f g).app M).hom_inv_id) _

/-- The isomorphism of an iterated extension of scalars with one extension carries `x ⊗ (a ⊗ m)` to
`x h(a) ⊗ m`. -/
theorem extendScalarsCompInvOfEq_app_bcTmul (f : R₀ →+* A₀) (h : A₀ →+* B₀) (hc : R₀ →+* B₀)
    (hfh : h.comp f = hc) (M : ModuleCat.{max v uR uA uRp} R₀) (x : B₀) (a : A₀) (m : M) :
    ((RingTheory.TorIndependence.extendScalarsCompInvOfEq.{uR, uA, uRp, v} f h hc hfh).app
        M).hom (bcTmul.{uA, uRp, max v uR uA uRp} h x (bcTmul.{uR, uA, max v uR uA uRp} f a m)) =
      bcTmul.{uR, uRp, max v uR uA uRp} hc (x * h a) m := by
  subst hfh
  simp only [RingTheory.TorIndependence.extendScalarsCompInvOfEq, eqToHom_refl,
    Category.comp_id]
  exact extendScalarsComp_inv_app_bcTmul f h M x a m

/-- The inverse of `extendScalarsCompIsoOfEq` carries `y ⊗ m` to `y ⊗ (1 ⊗ m)`. -/
theorem extendScalarsCompIsoOfEq_inv_app_bcTmul (f : R₀ →+* A₀) (h : A₀ →+* B₀) (hc : R₀ →+* B₀)
    (hfh : h.comp f = hc) (M : ModuleCat.{max v uR uA uRp} R₀) (y : B₀) (m : M) :
    ((extendScalarsCompIsoOfEq.{uR, uA, uRp, v} f h hc hfh).inv.app M).hom
        (bcTmul.{uR, uRp, max v uR uA uRp} hc y m) =
      bcTmul.{uA, uRp, max v uR uA uRp} h y (bcTmul.{uR, uA, max v uR uA uRp} f 1 m) := by
  subst hfh
  simp only [extendScalarsCompIsoOfEq, Iso.trans_inv, eqToIso_refl, Iso.refl_inv,
    Iso.symm_inv, Category.id_comp]
  exact extendScalarsComp_hom_app_bcTmul f h M y m

end ExtendScalarsComp

section ChainProjection

variable {S : Type uR} {T : Type uA} [CommRing S] [CommRing T] (φ : S →+* T)
  (K : CochainComplex (ModuleCat.{max v uR uA} S) ℤ)

/-- The component of `extendRestrictComplexIso` in degree `n` is `t ⊗ m ↦ m ⊗ t`, followed by the
inclusion of the summand of bidegree `(n, 0)`. -/
theorem extendRestrictComplexIso_hom_f (n : ℤ) :
    haveI := moduleTensor_flip_obj_additive.{max v uR uA, uR} (algebraModule.{v} φ)
    (extendRestrictComplexIso.{v} φ K).hom.f n =
      (extendRestrictFlipIso.{v} φ).hom.app (K.X n) ≫
        ((CochainComplex.Tor.moduleTensorBifunctor.{uR, max v uR uA} S).obj (K.X n)).map
          (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 (algebraModule.{v} φ)).inv ≫
        HomologicalComplex.singleRightι
            (CochainComplex.Tor.moduleTensorBifunctor.{uR, max v uR uA} S) K
          (algebraModule.{v} φ) n :=
  rfl

/-- The value of `extendRestrictComplexIso` on a pure tensor. -/
theorem extendRestrictComplexIso_hom_f_tmul (n : ℤ) (t : T) (m : K.X n) :
    haveI := moduleTensor_flip_obj_additive.{max v uR uA, uR} (algebraModule.{v} φ)
    letI := φ.toModule
    ((extendRestrictComplexIso.{v} φ K).hom.f n).hom (t ⊗ₜ[S] m) =
      (HomologicalComplex.singleRightι
          (CochainComplex.Tor.moduleTensorBifunctor.{uR, max v uR uA} S) K
          (algebraModule.{v} φ) n).hom
        (m ⊗ₜ[S] (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0
          (algebraModule.{v} φ)).inv.hom (ULift.up t : ULift.{max v uR uA} T)) := by
  exact ConcreteCategory.congr_hom (extendRestrictComplexIso_hom_f φ K n)
    (bcTmul.{uR, uA, max v uR uA} φ t m)

/-- The value of the inverse of `extendRestrictComplexIso` on the summand of bidegree `(n, 0)`. -/
theorem extendRestrictComplexIso_inv_f_singleRightι (n : ℤ) (m : K.X n)
    (x : ((algebraComplex.{v} φ).X 0 : Type _)) :
    haveI := moduleTensor_flip_obj_additive.{max v uR uA, uR} (algebraModule.{v} φ)
    letI := φ.toModule
    ((extendRestrictComplexIso.{v} φ K).inv.f n).hom
        ((HomologicalComplex.singleRightι
            (CochainComplex.Tor.moduleTensorBifunctor.{uR, max v uR uA} S) K
          (algebraModule.{v} φ) n).hom (m ⊗ₜ[S] x)) =
      (((HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0
          (algebraModule.{v} φ)).hom.hom x).down : T) ⊗ₜ[S] m := by
  have := moduleTensor_flip_obj_additive.{max v uR uA, uR} (algebraModule.{v} φ)
  let := φ.toModule
  have hy : ((extendRestrictComplexIso.{v} φ K).hom.f n).hom
        ((((HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0
          (algebraModule.{v} φ)).hom.hom x).down : T) ⊗ₜ[S] m) =
      (HomologicalComplex.singleRightι
          (CochainComplex.Tor.moduleTensorBifunctor.{uR, max v uR uA} S)
        K (algebraModule.{v} φ) n).hom (m ⊗ₜ[S] x) := by
    rw [extendRestrictComplexIso_hom_f_tmul]
    congr 2
  rw [← hy]
  have h := HomologicalComplex.congr_hom (extendRestrictComplexIso.{v} φ K).hom_inv_id n
  rw [HomologicalComplex.comp_f, HomologicalComplex.id_f] at h
  exact ConcreteCategory.congr_hom h _

/-- The value of the inverse of `extendRestrictComplexIso`, as an element `bcTmul`. -/
theorem extendRestrictComplexIso_inv_f_singleRightι_bcTmul (n : ℤ) (m : K.X n)
    (x : ((algebraComplex.{v} φ).X 0 : Type _)) :
    haveI := moduleTensor_flip_obj_additive.{max v uR uA, uR} (algebraModule.{v} φ)
    ((extendRestrictComplexIso.{v} φ K).inv.f n).hom
        ((HomologicalComplex.singleRightι
            (CochainComplex.Tor.moduleTensorBifunctor.{uR, max v uR uA} S) K
          (algebraModule.{v} φ) n).hom (m ⊗ₜ[S] x)) =
      bcTmul.{uR, uA, max v uR uA} φ (((HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0
          (algebraModule.{v} φ)).hom.hom x).down : T) m :=
  extendRestrictComplexIso_inv_f_singleRightι φ K n m x

/-- The value of `extendRestrictComplexIso` on an element `bcTmul`. -/
theorem extendRestrictComplexIso_hom_f_bcTmul (n : ℤ) (t : T) (m : K.X n) :
    haveI := moduleTensor_flip_obj_additive.{max v uR uA, uR} (algebraModule.{v} φ)
    ((extendRestrictComplexIso.{v} φ K).hom.f n).hom (bcTmul.{uR, uA, max v uR uA} φ t m) =
      (HomologicalComplex.singleRightι
          (CochainComplex.Tor.moduleTensorBifunctor.{uR, max v uR uA} S) K
          (algebraModule.{v} φ) n).hom
        (m ⊗ₜ[S] (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0
          (algebraModule.{v} φ)).inv.hom (ULift.up t : ULift.{max v uR uA} T)) :=
  extendRestrictComplexIso_hom_f_tmul φ K n t m

end ChainProjection

/-- Two maps out of `(T ⊗ M) ⊗_T (T ⊗ N)` agree as soon as they agree on `(1 ⊗ m) ⊗ (1 ⊗ n)`. -/
theorem extendScalars_tensor_hom_ext.{u₁, u₂, w} {S : Type u₁} {T : Type u₂} [CommRing S]
    [CommRing T] (f : S →+* T) {M N : ModuleCat.{max u₁ u₂ w} S}
    {Z : ModuleCat.{max u₁ u₂ w} T}
    (α β : ((CochainComplex.Tor.moduleTensorBifunctor.{u₂, max u₁ w} T).obj
        ((ModuleCat.extendScalars.{u₁, u₂, max u₁ u₂ w} f).obj M)).obj
        ((ModuleCat.extendScalars.{u₁, u₂, max u₁ u₂ w} f).obj N) ⟶ Z)
    (h : ∀ (m : M) (x : N), α.hom (bcTmul.{u₁, u₂, max u₁ u₂ w} f 1 m ⊗ₜ[T]
        bcTmul.{u₁, u₂, max u₁ u₂ w} f 1 x) =
      β.hom (bcTmul.{u₁, u₂, max u₁ u₂ w} f 1 m ⊗ₜ[T]
        bcTmul.{u₁, u₂, max u₁ u₂ w} f 1 x)) :
    α = β := by
  have h₁ : ∀ (m : M) (y' : (ModuleCat.extendScalars.{u₁, u₂, max u₁ u₂ w} f).obj N),
      α (((1 : T) ⊗ₜ[S, f] m) ⊗ₜ[T] y') = β (((1 : T) ⊗ₜ[S, f] m) ⊗ₜ[T] y') := by
    intro m y'
    have := ModuleCat.ExtendScalars.hom_ext
      (α := ModuleCat.ofHom (X := (ModuleCat.extendScalars.{u₁, u₂, max u₁ u₂ w} f).obj N)
        (Y := Z) (α.hom ∘ₗ TensorProduct.mk T
          ((ModuleCat.extendScalars.{u₁, u₂, max u₁ u₂ w} f).obj M)
          ((ModuleCat.extendScalars.{u₁, u₂, max u₁ u₂ w} f).obj N) ((1 : T) ⊗ₜ[S, f] m)))
      (β := ModuleCat.ofHom (X := (ModuleCat.extendScalars.{u₁, u₂, max u₁ u₂ w} f).obj N)
        (Y := Z) (β.hom ∘ₗ TensorProduct.mk T
          ((ModuleCat.extendScalars.{u₁, u₂, max u₁ u₂ w} f).obj M)
          ((ModuleCat.extendScalars.{u₁, u₂, max u₁ u₂ w} f).obj N) ((1 : T) ⊗ₜ[S, f] m)))
      (fun x ↦ h m x)
    exact congrArg (fun φ ↦ φ.hom y') this
  apply ModuleCat.hom_ext
  apply TensorProduct.ext'
  intro y y'
  have := ModuleCat.ExtendScalars.hom_ext
    (α := ModuleCat.ofHom (X := (ModuleCat.extendScalars.{u₁, u₂, max u₁ u₂ w} f).obj M)
      (Y := Z) (α.hom ∘ₗ (TensorProduct.mk T
        ((ModuleCat.extendScalars.{u₁, u₂, max u₁ u₂ w} f).obj M)
        ((ModuleCat.extendScalars.{u₁, u₂, max u₁ u₂ w} f).obj N)).flip y'))
    (β := ModuleCat.ofHom (X := (ModuleCat.extendScalars.{u₁, u₂, max u₁ u₂ w} f).obj M)
      (Y := Z) (β.hom ∘ₗ (TensorProduct.mk T
        ((ModuleCat.extendScalars.{u₁, u₂, max u₁ u₂ w} f).obj M)
        ((ModuleCat.extendScalars.{u₁, u₂, max u₁ u₂ w} f).obj N)).flip y'))
    (fun m ↦ h₁ m y')
  exact congrArg (fun φ ↦ φ.hom y) this

/-- Two maps out of the tensor product of a term of `T ⊗ X` and a term of `T ⊗ Y` agree as soon as
they agree on `(1 ⊗ m) ⊗ (1 ⊗ n)`. -/
theorem extendScalars_tensor_hom_ext_complex.{u₁, u₂, w} {S : Type u₁} {T : Type u₂} [CommRing S]
    [CommRing T] (f : S →+* T) (X Y : CochainComplex (ModuleCat.{max u₁ u₂ w} S) ℤ) (a b : ℤ)
    {Z : ModuleCat.{max u₁ u₂ w} T}
    (α β : ((CochainComplex.Tor.moduleTensorBifunctor.{u₂, max u₁ w} T).obj
        ((((ModuleCat.extendScalars.{u₁, u₂, max u₁ u₂ w} f).mapHomologicalComplex
          (ComplexShape.up ℤ)).obj X).X a)).obj
        ((((ModuleCat.extendScalars.{u₁, u₂, max u₁ u₂ w} f).mapHomologicalComplex
          (ComplexShape.up ℤ)).obj Y).X b) ⟶ Z)
    (h : ∀ (m : X.X a) (x : Y.X b),
      α.hom (bcTmulC.{u₁, u₂, max u₁ u₂ w} f X a 1 m ⊗ₜ[T]
        bcTmulC.{u₁, u₂, max u₁ u₂ w} f Y b 1 x) =
      β.hom (bcTmulC.{u₁, u₂, max u₁ u₂ w} f X a 1 m ⊗ₜ[T]
        bcTmulC.{u₁, u₂, max u₁ u₂ w} f Y b 1 x)) :
    α = β :=
  extendScalars_tensor_hom_ext.{u₁, u₂, w} f α β h

/-- The base change `R' ⊗_R M ⟶ (A ⊗_R R') ⊗_A M` carries `1 ⊗ m` to `1 ⊗ m`. -/
theorem derivedBaseChangeComparison_fst_app_bcTmul (M : ModuleCat.{max v uR uA uRp} A) (m : M) :
    ((RingTheory.TorIndependence.derivedBaseChangeComparison
        (algebraMap R A) (algebraMap R R')
        (algebraMap A (TensorProduct R A R')) (algebraMap R' (TensorProduct R A R'))
        ((IsScalarTower.algebraMap_eq R A (TensorProduct R A R')).symm.trans
          (IsScalarTower.algebraMap_eq R R' (TensorProduct R A R')))
        baseChangeR baseChangeA comparisonR comparisonA).1.app M).hom
      (bcTmul.{uR, uRp, max v uR uA uRp}
        (M := (ModuleCat.restrictScalars.{max v uR uA uRp} (algebraMap R A)).obj M)
        (algebraMap R R') 1 m) =
      bcTmul.{uA, max uA uRp, max v uR uA uRp} (algebraMap A (TensorProduct R A R')) 1 m := by
  have := ModuleCat.instIsLeftAdjointExtendScalars.{uR, uRp, max v uR uA uRp} (algebraMap R R')
  have := ModuleCat.instIsLeftAdjointExtendScalars.{uA, max uA uRp, max v uR uA uRp}
    (algebraMap A (TensorProduct R A R'))
  exact (RingTheory.TorIndependence.derivedBaseChangeComparison_fst_app_tmul.{uR, uA, uRp,
    max uA uRp, v} _ _ _ _ _ _ _ _ _ M 1 m).trans
      (congrArg (fun t ↦ bcTmul.{uA, max uA uRp, max v uR uA uRp}
        (algebraMap A (TensorProduct R A R')) t m) (map_one _))

/-- In degree zero `algebraBaseChangeChain` carries `1 ⊗ a` to `a ⊗ 1 ∈ A ⊗_R R'`. -/
theorem algebraBaseChangeChain_f_zero_bcTmul
    (x : ((algebraComplex.{max v uRp} (algebraMap R A)).X 0 : Type _)) :
    ((algebraBaseChangeChain.{uR, uA, uRp, v} baseChangeR comparisonR baseChangeA
        comparisonA).f 0).hom (bcTmul.{uR, uRp, max v uR uA uRp} (algebraMap R R') 1 x) =
      (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0
        ((ModuleCat.restrictScalars.{max v uR uA uRp} (algebraMap R' (TensorProduct R A R'))).obj
          (ModuleCat.of (TensorProduct R A R')
            (ULift.{max v uR uA uRp} (TensorProduct R A R'))))).inv.hom
        (ULift.up (algebraMap A (TensorProduct R A R')
          ((HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0
            (algebraModule.{max v uRp} (algebraMap R A))).hom.hom x).down)) := by
  refine hom_comp_apply_eq_of_eq rfl (hom_comp_apply_eq_of_eq
    (derivedBaseChangeComparison_fst_app_bcTmul.{uR, uA, uRp, v} baseChangeR comparisonR baseChangeA
      comparisonA _ _) ?_)
  exact congrArg (fun r ↦ (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0
    ((ModuleCat.restrictScalars.{max v uR uA uRp} (algebraMap R' (TensorProduct R A R'))).obj
      (ModuleCat.of (TensorProduct R A R')
        (ULift.{max v uR uA uRp} (TensorProduct R A R'))))).inv.hom (ULift.up r)) (mul_one _)

/-- The map of tensor products of complexes given by `f₁` and `f₂` carries `x ⊗ y` to `f₁ x ⊗ f₂ y`.
-/
theorem mapBifunctorMap_f_ι_tmul.{u₁, w₁} {S : Type u₁} [CommRing S]
    {K₁ K₂ L₁ L₂ : CochainComplex (ModuleCat.{max u₁ w₁} S) ℤ} (f₁ : K₁ ⟶ K₂) (f₂ : L₁ ⟶ L₂)
    (a b n : ℤ) (hab : (ComplexShape.up ℤ).π (ComplexShape.up ℤ) (ComplexShape.up ℤ) (a, b) = n)
    (x : K₁.X a) (y : L₁.X b) :
    ((HomologicalComplex.mapBifunctorMap f₁ f₂ (CochainComplex.Tor.moduleTensorBifunctor.{u₁, w₁} S)
        (ComplexShape.up ℤ)).f n).hom
      ((HomologicalComplex.ιMapBifunctor K₁ L₁ (CochainComplex.Tor.moduleTensorBifunctor.{u₁, w₁} S)
        (ComplexShape.up ℤ) a b n hab).hom (x ⊗ₜ[S] y)) =
      (HomologicalComplex.ιMapBifunctor K₂ L₂ (CochainComplex.Tor.moduleTensorBifunctor.{u₁, w₁} S)
        (ComplexShape.up ℤ) a b n hab).hom ((f₁.f a).hom x ⊗ₜ[S] (f₂.f b).hom y) := by
  have h := ConcreteCategory.congr_hom
    (HomologicalComplex.ι_mapBifunctorMap f₁ f₂
        (CochainComplex.Tor.moduleTensorBifunctor.{u₁, w₁} S)
      (ComplexShape.up ℤ) a b n hab) (x ⊗ₜ[S] y)
  exact h

/-- The base change map `R' ⊗_R X ⟶ (A ⊗_R R') ⊗_A X` for a complex `X` of `A`-modules. -/
def chainBaseChangeComparison (X : CochainComplex (ModuleCat.{max v uR uA uRp} A) ℤ) :
    ((ModuleCat.extendScalars.{uR, uRp, max v uR uA uRp} (algebraMap R R')).mapHomologicalComplex
        (ComplexShape.up ℤ)).obj
      (((ModuleCat.restrictScalars.{max v uR uA uRp} (algebraMap R A)).mapHomologicalComplex
        (ComplexShape.up ℤ)).obj X) ⟶
    ((ModuleCat.restrictScalars.{max v uR uA uRp}
        (Algebra.TensorProduct.includeRight :
          R' →ₐ[R] TensorProduct R A R').toRingHom).mapHomologicalComplex
        (ComplexShape.up ℤ)).obj
      (((ModuleCat.extendScalars.{uA, max uA uRp, max v uR uA uRp}
        (algebraMap A (TensorProduct R A R'))).mapHomologicalComplex (ComplexShape.up ℤ)).obj X) :=
  (NatTrans.mapHomologicalComplex
    (RingTheory.TorIndependence.derivedBaseChangeComparison
      (algebraMap R A) (algebraMap R R')
      (algebraMap A (TensorProduct R A R')) (algebraMap R' (TensorProduct R A R'))
      ((IsScalarTower.algebraMap_eq R A (TensorProduct R A R')).symm.trans
        (IsScalarTower.algebraMap_eq R R' (TensorProduct R A R')))
      baseChangeR baseChangeA comparisonR comparisonA).1
    (ComplexShape.up ℤ)).app X

/-- The isomorphism `(A ⊗_R R') ⊗_A (A ⊗_R K) ⟶ (A ⊗_R R') ⊗_{R'} (R' ⊗_R K)` for a complex `K` of
`R`-modules. -/
def chainExtendScalarsSwap (K : CochainComplex (ModuleCat.{max v uR uA uRp} R) ℤ) :
    ((ModuleCat.extendScalars.{uA, max uA uRp, max v uR uA uRp}
        (algebraMap A (TensorProduct R A R'))).mapHomologicalComplex (ComplexShape.up ℤ)).obj
      (((ModuleCat.extendScalars.{uR, uA, max v uR uA uRp} (algebraMap R A)).mapHomologicalComplex
        (ComplexShape.up ℤ)).obj K) ⟶
    ((ModuleCat.extendScalars.{uRp, max uA uRp, max v uR uA uRp}
        (Algebra.TensorProduct.includeRight :
          R' →ₐ[R] TensorProduct R A R').toRingHom).mapHomologicalComplex
        (ComplexShape.up ℤ)).obj
      (((ModuleCat.extendScalars.{uR, uRp, max v uR uA uRp} (algebraMap R R')).mapHomologicalComplex
        (ComplexShape.up ℤ)).obj K) :=
  (NatTrans.mapHomologicalComplex
      (RingTheory.TorIndependence.extendScalarsCompInvOfEq.{uR, uA, max uA uRp, max v uRp}
        (algebraMap R A)
        (algebraMap A (TensorProduct R A R')) (algebraMap R (TensorProduct R A R'))
        algebraMap_tensorProduct_comp_left) (ComplexShape.up ℤ)).app K ≫
    ((NatIso.mapHomologicalComplex
      (extendScalarsCompIsoOfEq.{uR, uRp, max uA uRp, max v uA} (algebraMap R R')
        (Algebra.TensorProduct.includeRight :
          R' →ₐ[R] TensorProduct R A R').toRingHom
        (algebraMap R (TensorProduct R A R')) algebraMap_tensorProduct_comp_right)
      (ComplexShape.up ℤ)).app K).inv

omit [QuasiIso p] in
/-- The value of `K ⊗ P ⟶ K ⊗ A ≅ A ⊗_R K`, after extension of scalars to `R'`, on a pure tensor of
bidegree `(a, 0)`. -/
theorem chainIdentity_piece₁ (K : CochainComplex (ModuleCat.{max v uR uA uRp} R) ℤ) (a : ℤ)
    (hab : (ComplexShape.up ℤ).π (ComplexShape.up ℤ) (ComplexShape.up ℤ) (a, 0) = a)
    (k : K.X a) (z : P.X 0) :
    ((((ModuleCat.extendScalars.{uR, uRp, max v uR uA uRp}
          (algebraMap R R')).mapHomologicalComplex
          (ComplexShape.up ℤ)).map
        (HomologicalComplex.mapBifunctorMap (𝟙 K) p
            (CochainComplex.Tor.moduleTensorBifunctor.{uR, max (max v uRp) uR uA} R)
          (ComplexShape.up ℤ) ≫
          (extendRestrictComplexIso.{max v uRp} (algebraMap R A) K).inv)).f a).hom
        (bcTmulC.{uR, uRp, max v uR uA uRp} (algebraMap R R')
          (HomologicalComplex.mapBifunctor K P
              (CochainComplex.Tor.moduleTensorBifunctor.{uR, max (max v uRp) uR uA} R)
            (ComplexShape.up ℤ)) a 1
          ((HomologicalComplex.ιMapBifunctor K P
              (CochainComplex.Tor.moduleTensorBifunctor.{uR, max (max v uRp) uR uA} R)
            (ComplexShape.up ℤ) a 0 a hab).hom (k ⊗ₜ[R] z))) =
      bcTmulC.{uR, uRp, max v uR uA uRp} (algebraMap R R')
        (((ModuleCat.restrictScalars.{max v uR uA uRp} (algebraMap R A)).mapHomologicalComplex
          (ComplexShape.up ℤ)).obj
          (((ModuleCat.extendScalars.{uR, uA, max v uR uA uRp}
            (algebraMap R A)).mapHomologicalComplex (ComplexShape.up ℤ)).obj K)) a 1
        (bcTmul.{uR, uA, max v uR uA uRp} (algebraMap R A)
          ((HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0
            (algebraModule.{max v uRp} (algebraMap R A))).hom.hom ((p.f 0).hom z)).down k) := by
  rw [mapHomologicalComplex_map_f_bcTmulC, HomologicalComplex.comp_f, ModuleCat.hom_comp,
    LinearMap.comp_apply, mapBifunctorMap_f_ι_tmul, HomologicalComplex.id_f, ModuleCat.id_apply]
  rw [show HomologicalComplex.ιMapBifunctor K (algebraComplex.{max v uRp} (algebraMap R A))
      (CochainComplex.Tor.moduleTensorBifunctor.{uR, max (max v uRp) uR uA} R) (ComplexShape.up ℤ)
          a 0 a hab =
    HomologicalComplex.singleRightι
        (CochainComplex.Tor.moduleTensorBifunctor.{uR, max (max v uRp) uR uA} R) K
      (algebraModule.{max v uRp} (algebraMap R A)) a from rfl,
    extendRestrictComplexIso_inv_f_singleRightι_bcTmul]

/-- The value of `chainBaseChangeComparison` on `1 ⊗ m`. -/
theorem chainIdentity_piece₂ (X : CochainComplex (ModuleCat.{max v uR uA uRp} A) ℤ) (a : ℤ)
    (m : X.X a) :
    ((chainBaseChangeComparison.{uR, uA, uRp, v} baseChangeR comparisonR baseChangeA
        comparisonA X).f a).hom
      (bcTmulC.{uR, uRp, max v uR uA uRp} (algebraMap R R')
        (((ModuleCat.restrictScalars.{max v uR uA uRp} (algebraMap R A)).mapHomologicalComplex
          (ComplexShape.up ℤ)).obj X) a 1 m) =
      bcTmulC.{uA, max uA uRp, max v uR uA uRp} (algebraMap A (TensorProduct R A R')) X a 1 m := by
  exact derivedBaseChangeComparison_fst_app_bcTmul.{uR, uA, uRp, v} baseChangeR comparisonR
    baseChangeA comparisonA (X.X a) m

/-- The value of `extendRestrictComplexIso` over `R'` on `t ⊗ (1 ⊗ k)`. -/
theorem chainIdentity_piece₄ (K : CochainComplex (ModuleCat.{max v uR uA uRp} R) ℤ) (a : ℤ)
    (t : TensorProduct R A R') (k : K.X a) :
    ((extendRestrictComplexIso.{max v uR}
        (Algebra.TensorProduct.includeRight : R' →ₐ[R] TensorProduct R A R').toRingHom
        (((ModuleCat.extendScalars.{uR, uRp, max v uR uA uRp}
          (algebraMap R R')).mapHomologicalComplex (ComplexShape.up ℤ)).obj K)).hom.f a).hom
      (bcTmulC.{uRp, max uA uRp, max v uR uA uRp}
        (Algebra.TensorProduct.includeRight : R' →ₐ[R] TensorProduct R A R').toRingHom
        (((ModuleCat.extendScalars.{uR, uRp, max v uR uA uRp}
          (algebraMap R R')).mapHomologicalComplex (ComplexShape.up ℤ)).obj K) a t
        (bcTmul.{uR, uRp, max v uR uA uRp} (algebraMap R R') 1 k)) =
      (HomologicalComplex.singleRightι
          (CochainComplex.Tor.moduleTensorBifunctor.{uRp, max (max v uR) uRp (max uA uRp)} R')
          (((ModuleCat.extendScalars.{uR, uRp, max v uR uA uRp}
            (algebraMap R R')).mapHomologicalComplex (ComplexShape.up ℤ)).obj K)
          (algebraModule.{max v uR}
            (Algebra.TensorProduct.includeRight : R' →ₐ[R] TensorProduct R A R').toRingHom) a).hom
        (bcTmulC.{uR, uRp, max v uR uA uRp} (algebraMap R R') K a 1 k ⊗ₜ[R']
          (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0
            (algebraModule.{max v uR}
              (Algebra.TensorProduct.includeRight :
                R' →ₐ[R] TensorProduct R A R').toRingHom)).inv.hom
            (ULift.up t : ULift.{max v uR uA uRp} (TensorProduct R A R'))) :=
  extendRestrictComplexIso_hom_f_bcTmul _ _ a t _

omit [QuasiIso p] in
/-- The value of the tensor product of the identity and the base change of the resolution on a pure
tensor of bidegree `(a, 0)`. -/
theorem chainIdentity_rhs (K : CochainComplex (ModuleCat.{max v uR uA uRp} R) ℤ) (a : ℤ)
    (hab : (ComplexShape.up ℤ).π (ComplexShape.up ℤ) (ComplexShape.up ℤ) (a, 0) = a)
    (k : K.X a) (z : P.X 0) :
    (HomologicalComplex.ιMapBifunctor
          (((ModuleCat.extendScalars.{uR, uRp, max v uR uA uRp}
            (algebraMap R R')).mapHomologicalComplex (ComplexShape.up ℤ)).obj K)
          (((ModuleCat.extendScalars.{uR, uRp, max v uR uA uRp}
            (algebraMap R R')).mapHomologicalComplex (ComplexShape.up ℤ)).obj P)
          (CochainComplex.Tor.moduleTensorBifunctor.{uRp, max (max v uR) uRp (max uA uRp)} R')
              (ComplexShape.up ℤ) a 0 a hab ≫
        (HomologicalComplex.mapBifunctorMap (𝟙 _)
          (baseChangeResolution.{uR, uA, uRp, v} baseChangeR comparisonR baseChangeA comparisonA
            P p)
          (CochainComplex.Tor.moduleTensorBifunctor.{uRp, max (max v uR) uRp (max uA uRp)} R')
              (ComplexShape.up ℤ)).f a).hom
        ((bcTmulC.{uR, uRp, max v uR uA uRp} (algebraMap R R') K a 1 k) ⊗ₜ[R']
          (bcTmulC.{uR, uRp, max v uR uA uRp} (algebraMap R R') P 0 1 z)) =
      (HomologicalComplex.singleRightι
          (CochainComplex.Tor.moduleTensorBifunctor.{uRp, max (max v uR) uRp (max uA uRp)} R')
          (((ModuleCat.extendScalars.{uR, uRp, max v uR uA uRp}
            (algebraMap R R')).mapHomologicalComplex (ComplexShape.up ℤ)).obj K)
          (algebraModule.{max v uR}
            (Algebra.TensorProduct.includeRight : R' →ₐ[R] TensorProduct R A R').toRingHom) a).hom
        (bcTmulC.{uR, uRp, max v uR uA uRp} (algebraMap R R') K a 1 k ⊗ₜ[R']
          (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0
            (algebraModule.{max v uR}
              (Algebra.TensorProduct.includeRight :
                R' →ₐ[R] TensorProduct R A R').toRingHom)).inv.hom
            (ULift.up (algebraMap A (TensorProduct R A R')
              ((HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0
                (algebraModule.{max v uRp} (algebraMap R A))).hom.hom ((p.f 0).hom z)).down) :
              ULift.{max v uR uA uRp} (TensorProduct R A R'))) := by
  have hCH := algebraBaseChangeChain_f_zero_bcTmul baseChangeR comparisonR baseChangeA
    comparisonA ((p.f 0).hom z)
  refine hom_comp_apply_eq_of_eq rfl
    ((mapBifunctorMap_f_ι_tmul.{uRp, max (max v uR) uRp (max uA uRp)} _ _ a 0 a hab _ _).trans ?_)
  exact congrArg (fun w ↦ (HomologicalComplex.singleRightι
          (CochainComplex.Tor.moduleTensorBifunctor.{uRp, max (max v uR) uRp (max uA uRp)} R')
          (((ModuleCat.extendScalars.{uR, uRp, max v uR uA uRp}
            (algebraMap R R')).mapHomologicalComplex (ComplexShape.up ℤ)).obj K)
          (algebraModule.{max v uR}
            (Algebra.TensorProduct.includeRight : R' →ₐ[R] TensorProduct R A R').toRingHom) a).hom
        (bcTmulC.{uR, uRp, max v uR uA uRp} (algebraMap R R') K a 1 k ⊗ₜ[R'] w)) hCH

end Dualizing
