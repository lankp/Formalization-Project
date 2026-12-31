/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/TwoAffineCech/Fibre.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import Preliminaries.DerivedCategories.DistinguishedOfIso
public import SchemeTheory.CohomologyOfSchemes.ProperCohomologyFinite.Basic
public import SchemeTheory.CohomologyOfSchemes.TwoAffineCech.Family
public import SchemeTheory.Varieties.EulerChar.Cohomology

/-!
# The cohomology of a base change to a field and the Čech complex

Let `X` be a separated scheme over `Spec A` with a covering by two affine opens, `F` a
quasi-coherent module on `X` and `A ⟶ K` a homomorphism to a field. The cohomology of the inverse
image of `F` on `X_K` in degrees `0` and `1` is the kernel and the cokernel of the base change to
`K` of the Čech differential of `F`.

## Main definitions

* `DCAG.TwoAffineCech.cohomologyOverFieldZeroEquiv`: the isomorphism in degree `0`.
* `DCAG.TwoAffineCech.cohomologyOverFieldOneEquiv`: the isomorphism in degree `1`.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace AlgebraicGeometry
open scoped TensorProduct

universe u

namespace DCAG.TwoAffineCech

/-! ### Kernels and cokernels -/

section Linear

variable {R : Type u} [CommRing R] {C₀ C₁ D₀ D₁ : Type u} [AddCommGroup C₀] [AddCommGroup C₁]
  [AddCommGroup D₀] [AddCommGroup D₁] [Module R C₀] [Module R C₁] [Module R D₀] [Module R D₁]
  (d : C₀ →ₗ[R] C₁) (d' : D₀ →ₗ[R] D₁) (e₀ : C₀ ≃ₗ[R] D₀) (e₁ : C₁ ≃ₗ[R] D₁)
  (hd : e₁.toLinearMap ∘ₗ d = d' ∘ₗ e₀.toLinearMap)
include hd

/-- The isomorphism of the kernels of two linear maps given by a commutative square with
isomorphisms. -/
def kerEquivOfComm : LinearMap.ker d ≃ₗ[R] LinearMap.ker d' :=
  e₀.ofSubmodules _ _ (by
    ext y
    rw [Submodule.mem_map_equiv, LinearMap.mem_ker, LinearMap.mem_ker,
      ← LinearEquiv.map_eq_zero_iff e₁,
      show e₁ (d (e₀.symm y)) = d' (e₀ (e₀.symm y)) from LinearMap.congr_fun hd _,
      LinearEquiv.apply_symm_apply])

/-- The isomorphism of the cokernels of two linear maps given by a commutative square with
isomorphisms. -/
def cokerEquivOfComm : (C₁ ⧸ LinearMap.range d) ≃ₗ[R] (D₁ ⧸ LinearMap.range d') :=
  Submodule.Quotient.equiv _ _ e₁ (by
    rw [← LinearMap.range_comp, hd, LinearMap.range_comp_of_range_eq_top _ e₀.range])

end Linear

/-! ### Base change to a field -/

variable {A K : Type u} [CommRing A] [Field K] (φ : A →+* K)
  {X X' : Scheme.{u}} (f : X ⟶ Spec (.of A)) (f' : X' ⟶ Spec (.of K)) (g : X' ⟶ X)
  (hsq : IsPullback g f' f (Spec.map (CommRingCat.ofHom φ)))
  (U : Cover.{u} → X.Opens) (F : X.Modules) [IsSeparated f] [F.IsQuasicoherent]
  (hU : (⊤ : X.Opens) = ⨆ i, U i) (hUaff : ∀ i, IsAffineOpen (U i))

include hsq in
/-- A base change of a separated morphism is separated. -/
theorem isSeparated_of_isPullback : IsSeparated f' :=
  MorphismProperty.of_isPullback hsq inferInstance

include hU in
/-- The inverse images of the members of a covering cover. -/
theorem top_eq_iSup_preimage : (⊤ : X'.Opens) = ⨆ i, g ⁻¹ᵁ U i := by
  rw [← Scheme.Hom.preimage_iSup, ← hU, Scheme.Hom.preimage_top]

omit [IsSeparated f] in
include hsq hUaff in
/-- The inverse images of affine opens of `X` in `X_K` are affine. -/
theorem isAffineOpen_preimage (i : Cover.{u}) : IsAffineOpen (g ⁻¹ᵁ U i) :=
  DCAG.Cech.isAffineOpen_preimage_of_isPullback φ f f' g hsq (hUaff i)

/-- The cohomology over the field `K` is the cohomology over the ring of global sections of `X_K`,
as a vector space over `K`. -/
theorem cohomologyOverField_eq (M : X'.Modules) (n : ℕ) :
    cohomologyOverField K f' M n =
      (ModuleCat.restrictScalars.{u} (DCAG.Cech.globalRingHom f').hom).obj
        ((((AlgebraicGeometry.moduleGlobalSections X')).rightDerived n).obj M) :=
  cohomologyOverField_eq_restrictScalars_appTop _ _ _ _

include hsq hU hUaff in
/-- The cohomology of degree `0` on `X_K` is the kernel of the base change to `K` of the Čech
differential. -/
def cohomologyOverFieldZeroEquiv :
    letI : Algebra A K := φ.toAlgebra
    cohomologyOverField K f' ((Scheme.Modules.pullback g).obj F) 0 ≃ₗ[K]
      LinearMap.ker ((cechD f U F).baseChange K) :=
  letI : Algebra A K := φ.toAlgebra
  have : IsSeparated f' := isSeparated_of_isPullback φ f f' g hsq
  have : ((Scheme.Modules.pullback g).obj F).IsQuasicoherent := inferInstance
  ((eqToIso (cohomologyOverField_eq f' ((Scheme.Modules.pullback g).obj F) 0)) ≪≫
    cohomologyZeroIso f' (fun i ↦ g ⁻¹ᵁ U i) ((Scheme.Modules.pullback g).obj F)
      (top_eq_iSup_preimage g U hU)
      (isAffineOpen_preimage φ f f' g hsq U hUaff)).toLinearEquiv.trans
    (kerEquivOfComm _ _ (baseChangeEquiv φ f f' g hsq U F hUaff 0)
      (baseChangeEquiv φ f f' g hsq U F hUaff 1) (baseChangeEquiv_comm φ f f' g hsq U F hUaff)).symm

include hsq hU hUaff in
/-- The cohomology of degree `1` on `X_K` is the cokernel of the base change to `K` of the Čech
differential. -/
def cohomologyOverFieldOneEquiv :
    letI : Algebra A K := φ.toAlgebra
    cohomologyOverField K f' ((Scheme.Modules.pullback g).obj F) 1 ≃ₗ[K]
      (K ⊗[A] (DCAG.Cech.alternatingCechModuleComplex f U F).X 1 ⧸
        LinearMap.range ((cechD f U F).baseChange K)) :=
  letI : Algebra A K := φ.toAlgebra
  have : IsSeparated f' := isSeparated_of_isPullback φ f f' g hsq
  have : ((Scheme.Modules.pullback g).obj F).IsQuasicoherent := inferInstance
  ((eqToIso (cohomologyOverField_eq f' ((Scheme.Modules.pullback g).obj F) 1)) ≪≫
    cohomologyOneIso f' (fun i ↦ g ⁻¹ᵁ U i) ((Scheme.Modules.pullback g).obj F)
      (top_eq_iSup_preimage g U hU)
      (isAffineOpen_preimage φ f f' g hsq U hUaff)).toLinearEquiv.trans
    (cokerEquivOfComm _ _ (baseChangeEquiv φ f f' g hsq U F hUaff 0)
      (baseChangeEquiv φ f f' g hsq U F hUaff 1) (baseChangeEquiv_comm φ f f' g hsq U F hUaff)).symm

end DCAG.TwoAffineCech
