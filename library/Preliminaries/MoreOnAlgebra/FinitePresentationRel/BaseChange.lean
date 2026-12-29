/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Module/FinitePresentationRel/BaseChange.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.RingTheory.TotallySplit
public import Preliminaries.MoreOnAlgebra.FinitePresentation.Relative
public import Preliminaries.MoreOnAlgebra.FinitePresentation.Transport
public import Mathlib.RingTheory.FiniteStability
public import Mathlib.RingTheory.Finiteness.ModuleFinitePresentation
import Preliminaries.Tags.EgaSgaAttribute

@[expose] public section

/-!
# Base change of relatively finitely presented modules

Let `R → A` be a finite type ring map and let `M` be an `A`-module that is finitely presented
relative to `R`, in the sense of `Module.FinitePresentationRel`.

## Main definitions

* `baseChangeCollapseEquiv`: for a surjective `algebraMap P A`, the `A`-linear isomorphism
  `A ⊗[P] M ≃ M`, `a ⊗ m ↦ a • m`.
* `baseChangeQuotientLinearEquiv`: for presentations `α : P ↠ A` and `β : P'' ↠ A'` with
  `P = R[x_1, …, x_n]` and `P'' = A[y_1, …, y_m]`, the identification of `A' ⊗[A] M` with
  `(P' ⧸ ker δ) ⊗[P'] (P' ⊗[P] M)`, where `P' = P[y_1, …, y_m]` and `δ : P' ↠ A'` is the
  combined surjection.

## Main results

* `finitelyPresentedRelative_baseChange`: for a ring map `A → A'` of finite presentation, the
  `A'`-module `A' ⊗[A] M` is finitely presented relative to `R`.

## Implementation notes

The ring `A ⊗[R] R'` carries `Algebra R' (A ⊗[R] R')` via `Algebra.TensorProduct.rightAlgebra`
and `Algebra A (A ⊗[R] R')` via `Algebra.TensorProduct.leftAlgebra`; both are introduced
explicitly in the statement of `finitePresentation_relative_baseChange`.
-/
open scoped TensorProduct

/-- An element of the ideal generated in a `P`-algebra `P'` by `RingHom.ker α` annihilates the
base change `P' ⊗[P] M`, where `M` is an `A`-module whose `P`-action is the one induced by
`α : P →+* A`. -/
theorem TensorProduct.smul_eq_zero_of_mem_map_ker {P P' A : Type*} [CommRing P] [CommRing P']
    [CommRing A] [Algebra P P'] (M : Type*) [AddCommGroup M] [Module A M] [Module P M]
    (α : P →+* A) (hcompat : ∀ (k : P) (y : M), k • y = α k • y) {z : P'}
    (hz : z ∈ Ideal.map (algebraMap P P') (RingHom.ker α)) (x : P' ⊗[P] M) :
    z • x = 0 := by
  have key : ∀ k : P, α k = 0 → ∀ x : P' ⊗[P] M, (algebraMap P P' k) • x = 0 := by
    intro k hk x
    induction x using TensorProduct.inductionOn with
    | add a b ha hb => rw [smul_add, ha, hb, add_zero]
    | tmul p' mm =>
        rw [algebraMap_smul, TensorProduct.smul_tmul']
        have hkm : k • mm = (0 : M) := by rw [hcompat, hk, zero_smul]
        rw [TensorProduct.smul_tmul, hkm, TensorProduct.tmul_zero]
  rw [Ideal.map, Ideal.span] at hz
  induction hz using Submodule.span_induction with
  | mem z hz => obtain ⟨k, hk, rfl⟩ := hz; exact key k hk x
  | zero => rw [zero_smul]
  | add a b _ _ ha hb => rw [add_smul, ha, hb, add_zero]
  | smul c a _ ha => rw [smul_assoc, ha, smul_zero]

section baseChangeCollapse

variable (P A M : Type*) [CommSemiring P] [CommSemiring A] [Algebra P A]
  [AddCommMonoid M] [Module A M] [Module P M] [IsScalarTower P A M]

/-- For a `P`-algebra `A` with `algebraMap P A` surjective and an `A`-module `M`,
the canonical map `A ⊗[P] M → M`, `a ⊗ m ↦ a • m`, is an `A`-linear isomorphism. -/
noncomputable def baseChangeCollapseEquiv (hsurj : Function.Surjective (algebraMap P A)) :
    A ⊗[P] M ≃ₗ[A] M :=
  LinearEquiv.ofLinearMap
    (TensorProduct.AlgebraTensorModule.lift
      { toFun := fun a => a • (LinearMap.id : M →ₗ[P] M)
        map_add' := fun a b => by ext m; simp [add_smul]
        map_smul' := fun a b => by ext m; simp [mul_smul] })
    { toFun := fun m => (1 : A) ⊗ₜ[P] m
      map_add' := fun x y => by simp [TensorProduct.tmul_add]
      map_smul' := fun a m => by
        simp only [RingHom.id_apply]
        obtain ⟨p, rfl⟩ := hsurj a
        have h1 : (algebraMap P A p) • m = p • m := (algebraMap_smul A p m)
        rw [h1, ← TensorProduct.smul_tmul, TensorProduct.smul_tmul']
        congr 1
        rw [Algebra.smul_def, mul_one]; simp }
    (by ext m; simp)
    (by ext a; simp only [LinearMap.coe_comp, Function.comp_apply, LinearMap.id_coe, id_eq,
        TensorProduct.AlgebraTensorModule.curry_apply, TensorProduct.curry_apply,
        LinearMap.coe_restrictScalars, TensorProduct.AlgebraTensorModule.lift_tmul,
        LinearMap.coe_mk, AddHom.coe_mk, one_smul])

/-- `baseChangeCollapseEquiv` sends `a ⊗ x` to `a • x`. -/
@[simp]
theorem baseChangeCollapseEquiv_tmul (hsurj : Function.Surjective (algebraMap P A)) (a : A)
    (x : M) : baseChangeCollapseEquiv P A M hsurj (a ⊗ₜ[P] x) = a • x := rfl

/-- The inverse of `baseChangeCollapseEquiv` sends `x` to `1 ⊗ x`. -/
@[simp]
theorem baseChangeCollapseEquiv_symm_apply (hsurj : Function.Surjective (algebraMap P A))
    (x : M) : (baseChangeCollapseEquiv P A M hsurj).symm x = 1 ⊗ₜ[P] x := rfl

end baseChangeCollapse

/-- With `P := MvPolynomial (Fin n) R`, `P' := MvPolynomial (Fin m) P`, `N := P' ⊗[P] M`, and
`δ : P' →ₐ[R] A'` the surjection combining `MvPolynomial.mapAlgHom α` with `β`, the submodule
`(RingHom.ker δ) • ⊤` of `N` is finitely generated when `RingHom.ker β` is. -/
theorem baseChange_smul_top_fg
    (R A A' : Type*) [CommRing R] [CommRing A] [CommRing A']
    [Algebra R A] [Algebra A A'] [Algebra R A'] [IsScalarTower R A A']
    (M : Type*) [AddCommGroup M] [Module A M]
    {n : ℕ} (α : MvPolynomial (Fin n) R →ₐ[R] A) (hα : Function.Surjective α)
    [@Module.FinitePresentation (MvPolynomial (Fin n) R) M _ _
      (Module.compHom M (α : MvPolynomial (Fin n) R →+* A))]
    {m : ℕ} (β : MvPolynomial (Fin m) A →ₐ[A] A')
    (hJ : (RingHom.ker β.toRingHom).FG) :
    letI : Module (MvPolynomial (Fin n) R) M :=
      Module.compHom M (α : MvPolynomial (Fin n) R →+* A)
    (((RingHom.ker
        (((β.restrictScalars R).comp (MvPolynomial.mapAlgHom α) :
            MvPolynomial (Fin m) (MvPolynomial (Fin n) R) →ₐ[R] A').toRingHom)) •
      (⊤ : Submodule (MvPolynomial (Fin m) (MvPolynomial (Fin n) R))
        (TensorProduct (MvPolynomial (Fin n) R)
          (MvPolynomial (Fin m) (MvPolynomial (Fin n) R)) M))).FG) := by
  let : Module (MvPolynomial (Fin n) R) M :=
    Module.compHom M (α : MvPolynomial (Fin n) R →+* A)
  classical
  let f : MvPolynomial (Fin m) (MvPolynomial (Fin n) R) →+* MvPolynomial (Fin m) A :=
    MvPolynomial.map α.toRingHom
  have hf : Function.Surjective f := MvPolynomial.map_surjective α.toRingHom hα
  obtain ⟨G, hG⟩ := hJ
  let G' := G.image (Function.surjInv hf)
  have hmapJ : Ideal.map f (Ideal.span (G' : Set _)) = RingHom.ker β.toRingHom := by
    rw [Ideal.map_span, ← hG, Finset.coe_image, Set.image_image]
    simp [Function.surjInv_eq hf]
  have hdecomp : RingHom.ker ((β.restrictScalars R).comp (MvPolynomial.mapAlgHom α)).toRingHom
      = Ideal.span (G' : Set _) ⊔ RingHom.ker f := by
    rw [show RingHom.ker ((β.restrictScalars R).comp (MvPolynomial.mapAlgHom α)).toRingHom
      = Ideal.comap f (RingHom.ker β.toRingHom) from rfl, ← hmapJ,
      Ideal.comap_map_of_surjective f hf]
    congr 1
  have hannih : RingHom.ker f •
      (⊤ : Submodule (MvPolynomial (Fin m) (MvPolynomial (Fin n) R))
        (TensorProduct (MvPolynomial (Fin n) R)
          (MvPolynomial (Fin m) (MvPolynomial (Fin n) R)) M)) = ⊥ := by
    rw [eq_bot_iff, Submodule.smul_le]
    intro r hr x _
    rw [MvPolynomial.ker_map, ← MvPolynomial.algebraMap_eq] at hr
    exact (Submodule.mem_bot _).mpr
      (TensorProduct.smul_eq_zero_of_mem_map_ker M α.toRingHom (fun _ _ => rfl) hr x)
  rw [hdecomp, Submodule.sup_smul, hannih, sup_bot_eq]
  exact Submodule.FG.smul ⟨G', rfl⟩ Module.Finite.fg_top

/-- With `P := MvPolynomial (Fin n) R`, `P' := MvPolynomial (Fin m) P`, `N := P' ⊗[P] M`, and
`δ : P' →ₐ[R] A'` the surjection combining `MvPolynomial.mapAlgHom α` with `β`, the
`P'`-linear equivalence between `A' ⊗[A] M`, with its `δ`-twisted `P'`-module structure, and
`(P' ⧸ ker δ) ⊗[P'] N`. -/
noncomputable def baseChangeQuotientLinearEquiv
    (R A A' : Type*) [CommRing R] [CommRing A] [CommRing A']
    [Algebra R A] [Algebra A A'] [Algebra R A'] [IsScalarTower R A A']
    (M : Type*) [AddCommGroup M] [Module A M]
    {n : ℕ} (α : MvPolynomial (Fin n) R →ₐ[R] A) (hα : Function.Surjective α)
    {m : ℕ} (β : MvPolynomial (Fin m) A →ₐ[A] A') (hβ : Function.Surjective β) :
    letI : Module (MvPolynomial (Fin n) R) M :=
      Module.compHom M (α : MvPolynomial (Fin n) R →+* A)
    letI : Module (MvPolynomial (Fin m) (MvPolynomial (Fin n) R)) (TensorProduct A A' M) :=
      Module.compHom (TensorProduct A A' M)
        (((β.restrictScalars R).comp (MvPolynomial.mapAlgHom α) :
            MvPolynomial (Fin m) (MvPolynomial (Fin n) R) →ₐ[R] A').toRingHom)
    ((TensorProduct A A' M) ≃ₗ[MvPolynomial (Fin m) (MvPolynomial (Fin n) R)]
      (TensorProduct (MvPolynomial (Fin m) (MvPolynomial (Fin n) R))
        ((MvPolynomial (Fin m) (MvPolynomial (Fin n) R)) ⧸
          (RingHom.ker
            (((β.restrictScalars R).comp (MvPolynomial.mapAlgHom α) :
                MvPolynomial (Fin m) (MvPolynomial (Fin n) R) →ₐ[R] A').toRingHom)))
        (TensorProduct (MvPolynomial (Fin n) R)
          (MvPolynomial (Fin m) (MvPolynomial (Fin n) R)) M))) := by
  letI : Module (MvPolynomial (Fin n) R) M :=
    Module.compHom M (α : MvPolynomial (Fin n) R →+* A)
  let δ : MvPolynomial (Fin m) (MvPolynomial (Fin n) R) →ₐ[R] A' :=
    (β.restrictScalars R).comp (MvPolynomial.mapAlgHom α)
  letI : Module (MvPolynomial (Fin m) (MvPolynomial (Fin n) R)) (TensorProduct A A' M) :=
    Module.compHom (TensorProduct A A' M) δ.toRingHom
  letI : Algebra (MvPolynomial (Fin n) R) A := α.toRingHom.toAlgebra
  haveI : IsScalarTower (MvPolynomial (Fin n) R) A M := ⟨fun p a x => mul_smul (α p) a x⟩
  letI : Algebra (MvPolynomial (Fin n) R) A' := ((algebraMap A A').comp α.toRingHom).toAlgebra
  letI : Algebra (MvPolynomial (Fin m) (MvPolynomial (Fin n) R)) A' := δ.toRingHom.toAlgebra
  haveI : IsScalarTower (MvPolynomial (Fin n) R) A A' := .of_algebraMap_eq fun _ => rfl
  haveI : IsScalarTower (MvPolynomial (Fin n) R)
      (MvPolynomial (Fin m) (MvPolynomial (Fin n) R)) A' := .of_algebraMap_eq fun p => by
    change algebraMap A A' (α p) = β (MvPolynomial.map α.toRingHom (MvPolynomial.C p))
    rw [MvPolynomial.map_C]
    exact (β.commutes (α p)).symm
  let chainA' := (TensorProduct.AlgebraTensorModule.congr (LinearEquiv.refl A' A')
      (baseChangeCollapseEquiv (MvPolynomial (Fin n) R) A M hα)).symm ≪≫ₗ
    TensorProduct.AlgebraTensorModule.cancelBaseChange (MvPolynomial (Fin n) R) A A' A' M ≪≫ₗ
    (TensorProduct.AlgebraTensorModule.cancelBaseChange (MvPolynomial (Fin n) R)
      (MvPolynomial (Fin m) (MvPolynomial (Fin n) R)) A' A' M).symm
  haveI : IsScalarTower (MvPolynomial (Fin m) (MvPolynomial (Fin n) R)) A' A' :=
    IsScalarTower.right
  let qkae : ((MvPolynomial (Fin m) (MvPolynomial (Fin n) R)) ⧸ RingHom.ker δ.toRingHom)
      ≃ₐ[MvPolynomial (Fin m) (MvPolynomial (Fin n) R)] A' :=
    Ideal.quotientKerAlgEquivOfSurjective
      (f := Algebra.ofId (MvPolynomial (Fin m) (MvPolynomial (Fin n) R)) A')
      (hβ.comp (MvPolynomial.map_surjective α.toRingHom hα))
  let chainP' : (A' ⊗[A] M) ≃ₗ[MvPolynomial (Fin m) (MvPolynomial (Fin n) R)]
      A' ⊗[MvPolynomial (Fin m) (MvPolynomial (Fin n) R)]
        (MvPolynomial (Fin m) (MvPolynomial (Fin n) R) ⊗[MvPolynomial (Fin n) R] M) :=
    { chainA'.toAddEquiv with
      map_smul' := fun p x => map_smul chainA' (δ p) x }
  exact chainP' ≪≫ₗ LinearEquiv.rTensor _ qkae.symm.toLinearEquiv

/-- The quotient of a finitely presented module by a finitely generated submodule is finitely
presented. -/
theorem Module.finitePresentation_quotient {S Y : Type*} [Ring S] [AddCommGroup Y] [Module S Y]
    [Module.FinitePresentation S Y] {p : Submodule S Y} (hp : p.FG) :
    Module.FinitePresentation S (Y ⧸ p) :=
  Module.finitePresentation_of_surjective p.mkQ p.mkQ_surjective (by rwa [Submodule.ker_mkQ])

/-- Let `P = MvPolynomial (Fin n) R`, let `α : P →ₐ[R] A` be a surjection making `M` a finitely
presented `P`-module, and let `β : MvPolynomial (Fin m) A →ₐ[A] A'` be a surjection with
finitely generated kernel. Set `P' := MvPolynomial (Fin m) P`. Then `A' ⊗[A] M`, viewed as a
`P'`-module via the surjection
`δ := β.restrictScalars R ∘ MvPolynomial.mapAlgHom α : P' →ₐ[R] A'`, is finitely presented
over `P'`. -/
@[ega "IV 1.4.1" "more general"]
theorem baseChange_finitePresentation_over_polynomial
    (R A A' : Type*) [CommRing R] [CommRing A] [CommRing A']
    [Algebra R A] [Algebra A A'] [Algebra R A'] [IsScalarTower R A A']
    (M : Type*) [AddCommGroup M] [Module A M]
    {n : ℕ} (α : MvPolynomial (Fin n) R →ₐ[R] A) (hα : Function.Surjective α)
    [@Module.FinitePresentation (MvPolynomial (Fin n) R) M _ _
      (Module.compHom M (α : MvPolynomial (Fin n) R →+* A))]
    {m : ℕ} (β : MvPolynomial (Fin m) A →ₐ[A] A') (hβ : Function.Surjective β)
    (hJ : (RingHom.ker β.toRingHom).FG) :
    @Module.FinitePresentation (MvPolynomial (Fin m) (MvPolynomial (Fin n) R))
      (TensorProduct A A' M) _ _
      (Module.compHom (TensorProduct A A' M)
        (((β.restrictScalars R).comp (MvPolynomial.mapAlgHom α) :
            MvPolynomial (Fin m) (MvPolynomial (Fin n) R) →ₐ[R] A') :
          MvPolynomial (Fin m) (MvPolynomial (Fin n) R) →+* A')) := by
  let : Module (MvPolynomial (Fin n) R) M :=
    Module.compHom M (α : MvPolynomial (Fin n) R →+* A)
  let δ : MvPolynomial (Fin m) (MvPolynomial (Fin n) R) →ₐ[R] A' :=
    (β.restrictScalars R).comp (MvPolynomial.mapAlgHom α)
  let : Module (MvPolynomial (Fin m) (MvPolynomial (Fin n) R)) (TensorProduct A A' M) :=
    Module.compHom (TensorProduct A A' M) δ.toRingHom
  exact (LinearEquiv.finitePresentation_iff
    (baseChangeQuotientLinearEquiv R A A' M α hα β hβ ≪≫ₗ
      TensorProduct.quotTensorEquivQuotSMul (R := MvPolynomial (Fin m) (MvPolynomial (Fin n) R))
        (TensorProduct (MvPolynomial (Fin n) R)
          (MvPolynomial (Fin m) (MvPolynomial (Fin n) R)) M) (RingHom.ker δ.toRingHom))).mpr
    (Module.finitePresentation_quotient (baseChange_smul_top_fg R A A' M α hα β hJ))

/-- Let `R → A` be a ring map, `M` an `A`-module finitely presented relative to `R`, and
`A → A'` a ring map of finite presentation. Then the `A'`-module `A' ⊗[A] M` (here
`TensorProduct A A' M`, with its natural `A'`-module structure) is finitely presented relative
to `R`.

The finite type hypothesis on `R → A` of the Stacks statement is not needed. -/
@[stacks 0670, ega "IV 1.4.1" "more general"]
theorem finitelyPresentedRelative_baseChange
    (R A A' : Type*) [CommRing R] [CommRing A] [CommRing A']
    [Algebra R A] [Algebra A A'] [Algebra R A'] [IsScalarTower R A A']
    (M : Type*) [AddCommGroup M] [Module A M]
    (hM : Module.FinitePresentationRel R A M)
    [Algebra.FinitePresentation A A'] :
    Module.FinitePresentationRel R A' (TensorProduct A A' M) := by
  obtain ⟨n, α, hα, hMfp⟩ := hM
  let : Module (MvPolynomial (Fin n) R) M :=
    Module.compHom M (α : MvPolynomial (Fin n) R →+* A)
  have : @Module.FinitePresentation (MvPolynomial (Fin n) R) M _ _ _ := hMfp
  obtain ⟨m, β, hβ, hJ⟩ := (Algebra.FinitePresentation.out (R := A) (A := A'))
  let δ : MvPolynomial (Fin m) (MvPolynomial (Fin n) R) →ₐ[R] A' :=
    (β.restrictScalars R).comp (MvPolynomial.mapAlgHom α)
  let e : MvPolynomial (Fin (m + n)) R ≃ₐ[R]
      MvPolynomial (Fin m) (MvPolynomial (Fin n) R) :=
    (MvPolynomial.renameEquiv R (finSumFinEquiv (m := m) (n := n)).symm).trans
      (MvPolynomial.sumAlgEquiv R (Fin m) (Fin n))
  let : Module (MvPolynomial (Fin m) (MvPolynomial (Fin n) R)) (TensorProduct A A' M) :=
    Module.compHom (TensorProduct A A' M) (δ : _ →+* A')
  have := baseChange_finitePresentation_over_polynomial R A A' M α hα β hβ hJ
  refine ⟨m + n, δ.comp (e : _ →ₐ[R] _), ?_, ?_⟩
  · exact (hβ.comp (MvPolynomial.map_surjective α.toRingHom hα)).comp e.surjective
  · exact fp_transport (e : MvPolynomial (Fin (m + n)) R ≃+*
      MvPolynomial (Fin m) (MvPolynomial (Fin n) R))
