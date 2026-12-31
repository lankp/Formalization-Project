/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/Flat/LocalCriterionVariant/BaseChangeSquare.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.CommutativeAlgebra.Flat.LocalCriterionVariant.Criterion
import all Preliminaries.CommutativeAlgebra.Flat.LocalCriterionVariant.TorVanishing
import all Preliminaries.CommutativeAlgebra.Flat.LocalCriterionVariant.Criterion

/-!
# The local criterion for flatness after a base change and a localization

Let `S'` be a localization of `S ⊗_R R'`, let `M` be a finite `S`-module and let `M' = S' ⊗_S M`.

## Main results

* `Module.Flat.of_flat_quotient_of_tor_one_map_eq_zero`: if `M/IM` is flat over `R/I` and
  `Tor_1^R(M, R/I) → Tor_1^{R'}(M', R'/IR')` is zero, then `M'` is flat over `R'`.
* `Module.Flat.of_flat_quotient_of_tor_one_map_eq_zero_of_mem`: the same for an ideal of `R'` that
  contains `IR'`.

## References

* [Stacks Project, Tag 00MO](https://stacks.math.columbia.edu/tag/00MO)
-/

@[expose] public section

open TensorProduct

namespace DCAG.Flat.LocalCriterion

section Square

attribute [local instance] Algebra.TensorProduct.rightAlgebra

/-- For `B = S ⊗[R] R'` and an `S`-module `M`, the `B`-module `B ⊗[S] M` is the base change of `M`
along `R → R'`, the structural map being `m ↦ 1 ⊗ₜ m`. -/
private theorem isBaseChange_one_tmul {R S R' M : Type*} [CommRing R] [CommRing S] [CommRing R']
    [Algebra R S] [Algebra R R'] [AddCommGroup M] [Module R M] [Module S M] [IsScalarTower R S M] :
    IsBaseChange R' ((TensorProduct.mk S (S ⊗[R] R') M 1).restrictScalars R) :=
  IsBaseChange.of_equiv (Algebra.IsPushout.cancelBaseChange R R' S (S ⊗[R] R') M).symm fun x ↦ by
    simp

/-- Let `B → S'` be a localization at `T` and let `f : M → M'` be the base change of `M` along
`S → B → S'`. Then the map `B ⊗_S M → M'` induced by `f` is the localization at `T`. -/
private theorem isLocalizedModule_lift {S B S' M M' : Type*} [CommRing S] [CommRing B] [CommRing S']
    [Algebra S B] [Algebra B S'] [Algebra S S'] [IsScalarTower S B S'] (T : Submonoid B)
    [IsLocalization T S'] [AddCommGroup M] [Module S M] [AddCommGroup M'] [Module S M']
    [Module B M'] [Module S' M'] [IsScalarTower S S' M'] [IsScalarTower B S' M']
    [IsScalarTower S B M'] (f : M →ₗ[S] M') (hf : IsBaseChange S' f) :
    IsLocalizedModule T ((TensorProduct.isBaseChange S M B).lift f) := by
  rw [isLocalizedModule_iff_isBaseChange T S']
  refine (TensorProduct.isBaseChange S M B).of_comp ?_
  rwa [IsBaseChange.lift_comp]

/-- Let `P'` be the localization of a `C`-module `P` at `T` and let `u : X → Y` be a map of
`A`-modules. If every element of the kernel of `P ⊗_A u` is annihilated by an element of `T`, then
`P' ⊗_A u` is injective. -/
theorem lTensor_injective_of_isLocalizedModule {A C P P' X Y : Type*} [CommRing A]
    [CommRing C] [Algebra A C] [AddCommGroup P] [Module A P] [Module C P] [IsScalarTower A C P]
    [AddCommGroup P'] [Module A P'] [Module C P'] [IsScalarTower A C P'] [AddCommGroup X]
    [Module A X] [AddCommGroup Y] [Module A Y] (T : Submonoid C) (g : P →ₗ[C] P')
    [IsLocalizedModule T g] (u : X →ₗ[A] Y)
    (hu : ∀ z : P ⊗[A] X, LinearMap.lTensor P u z = 0 → ∃ t : T, (t : C) • z = 0) :
    Function.Injective (LinearMap.lTensor P' u) := by
  let α : P ⊗[A] X →ₗ[C] P ⊗[A] Y := AlgebraTensorModule.map LinearMap.id u
  let α' : P' ⊗[A] X →ₗ[C] P' ⊗[A] Y := AlgebraTensorModule.map LinearMap.id u
  have hcα : ⇑α = ⇑(LinearMap.lTensor P u) := rfl
  have hcα' : ⇑α' = ⇑(LinearMap.lTensor P' u) := rfl
  have hsq : ∀ z : P ⊗[A] X,
      α' (AlgebraTensorModule.rTensor A X g z) = AlgebraTensorModule.rTensor A Y g (α z) := by
    intro z
    induction z using TensorProduct.inductionOn with
    | tmul p x => simp [α, α']
    | add a b ha hb => rw [map_add, map_add, ha, hb, map_add, map_add]
  rw [← hcα']
  refine IsLocalizedModule.injective_of_map_zero T (AlgebraTensorModule.rTensor A X g) ?_
  intro z hz
  rw [hsq] at hz
  obtain ⟨t, ht⟩ := (IsLocalizedModule.eq_zero_iff T _).mp hz
  obtain ⟨t', ht'⟩ := hu ((t : C) • z) (by
    rw [← hcα, map_smul]
    simpa [Submonoid.smul_def] using ht)
  rw [IsLocalizedModule.eq_zero_iff T]
  exact ⟨t' * t, by simpa [mul_smul, Submonoid.smul_def] using ht'⟩

/-- The `Tor`-vanishing hypothesis of 00ML for the module `M'` over `R'` and the ideal `J`: the map
`J ⊗_{R'} M' → R' ⊗_{R'} M'` is injective. For `J = IR'` this is the hypothesis needed by 00MO;
`DCAG.Flat.LocalCriterion.eq_zero_of_rTensor_eq_zero` is stated for an arbitrary such `J`. -/
private theorem rTensor_subtype_injective_of_mem {R R' S S' M M' : Type*} [CommRing R]
    [CommRing R'] [CommRing S] [CommRing S'] [Algebra R S] [Algebra R R'] [Algebra S S']
    [Algebra R' S'] [Algebra (S ⊗[R] R') S'] [IsScalarTower S (S ⊗[R] R') S']
    (hR' :
      (algebraMap (S ⊗[R] R') S').comp
          (Algebra.TensorProduct.includeRight : R' →ₐ[R] S ⊗[R] R').toRingHom =
        algebraMap R' S')
    (T : Submonoid (S ⊗[R] R')) [IsLocalization T S'] [AddCommGroup M] [Module R M] [Module S M]
    [IsScalarTower R S M] [AddCommGroup M'] [Module R M'] [Module S M'] [Module R' M']
    [Module S' M'] [IsScalarTower R S M'] [IsScalarTower R R' M'] [IsScalarTower S S' M']
    [IsScalarTower R' S' M'] (I : Ideal R) (J : Ideal R') (hJ : ∀ a ∈ I, algebraMap R R' a ∈ J)
    (f : M →ₗ[S] M') (hf : IsBaseChange S' f)
    (hflat : Module.Flat (R ⧸ I) (M ⧸ (I • (⊤ : Submodule R M))))
    (htor :
      LinearMap.ker (I.subtype.rTensor M) ≤
        LinearMap.ker
          (TensorProduct.lift
            (((TensorProduct.mk R' ↥J M').restrictScalars₁₂ R R).compl₁₂
              ((Algebra.linearMap R R').restrict (p := I) (q := J.restrictScalars R) hJ)
              (f.restrictScalars R)))) :
    Function.Injective (J.subtype.rTensor M') := by
  -- `M'` is the localization at `T` of `N = (S ⊗ R') ⊗ M`, which is the base change of `M` to `R'`
  let _ : Module (S ⊗[R] R') M' := Module.compHom M' (algebraMap (S ⊗[R] R') S')
  have : IsScalarTower (S ⊗[R] R') S' M' := .of_algebraMap_smul fun _ _ ↦ rfl
  have : IsScalarTower S (S ⊗[R] R') M' := .to₁₂₄ S (S ⊗[R] R') S' M'
  have : IsScalarTower R' (S ⊗[R] R') S' := .of_algebraMap_eq' hR'.symm
  have : IsScalarTower R' (S ⊗[R] R') M' := .to₁₂₄ R' (S ⊗[R] R') S' M'
  let g := (TensorProduct.isBaseChange S M (S ⊗[R] R')).lift f
  have : IsLocalizedModule T g := isLocalizedModule_lift T f hf
  have hj : IsBaseChange R' ((TensorProduct.mk S (S ⊗[R] R') M 1).restrictScalars R) :=
    isBaseChange_one_tmul
  let Γ := AlgebraTensorModule.rTensor R' J g
  let Ψ : J ⊗[R] M →ₗ[R'] M' ⊗[R'] J := Γ.restrictScalars R' ∘ₗ (bc hj J).toLinearMap
  have hval (x : I ⊗[R] M) : Ψ (LinearMap.rTensor M (incl I J hJ) x) =
      TensorProduct.comm R' J M' (TensorProduct.lift
        (((TensorProduct.mk R' J M').restrictScalars₁₂ R R).compl₁₂
          ((Algebra.linearMap R R').restrict (p := I) (q := J.restrictScalars R) hJ)
          (f.restrictScalars R)) x) := by
    induction x with
    | tmul a m =>
      have hm : g (1 ⊗ₜ m) = f m := (TensorProduct.isBaseChange S M (S ⊗[R] R')).lift_eq f m
      simp only [Ψ, Γ, LinearMap.rTensor_tmul, LinearMap.comp_apply, LinearEquiv.coe_coe, bc_tmul,
        LinearMap.coe_restrictScalars, AlgebraTensorModule.rTensor_tmul, TensorProduct.mk_apply, hm]
      rfl
    | add x y hx hy => simp only [map_add, hx, hy]
  rw [← LinearMap.lTensor_inj_iff_rTensor_inj]
  refine lTensor_injective_of_isLocalizedModule T g J.subtype fun z hz ↦ ?_
  obtain ⟨z, rfl⟩ := (bc hj J).surjective z
  exact (IsLocalizedModule.eq_zero_iff T Γ).mp <| eq_zero_of_rTensor_eq_zero I J hJ hflat Ψ
    (fun x hx ↦ by rw [hval, LinearMap.mem_ker.mp (htor hx), map_zero]) z
    ((bc hj R').injective (by rw [← bc_sg, hz, map_zero]))

/-- Let `A'` be a quotient of `R'` and let `u` be a map of `A'`-modules. Then
`(A' ⊗_{R'} P) ⊗_{A'} u` is injective if and only if `P ⊗_{R'} u` is. -/
theorem lTensor_baseChange_injective_iff {R' A' P X Y : Type*} [CommRing R'] [CommRing A']
    [Algebra R' A'] [AddCommGroup P] [Module R' P] [AddCommGroup X] [Module R' X] [Module A' X]
    [IsScalarTower R' A' X] [AddCommGroup Y] [Module R' Y] [Module A' Y] [IsScalarTower R' A' Y]
    (u : X →ₗ[A'] Y) :
    Function.Injective (LinearMap.lTensor (A' ⊗[R'] P) u) ↔
      Function.Injective (LinearMap.lTensor P (u.restrictScalars R')) := by
  set eX :=
    (((TensorProduct.comm A' (A' ⊗[R'] P) X).trans
              (AlgebraTensorModule.cancelBaseChange R' A' A' X P)).restrictScalars
          R').trans
      (TensorProduct.comm R' X P) with
    heX
  set eY :=
    (((TensorProduct.comm A' (A' ⊗[R'] P) Y).trans
              (AlgebraTensorModule.cancelBaseChange R' A' A' Y P)).restrictScalars
          R').trans
      (TensorProduct.comm R' Y P) with
    heY
  have key :
    ∀ z,
      LinearMap.lTensor P (u.restrictScalars R') (eX z) =
        eY (LinearMap.lTensor (A' ⊗[R'] P) u z) := by
    intro z
    induction z using TensorProduct.inductionOn with
    | tmul w x =>
      induction w using TensorProduct.inductionOn with
      | tmul a p => simp [heX, heY]
      | add w1 w2 h1 h2 => rw [TensorProduct.add_tmul, map_add, map_add, map_add, map_add, h1, h2]
    | add z1 z2 h1 h2 => rw [map_add, map_add, map_add, map_add, h1, h2]
  refine ⟨fun h1 a b hab ↦ ?_, fun h1 a b hab ↦ eX.injective (h1 (by rw [key, key, hab]))⟩
  obtain ⟨a', rfl⟩ := eX.surjective a
  obtain ⟨b', rfl⟩ := eX.surjective b
  rw [key, key] at hab
  exact congrArg eX (h1 (eY.injective hab))

/-- Let `N` be the base change to `R'` of an `R`-module `M` and let `I' = IR'`. If `M/IM` is flat
over `R/I`, then `N/I'N` is flat over `R'/I'`. -/
private theorem flat_quotient_of_isBaseChange {R R' M N : Type*} [CommRing R] [CommRing R']
    [Algebra R R'] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] [Module R' N]
    [IsScalarTower R R' N] (I : Ideal R) {j : M →ₗ[R] N} (hj : IsBaseChange R' j)
    (hflat : Module.Flat (R ⧸ I) (M ⧸ (I • (⊤ : Submodule R M)))) :
    Module.Flat (R' ⧸ I.map (algebraMap R R'))
      (N ⧸ (I.map (algebraMap R R') • (⊤ : Submodule R' N))) := by
  rw [Module.flat_quotient_smul_top_iff_tensorProduct] at hflat ⊢
  let I' := I.map (algebraMap R R')
  have e : (R' ⧸ I') ⊗[R ⧸ I] ((R ⧸ I) ⊗[R] M) ≃ₗ[R' ⧸ I'] (R' ⧸ I') ⊗[R'] N :=
    (AlgebraTensorModule.cancelBaseChange R (R ⧸ I) (R' ⧸ I') (R' ⧸ I') M).trans <|
      (AlgebraTensorModule.cancelBaseChange R R' (R' ⧸ I') (R' ⧸ I') M).symm.trans <|
        AlgebraTensorModule.congr (LinearEquiv.refl _ _) hj.equiv
  exact Module.Flat.of_linearEquiv e.symm

/-- Let `M'` be a localization of `N` at a submonoid of a ring that acts on `N`. If `N/I'N` is flat
over `R'/I'`, then so is `M'/I'M'`. -/
theorem flat_quotient_of_isLocalizedModule {R' B N M' : Type*} [CommRing R'] [CommRing B]
    [Algebra R' B] [AddCommGroup N] [Module R' N] [Module B N] [IsScalarTower R' B N]
    [AddCommGroup M'] [Module R' M'] [Module B M'] [IsScalarTower R' B M'] (I' : Ideal R')
    (T : Submonoid B) (g : N →ₗ[B] M') [IsLocalizedModule T g]
    (h : Module.Flat (R' ⧸ I') (N ⧸ (I' • (⊤ : Submodule R' N)))) :
    Module.Flat (R' ⧸ I') (M' ⧸ (I' • (⊤ : Submodule R' M'))) := by
  rw [Module.flat_quotient_smul_top_iff_tensorProduct] at h ⊢
  rw [Module.Flat.iff_lTensor_preserves_injective_linearMap]
  intro X Y _ _ _ _ u hu
  let _ : Module R' X := Module.compHom X (algebraMap R' (R' ⧸ I'))
  have _ : IsScalarTower R' (R' ⧸ I') X := .of_algebraMap_smul fun _ _ ↦ rfl
  let _ : Module R' Y := Module.compHom Y (algebraMap R' (R' ⧸ I'))
  have _ : IsScalarTower R' (R' ⧸ I') Y := .of_algebraMap_smul fun _ _ ↦ rfl
  rw [lTensor_baseChange_injective_iff]
  have hinj : Function.Injective (LinearMap.lTensor N (u.restrictScalars R')) := by
    rw [← lTensor_baseChange_injective_iff]
    exact Module.Flat.lTensor_preserves_injective_linearMap (M := (R' ⧸ I') ⊗[R'] N) u hu
  exact lTensor_injective_of_isLocalizedModule T g (u.restrictScalars R')
    fun z hz ↦ ⟨1, by rw [hinj (hz.trans (map_zero _).symm), smul_zero]⟩

/-- If `M/IM` is flat over `R/I`, then `M'/I'M'` is flat over `R'/I'`, for `I' = IR'` and
`M' = S' ⊗_S M` with `S'` a localization of `S ⊗_R R'`. -/
private theorem flat_quotient_baseChange {R R' S S' M M' : Type*} [CommRing R] [CommRing R']
    [CommRing S] [CommRing S'] [Algebra R S] [Algebra R R'] [Algebra S S'] [Algebra R' S']
    [Algebra (S ⊗[R] R') S'] [IsScalarTower S (S ⊗[R] R') S']
    (hR' :
      (algebraMap (S ⊗[R] R') S').comp
          (Algebra.TensorProduct.includeRight : R' →ₐ[R] S ⊗[R] R').toRingHom =
        algebraMap R' S')
    (T : Submonoid (S ⊗[R] R')) [IsLocalization T S'] [AddCommGroup M] [Module R M] [Module S M]
    [IsScalarTower R S M] [AddCommGroup M'] [Module R M'] [Module S M'] [Module R' M']
    [Module S' M'] [IsScalarTower R S M'] [IsScalarTower R R' M'] [IsScalarTower S S' M']
    [IsScalarTower R' S' M'] (I : Ideal R) (f : M →ₗ[S] M') (hf : IsBaseChange S' f)
    (hflat : Module.Flat (R ⧸ I) (M ⧸ (I • (⊤ : Submodule R M)))) :
    Module.Flat (R' ⧸ I.map (algebraMap R R'))
      (M' ⧸ (I.map (algebraMap R R') • (⊤ : Submodule R' M'))) := by
  let _ : Module (S ⊗[R] R') M' := Module.compHom M' (algebraMap (S ⊗[R] R') S')
  have : IsScalarTower (S ⊗[R] R') S' M' := .of_algebraMap_smul fun _ _ ↦ rfl
  have : IsScalarTower S (S ⊗[R] R') M' := .to₁₂₄ S (S ⊗[R] R') S' M'
  have : IsScalarTower R' (S ⊗[R] R') S' := .of_algebraMap_eq' hR'.symm
  have : IsScalarTower R' (S ⊗[R] R') M' := .to₁₂₄ R' (S ⊗[R] R') S' M'
  have hj : IsBaseChange R' ((TensorProduct.mk S (S ⊗[R] R') M 1).restrictScalars R) :=
    isBaseChange_one_tmul
  let g := (TensorProduct.isBaseChange S M (S ⊗[R] R')).lift f
  have : IsLocalizedModule T g := isLocalizedModule_lift T f hf
  exact flat_quotient_of_isLocalizedModule (I.map (algebraMap R R')) T g
    (flat_quotient_of_isBaseChange I hj hflat)

end Square

end DCAG.Flat.LocalCriterion

namespace Module.Flat

/-- Let `R → R' → S'` be local homomorphisms of local rings with `R'` and `S'` Noetherian and let
`S'` be a localization of `S ⊗_R R'`. Let `I ≠ R` be an ideal, `M` a finite `S`-module and
`M' = S' ⊗_S M`. If `M/IM` is flat over `R/I` and the map `Tor_1^R(M, R/I) → Tor_1^{R'}(M', R'/IR')`
is zero, then `M'` is flat over `R'`. Here `Tor_1^R(M, R/I)` is the kernel of `I ⊗_R M → R ⊗_R M`.
See also [EGA, IV 11.2.5], [EGA, IV 11.3.12]. -/
@[stacks 00MO]
theorem of_flat_quotient_of_tor_one_map_eq_zero {R R' S S' M M' : Type*} [CommRing R]
    [CommRing R'] [CommRing S] [CommRing S'] [IsLocalRing R] [IsLocalRing R'] [IsNoetherianRing R']
    [IsLocalRing S'] [IsNoetherianRing S'] [Algebra R S] [Algebra R R'] [Algebra S S']
    [Algebra R' S'] [IsLocalHom (algebraMap R R')] [IsLocalHom (algebraMap R' S')]
    [Algebra (S ⊗[R] R') S'] [IsScalarTower S (S ⊗[R] R') S']
    (hR' :
      (algebraMap (S ⊗[R] R') S').comp
          (Algebra.TensorProduct.includeRight : R' →ₐ[R] S ⊗[R] R').toRingHom =
        algebraMap R' S')
    (T : Submonoid (S ⊗[R] R')) [IsLocalization T S'] [AddCommGroup M] [Module R M] [Module S M]
    [IsScalarTower R S M] [Module.Finite S M] [AddCommGroup M'] [Module R M'] [Module S M']
    [Module R' M'] [Module S' M'] [IsScalarTower R S M'] [IsScalarTower R R' M']
    [IsScalarTower S S' M'] [IsScalarTower R' S' M'] (I : Ideal R) (hI : I ≠ ⊤) (f : M →ₗ[S] M')
    (hf : IsBaseChange S' f) (hflat : Module.Flat (R ⧸ I) (M ⧸ (I • (⊤ : Submodule R M))))
    (htor :
      LinearMap.ker (I.subtype.rTensor M) ≤
        LinearMap.ker
          (TensorProduct.lift
            (((TensorProduct.mk R' ↥(I.map (algebraMap R R')) M').restrictScalars₁₂ R R).compl₁₂
              ((Algebra.linearMap R R').restrict (p := I) (q :=
                (I.map (algebraMap R R')).restrictScalars R) fun _ hx ↦ Ideal.mem_map_of_mem _ hx)
              (f.restrictScalars R)))) :
    Module.Flat R' M' := by
  have hfin : Module.Finite S' M' := Module.Finite.equiv hf.equiv
  exact
    Module.Flat.of_rTensor_subtype_injective_of_flat_quotient S' M' (I.map (algebraMap R R'))
      (Module.Flat.map_ne_top_of_isLocalHom hI)
      (DCAG.Flat.LocalCriterion.rTensor_subtype_injective_of_mem hR' T I _
        (fun _ hx ↦ Ideal.mem_map_of_mem _ hx) f hf hflat htor)
      (DCAG.Flat.LocalCriterion.flat_quotient_baseChange hR' T I f hf hflat)

end Module.Flat

/-! ## A larger ideal at the target -/

namespace Module.Flat

/-- Let `R' → S'` be a local homomorphism of Noetherian local rings and let `S'` be a localization
of `S ⊗_R R'`. Let `J ≠ R'` be an ideal that contains the image of the ideal `I` of `R`, `M` a
finite `S`-module and `M' = S' ⊗_S M`. If `M/IM` is flat over `R/I`, `M'/JM'` is flat over `R'/J`
and the map `Tor_1^R(M, R/I) → Tor_1^{R'}(M', R'/J)` is zero, then `M'` is flat over `R'`. See also
[EGA, IV 11.3.12]. -/
theorem of_flat_quotient_of_tor_one_map_eq_zero_of_mem {R R' S S' M M' : Type*} [CommRing R]
    [CommRing R'] [CommRing S] [CommRing S'] [IsLocalRing R'] [IsNoetherianRing R']
    [IsLocalRing S'] [IsNoetherianRing S'] [Algebra R S] [Algebra R R'] [Algebra S S']
    [Algebra R' S'] [IsLocalHom (algebraMap R' S')] [Algebra (S ⊗[R] R') S']
    [IsScalarTower S (S ⊗[R] R') S']
    (hR' :
      (algebraMap (S ⊗[R] R') S').comp
          (Algebra.TensorProduct.includeRight : R' →ₐ[R] S ⊗[R] R').toRingHom =
        algebraMap R' S')
    (T : Submonoid (S ⊗[R] R')) [IsLocalization T S'] [AddCommGroup M] [Module R M] [Module S M]
    [IsScalarTower R S M] [Module.Finite S M] [AddCommGroup M'] [Module R M'] [Module S M']
    [Module R' M'] [Module S' M'] [IsScalarTower R S M'] [IsScalarTower R R' M']
    [IsScalarTower S S' M'] [IsScalarTower R' S' M'] (I : Ideal R) (J : Ideal R')
    (hJ : ∀ a ∈ I, algebraMap R R' a ∈ J) (hJtop : J ≠ ⊤) (f : M →ₗ[S] M') (hf : IsBaseChange S' f)
    (hflat : Module.Flat (R ⧸ I) (M ⧸ (I • (⊤ : Submodule R M))))
    (hflatJ : Module.Flat (R' ⧸ J) (M' ⧸ (J • (⊤ : Submodule R' M'))))
    (htor :
      LinearMap.ker (I.subtype.rTensor M) ≤
        LinearMap.ker
          (TensorProduct.lift
            (((TensorProduct.mk R' ↥J M').restrictScalars₁₂ R R).compl₁₂
              ((Algebra.linearMap R R').restrict (p := I) (q := J.restrictScalars R) hJ)
              (f.restrictScalars R)))) :
    Module.Flat R' M' := by
  have hfin : Module.Finite S' M' := Module.Finite.equiv hf.equiv
  exact
    Module.Flat.of_rTensor_subtype_injective_of_flat_quotient S' M' J hJtop
      (DCAG.Flat.LocalCriterion.rTensor_subtype_injective_of_mem hR' T I J hJ f hf hflat htor)
        hflatJ

end Module.Flat
