/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/Flat/LocalCriterionVariant/Criterion.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Mathlib.Algebra.Module.Presentation.Basic
public import Mathlib.RingTheory.Filtration
public import Mathlib.RingTheory.Flat.Equalizer
public import Mathlib.RingTheory.PicardGroup
public import Preliminaries.CommutativeAlgebra.Flat.LocalCriterionVariant.TorVanishing
import all Preliminaries.CommutativeAlgebra.Flat.LocalCriterionVariant.TorVanishing

/-!
# The local criterion for flatness over Noetherian local rings

## Main results

* `Module.Flat.of_rTensor_subtype_injective_of_flat_quotient`: let `R → S` be a local homomorphism
  of Noetherian local rings, `I ≠ R` an ideal and `M` a finite `S`-module. If `I ⊗_R M → M` is
  injective and `M/IM` is flat over `R/I`, then `M` is flat over `R`.
* `DCAG.Flat.LocalCriterion.eq_zero_of_rTensor_eq_zero`: if `M/IM` is flat over `R/I` and `IR' ⊆ J`,
  then the image of the kernel of `I ⊗_R M → M` generates the kernel of `J ⊗_R M → R' ⊗_R M` over
  `R'`.

## References

* [Stacks Project, Tag 00ML](https://stacks.math.columbia.edu/tag/00ML)
-/

@[expose] public section

universe u v w

open TensorProduct DCAG.UniversalInjectivity.FGIdealTest

namespace Module.Flat

/-- Let `I ⊗_R M → M` be injective, let `M/IM` be flat over `R/I` and let `J` be an ideal of the
Noetherian ring `R`. Then the kernel of `M ⊗_R J → M ⊗_R R` lies in `Iⁿ(M ⊗_R J)` for every `n`. -/
private theorem mem_pow_smul_top_of_lTensor_subtype_eq_zero {R : Type u} {M : Type w} [CommRing R]
    [IsNoetherianRing R] [AddCommGroup M] [Module R M] (I : Ideal R)
    (hflat : Module.Flat (R ⧸ I) (M ⧸ (I • (⊤ : Submodule R M))))
    (htor : Function.Injective (lift (LinearMap.lsmul R M ∘ₗ I.subtype))) (J : Ideal R)
    (n : ℕ) {x : M ⊗[R] J} (hx : LinearMap.lTensor M J.subtype x = 0) :
    x ∈ I ^ n • (⊤ : Submodule R (M ⊗[R] J)) := by
  -- by Artin–Rees, `I ^ (n + c) ∩ J ⊆ I ^ n J`
  obtain ⟨c, hc⟩ := Ideal.exists_pow_inf_eq_pow_smul I (M := R) J
  let L : Ideal R := I ^ (n + c)
  let ρ : J →ₗ[R] R ⧸ L := L.mkQ ∘ₗ J.subtype
  have hinj := DCAG.Flatness.LocalCriterionVariant.lTensor_subtype_injective_of_quotient_annihilated
    I hflat htor (LinearMap.range ρ) (n + c)
    (DCAG.Flatness.LocalCriterionVariant.smul_top_quotient_of_smul_top
      (DCAG.Flatness.LocalCriterionVariant.smul_top_quotient_self L) _)
  have hρ : ρ.rangeRestrict.lTensor M x = 0 := hinj <| by
    rw [map_zero, ← LinearMap.lTensor_comp_apply,
      show (LinearMap.range ρ).subtype ∘ₗ ρ.rangeRestrict = L.mkQ ∘ₗ J.subtype from rfl,
      LinearMap.lTensor_comp_apply, hx, map_zero]
  have h := _root_.lTensor_exact M (LinearMap.exact_subtype_ker_map ρ.rangeRestrict)
    ρ.surjective_rangeRestrict
  refine DCAG.Flatness.LocalCriterionVariant.lTensor_range_subtype_le_smul_top (I ^ n) _
    (fun y hy ↦ ?_) ((h x).mp hρ)
  have hyL : (y : R) ∈ I ^ (n + c) • (⊤ : Submodule R R) ⊓ J := by
    refine ⟨?_, y.2⟩
    rw [LinearMap.ker_rangeRestrict, LinearMap.ker_comp, Submodule.ker_mkQ] at hy
    simpa using hy
  rw [hc (n + c) (Nat.le_add_left c n), Nat.add_sub_cancel] at hyL
  exact Submodule.smul_mono le_rfl inf_le_right hyL

/-- The image `IS` of a proper ideal of a local ring `R` under a local homomorphism into a local
ring `S` is again proper. -/
private theorem map_ne_top_of_isLocalHom {R S : Type*} [CommRing R] [CommRing S] [IsLocalRing R]
    [IsLocalRing S] [Algebra R S] [IsLocalHom (algebraMap R S)] {I : Ideal R} (hI : I ≠ ⊤) :
    I.map (algebraMap R S) ≠ ⊤ := by
  have h : I.map (algebraMap R S) ≤ IsLocalRing.maximalIdeal S :=
    Ideal.map_le_iff_le_comap.mpr fun x hx hu ↦
      IsLocalRing.le_maximalIdeal hI hx (isUnit_of_map_unit _ x hu)
  exact fun htop ↦ (IsLocalRing.maximalIdeal.isMaximal S).ne_top (top_le_iff.mp (htop ▸ h))

/-- Let `R → S` be a local homomorphism of Noetherian local rings, `I ≠ R` an ideal and `M` a finite
`S`-module. If `I ⊗_R M → R ⊗_R M` is injective, that is `Tor₁^R(M, R/I) = 0`, and `M/IM` is flat
over `R/I`, then `M` is flat over `R`. See also [EGA, IV 11.3.12], [SGA, 1 IV 5.6]. -/
@[stacks 00ML]
theorem of_rTensor_subtype_injective_of_flat_quotient {R : Type u} (S : Type v) (M : Type w)
    [CommRing R] [CommRing S] [IsLocalRing R] [IsLocalRing S] [IsNoetherianRing R]
    [IsNoetherianRing S] [Algebra R S] [IsLocalHom (algebraMap R S)] [AddCommGroup M] [Module R M]
    [Module S M] [IsScalarTower R S M] [Module.Finite S M] (I : Ideal R) (hI : I ≠ ⊤)
    (hTor : Function.Injective (I.subtype.rTensor M))
    (hflat : Module.Flat (R ⧸ I) (M ⧸ (I • (⊤ : Submodule R M)))) : Module.Flat R M := by
  have htor := DCAG.Flatness.LocalCriterionVariant.lift_lsmul_injective_of_rTensor_injective I hTor
  rw [Module.Flat.iff_rTensor_injective']
  intro J
  rw [← LinearMap.lTensor_inj_iff_rTensor_inj]
  refine (injective_iff_map_eq_zero _).mpr fun x hx ↦ ?_
  -- `x` lies in `(IS)ⁿ(M ⊗_R J)` for every `n`, and Krull's intersection theorem applies over `S`
  have hx' (n : ℕ) : x ∈ (I.map (algebraMap R S)) ^ n • (⊤ : Submodule S (M ⊗[R] J)) := by
    rw [← Ideal.map_pow, ← Submodule.restrictScalars_mem R, Ideal.smul_restrictScalars]
    exact mem_pow_smul_top_of_lTensor_subtype_eq_zero I hflat htor J n hx
  have : Module.Finite S (M ⊗[S] (S ⊗[R] J)) := Module.Finite.tensorProduct S M (S ⊗[R] J)
  have : Module.Finite S (M ⊗[R] J) :=
    Module.Finite.equiv (TensorProduct.AlgebraTensorModule.cancelBaseChange R S S M J)
  rw [← Submodule.mem_bot S, ← Ideal.iInf_pow_smul_eq_bot_of_isLocalRing (I.map (algebraMap R S))
    (map_ne_top_of_isLocalHom hI)]
  exact (Submodule.mem_iInf _).mpr hx'

end Module.Flat

/-! ## Kernels after a change of the ideal -/

namespace DCAG.Flat.LocalCriterion

section Core

variable {R R' : Type*} [CommRing R] [CommRing R'] [Algebra R R']

/-- The inclusion `I → J` induced by `R → R'`, for `J` an ideal of `R'` containing the image
of the ideal `I` of `R`. -/
private noncomputable def incl (I : Ideal R) (J : Ideal R') (hJ : ∀ a ∈ I, algebraMap R R' a ∈ J) :
    ↥I →ₗ[R] ↥J :=
  (Algebra.linearMap R R').restrict (p := I) (q := J.restrictScalars R) hJ

private theorem incl_apply (I : Ideal R) (J : Ideal R') (hJ : ∀ a ∈ I, algebraMap R R' a ∈ J)
    (a : ↥I) : ((incl I J hJ a : ↥J) : R') = algebraMap R R' (a : R) :=
  rfl

/-- The multiplication `a ⊗ x ↦ a • x` on `I ⊗_R X`. -/
private noncomputable def sm {X : Type*} [AddCommGroup X] [Module R X] (I : Ideal R) :
    ↥I ⊗[R] X →ₗ[R] X :=
  TensorProduct.lift ((LinearMap.lsmul R X).comp I.subtype)

private theorem sm_tmul {X : Type*} [AddCommGroup X] [Module R X] (I : Ideal R) (a : ↥I) (x : X) :
    sm I (a ⊗ₜ[R] x) = (a : R) • x :=
  rfl

private theorem exists_sm_eq {X : Type*} [AddCommGroup X] [Module R X] (I : Ideal R) {y : X}
    (hy : y ∈ I • (⊤ : Submodule R X)) : ∃ θ : ↥I ⊗[R] X, sm I θ = y := by
  refine Submodule.smul_induction_on hy ?_ ?_
  · intro a ha x _
    exact ⟨(⟨a, ha⟩ : ↥I) ⊗ₜ[R] x, rfl⟩
  · rintro x y ⟨θ, hθ⟩ ⟨ρ, hρ⟩
    exact ⟨θ + ρ, by rw [map_add, hθ, hρ]⟩

/-- The change of the left factor from `J` to `R'`, an `R'`-linear map `J ⊗_R X → R' ⊗_R X`. -/
private noncomputable abbrev sg (J : Ideal R') (X : Type*) [AddCommGroup X] [Module R X] :
    ↥J ⊗[R] X →ₗ[R'] R' ⊗[R] X :=
  AlgebraTensorModule.map J.subtype LinearMap.id

private theorem sg_eq_rTensor (J : Ideal R') (X : Type*) [AddCommGroup X] [Module R X]
    (y : ↥J ⊗[R] X) : sg J X y = LinearMap.rTensor X (J.subtype.restrictScalars R) y := by
  induction y using TensorProduct.inductionOn with
  | tmul a x => simp
  | add a b ha hb => rw [map_add, map_add, ha, hb]

private theorem sg_injective (J : Ideal R') (X : Type*) [AddCommGroup X] [Module R X]
    [Module.Flat R X] : Function.Injective (sg (R := R) J X) := by
  have h : ⇑(sg (R := R) J X) = ⇑(LinearMap.rTensor X (J.subtype.restrictScalars R)) :=
    funext (sg_eq_rTensor J X)
  rw [h]
  exact Module.Flat.rTensor_preserves_injective_linearMap _ Subtype.val_injective

private theorem sg_tau (I : Ideal R) (J : Ideal R') (hJ : ∀ a ∈ I, algebraMap R R' a ∈ J)
    (X : Type*) [AddCommGroup X] [Module R X] (θ : ↥I ⊗[R] X) :
    sg J X (LinearMap.rTensor X (incl I J hJ) θ) = 1 ⊗ₜ[R] (sm I θ) := by
  induction θ using TensorProduct.inductionOn with
  | tmul a
    x =>
    simp only [LinearMap.rTensor_tmul, AlgebraTensorModule.map_tmul, LinearMap.id_coe, id_eq,
      Submodule.coe_subtype, incl_apply, sm_tmul]
    rw [Algebra.algebraMap_eq_smul_one, TensorProduct.smul_tmul]
  | add a b ha hb => rw [map_add, map_add, ha, hb, map_add, TensorProduct.tmul_add]

private theorem atm_map_id_eq_lTensor {W X Y : Type*} [AddCommGroup W] [Module R W] [Module R' W]
    [IsScalarTower R R' W] [AddCommGroup X] [Module R X] [AddCommGroup Y] [Module R Y]
    (g : X →ₗ[R] Y) (y : W ⊗[R] X) :
    AlgebraTensorModule.map (LinearMap.id : W →ₗ[R'] W) g y = LinearMap.lTensor W g y := by
  induction y using TensorProduct.inductionOn with
  | tmul w x => simp
  | add a b ha hb => rw [map_add, map_add, ha, hb]

/-- `sg` is natural in the right factor. -/
private theorem sg_natural (J : Ideal R') {X Y : Type*} [AddCommGroup X] [Module R X]
    [AddCommGroup Y] [Module R Y] (g : X →ₗ[R] Y) (w : ↥J ⊗[R] X) :
    sg J Y (AlgebraTensorModule.map (LinearMap.id : ↥J →ₗ[R'] ↥J) g w) =
      AlgebraTensorModule.map (LinearMap.id : R' →ₗ[R'] R') g (sg J X w) := by
  induction w using TensorProduct.inductionOn with
  | tmul a x => simp
  | add a b ha hb => simp only [map_add, ha, hb]

/-- Composing `sg` with the reduction `R' → R'/J` kills everything. -/
private theorem mk_sg (J : Ideal R') (X : Type*) [AddCommGroup X] [Module R X] (w : ↥J ⊗[R] X) :
    LinearMap.rTensor X (J.mkQ.restrictScalars R) (sg J X w) = 0 := by
  induction w using TensorProduct.inductionOn with
  | tmul a
    x =>
    simp only [AlgebraTensorModule.map_tmul, LinearMap.id_coe, id_eq, Submodule.coe_subtype,
      LinearMap.rTensor_tmul, LinearMap.coe_restrictScalars, Submodule.mkQ_apply]
    rw [(Submodule.Quotient.mk_eq_zero _).2 a.2, TensorProduct.zero_tmul]
  | add a b ha hb => rw [map_add, map_add, ha, hb, add_zero]

/-- The element of `I ⊗_R M` attached to `θ : I ⊗_R F` lies in `Ker(I ⊗_R M → R ⊗_R M)` if `sm I θ`
lies in `Ker π`. -/
private theorem rTensor_subtype_lTensor (I : Ideal R) {F M : Type*} [AddCommGroup F] [Module R F]
    [AddCommGroup M] [Module R M] (π : F →ₗ[R] M) (θ : ↥I ⊗[R] F) :
    TensorProduct.lid R M (LinearMap.rTensor M I.subtype (LinearMap.lTensor ↥I π θ)) =
      π (sm I θ) := by
  induction θ using TensorProduct.inductionOn with
  | tmul a x => simp [sm_tmul]
  | add a b ha hb => simp only [map_add, ha, hb]

private theorem lTensor_incl_natural (I : Ideal R) (J : Ideal R')
    (hJ : ∀ a ∈ I, algebraMap R R' a ∈ J) {F M : Type*} [AddCommGroup F] [Module R F]
    [AddCommGroup M] [Module R M] (π : F →ₗ[R] M) (θ : ↥I ⊗[R] F) :
    AlgebraTensorModule.map (LinearMap.id : ↥J →ₗ[R'] ↥J) π (LinearMap.rTensor F (incl I J hJ) θ) =
      LinearMap.rTensor M (incl I J hJ) (LinearMap.lTensor ↥I π θ) := by
  induction θ using TensorProduct.inductionOn with
  | tmul a x => simp
  | add a b ha hb => simp only [map_add, ha, hb]

/-- Let `X → Y → P → 0` be exact with `X → Y` injective, let `I` kill `X` and `Y`, and let `P` be
flat over `A/I`. Then `W ⊗ X → W ⊗ Y` is injective for every `A/I`-module `W`. -/
private theorem lTensor_injective_of_exact_of_flat_quotient {A X Y P W : Type*} [CommRing A]
    {I : Ideal A} [AddCommGroup X] [Module A X] [AddCommGroup Y] [Module A Y] [AddCommGroup P]
    [Module A P] [Module (A ⧸ I) P] [IsScalarTower A (A ⧸ I) P] [Module.Flat (A ⧸ I) P]
    [AddCommGroup W] [Module A W] [Module (A ⧸ I) W] [IsScalarTower A (A ⧸ I) W]
    (hX : I • (⊤ : Submodule A X) = ⊥) (hY : I • (⊤ : Submodule A Y) = ⊥) (u : X →ₗ[A] Y)
    (hu : Function.Injective u) (p : Y →ₗ[A] P) (hp : Function.Surjective p)
    (hup : Function.Exact u p) : Function.Injective (u.lTensor W) := by
  have hs : Function.Surjective (algebraMap A (A ⧸ I)) := Ideal.Quotient.mk_surjective
  have hX' := isTorsionBySet_of_smul_top_eq_bot hX
  have hY' := isTorsionBySet_of_smul_top_eq_bot hY
  let : Module (A ⧸ I) X := hX'.module
  let : Module (A ⧸ I) Y := hY'.module
  have : IsScalarTower A (A ⧸ I) X := hX'.isScalarTower
  have : IsScalarTower A (A ⧸ I) Y := hY'.isScalarTower
  have : CompatibleSMul A (A ⧸ I) W X := .of_algebraMap_surjective _ _ hs
  have : CompatibleSMul A (A ⧸ I) W Y := .of_algebraMap_surjective _ _ hs
  let e := TensorProduct.equivOfCompatibleSMul A (A ⧸ I) A W X
  let e' := TensorProduct.equivOfCompatibleSMul A (A ⧸ I) A W Y
  let u' := u.extendScalarsOfSurjective hs
  have h (t) : u.lTensor W (e t) = e' (u'.lTensor W t) := by
    induction t with
    | tmul w x => rfl
    | add t t' h h' => simp only [map_add, h, h']
  refine Function.Injective.of_comp_right (g := e) ?_ e.surjective
  rw [show _ ∘ _ = e' ∘ u'.lTensor W from funext h]
  exact e'.injective.comp (LinearMap.lTensor_injective_of_exact_of_flat
    (p.extendScalarsOfSurjective hs) hp u' hu hup W)

/-- The flatness step of Stacks 00MM: let `π : F → M` be surjective with kernel `Z` and let `M/IM`
be flat over `A/I`. For an `A/I`-module `W`, the kernel of `W ⊗ Z → W ⊗ F` is the image of
`W ⊗ (Z ∩ IF)`. -/
private theorem ker_lTensor_le_range_of_flat_quotient {A W F M : Type*} [CommRing A] (I : Ideal A)
    [AddCommGroup W] [Module A W] [Module (A ⧸ I) W] [IsScalarTower A (A ⧸ I) W]
    [AddCommGroup F] [Module A F] [AddCommGroup M] [Module A M] (π : F →ₗ[A] M)
    (hπ : Function.Surjective π) [Module.Flat (A ⧸ I) (M ⧸ I • (⊤ : Submodule A M))]
    {ζ : W ⊗[A] LinearMap.ker π} (hζ : (LinearMap.ker π).subtype.lTensor W ζ = 0) :
    ζ ∈ LinearMap.range
      (((I • (⊤ : Submodule A F)).comap (LinearMap.ker π).subtype).subtype.lTensor W) := by
  let D := (I • (⊤ : Submodule A F)).comap (LinearMap.ker π).subtype
  -- with `Z = ker π`, `Z ⧸ (Z ∩ IF) → F ⧸ IF → M ⧸ IM → 0` is exact and its
  -- first map is injective
  let u : LinearMap.ker π ⧸ D →ₗ[A] F ⧸ I • (⊤ : Submodule A F) :=
    D.mapQ _ (LinearMap.ker π).subtype le_rfl
  let p : F ⧸ I • (⊤ : Submodule A F) →ₗ[A] M ⧸ I • (⊤ : Submodule A M) :=
    Submodule.mapQ _ _ π (Submodule.smul_top_le_comap_smul_top I π)
  have hu : Function.Injective u := (injective_mapQ_iff _ _).mpr le_rfl
  have hp : Function.Surjective p := .of_comp (g := Submodule.mkQ _) <|
    (Submodule.mkQ_surjective (I • (⊤ : Submodule A M))).comp hπ
  have hup : Function.Exact u p := fun y ↦ by
    obtain ⟨f, rfl⟩ := Submodule.mkQ_surjective _ y
    refine ⟨fun hy ↦ ?_, ?_⟩
    · have hf : π f ∈ (I • (⊤ : Submodule A F)).map π := by
        rw [Submodule.map_smul'', Submodule.map_top, LinearMap.range_eq_top.mpr hπ]
        exact (Submodule.Quotient.mk_eq_zero _).mp hy
      obtain ⟨g, hg, hgf⟩ := hf
      exact ⟨D.mkQ ⟨f - g, by simp [hgf]⟩, (Submodule.Quotient.eq _).mpr (by simpa using hg)⟩
    · rintro ⟨x, hx⟩
      obtain ⟨z, rfl⟩ := D.mkQ_surjective x
      rw [← hx]
      exact congrArg (Submodule.mkQ _) z.2
  have hY := smul_top_quotient_smul_top I F
  refine (lTensor_exact W (LinearMap.exact_subtype_mkQ D) D.mkQ_surjective ζ).mp <|
    lTensor_injective_of_exact_of_flat_quotient (smul_top_eq_bot_of_injective u hu hY) hY u hu p hp
      hup ?_
  rw [map_zero, ← LinearMap.lTensor_comp_apply,
    show u ∘ₗ D.mkQ = Submodule.mkQ _ ∘ₗ (LinearMap.ker π).subtype from rfl,
    LinearMap.lTensor_comp_apply, hζ, map_zero]

section Presentation

variable {M Q F : Type*} [AddCommGroup M] [Module R M] [AddCommGroup Q] [Module R' Q]
  [AddCommGroup F] [Module R F] (J : Ideal R') (π : F →ₗ[R] M) (ψ : J ⊗[R] M →ₗ[R'] Q)

/-- The image in `R' ⊗ F` of the kernel of `J ⊗ F → J ⊗ M → Q`. -/
private noncomputable abbrev kerImage : Submodule R' (R' ⊗[R] F) :=
  (LinearMap.ker (ψ ∘ₗ AlgebraTensorModule.map LinearMap.id π)).map (sg J F)

/-- Let `Z` be the kernel of `π : F → M`. The image of `J ⊗ Z` lies in `kerImage J π ψ`. -/
private theorem lTensor_rTensor_mem_kerImage (d : J ⊗[R] LinearMap.ker π) :
    (LinearMap.ker π).subtype.lTensor R' ((J.subtype.restrictScalars R).rTensor _ d) ∈
      kerImage J π ψ := by
  induction d with
  | tmul a z => exact ⟨a ⊗ₜ (z : F), by simp, by simp⟩
  | add d d' h h' =>
    rw [map_add, map_add]
    exact add_mem h h'

/-- Let `Z` be the kernel of `π : F → M` and let `ψ` vanish on the image of `Ker(I ⊗ M → R ⊗ M)`.
The image of `R' ⊗ (Z ∩ IF)` lies in `kerImage J π ψ`. -/
private theorem lTensor_mem_kerImage (I : Ideal R) (hJ : ∀ a ∈ I, algebraMap R R' a ∈ J)
    (hψ : ∀ x : I ⊗[R] M, LinearMap.rTensor M I.subtype x = 0 →
      ψ (LinearMap.rTensor M (incl I J hJ) x) = 0)
    (x : R' ⊗[R] ((I • (⊤ : Submodule R F)).comap (LinearMap.ker π).subtype)) :
    (LinearMap.ker π).subtype.lTensor R' ((Submodule.subtype _).lTensor R' x) ∈
      kerImage J π ψ := by
  induction x with
  | tmul r z =>
    obtain ⟨θ, hθ⟩ := exists_sm_eq I z.2
    refine ⟨r • LinearMap.rTensor F (incl I J hJ) θ, ?_, ?_⟩
    · rw [SetLike.mem_coe, LinearMap.mem_ker, map_smul, LinearMap.comp_apply, lTensor_incl_natural,
        hψ, smul_zero]
      apply (TensorProduct.lid R M).injective
      rw [map_zero, rTensor_subtype_lTensor, hθ]
      exact z.1.2
    · rw [map_smul, sg_tau, hθ, TensorProduct.smul_tmul', smul_eq_mul, mul_one,
        LinearMap.lTensor_tmul, LinearMap.lTensor_tmul]
      rfl
  | add x x' h h' =>
    rw [map_add, map_add]
    exact add_mem h h'

end Presentation

/-- Let `M/IM` be flat over `R/I` and let `IR' ⊆ J`. An `R'`-linear map on `J ⊗_R M` that vanishes
on the image of `Ker(I ⊗_R M → R ⊗_R M)` vanishes on `Ker(J ⊗_R M → R' ⊗_R M)`. -/
private theorem eq_zero_of_rTensor_eq_zero {M Q : Type*} [AddCommGroup M] [Module R M]
    [AddCommGroup Q] [Module R' Q] (I : Ideal R) (J : Ideal R')
    (hJ : ∀ a ∈ I, algebraMap R R' a ∈ J)
    (hflat : Module.Flat (R ⧸ I) (M ⧸ (I • (⊤ : Submodule R M)))) (ψ : J ⊗[R] M →ₗ[R'] Q)
    (hψ : ∀ x : I ⊗[R] M, LinearMap.rTensor M I.subtype x = 0 →
      ψ (LinearMap.rTensor M (incl I J hJ) x) = 0)
    (z : J ⊗[R] M) (hz : sg J M z = 0) : ψ z = 0 := by
  let _ : Algebra (R ⧸ I) (R' ⧸ J) := Ideal.Quotient.algebraQuotientOfLEComap hJ
  have _ : IsScalarTower R (R ⧸ I) (R' ⧸ J) := IsScalarTower.of_algebraMap_eq (fun _ ↦ rfl)
  let π := Finsupp.linearCombination R (id : M → M)
  have hπ : Function.Surjective π := Finsupp.linearCombination_id_surjective R M
  let D := (I • (⊤ : Submodule R (M →₀ R))).comap (LinearMap.ker π).subtype
  let q : R' →ₗ[R] R' ⧸ J := J.mkQ.restrictScalars R
  -- `z` comes from `η`, and the image of `η` in `R' ⊗ F` comes from `ζ ∈ R' ⊗ Ker π`
  obtain ⟨η, hη⟩ := LinearMap.lTensor_surjective J hπ z
  rw [← atm_map_id_eq_lTensor (R' := R')] at hη
  obtain ⟨ζ, hζ⟩ := (lTensor_exact R' (LinearMap.exact_subtype_ker_map π) hπ (sg J _ η)).mp <| by
    rw [← atm_map_id_eq_lTensor (R' := R'), ← sg_natural, hη, hz]
  -- modulo `J`, `ζ` comes from `R' ⊗ (Ker π ∩ IF)`; the difference comes from `J ⊗ Ker π`
  obtain ⟨ν, hν⟩ := ker_lTensor_le_range_of_flat_quotient (W := R' ⧸ J) I π hπ
    (ζ := q.rTensor _ ζ) (by rw [← LinearMap.rTensor_lTensor_comm_apply, hζ, mk_sg])
  obtain ⟨ν, rfl⟩ := LinearMap.rTensor_surjective D (g := q) J.mkQ_surjective ν
  obtain ⟨δ, hδ⟩ := (rTensor_exact (f := J.subtype.restrictScalars R) (g := q) _
    (LinearMap.exact_subtype_mkQ J) J.mkQ_surjective (ζ - D.subtype.lTensor R' ν)).mp
      (by rw [map_sub, LinearMap.rTensor_lTensor_comm_apply, hν, sub_self])
  obtain ⟨w, hw, hwη⟩ : sg J _ η ∈ kerImage J π ψ := by
    rw [← hζ, ← sub_add_cancel ζ (D.subtype.lTensor R' ν), map_add, ← hδ]
    exact add_mem (lTensor_rTensor_mem_kerImage J π ψ δ) (lTensor_mem_kerImage J π ψ I hJ hψ ν)
  rw [← hη, ← sg_injective J _ hwη]
  exact hw

section BaseChange

variable {M N : Type*} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] [Module R' N]
  [IsScalarTower R R' N]

/-- For `N` the base change of `M` to `R'` and `P` an `R'`-module, the canonical `R'`-linear
identification `P ⊗_R M = N ⊗_{R'} P`. -/
private noncomputable def bc {j : M →ₗ[R] N} (hj : IsBaseChange R' j) (P : Type*) [AddCommGroup P]
    [Module R P] [Module R' P] [IsScalarTower R R' P] : P ⊗[R] M ≃ₗ[R'] N ⊗[R'] P :=
  ((AlgebraTensorModule.cancelBaseChange R R' R' P M).symm.trans
        (TensorProduct.congr (LinearEquiv.refl R' P) hj.equiv)).trans
    (TensorProduct.comm R' P N)

private theorem bc_tmul {j : M →ₗ[R] N} (hj : IsBaseChange R' j) (P : Type*) [AddCommGroup P]
    [Module R P] [Module R' P] [IsScalarTower R R' P] (a : P) (m : M) :
    bc hj P (a ⊗ₜ[R] m) = j m ⊗ₜ[R'] a := by simp [bc, IsBaseChange.equiv_tmul]

private theorem bc_sg {j : M →ₗ[R] N} (hj : IsBaseChange R' j) (J : Ideal R') (v : ↥J ⊗[R] M) :
    LinearMap.lTensor N J.subtype (bc hj ↥J v) = bc hj R' (sg J M v) := by
  induction v using TensorProduct.inductionOn with
  | tmul a m => simp [bc_tmul]
  | add x y hx hy => rw [map_add, map_add, hx, hy, map_add, map_add]

end BaseChange

end Core

end DCAG.Flat.LocalCriterion
