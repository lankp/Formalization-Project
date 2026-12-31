/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Homology/PseudoCoherent/HomFlat.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.MoreOnAlgebra.PseudoCoherent.Coherent
public import Preliminaries.CommutativeAlgebra.Coherent.Basic
public import Mathlib
public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRingsExact
public import Mathlib.Algebra.Category.ModuleCat.Ulift
public import Mathlib.RingTheory.Coalgebra.IsFrobenius
public import Mathlib.RingTheory.HopfAlgebra.Basic
public import Mathlib.RingTheory.TotallySplit
public import Mathlib.Tactic.Basify
public import Preliminaries.CommutativeAlgebra.Tor.TorOneBaseChange
public import Preliminaries.CommutativeAlgebra.Ext.BaseChange
public import Preliminaries.MoreOnAlgebra.PseudoCoherent.Module
import Preliminaries.Tags.EgaSgaAttribute

/-!
# Hom and Ext against a flat tensor factor

Let `R` be a commutative ring. For a finitely presented `R`-module `M` and a flat `R`-module `L`
the canonical map `Hom_R(M, N) ⊗_R L → Hom_R(M, N ⊗_R L)` is bijective, and if `M` is only
`(-d)`-pseudo-coherent the analogous comparison
`Ext^i_R(M, N) ⊗_R L → Ext^i_R(M, N ⊗_R L)` is bijective in every degree `i < d`.

## Main definitions

* `DCAG.PseudoCoherence.tensorElementHom`: the map `L → Hom_R(N, N ⊗_R L)` sending `l`
  to `n ↦ n ⊗ l`.
* `DCAG.PseudoCoherence.canonicalExtTensorComparison`: the canonical comparison
  `Ext^i_R(M, N) ⊗_R L → Ext^i_R(M, N ⊗_R L)`, obtained from `tensorElementHom` by
  postcomposition.
* `DCAG.PseudoCoherence.homBaseChangeComparison`: the canonical Hom base-change map
  `Hom_R(M, N) ⊗_R S → Hom_S(S ⊗_R M, S ⊗_R N)`, with the scalar ring as the right tensor
  factor.
* `DCAG.PseudoCoherence.uliftExtLinearEquiv₀`: the identification of degree-zero Ext
  between canonical universe lifts with Hom between the original modules.

## Main results

* `DCAG.PseudoCoherence.canonicalExtTensorComparison_bijective`: the Hom comparison is
  bijective for a finitely presented source, and the Ext comparison is bijective below the
  pseudo-coherence cutoff, Stacks 087Q.
* `DCAG.PseudoCoherence.baseChange_ext_bijective_of_pseudoCoherent`: the canonical Ext
  base-change comparison along a flat algebra, its uniqueness, its degree-zero identification
  with the Hom base-change map, and its bijectivity ranges, Stacks 087R.

## References

* [Stacks Project, Tag 087Q](https://stacks.math.columbia.edu/tag/087Q)
* [Stacks Project, Tag 087R](https://stacks.math.columbia.edu/tag/087R)
-/

@[expose] public section

open CategoryTheory
open scoped TensorProduct

namespace DCAG.PseudoCoherence

section TensorFactor

universe u v w x

variable (R : Type u) [CommRing R]

/-! ### The canonical Ext--tensor comparison -/

/-- An additive map lifts uniquely along a bijective one, and the lift of a bijective map is
bijective. -/
private theorem exists_lift_of_bijective {M N P : Type*} [AddMonoid M] [AddMonoid N] [AddMonoid P]
    {c : N →+ P} (hc : Function.Bijective c) (a : M →+ P) :
    ∃ β : M →+ N, c.comp β = a ∧ (∀ γ : M →+ N, c.comp γ = a → γ = β) ∧
      (Function.Bijective a → Function.Bijective β) := by
  let e := AddEquiv.ofBijective c hc
  have he : c.comp (e.symm.toAddMonoidHom.comp a) = a :=
    AddMonoidHom.ext fun x ↦ e.apply_symm_apply (a x)
  exact ⟨e.symm.toAddMonoidHom.comp a, he, fun γ hγ ↦ AddMonoidHom.ext fun x ↦
    hc.injective (DFunLike.congr_fun (hγ.trans he.symm) x), fun h ↦ e.symm.bijective.comp h⟩

section Comparison

variable [Small.{v} R]

/-- The map `K → Hom_R(Y, Y ⊗ K)` sending `k` to `y ↦ y ⊗ k`. -/
def tensorElementHom (Y K : ModuleCat.{v} R) :
    K →ₗ[R] (Y ⟶ ModuleCat.of R (Y ⊗[R] K)) :=
  ModuleCat.homLinearEquiv.symm.toLinearMap.comp (TensorProduct.mk R Y K).flip

/-- The canonical comparison `Extⁱ_R(X,Y) ⊗_R K → Extⁱ_R(X,Y ⊗_R K)`.
It is defined for every tensor factor. -/
noncomputable def canonicalExtTensorComparison (X Y K : ModuleCat.{v} R) (i : ℕ) :
    (Abelian.Ext X Y i) ⊗[R] K →ₗ[R]
      Abelian.Ext X (ModuleCat.of R (Y ⊗[R] K)) i :=
  let kToExt : K →ₗ[R] Abelian.Ext Y (ModuleCat.of R (Y ⊗[R] K)) 0 :=
    (Abelian.Ext.linearEquiv₀ (R := R)).symm.toLinearMap.comp (tensorElementHom R Y K)
  TensorProduct.lift
    (((Abelian.Ext.bilinearCompOfLinear R X Y (ModuleCat.of R (Y ⊗[R] K))
      i 0 i (add_zero i)).flip.comp kToExt).flip)

/-- On pure tensors, the comparison is postcomposition by `y ↦ y ⊗ k`. -/
theorem canonicalExtTensorComparison_tmul (X Y K : ModuleCat.{v} R)
    (i : ℕ) (e : Abelian.Ext X Y i) (k : K) :
    canonicalExtTensorComparison R X Y K i (e ⊗ₜ[R] k) =
      e.comp (Abelian.Ext.mk₀ (tensorElementHom R Y K k)) (add_zero i) := by
  rfl

end Comparison

/-! ### The Hom comparison for a finitely presented source -/

/-- Precomposition with an exact pair of maps whose second member is surjective is exact. -/
private theorem exact_lcomp
    {A B C D : Type*} [AddCommGroup A] [AddCommGroup B]
    [AddCommGroup C] [AddCommGroup D]
    [Module R A] [Module R B] [Module R C] [Module R D]
    (f : A →ₗ[R] B) (g : B →ₗ[R] C) (hg : Function.Surjective g)
    (h : Function.Exact f g) :
    Function.Exact (LinearMap.lcomp R D g) (LinearMap.lcomp R D f) := by
  intro k
  constructor
  · intro hk
    have hker : g.ker ≤ k.ker := by
      intro b hb
      obtain ⟨a, rfl⟩ := (h b).mp hb
      exact DFunLike.congr_fun hk a
    refine ⟨((g.ker.liftQ k hker).comp
      (g.quotKerEquivOfSurjective hg).symm.toLinearMap), ?_⟩
    ext b
    simp
  · rintro ⟨k, rfl⟩
    ext a
    change k (g (f a)) = 0
    rw [(h (f a)).mpr ⟨a, rfl⟩, map_zero]

/-- The Hom--tensor map is natural in the source. -/
private theorem rTensorHomToHomRTensor_lcomp
    {A B N L : Type*} [AddCommGroup A] [AddCommGroup B]
    [AddCommGroup N] [AddCommGroup L]
    [Module R A] [Module R B] [Module R N] [Module R L]
    (f : A →ₗ[R] B) :
    (LinearMap.lcomp R (N ⊗[R] L) f).comp
        (TensorProduct.rTensorHomToHomRTensor (RingHom.id R) B N L) =
      (TensorProduct.rTensorHomToHomRTensor (RingHom.id R) A N L).comp
        ((LinearMap.lcomp R N f).rTensor L) := by
  ext k l a
  rfl

/-- The Hom--tensor map is bijective for a finite projective source, with no flatness needed. -/
private theorem rTensorHomToHomRTensor_bijective_of_finite_projective
    (M N L : Type*) [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] [AddCommGroup L] [Module R L]
    [Module.Finite R M] [Module.Projective R M] :
    Function.Bijective
      (TensorProduct.rTensorHomToHomRTensor (RingHom.id R) M N L) := by
  have he : ⇑(rTensorHomEquivHomRTensor R M N L) =
      ⇑(TensorProduct.rTensorHomToHomRTensor (RingHom.id R) M N L) :=
    funext rTensorHomEquivHomRTensor_apply
  rw [← he]
  exact (rTensorHomEquivHomRTensor R M N L).bijective

/-- The Hom--tensor map is bijective for a finitely presented source and a flat tensor factor. -/
private theorem rTensorHomToHomRTensor_bijective_of_finitePresentation
    (M : Type v) (N : Type w) (L : Type x)
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    [AddCommGroup L] [Module R L] [Module.Flat R L]
    (hM : Module.FinitePresentation R M) :
    Function.Bijective
      (TensorProduct.rTensorHomToHomRTensor (RingHom.id R) M N L) := by
  let := hM
  obtain ⟨n, m, g, f, hg, hfg⟩ := Module.FinitePresentation.exists_fin' R M
  apply LinearMap.bijective_of_bijective_of_injective_of_left_exact
    ((LinearMap.lcomp R N g).rTensor L) ((LinearMap.lcomp R N f).rTensor L)
    (LinearMap.lcomp R (N ⊗[R] L) g) (LinearMap.lcomp R (N ⊗[R] L) f)
    _ (TensorProduct.rTensorHomToHomRTensor (RingHom.id R) (Fin n → R) N L)
    (TensorProduct.rTensorHomToHomRTensor (RingHom.id R) (Fin m → R) N L)
    (rTensorHomToHomRTensor_lcomp R g) (rTensorHomToHomRTensor_lcomp R f)
    (Module.Flat.rTensor_exact L (exact_lcomp R f g hg hfg))
    (exact_lcomp R f g hg hfg)
  · exact rTensorHomToHomRTensor_bijective_of_finite_projective R _ _ _
  · exact (rTensorHomToHomRTensor_bijective_of_finite_projective R _ _ _).1
  · exact Module.Flat.rTensor_preserves_injective_linearMap _
      (LinearMap.lcomp_injective_of_surjective g hg)
  · exact LinearMap.lcomp_injective_of_surjective g hg

/-! ### The Ext comparison along a finite free resolution -/

section Ext

variable [Small.{v} R]

/-- The degree-zero identification sends the class of a morphism to that morphism. -/
private theorem linearEquiv₀_mk₀ {X Y : ModuleCat.{v} R} (f : X ⟶ Y) :
    Abelian.Ext.linearEquiv₀ (R := R) (Abelian.Ext.mk₀ f) = f :=
  (Abelian.Ext.linearEquiv₀ (R := R)).apply_symm_apply f

/-- In degree zero the Ext comparison is the Hom--tensor map. -/
private theorem canonicalExtTensorComparison_zero_bijective
    (X Y K : ModuleCat.{v} R)
    (hX : Function.Bijective
      (TensorProduct.rTensorHomToHomRTensor (RingHom.id R) X Y K)) :
    Function.Bijective (canonicalExtTensorComparison R X Y K 0) := by
  let e : Abelian.Ext X Y 0 ≃ₗ[R] (X →ₗ[R] Y) :=
    Abelian.Ext.linearEquiv₀.trans ModuleCat.homLinearEquiv
  let e' : Abelian.Ext X (ModuleCat.of R (Y ⊗[R] K)) 0 ≃ₗ[R]
      (X →ₗ[R] Y ⊗[R] K) :=
    Abelian.Ext.linearEquiv₀.trans ModuleCat.homLinearEquiv
  have h : e'.toLinearMap.comp (canonicalExtTensorComparison R X Y K 0) =
      (TensorProduct.rTensorHomToHomRTensor (RingHom.id R) X Y K).comp
        (e.toLinearMap.rTensor K) := by
    ext a k x
    obtain ⟨f, rfl⟩ := (Abelian.Ext.linearEquiv₀ (R := R)).symm.surjective a
    simp [e, e', canonicalExtTensorComparison_tmul, Abelian.Ext.mk₀_comp_mk₀,
      tensorElementHom, linearEquiv₀_mk₀]
    rfl
  have hb : Function.Bijective (e'.toLinearMap.comp
      (canonicalExtTensorComparison R X Y K 0)) := by
    rw [h]
    exact hX.comp (e.rTensor K).bijective
  exact (e'.bijective.of_comp_iff' _).mp hb

/-- The Ext comparison is natural for precomposition by a class in the source. -/
private theorem canonicalExtTensorComparison_precomp
    {X X' Y K : ModuleCat.{v} R} {a b c : ℕ}
    (f : Abelian.Ext X X' a) (h : a + b = c) :
    (f.precompOfLinear R (ModuleCat.of R (Y ⊗[R] K)) h).comp
        (canonicalExtTensorComparison R X' Y K b) =
      (canonicalExtTensorComparison R X Y K c).comp
        ((f.precompOfLinear R Y h).rTensor K) := by
  refine TensorProduct.ext (LinearMap.ext fun e ↦ LinearMap.ext fun k ↦ ?_)
  change f.comp (canonicalExtTensorComparison R X' Y K b (e ⊗ₜ[R] k)) h =
    canonicalExtTensorComparison R X Y K c ((f.comp e h) ⊗ₜ[R] k)
  rw [canonicalExtTensorComparison_tmul, canonicalExtTensorComparison_tmul]
  exact (Abelian.Ext.comp_assoc_of_third_deg_zero f e _ h).symm

/-- Two consecutive maps of the contravariant long exact sequence of a short exact sequence. See
also [SGA, 4½ Etat_0 1.1.2]. -/
private theorem ext_precomp_extClass_exact
    {S : ShortComplex (ModuleCat.{v} R)} (hS : S.ShortExact)
    (Y : ModuleCat.{v} R) (n : ℕ) :
    Function.Exact ((Abelian.Ext.mk₀ S.f).precompOfLinear R Y (zero_add n))
      (hS.extClass.precompOfLinear R Y (by lia : 1 + n = n + 1)) := by
  intro a
  constructor
  · exact Abelian.Ext.contravariant_sequence_exact₁ hS Y a (by lia)
  · rintro ⟨b, rfl⟩
    exact hS.extClass_comp_assoc (h := by lia) b

/-- Precomposition by the extension class is surjective when the middle term is projective. -/
private theorem ext_precomp_extClass_surjective
    {S : ShortComplex (ModuleCat.{v} R)} (hS : S.ShortExact)
    [Projective S.X₂] (Y : ModuleCat.{v} R) (n : ℕ) :
    Function.Surjective
      (hS.extClass.precompOfLinear R Y (by lia : 1 + n = n + 1)) := fun a ↦
  Abelian.Ext.contravariant_sequence_exact₃ hS Y a (Abelian.Ext.eq_zero_of_projective _) (by lia)

/-- The inductive step: bijectivity in degree `n` for the sub- and middle terms of a short exact
sequence with projective middle term gives bijectivity in degree `n + 1` for the quotient. -/
private theorem canonicalExtTensorComparison_bijective_of_shortExact
    {S : ShortComplex (ModuleCat.{v} R)} (hS : S.ShortExact)
    [Projective S.X₂] (Y K : ModuleCat.{v} R) [Module.Flat R K]
    (n : ℕ)
    (h₁ : Function.Bijective (canonicalExtTensorComparison R S.X₁ Y K n))
    (h₂ : Function.Surjective (canonicalExtTensorComparison R S.X₂ Y K n)) :
    Function.Bijective (canonicalExtTensorComparison R S.X₃ Y K (n + 1)) := by
  apply LinearMap.bijective_of_surjective_of_bijective_of_right_exact
    (((Abelian.Ext.mk₀ S.f).precompOfLinear R Y (zero_add n)).rTensor K)
    ((hS.extClass.precompOfLinear R Y (by lia : 1 + n = n + 1)).rTensor K)
    ((Abelian.Ext.mk₀ S.f).precompOfLinear R
      (ModuleCat.of R (Y ⊗[R] K)) (zero_add n))
    (hS.extClass.precompOfLinear R (ModuleCat.of R (Y ⊗[R] K))
      (by lia : 1 + n = n + 1))
    (canonicalExtTensorComparison R S.X₂ Y K n)
    (canonicalExtTensorComparison R S.X₁ Y K n) _
    (canonicalExtTensorComparison_precomp R _ _) (canonicalExtTensorComparison_precomp R _ _)
    (Module.Flat.rTensor_exact K (ext_precomp_extClass_exact R hS Y n))
    (ext_precomp_extClass_exact R hS _ n) h₂ h₁
  · exact LinearMap.rTensor_surjective K (ext_precomp_extClass_surjective R hS Y n)
  · exact ext_precomp_extClass_surjective R hS _ n

/-- For a finite projective source the comparison is bijective in every degree: degree zero is
the Hom--tensor map and the higher Ext groups vanish on both sides. -/
private theorem canonicalExtTensorComparison_bijective_of_finite_projective
    (X Y K : ModuleCat.{v} R)
    [Module.Finite R X] [Module.Projective R X] (i : ℕ) :
    Function.Bijective (canonicalExtTensorComparison R X Y K i) := by
  cases i with
  | zero =>
      exact canonicalExtTensorComparison_zero_bijective R X Y K
        (rTensorHomToHomRTensor_bijective_of_finite_projective R X Y K)
  | succ i =>
    let := Abelian.Ext.subsingleton_of_projective X Y i
    let := Abelian.Ext.subsingleton_of_projective X (ModuleCat.of R (Y ⊗[R] K)) i
    exact ⟨fun _ _ _ ↦ Subsingleton.elim _ _, fun _ ↦ ⟨0, Subsingleton.elim _ _⟩⟩

/-- Bijectivity in degree `i` from a resolution whose terms through degree `i + 1` are finite
projective, by induction on `i` along the syzygies of the resolution. -/
private theorem canonicalExtTensorComparison_bijective_of_resolution
    (Y K : ModuleCat.{v} R) [Module.Flat R K] (i : ℕ)
    (X : ModuleCat.{v} R) (F : ℕ → ModuleCat.{v} R)
    (f : ∀ n, F (n + 1) →ₗ[R] F n) (ε : F 0 →ₗ[R] X)
    (hε : Function.Surjective ε) (h₀ : Function.Exact (f 0) ε)
    (hf : ∀ n, Function.Exact (f (n + 1)) (f n))
    (hF : ∀ n ≤ i + 1, Module.Finite R (F n) ∧ Module.Projective R (F n)) :
    Function.Bijective (canonicalExtTensorComparison R X Y K i) := by
  induction i generalizing X F with
  | zero =>
    obtain ⟨_, _⟩ := hF 0 (by lia)
    let := (hF 1 (by lia)).1
    let := Module.finitePresentation_of_projective R (F 0)
    apply canonicalExtTensorComparison_zero_bijective R X Y K
    apply rTensorHomToHomRTensor_bijective_of_finitePresentation R X Y K
    apply Module.finitePresentation_of_surjective ε hε
    rw [h₀.linearMap_ker_eq]
    exact Submodule.fg_range (f 0)
  | succ i ih =>
    obtain ⟨_, _⟩ := hF 0 (by lia)
    let ε' : F 1 →ₗ[R] ε.ker := (f 0).codRestrict ε.ker
      (fun x ↦ (h₀ _).mpr ⟨x, rfl⟩)
    have hε' : Function.Surjective ε' := by
      intro x
      obtain ⟨a, ha⟩ := (h₀ x).mp x.property
      exact ⟨a, Subtype.ext ha⟩
    have h₀' : Function.Exact (f 1) ε' := by
      intro x
      rw [Subtype.ext_iff]
      exact hf 0 x
    have hK := ih (ModuleCat.of R ε.ker) (fun n ↦ F (n + 1))
      (fun n ↦ f (n + 1)) ε' hε' h₀' (fun n ↦ hf (n + 1))
      (fun n hn ↦ hF (n + 1) (by lia))
    exact canonicalExtTensorComparison_bijective_of_shortExact R
      (LinearMap.shortExact_shortComplexKer hε) Y K i hK
      (canonicalExtTensorComparison_bijective_of_finite_projective R (F 0) Y K i).2

/-- Over a Noetherian ring the comparison is bijective in every degree for a finite source:
degree zero is the Hom comparison for the finitely presented source, and the inductive step runs
along a finite free cover, whose kernel is again finite. -/
private theorem canonicalExtTensorComparison_bijective_of_isNoetherianRing [IsNoetherianRing R]
    (X Y K : ModuleCat.{v} R) [Module.Finite R X] [Module.Flat R K] (i : ℕ) :
    Function.Bijective (canonicalExtTensorComparison R X Y K i) := by
  induction i generalizing X with
  | zero =>
    exact canonicalExtTensorComparison_zero_bijective R X Y K
      (rTensorHomToHomRTensor_bijective_of_finitePresentation R X Y K
        (Module.finitePresentation_of_finite R X))
  | succ i ih =>
    obtain ⟨P, _, _, _, _, f, hf⟩ := Module.exists_finite_presentation R X
    exact canonicalExtTensorComparison_bijective_of_shortExact R
      (LinearMap.shortExact_shortComplexKer hf) Y K i (ih _)
      (canonicalExtTensorComparison_bijective_of_finite_projective R (ModuleCat.of R P) Y K i).2

end Ext

/-! ### Stacks 087Q -/

/-- A resolution of a module is exact in the form needed by the inductive comparison. -/
private theorem moduleResolution_exact
    {M : Type v} [AddCommGroup M] [Module R M] (P : ModuleResolution R M) :
    Function.Surjective (P.π.f 0).hom ∧
    Function.Exact (P.complex.d 1 0).hom (P.π.f 0).hom ∧
    ∀ n, Function.Exact (P.complex.d (n + 2) (n + 1)).hom
      (P.complex.d (n + 1) n).hom := by
  let := P.quasiIso
  have hq := (ChainComplex.quasiIsoAt₀_iff P.π).mp (inferInstance : QuasiIsoAt P.π 0)
  have h := (ShortComplex.quasiIso_iff_of_zeros'
    ((HomologicalComplex.shortComplexFunctor' (ModuleCat.{v} R) (.down ℕ) 1 0 0).map P.π)
    (by exact P.complex.shape 0 0 (by simp))
    (HomologicalComplex.single_obj_d (.down ℕ) 0 (ModuleCat.of R M) 1 0)
    (HomologicalComplex.single_obj_d (.down ℕ) 0 (ModuleCat.of R M) 0 0)).mp hq
  refine ⟨(ModuleCat.epi_iff_surjective _).mp h.2,
    (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mp h.1, ?_⟩
  intro n
  have he : P.complex.ExactAt (n + 1) := by
    rw [← quasiIsoAt_iff_exactAt' P.π (n + 1) (ChainComplex.exactAt_succ_single_obj _ _)]
    infer_instance
  have he' := ((HomologicalComplex.exactAt_iff' P.complex (n + 2) (n + 1) n)
    (by simp only [ChainComplex.prev]; rfl) (by simp)).mp he
  exact (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mp he'

/-- A module that is pseudo-coherent from a negative degree either lives over a ring small
relative to its own universe, or vanishes. -/
private theorem small_or_subsingleton_of_isModulePseudoCoherentFrom
    [HasDerivedCategory (ModuleCat.{v} R)]
    (M : Type v) [AddCommGroup M] [Module R M] (d : ℕ) (hd : 0 < d)
    (hM : IsModulePseudoCoherentFrom (R := R) M (-(d : ℤ))) :
    Small.{v} R ∨ Subsingleton M := by
  classical
  obtain ⟨E, hE, α, hα, _⟩ := hM
  by_cases h : ∀ j, Subsingleton (E.X j)
  · right
    have hE₀ : CategoryTheory.Limits.IsZero (E.homology 0) :=
      (HomologicalComplex.ExactAt.of_isZero
        (ModuleCat.isZero_iff_subsingleton.mpr (h 0))).isZero_homology
    have hz : CategoryTheory.Limits.IsZero
        ((DerivedCategory.homologyFunctor (ModuleCat.{v} R) 0).obj
          (DerivedCategory.Q.obj E)) :=
      hE₀.of_iso ((DerivedCategory.homologyFunctorFactors (ModuleCat.{v} R) 0).app E)
    let := hα 0 (by lia)
    exact ModuleCat.subsingleton_of_isZero
      ((CategoryTheory.Limits.IsZero.of_epi
        ((DerivedCategory.homologyFunctor (ModuleCat.{v} R) 0).map α) hz).of_iso
          ((DerivedCategory.singleFunctorCompHomologyFunctorIso (ModuleCat.{v} R) 0).app
            (ModuleCat.of R M)).symm)
  · left
    push Not at h
    obtain ⟨j, hj⟩ := h
    let : Nontrivial (E.X j) := hj
    let := (hE.finiteFree j).2
    exact small_of_injective (f := fun r : R ↦ fun x : E.X j ↦ r • x)
      (fun _ _ h ↦ eq_of_smul_eq_smul (fun x ↦ congrFun h x))

/-- Exactness of a pair of morphisms of modules is preserved by the universe lift functor. -/
private theorem exact_ulift
    {A B C : ModuleCat.{v} R} (f : A ⟶ B) (g : B ⟶ C)
    (h : Function.Exact f.hom g.hom) :
    Function.Exact ((ModuleCat.uliftFunctor.{w} R).map f).hom
      ((ModuleCat.uliftFunctor.{w} R).map g).hom := by
  intro x
  constructor
  · intro hx
    obtain ⟨y, hy⟩ := (h x.down).mp (congrArg ULift.down hx)
    exact ⟨ULift.up y, congrArg ULift.up hy⟩
  · rintro ⟨y, rfl⟩
    exact congrArg ULift.up ((h (f y.down)).mpr ⟨y.down, rfl⟩)

/-- Stacks 087Q. The canonical Hom--tensor map is bijective for a finitely presented
source and flat tensor factor. The canonical Ext--tensor map is bijective below the
pseudo-coherence cutoff for a flat tensor factor. See also [SGA, 6 I 3.7]. See also
[SGA, 4 V 8.2.10]. -/
@[stacks 087Q, ega "0 6.2.2"]
theorem canonicalExtTensorComparison_bijective [HasDerivedCategory (ModuleCat.{v} R)] :
    ∀ (M : Type v) (N : Type w) (L : Type x)
        [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
        [AddCommGroup L] [Module R L] [Module.Flat R L],
        (Module.FinitePresentation R M →
          Function.Bijective
            (TensorProduct.rTensorHomToHomRTensor (RingHom.id R) M N L)) ∧
        (∀ (d : ℕ), IsModulePseudoCoherentFrom (R := R) M (-(d : ℤ)) →
          ∀ i < d, Function.Bijective
            (canonicalExtTensorComparison R (ModuleCat.of R (ULift.{max u v w x} M))
              (ModuleCat.of R (ULift.{max u v w x} N))
              (ModuleCat.of R (ULift.{max u v w x} L)) i)) := by
  intro M N L _ _ _ _ _ _ _
  refine ⟨rTensorHomToHomRTensor_bijective_of_finitePresentation R M N L, ?_⟩
  intro d hM i hi
  let X := ModuleCat.of R (ULift.{max u v w x} M)
  let Y := ModuleCat.of R (ULift.{max u v w x} N)
  let K := ModuleCat.of R (ULift.{max u v w x} L)
  let : Module.Flat R K := Module.Flat.of_linearEquiv (ULift.moduleEquiv : K ≃ₗ[R] L)
  rcases small_or_subsingleton_of_isModulePseudoCoherentFrom R M d (by lia) hM with hR | hZ
  · let := hR
    obtain ⟨P, hP⟩ :=
      ((modulePseudoCoherent_iff_finiteness_and_resolutions_of_small
        (R := R) M).2.2.1 d).mp hM
    obtain ⟨hε, h₀, hf⟩ := moduleResolution_exact R P
    let U := ModuleCat.uliftFunctor.{max u v w x, v} R
    apply canonicalExtTensorComparison_bijective_of_resolution R Y K i X
      (fun n ↦ U.obj (P.complex.X n))
      (fun n ↦ (U.map (P.complex.d (n + 1) n)).hom) (U.map (P.π.f 0)).hom
    · intro x
      obtain ⟨a, ha⟩ := hε x.down
      exact ⟨ULift.up a, congrArg ULift.up ha⟩
    · exact exact_ulift R _ _ h₀
    · exact fun n ↦ exact_ulift R _ _ (hf n)
    · intro n hn
      obtain ⟨_, _⟩ := hP n (by lia)
      exact ⟨Module.Finite.equiv (ULift.moduleEquiv.symm :
        P.complex.X n ≃ₗ[R] ULift.{max u v w x} (P.complex.X n)), inferInstance⟩
  · let := hZ
    exact canonicalExtTensorComparison_bijective_of_finite_projective R X Y K i

end TensorFactor

/-! ## Flat base change for Hom and Ext -/

section BaseChange

open CategoryTheory.Abelian

/-! ### Stacks 087R -/

universe uR uS uM uN w

/-- The canonical map `Hom_R(M, N) ⊗_R S → Hom_S(S ⊗_R M, S ⊗_R N)`, sending
`f ⊗ s` to `s` times the scalar extension of `f`. -/
noncomputable def homBaseChangeComparison
    (R : Type uR) (S : Type uS) (M : Type uM) (N : Type uN)
    [CommSemiring R] [CommSemiring S] [Algebra R S]
    [AddCommMonoid M] [Module R M] [AddCommMonoid N] [Module R N] :
    ((M →ₗ[R] N) ⊗[R] S) →ₗ[R] ((S ⊗[R] M) →ₗ[S] (S ⊗[R] N)) :=
  ((LinearMap.baseChangeHom R S M N).liftBaseChange S).restrictScalars R |>.comp
    (TensorProduct.comm R _ _).toLinearMap

/-- On pure tensors the Hom comparison sends `f ⊗ s` to `a ⊗ m ↦ as ⊗ f(m)`. -/
@[simp] theorem homBaseChangeComparison_tmul_apply
    (R : Type uR) (S : Type uS) (M : Type uM) (N : Type uN)
    [CommSemiring R] [CommSemiring S] [Algebra R S]
    [AddCommMonoid M] [Module R M] [AddCommMonoid N] [Module R N]
    (f : M →ₗ[R] N) (s a : S) (m : M) :
    homBaseChangeComparison R S M N (f ⊗ₜ[R] s) (a ⊗ₜ[R] m) =
      (a * s) ⊗ₜ[R] f m := by
  simp [homBaseChangeComparison, TensorProduct.smul_tmul', mul_comm]

/-- Degree-zero Ext between canonical universe lifts is linearly equivalent to Hom between the
original modules, by transporting `Ext.linearEquiv₀` along `ULift.moduleEquiv`. -/
noncomputable def uliftExtLinearEquiv₀
    (R : Type uR) (M : Type uM) (N : Type uN)
    [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] :
    Ext (ModuleCat.of R (ULift.{max uR uM uN w} M))
      (ModuleCat.of R (ULift.{max uR uM uN w} N)) 0 ≃ₗ[R] (M →ₗ[R] N) :=
  Ext.linearEquiv₀.trans (ModuleCat.homLinearEquiv.trans
    (LinearEquiv.arrowCongr ULift.moduleEquiv ULift.moduleEquiv))

/-- The degree-zero identification sends the class of a morphism to its underlying map on the
original modules. -/
@[simp] theorem uliftExtLinearEquiv₀_mk₀_apply
    (R : Type uR) (M : Type uM) (N : Type uN)
    [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    (f : ModuleCat.of R (ULift.{max uR uM uN w} M) ⟶
      ModuleCat.of R (ULift.{max uR uM uN w} N)) (m : M) :
    uliftExtLinearEquiv₀.{uR, uM, uN, w} R M N (Ext.mk₀ f) m = (f (ULift.up m)).down := by
  change ((Ext.linearEquiv₀ (R := R) (Ext.mk₀ f)) (ULift.up m)).down = _
  rw [linearEquiv₀_mk₀]

section Proof

universe v u

/-- Precomposition by an isomorphism is bijective on Ext groups. -/
private theorem precomp_iso_bijective
    {C : Type u} [Category.{v} C] [Abelian C] [HasExt C]
    {X X' : C} (e : X ≅ X') (Y : C) (i : ℕ) :
    Function.Bijective ((Ext.mk₀ e.hom).precomp Y (zero_add i)) := by
  have h₁ : Function.LeftInverse ((Ext.mk₀ e.inv).precomp Y (zero_add i))
      ((Ext.mk₀ e.hom).precomp Y (zero_add i)) := by
    intro x
    change (Ext.mk₀ e.inv).comp ((Ext.mk₀ e.hom).comp x (zero_add i)) (zero_add i) = x
    rw [← Ext.comp_assoc_of_second_deg_zero, Ext.mk₀_comp_mk₀, e.inv_hom_id,
      Ext.mk₀_id_comp]
  have h₂ : Function.RightInverse ((Ext.mk₀ e.inv).precomp Y (zero_add i))
      ((Ext.mk₀ e.hom).precomp Y (zero_add i)) := by
    intro x
    change (Ext.mk₀ e.hom).comp ((Ext.mk₀ e.inv).comp x (zero_add i)) (zero_add i) = x
    rw [← Ext.comp_assoc_of_second_deg_zero, Ext.mk₀_comp_mk₀, e.hom_inv_id,
      Ext.mk₀_id_comp]
  exact ⟨h₁.injective, h₂.surjective⟩

/-- Postcomposition by an isomorphism is bijective on Ext groups. -/
private theorem postcomp_iso_bijective
    {C : Type u} [Category.{v} C] [Abelian C] [HasExt C]
    (X : C) {Y Y' : C} (e : Y ≅ Y') (i : ℕ) :
    Function.Bijective ((Ext.mk₀ e.hom).postcomp X (add_zero i)) := by
  have h₁ : Function.LeftInverse ((Ext.mk₀ e.inv).postcomp X (add_zero i))
      ((Ext.mk₀ e.hom).postcomp X (add_zero i)) := by
    intro x
    change (x.comp (Ext.mk₀ e.hom) (add_zero i)).comp (Ext.mk₀ e.inv) (add_zero i) = x
    rw [Ext.comp_assoc_of_third_deg_zero, Ext.mk₀_comp_mk₀, e.hom_inv_id,
      Ext.comp_mk₀_id]
  have h₂ : Function.RightInverse ((Ext.mk₀ e.inv).postcomp X (add_zero i))
      ((Ext.mk₀ e.hom).postcomp X (add_zero i)) := by
    intro x
    change (x.comp (Ext.mk₀ e.inv) (add_zero i)).comp (Ext.mk₀ e.hom) (add_zero i) = x
    rw [Ext.comp_assoc_of_third_deg_zero, Ext.mk₀_comp_mk₀, e.inv_hom_id,
      Ext.comp_mk₀_id]
  exact ⟨h₁.injective, h₂.surjective⟩

/-- Flat base change for Ext, in the form produced by an arbitrary presentation of the extended
module: precomposition by the unit of the scalar adjunction after restriction of scalars is
bijective. -/
private theorem baseChangeComparison_bijective
    {R : Type uR} {S : Type uS} [CommRing R] [CommRing S]
    (f : R →+* S) (hf : f.Flat) (X : ModuleCat.{max uR uS v} R)
    (Y Z : ModuleCat.{max uR uS v} S)
    (e : (ModuleCat.extendScalars f).obj X ≅ Y)
    (η : X ⟶ (ModuleCat.restrictScalars f).obj Y)
    (hη : (ModuleCat.extendRestrictScalarsAdj.{max uR v, uR, uS} f).unit.app X ≫
      (ModuleCat.restrictScalars f).map e.hom = η) (i : ℕ) :
    Function.Bijective (((Ext.mk₀ η).precomp
      ((ModuleCat.restrictScalars f).obj Z) (zero_add i)).comp
      ((ModuleCat.restrictScalars f).mapExtAddHom Y Z i)) := by
  have heq : ((Ext.mk₀ η).precomp
      ((ModuleCat.restrictScalars f).obj Z) (zero_add i)).comp
      ((ModuleCat.restrictScalars f).mapExtAddHom Y Z i) =
      (extendScalarsExtComparison.{uR, uS, max uR v} f X Z i).comp
        ((Ext.mk₀ e.hom).precomp Z (zero_add i)) := by
    ext x
    change (Ext.mk₀ η).comp (x.mapExactFunctor (ModuleCat.restrictScalars f)) (zero_add i) =
      (Ext.mk₀ ((ModuleCat.extendRestrictScalarsAdj.{max uR v, uR, uS} f).unit.app X)).comp
        (((Ext.mk₀ e.hom).comp x (zero_add i)).mapExactFunctor
          (ModuleCat.restrictScalars f)) (zero_add i)
    rw [Ext.mapExactFunctor_comp, Ext.mapExactFunctor_mk₀,
      ← Ext.comp_assoc_of_second_deg_zero, Ext.mk₀_comp_mk₀, hη]
  rw [heq]
  exact (extendScalarsExtComparison_bijective.{uR, uS, max uR v} f hf X Z i).comp
    (precomp_iso_bijective e Z i)

section Comparison

variable {R : Type uR} {S : Type uS} [CommRing R] [CommRing S] [Algebra R S]
  {X Y K : ModuleCat.{max uR uS v} R} {X' Y' : ModuleCat.{max uR uS v} S}

/-- Restriction of scalars followed by precomposition with `η`, on Ext groups. -/
private noncomputable def extRestrictPrecomp
    (η : X ⟶ (ModuleCat.restrictScalars (algebraMap R S)).obj X')
    (Y' : ModuleCat.{max uR uS v} S) (i : ℕ) :
    Ext X' Y' i →+ Ext X ((ModuleCat.restrictScalars (algebraMap R S)).obj Y') i :=
  ((Ext.mk₀ η).precomp _ (zero_add i)).comp
    ((ModuleCat.restrictScalars (algebraMap R S)).mapExtAddHom X' Y' i)

/-- The comparison of Ext with a tensor factor, followed by postcomposition with `t`. -/
private noncomputable def extTensorPostcomp (X : ModuleCat.{max uR uS v} R)
    (t : ModuleCat.of R (Y ⊗[R] K) ⟶ (ModuleCat.restrictScalars (algebraMap R S)).obj Y')
    (u : S →ₗ[R] K) (i : ℕ) :
    Ext X Y i ⊗[R] S →+ Ext X ((ModuleCat.restrictScalars (algebraMap R S)).obj Y') i :=
  (((Ext.mk₀ t).postcomp X (add_zero i)).comp
    (canonicalExtTensorComparison R X Y K i).toAddMonoidHom).comp
      (TensorProduct.map (LinearMap.id : Ext X Y i →ₗ[R] Ext X Y i) u).toAddMonoidHom

variable (η : X ⟶ (ModuleCat.restrictScalars (algebraMap R S)).obj X')
  (t : ModuleCat.of R (Y ⊗[R] K) ⟶ (ModuleCat.restrictScalars (algebraMap R S)).obj Y')
  (u : S →ₗ[R] K)

/-- On pure tensors, `extTensorPostcomp` is postcomposition by `y ↦ t (y ⊗ u s)`. -/
private theorem extTensorPostcomp_tmul (i : ℕ) (x : Ext X Y i) (s : S) :
    extTensorPostcomp X t u i (x ⊗ₜ[R] s) =
      x.comp (Ext.mk₀ (tensorElementHom R Y K (u s) ≫ t)) (add_zero i) := by
  change (x.comp (Ext.mk₀ (tensorElementHom R Y K (u s)))
    (add_zero i)).comp (Ext.mk₀ t) (add_zero i) = _
  rw [Ext.comp_assoc_of_third_deg_zero, Ext.mk₀_comp_mk₀]

/-- `extRestrictPrecomp` sends a scalar multiple to the composition with the multiplication. -/
private theorem extRestrictPrecomp_smul (i : ℕ) (r : S) (y : Ext X' Y' i) :
    extRestrictPrecomp η Y' i (r • y) = (extRestrictPrecomp η Y' i y).comp
      (Ext.mk₀ ((ModuleCat.restrictScalars (algebraMap R S)).map (r • 𝟙 Y'))) (add_zero i) := by
  change (Ext.mk₀ η).comp ((r • y).mapExactFunctor _) (zero_add i) =
    ((Ext.mk₀ η).comp (y.mapExactFunctor _) (zero_add i)).comp _ (add_zero i)
  rw [Ext.smul_eq_comp_mk₀, Ext.mapExactFunctor_comp, Ext.mapExactFunctor_mk₀,
    ← Ext.comp_assoc_of_third_deg_zero]

/-- If `t` is `S`-linear in the tensor factor, a lift of `extTensorPostcomp` along
`extRestrictPrecomp` is `S`-linear. -/
private theorem lift_tmul_mul (i : ℕ) (hc : Function.Injective (extRestrictPrecomp η Y' i))
    {β : Ext X Y i ⊗[R] S → Ext X' Y' i}
    (hβ : ∀ x, extRestrictPrecomp η Y' i (β x) = extTensorPostcomp X t u i x)
    (ht : ∀ (y : Y) (r s : S), t (y ⊗ₜ[R] u (r * s)) = r • (show Y' from t (y ⊗ₜ[R] u s)))
    (x : Ext X Y i) (s r : S) : β (x ⊗ₜ[R] (r * s)) = r • β (x ⊗ₜ[R] s) := by
  apply hc
  rw [extRestrictPrecomp_smul, hβ, hβ, extTensorPostcomp_tmul, extTensorPostcomp_tmul,
    Ext.comp_assoc_of_third_deg_zero, Ext.mk₀_comp_mk₀]
  congr 2
  ext y
  exact ht y r s

/-- In degree zero, a lift of `extTensorPostcomp` along `extRestrictPrecomp` sends `f ⊗ s` to the
map `q` with `q (η x) = t (f x ⊗ u s)`. -/
private theorem lift_mk₀_tmul (hc : Function.Injective (extRestrictPrecomp η Y' 0))
    {β : Ext X Y 0 ⊗[R] S → Ext X' Y' 0}
    (hβ : ∀ x, extRestrictPrecomp η Y' 0 (β x) = extTensorPostcomp X t u 0 x)
    (f : X ⟶ Y) (s : S) (q : X' ⟶ Y')
    (hq : ∀ x : X, t (f x ⊗ₜ[R] u s) = q (η x)) : β (Ext.mk₀ f ⊗ₜ[R] s) = Ext.mk₀ q := by
  apply hc
  rw [hβ, extTensorPostcomp_tmul]
  change _ = (Ext.mk₀ η).comp ((Ext.mk₀ q).mapExactFunctor _) (zero_add 0)
  rw [Ext.mapExactFunctor_mk₀, Ext.mk₀_comp_mk₀, Ext.mk₀_comp_mk₀]
  congr 1
  ext x
  exact hq x

/-- `extTensorPostcomp` is bijective if the comparison of Ext with the tensor factor is, for
isomorphisms `t` and `u`. -/
private theorem extTensorPostcomp_bijective (i : ℕ)
    (t : ModuleCat.of R (Y ⊗[R] K) ≅ (ModuleCat.restrictScalars (algebraMap R S)).obj Y')
    (u : S ≃ₗ[R] K) (h : Function.Bijective (canonicalExtTensorComparison R X Y K i)) :
    Function.Bijective (extTensorPostcomp X t.hom u.toLinearMap i) :=
  ((postcomp_iso_bijective X t i).comp h).comp
    (TensorProduct.congr (LinearEquiv.refl R (Ext X Y i)) u).bijective

end Comparison

section Lift

variable (R : Type uR) (S : Type uS) [CommRing R] [CommRing S] [Algebra R S]

/-- The base change of a universe lift of `M` is the universe lift of `S ⊗ M`, and the unit of the
adjunction becomes `m ↦ 1 ⊗ m`. -/
private theorem exists_extendScalars_ulift_iso (M : Type uM) [AddCommGroup M] [Module R M] :
    ∃ e : (ModuleCat.extendScalars (algebraMap R S)).obj
        (ModuleCat.of R (ULift.{max uR uS uM w} M)) ≅
          ModuleCat.of S (ULift.{max uR uS uM w} (S ⊗[R] M)),
      ∀ m : M, ((ModuleCat.extendRestrictScalarsAdj.{max uR uM w, uR, uS}
        (algebraMap R S)).unit.app _ ≫
          (ModuleCat.restrictScalars (algebraMap R S)).map e.hom) (ULift.up m) =
            ULift.up ((1 : S) ⊗ₜ[R] m) := by
  let A := (ModuleCat.restrictScalars (algebraMap R S)).obj (ModuleCat.of S S)
  let : IsScalarTower R S A := IsScalarTower.of_algebraMap_smul (fun _ _ ↦ rfl)
  let eA : A ≃ₗ[S] S := LinearEquiv.refl S S
  let eM : (A ⊗[R] ULift.{max uR uS uM w} M) ≃ₗ[S] ULift.{max uR uS uM w} (S ⊗[R] M) :=
    (TensorProduct.AlgebraTensorModule.congr eA ULift.moduleEquiv).trans ULift.moduleEquiv.symm
  exact ⟨eM.toModuleIso, fun m ↦ congrArg ULift.up
    (TensorProduct.AlgebraTensorModule.congr_tmul eA ULift.moduleEquiv (show A from (1 : S))
      (ULift.up m))⟩

/-- An additive equivalence that commutes with the scalars is an isomorphism of modules. -/
private def isoOfAddEquiv {A : Type*} [Ring A] {X Y : ModuleCat A} (e : X ≃+ Y)
    (h : ∀ (r : A) (x : X), e (r • x) = r • e x) : X ≅ Y :=
  LinearEquiv.toModuleIso { e with map_smul' := h }

/-- The tensor product of the universe lifts of `N` and `S` is the universe lift of `S ⊗ N`. -/
private theorem exists_tensor_ulift_iso (N : Type uN) [AddCommGroup N] [Module R N] :
    ∃ t : ModuleCat.of R (ModuleCat.of R (ULift.{max uR uS uN w} N) ⊗[R]
        ModuleCat.of R (ULift.{max uR uS uN w} S)) ≅
          (ModuleCat.restrictScalars (algebraMap R S)).obj
            (ModuleCat.of S (ULift.{max uR uS uN w} (S ⊗[R] N))),
      ∀ (n : N) (s : S), t.hom (ULift.up n ⊗ₜ[R] ULift.up s) = ULift.up (s ⊗ₜ[R] n) := by
  let ι := isoOfAddEquiv (X := ModuleCat.of R (ULift.{max uR uS uN w} (S ⊗[R] N)))
    (Y := (ModuleCat.restrictScalars.{max uR uS uN w, uR, uS} (algebraMap R S)).obj
      (ModuleCat.of S (ULift.{max uR uS uN w} (S ⊗[R] N))))
    (AddEquiv.refl _) fun r p ↦ (algebraMap_smul S r p).symm
  exact ⟨((TensorProduct.congr ULift.moduleEquiv ULift.moduleEquiv).trans
    ((TensorProduct.comm R N S).trans ULift.moduleEquiv.symm)).toModuleIso ≪≫ ι, fun _ _ ↦ rfl⟩

end Lift

/-- In degree zero, a lift of `extTensorPostcomp` along `extRestrictPrecomp` is the base change map
of Hom. -/
private theorem uliftExtLinearEquiv₀_lift_eq
    (R : Type uR) (S : Type uS) (M : Type uM) (N : Type uN)
    [CommRing R] [CommRing S] [Algebra R S]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    (η : ModuleCat.of R (ULift.{max uR uS uM uN} M) ⟶
      (ModuleCat.restrictScalars (algebraMap R S)).obj
        (ModuleCat.of S (ULift.{max uR uS uM uN} (S ⊗[R] M))))
    (t : ModuleCat.of R (ModuleCat.of R (ULift.{max uR uS uM uN} N) ⊗[R]
      ModuleCat.of R (ULift.{max uR uS uM uN} S)) ⟶
        (ModuleCat.restrictScalars (algebraMap R S)).obj
          (ModuleCat.of S (ULift.{max uR uS uM uN} (S ⊗[R] N))))
    (hη : ∀ m : M, η (ULift.up m) = ULift.up ((1 : S) ⊗ₜ[R] m))
    (ht : ∀ (n : N) (s : S), t (ULift.up n ⊗ₜ[R] ULift.up s) = ULift.up (s ⊗ₜ[R] n))
    (hc : Function.Injective (extRestrictPrecomp.{uR, uS, max uM uN} η
      (ModuleCat.of S (ULift.{max uR uS uM uN} (S ⊗[R] N))) 0))
    {β : Ext (ModuleCat.of R (ULift.{max uR uS uM uN} M))
      (ModuleCat.of R (ULift.{max uR uS uM uN} N)) 0 ⊗[R] S →+ _}
    (hβ : ∀ x, extRestrictPrecomp.{uR, uS, max uM uN} η _ 0 (β x) =
      extTensorPostcomp.{uR, uS, max uM uN} _ t (ULift.moduleEquiv.symm.toLinearMap) 0 x)
    (x : Ext (ModuleCat.of R (ULift.{max uR uS uM uN} M))
      (ModuleCat.of R (ULift.{max uR uS uM uN} N)) 0 ⊗[R] S) :
    uliftExtLinearEquiv₀.{uS, max uS uM, max uS uN, uR} S (S ⊗[R] M) (S ⊗[R] N) (β x) =
      homBaseChangeComparison R S M N
        (TensorProduct.congr (uliftExtLinearEquiv₀.{uR, uM, uN, uS} R M N)
          (LinearEquiv.refl R S) x) := by
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => simpa only [map_add] using congrArg₂ (· + ·) hx hy
  | tmul z s =>
    obtain ⟨f, rfl⟩ := (Ext.linearEquiv₀ (R := R)).symm.surjective z
    let H := homBaseChangeComparison R S M N
      ((uliftExtLinearEquiv₀.{uR, uM, uN, uS} R M N (Ext.mk₀ f)) ⊗ₜ[R] s)
    refine (congrArg _ (lift_mk₀_tmul η t _ hc hβ f s (ModuleCat.ofHom
      (ULift.moduleEquiv.symm.toLinearMap ∘ₗ H ∘ₗ ULift.moduleEquiv.toLinearMap)) fun m ↦ ?_)).trans
        (LinearMap.ext fun y ↦ uliftExtLinearEquiv₀_mk₀_apply ..)
    refine (ht (f m).down s).trans (((congrArg _ (hη m.down)).trans ?_).symm)
    change ULift.up (H ((1 : S) ⊗ₜ[R] m.down)) = ULift.up (s ⊗ₜ[R] (f m).down)
    simp [H, homBaseChangeComparison_tmul_apply, uliftExtLinearEquiv₀_mk₀_apply]

end Proof

set_option maxHeartbeats 1600000 in
-- Scalar restriction and lifted tensor products require substantial typeclass elaboration.
set_option backward.isDefEq.respectTransparency false in
/-- Stacks 087R. The canonical Ext base-change map is bijective in degree zero for finitely
presented modules, below the pseudo-coherence cutoff, and in every degree for finite modules
over a Noetherian ring. -/
@[stacks 087R]
theorem baseChange_ext_bijective_of_pseudoCoherent
    (R : Type uR) (S : Type uS) (M : Type uM) (N : Type uN)
    [CommRing R] [CommRing S] [Algebra R S] [Module.Flat R S]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    [HasDerivedCategory (ModuleCat.{uM} R)] :
    let RM := ModuleCat.of R (ULift.{max uR uS uM uN} M)
    let RN := ModuleCat.of R (ULift.{max uR uS uM uN} N)
    let L := ModuleCat.of R (ULift.{max uR uS uM uN} S)
    let SM := ModuleCat.of S (ULift.{max uR uS uM uN} (S ⊗[R] M))
    let SN := ModuleCat.of S (ULift.{max uR uS uM uN} (S ⊗[R] N))
    let E := (ModuleCat.restrictScalars (algebraMap R S)).obj SN
    ∃ (η : RM ⟶ (ModuleCat.restrictScalars (algebraMap R S)).obj SM)
        (t : ModuleCat.of R (RN ⊗[R] L) ⟶ E),
      (∀ m : M, η (ULift.up m) = ULift.up ((1 : S) ⊗ₜ[R] m)) ∧
      (∀ (n : N) (s : S), t (ULift.up n ⊗ₜ[R] ULift.up s) =
        ULift.up (s ⊗ₜ[R] n)) ∧
      (∀ t' : ModuleCat.of R (RN ⊗[R] L) ⟶ E,
        (∀ (n : N) (s : S), t' (ULift.up n ⊗ₜ[R] ULift.up s) =
          ULift.up (s ⊗ₜ[R] n)) → t' = t) ∧
      ∀ i : ℕ,
        let c : Ext SM SN i →+ Ext RM E i :=
          ((Ext.mk₀ η).precomp E (zero_add i)).comp
            ((ModuleCat.restrictScalars (algebraMap R S)).mapExtAddHom SM SN i)
        let a : (Ext RM RN i) ⊗[R] S →+ Ext RM E i :=
          (((Ext.mk₀ t).postcomp RM (add_zero i)).comp
            (canonicalExtTensorComparison R RM RN L i).toAddMonoidHom).comp
              (TensorProduct.map (LinearMap.id : Ext RM RN i →ₗ[R] Ext RM RN i)
                (ULift.moduleEquiv.symm.toLinearMap : S →ₗ[R] L)).toAddMonoidHom
        ∃ β : (Ext RM RN i) ⊗[R] S →+ Ext SM SN i,
          c.comp β = a ∧
          (∀ γ : (Ext RM RN i) ⊗[R] S →+ Ext SM SN i,
            c.comp γ = a → γ = β) ∧
          (∀ (e : Ext RM RN i) (s r : S),
            β (e ⊗ₜ[R] (r * s)) = r • β (e ⊗ₜ[R] s)) ∧
          (∀ h : i = 0, ∀ x : (Ext RM RN 0) ⊗[R] S,
            uliftExtLinearEquiv₀.{uS, max uS uM, max uS uN, uR} S (S ⊗[R] M) (S ⊗[R] N)
                ((h ▸ β) x) =
              homBaseChangeComparison R S M N
                (TensorProduct.congr (uliftExtLinearEquiv₀.{uR, uM, uN, uS} R M N)
                  (LinearEquiv.refl R S) x)) ∧
          (i = 0 → Module.FinitePresentation R M → Function.Bijective β) ∧
          (∀ d : ℕ, IsModulePseudoCoherentFrom (R := R) M (-(d : ℤ)) →
            i < d → Function.Bijective β) ∧
          (IsNoetherianRing R → Module.Finite R M → Function.Bijective β) := by
  intro RM RN L SM SN E
  obtain ⟨e, he⟩ := exists_extendScalars_ulift_iso.{uR, uS, uM, uN} R S M
  obtain ⟨te, ht⟩ := exists_tensor_ulift_iso.{uR, uS, uN, uM} R S N
  let η : RM ⟶ (ModuleCat.restrictScalars (algebraMap R S)).obj SM :=
    (ModuleCat.extendRestrictScalarsAdj (algebraMap R S)).unit.app RM ≫
      (ModuleCat.restrictScalars (algebraMap R S)).map e.hom
  refine ⟨η, te.hom, he, ht, fun t' ht' ↦ ModuleCat.hom_ext (TensorProduct.ext'
    fun n s ↦ (ht' n.down s.down).trans (ht n.down s.down).symm), fun i ↦ ?_⟩
  have hc : Function.Bijective (extRestrictPrecomp.{uR, uS, max uM uN} η SN i) :=
    baseChangeComparison_bijective (algebraMap R S)
      (RingHom.flat_algebraMap_iff.mpr inferInstance) RM SM SN e η rfl i
  obtain ⟨β, hβ, huniq, hb⟩ := exists_lift_of_bijective hc (extTensorPostcomp.{uR, uS, max uM uN}
    RM te.hom ULift.moduleEquiv.symm.toLinearMap i)
  have hbij (h : Function.Bijective (canonicalExtTensorComparison R RM RN L i)) :
      Function.Bijective β :=
    hb (extTensorPostcomp_bijective.{uR, uS, max uM uN} i te ULift.moduleEquiv.symm h)
  refine ⟨β, hβ, huniq, lift_tmul_mul.{uR, uS, max uM uN} η te.hom
      ULift.moduleEquiv.symm.toLinearMap i hc.injective (DFunLike.congr_fun hβ) fun n r s ↦
        (ht n.down (r * s)).trans (congrArg (r • ·) (ht n.down s)).symm, ?_, ?_,
    fun d hM hi ↦ hbij ((canonicalExtTensorComparison_bijective R M N S).2 d hM i hi),
    fun _ _ ↦ hbij (canonicalExtTensorComparison_bijective_of_isNoetherianRing R RM RN L i)⟩
  · rintro rfl x
    exact uliftExtLinearEquiv₀_lift_eq R S M N η te.hom he ht hc.injective
      (DFunLike.congr_fun hβ) x
  · rintro rfl hM
    exact hbij (canonicalExtTensorComparison_zero_bijective R RM RN L
      (rTensorHomToHomRTensor_bijective_of_finitePresentation R RM RN L
        (Module.FinitePresentation.of_equiv (ULift.moduleEquiv.symm : M ≃ₗ[R] RM))))

end BaseChange

end DCAG.PseudoCoherence
