/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Smooth/InfinitesimalLifting.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; divided; names of modules.
-/
module

public import Mathlib.Algebra.Module.StablyFree.Basic
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import Mathlib.LinearAlgebra.FreeModule.PID
public import Mathlib.RingTheory.Flat.TorsionFree
public import Mathlib.RingTheory.HopkinsLevitzki
public import Mathlib.RingTheory.PicardGroup
public import Mathlib.RingTheory.SimpleRing.Principal
public import Preliminaries.Tags.EgaSgaAttribute

/-!
# The infinitesimal lifting criterion for smoothness

Let `S` be a locally Noetherian scheme, `f : X ⟶ S` a morphism locally of finite type and `x` a
point of `X`. The following are equivalent:

1. `f` is smooth at `x`;
2. `f` has the lifting property at `x` for the surjections of local rings with kernel of square
zero;
3. the same for small extensions: surjections of local Artinian rings with kernel of length `1`;
4. the same for small extensions with trivial extension of residue fields.

The lifting property for `B' → B` says that `α : Spec B ⟶ X`, with closed point sent to `x`, and
`β : Spec B' ⟶ S` that agree on `Spec B` come from some `γ : Spec B' ⟶ X`.

## References

* [Stacks Project, Tag 02HS](https://stacks.math.columbia.edu/tag/02HS)
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory

namespace InfinitesimalLifting

universe u

/-- A ring map `φ : B' → B` between commutative rings is a *square-zero surjection of local rings*
if `B'` and `B` are local rings, `φ` is surjective, and the kernel `ker φ` has square zero. -/
def IsSquareZeroSurjection {B' B : CommRingCat.{u}} (φ : B' ⟶ B) : Prop :=
  IsLocalRing B' ∧ IsLocalRing B ∧
  Function.Surjective φ.hom ∧
  (RingHom.ker φ.hom) ^ 2 = ⊥

/-- A ring map `φ : B' → B` is a *small extension* (Stacks tag 02HS) if `B'` and `B` are local
Artinian rings, `φ` is surjective, and the kernel `ker φ` has length `1` as a `B'`-module. See also
[SGA, 7 VI 1.4]. -/
@[stacks 02HS]
def IsSmallExtension {B' B : CommRingCat.{u}} (φ : B' ⟶ B) : Prop :=
  IsLocalRing B' ∧ IsLocalRing B ∧ IsArtinianRing B' ∧ IsArtinianRing B ∧
  Function.Surjective φ.hom ∧
  Module.length B' (RingHom.ker φ.hom) = 1

/-- `f` is *smooth at* `x` if there is an open neighbourhood `U` of `x` such that
the restricted morphism `f|_U : U → S` is smooth. -/
@[ega "IV 17.3.7",
  sga "1 II 1.1",
  sga "3 VIB 1.3",
  sga "3 XI 1.2",
  sga "3 XI 1.5",
  sga "4 XI 2.1",
  sga "7 VI 4.5"]
def SmoothAt {X S : Scheme.{u}} (f : X ⟶ S) (x : X) : Prop :=
  ∃ U : X.Opens, x ∈ U ∧ Smooth (f.resLE ⊤ U le_top)

/-- A smooth morphism is smooth at every point of its source: the whole source serves as the
open neighbourhood, on which the restricted morphism is `f` itself up to the isomorphisms
identifying a scheme with its top open. -/
theorem smoothAt_of_smooth {X S : Scheme.{u}} (f : X ⟶ S) [Smooth f] (x : X) :
    SmoothAt f x := by
  refine ⟨⊤, trivial, ?_⟩
  have he : f.resLE ⊤ ⊤ le_top = (⊤ : X.Opens).ι ≫ f ≫ S.topIso.inv := by
    apply (cancel_mono (⊤ : S.Opens).ι).1
    simp only [Category.assoc, Scheme.toIso_inv_ι, Category.comp_id]
    exact Scheme.Hom.resLE_comp_ι f le_top
  rw [he]
  infer_instance

/-- The kernel of a small extension has square zero. -/
theorem IsSmallExtension.isSquareZeroSurjection
    {B' B : CommRingCat.{u}} (φ : B' ⟶ B) (hφ : IsSmallExtension φ) :
    IsSquareZeroSurjection φ := by
  obtain ⟨hB', hB, -, -, hsurj, hlen⟩ := hφ
  refine ⟨hB', hB, hsurj, ?_⟩
  have : IsSimpleModule B' (RingHom.ker φ.hom) := Module.length_eq_one_iff.mp hlen
  -- the annihilator of the simple module `ker φ` is the maximal ideal
  have hann := IsLocalRing.eq_maximalIdeal
    (IsSimpleModule.annihilator_isMaximal (R := B') (M := RingHom.ker φ.hom))
  have hle : RingHom.ker φ.hom ≤ Module.annihilator B' (RingHom.ker φ.hom) :=
    hann ▸ IsLocalRing.le_maximalIdeal (RingHom.ker_ne_top φ.hom)
  rw [eq_bot_iff, pow_two, Ideal.mul_le]
  intro x hx y hy
  exact congrArg Subtype.val (Module.mem_annihilator.mp (hle hx) ⟨y, hy⟩)

/-! ## Reduction to the local ring at `x` -/

/-- Formal smoothness of the stalk map at a point `y` of an open `U` of the source is unchanged
by restricting `f` to `U`. -/
private theorem formallySmooth_resLE_stalkMap_iff {X S : Scheme.{u}} (f : X ⟶ S) (U : X.Opens)
    (y : U) : ((f.resLE ⊤ U le_top).stalkMap y).hom.FormallySmooth ↔
      (f.stalkMap (U.ι.base y)).hom.FormallySmooth :=
  RingHom.FormallySmooth.respectsIso.arrow_mk_iso_iff (f.resLEStalkMap (U := ⊤) (V := U) le_top y)

/-- If `f` is smooth at `x`, then `𝒪_{X,x}` is formally smooth over `𝒪_{S,f(x)}`. See also
[EGA, 0 22.6.4], [EGA, IV 17.5.3], [EGA, 0 19.0.2], [EGA, IV 6.8.6], [EGA, IV 17.5.1]. -/
theorem SmoothAt.formallySmooth_stalkMap
    {X S : Scheme.{u}} (f : X ⟶ S) (x : X) (hf : SmoothAt f x) :
    letI : Algebra (S.presheaf.stalk (f.base x)) (X.presheaf.stalk x) :=
      (f.stalkMap x).hom.toAlgebra
    Algebra.FormallySmooth (S.presheaf.stalk (f.base x)) (X.presheaf.stalk x) := by
  obtain ⟨U, hxU, hsmooth⟩ := hf
  exact ((formallySmooth_resLE_stalkMap_iff f U ⟨x, hxU⟩).mp
    (Scheme.Hom.mem_smoothLocus.mp ((f.resLE ⊤ U le_top).smoothLocus_eq_top ▸ trivial))).toAlgebra

/-- Every surjective map of `R`-algebras `A → B` lifts along the surjections `B' → B` of local
Artinian `R`-algebras with kernel of square zero and length `1`. -/
def AlgLiftsResTrivSmall (R A : Type u) [CommRing R] [CommRing A] [Algebra R A] : Prop :=
  ∀ (B' B : Type u) [CommRing B'] [CommRing B] [Algebra R B'] [Algebra R B]
    [IsLocalRing B'] [IsLocalRing B] [IsArtinianRing B'] [IsArtinianRing B]
    (φ : B' →ₐ[R] B), Function.Surjective φ →
    (RingHom.ker φ.toRingHom) ^ 2 = ⊥ →
    Module.length B' (RingHom.ker φ.toRingHom) = 1 →
    ∀ (a : A →ₐ[R] B), Function.Surjective a → ∃ c : A →ₐ[R] B', φ.comp c = a

/-! ### Obstructions to lifting -/

/-- If `𝔪 ^ n ≤ L ≤ 𝔪` for a maximal ideal `𝔪` of a Noetherian ring `P`, then `P ⧸ L` is local and
Artinian. -/
private lemma isLocalRing_and_isArtinianRing_quotient {P : Type*} [CommRing P] [IsNoetherianRing P]
    {𝔪 L : Ideal P} [h𝔪 : 𝔪.IsMaximal] {n : ℕ} (hn : 𝔪 ^ n ≤ L) (hL : L ≤ 𝔪) :
    IsLocalRing (P ⧸ L) ∧ IsArtinianRing (P ⧸ L) := by
  have hsurj : Function.Surjective (Ideal.Quotient.mk L) := Ideal.Quotient.mk_surjective
  have : Nontrivial (P ⧸ L) :=
    Ideal.Quotient.nontrivial_iff.mpr (ne_top_of_le_ne_top h𝔪.ne_top hL)
  have hcomap (Q : Ideal (P ⧸ L)) (hQ : Q.IsPrime) : 𝔪 = Q.comap (Ideal.Quotient.mk L) :=
    h𝔪.eq_of_le (hQ.comap _).ne_top <| (hQ.comap _).le_of_pow_le <| hn.trans fun x hx ↦ by
      rw [Ideal.mem_comap, Ideal.Quotient.eq_zero_iff_mem.mpr hx]
      exact zero_mem Q
  have hmax (Q : Ideal (P ⧸ L)) (hQ : Q.IsPrime) : Q.IsMaximal := by
    obtain ⟨M, hM, hQM⟩ := Ideal.exists_le_maximal Q hQ.ne_top
    rwa [Ideal.comap_injective_of_surjective _ hsurj
      ((hcomap Q hQ).symm.trans (hcomap M hM.isPrime))]
  have : Ring.KrullDimLE 0 (P ⧸ L) := .mk₀ hmax
  obtain ⟨M, hM⟩ := Ideal.exists_maximal (P ⧸ L)
  exact ⟨.of_unique_max_ideal ⟨M, hM, fun Q hQ ↦ Ideal.comap_injective_of_surjective _ hsurj
    ((hcomap Q hQ.isPrime).symm.trans (hcomap M hM.isPrime))⟩,
    isArtinianRing_iff_krullDimLE_zero.mpr this⟩

/-- Artin–Rees: `I ⊓ 𝔪 ^ n ≤ 𝔪 * I` for some `n`. -/
private lemma exists_inf_pow_le_mul {P : Type*} [CommRing P] [IsNoetherianRing P] (𝔪 I : Ideal P) :
    ∃ n, I ⊓ 𝔪 ^ n ≤ 𝔪 * I := by
  obtain ⟨k, hk⟩ := Ideal.exists_pow_inf_eq_pow_smul 𝔪 I
  refine ⟨k + 1, ?_⟩
  have := hk (k + 1) (Nat.le_succ k)
  rw [smul_eq_mul, Ideal.mul_top, add_tsub_cancel_left, pow_one] at this
  rw [inf_comm, this]
  exact Ideal.mul_mono_right inf_le_right

/-- Let `J ≤ I` and `T` be ideals of `P` with `I ⊓ T ≤ J`, and let `o : I → K` be surjective with
kernel `J`. Then `(I + T) / (J + T) ≃ K` by `o`. -/
private lemma exists_ker_factor_equiv (R : Type*) {P K : Type*} [CommRing R] [CommRing P]
    [Algebra R P] {I J T : Ideal P} (hJI : J ≤ I) (hT : I ⊓ T ≤ J) [AddCommGroup K] [Module P K]
    {o : I →ₗ[P] K} (ho : Function.Surjective o) (hoJ : ∀ i : I, o i = 0 ↔ (i : P) ∈ J) :
    ∃ θ : RingHom.ker (Ideal.Quotient.factorₐ R (sup_le_sup_right hJI T)).toRingHom ≃ₗ[P] K,
      ∀ i : I, θ ⟨Ideal.Quotient.mk _ i,
        Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_sup_left i.2)⟩ = o i := by
  let ψ : I →ₗ[P] RingHom.ker (Ideal.Quotient.factorₐ R (sup_le_sup_right hJI T)).toRingHom :=
    { toFun := fun i ↦
        ⟨Ideal.Quotient.mk _ i, Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_sup_left i.2)⟩
      map_add' := fun i j ↦ Subtype.ext (map_add _ _ _)
      map_smul' := fun p i ↦ Subtype.ext (map_mul _ _ _) }
  have hψ : Function.Surjective ψ := by
    rintro ⟨x, hx⟩
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨i, hi, t, ht, rfl⟩ := Submodule.mem_sup.mp (Ideal.Quotient.eq_zero_iff_mem.mp hx)
    refine ⟨⟨i, hi⟩, Subtype.ext (Ideal.Quotient.eq.mpr ?_)⟩
    simpa using Ideal.mem_sup_right ht
  have hker : LinearMap.ker ψ = LinearMap.ker o := by
    ext i
    refine (Subtype.ext_iff.trans Ideal.Quotient.eq_zero_iff_mem).trans
      (.trans ⟨fun hi ↦ ?_, Ideal.mem_sup_left⟩ (hoJ i).symm)
    obtain ⟨j, hj, t, ht, hjt⟩ := Submodule.mem_sup.mp hi
    have htI : t ∈ I := (add_mem_cancel_left (hJI hj)).mp (hjt ▸ i.2)
    exact hjt ▸ add_mem hj (hT ⟨htI, ht⟩)
  refine ⟨((ψ.quotKerEquivOfSurjective hψ).symm.trans (Submodule.quotEquivOfEq _ _ hker)).trans
    (o.quotKerEquivOfSurjective ho), fun i ↦ ?_⟩
  have : (ψ.quotKerEquivOfSurjective hψ).symm (ψ i) = Submodule.Quotient.mk i :=
    (LinearEquiv.symm_apply_eq _).mpr rfl
  exact congrArg (fun y ↦ o.quotKerEquivOfSurjective ho (Submodule.quotEquivOfEq _ _ hker y)) this

/-- Let `I ≤ 𝔪` be ideals of a Noetherian `R`-algebra `P` with `𝔪` maximal, and let `o : I → K` be a
surjection onto a module killed by `𝔪`. There are ideals `L ≤ L' ≤ 𝔪` with `P ⧸ L` and `P ⧸ L'`
local and Artinian and `I ≤ L'`, and an isomorphism `θ : L' / L ≃ K` with `θ i = o i` for
`i ∈ I`. -/
private lemma exists_small_quotient (R : Type*) {P K : Type*} [CommRing R] [CommRing P]
    [Algebra R P] [IsNoetherianRing P] {𝔪 I : Ideal P} [𝔪.IsMaximal] (hI : I ≤ 𝔪)
    [AddCommGroup K] [Module P K] (hK : ∀ p ∈ 𝔪, ∀ x : K, p • x = 0) {o : I →ₗ[P] K}
    (ho : Function.Surjective o) :
    ∃ (L L' : Ideal P) (h : L ≤ L') (hI : I ≤ L'), L' ≤ 𝔪 ∧
      (IsLocalRing (P ⧸ L) ∧ IsArtinianRing (P ⧸ L)) ∧
      (IsLocalRing (P ⧸ L') ∧ IsArtinianRing (P ⧸ L')) ∧
      ∃ θ : RingHom.ker (Ideal.Quotient.factorₐ R h).toRingHom ≃ₗ[P] K,
        ∀ i : I, θ ⟨Ideal.Quotient.mk _ i, Ideal.Quotient.eq_zero_iff_mem.mpr (hI i.2)⟩ = o i := by
  obtain ⟨n, hn⟩ := exists_inf_pow_le_mul 𝔪 I
  let J : Ideal P := (LinearMap.ker o).map I.subtype
  have hJI : J ≤ I := Submodule.map_subtype_le _ _
  have hoJ (i : I) : o i = 0 ↔ (i : P) ∈ J :=
    ⟨fun h ↦ ⟨i, h, rfl⟩, fun ⟨_, h, h'⟩ ↦ Subtype.ext h' ▸ h⟩
  have hT : I ⊓ 𝔪 ^ (n + 1) ≤ J := (inf_le_inf_left I (Ideal.pow_le_pow_right n.le_succ)).trans <|
    hn.trans <| Ideal.mul_le.mpr fun p hp i hi ↦
      (hoJ (p • ⟨i, hi⟩)).mp ((map_smul o p _).trans (hK p hp _))
  have hle : I ⊔ 𝔪 ^ (n + 1) ≤ 𝔪 := sup_le hI (Ideal.pow_le_self n.succ_ne_zero)
  exact ⟨_, _, sup_le_sup_right hJI _, le_sup_left, hle,
    isLocalRing_and_isArtinianRing_quotient le_sup_right ((sup_le_sup_right hJI _).trans hle),
    isLocalRing_and_isArtinianRing_quotient le_sup_right hle,
    exists_ker_factor_equiv R hJI hT ho hoJ⟩

/-- Let `A` satisfy `AlgLiftsResTrivSmall R A`, let `P → A` be a surjection with kernel `I`, and let
`L ≤ L'` be ideals of `P` with `I ≤ L'` such that `P ⧸ L → P ⧸ L'` is a small extension with kernel
`K`. The map `I → K` is the restriction of a derivation of `P`. -/
private lemma exists_derivation_of_small_quotient {R A P : Type u} [CommRing R] [CommRing A]
    [Algebra R A] (h : AlgLiftsResTrivSmall R A) [CommRing P] [Algebra R P] [Algebra P A]
    [IsScalarTower R P A] (hP : Function.Surjective (algebraMap P A)) {L L' : Ideal P} (hL : L ≤ L')
    [IsLocalRing (P ⧸ L)] [IsArtinianRing (P ⧸ L)] [IsLocalRing (P ⧸ L')] [IsArtinianRing (P ⧸ L')]
    (hsq : RingHom.ker (Ideal.Quotient.factorₐ R hL).toRingHom ^ 2 = ⊥)
    (hlen : Module.length (P ⧸ L) (RingHom.ker (Ideal.Quotient.factorₐ R hL).toRingHom) = 1)
    (hI : RingHom.ker (algebraMap P A) ≤ L') :
    ∃ D : Derivation R P (RingHom.ker (Ideal.Quotient.factorₐ R hL).toRingHom),
      ∀ i ∈ RingHom.ker (algebraMap P A), (D i : P ⧸ L) = Ideal.Quotient.mk L i := by
  let e := Ideal.quotientKerAlgEquivOfSurjective (f := IsScalarTower.toAlgHom R P A) hP
  let a : A →ₐ[R] P ⧸ L' := (Ideal.Quotient.factorₐ R hI).comp e.symm.toAlgHom
  have ha (p : P) : a (algebraMap P A p) = Ideal.Quotient.mk L' p :=
    congrArg (Ideal.Quotient.factorₐ R hI) ((e.symm_apply_eq (y := Ideal.Quotient.mk _ p)).mpr rfl)
  obtain ⟨c, hc⟩ := h _ _ (Ideal.Quotient.factorₐ R hL) (Ideal.Quotient.factor_surjective hL) hsq
    hlen a (.of_comp (g := algebraMap P A) fun y ↦
      (Ideal.Quotient.mk_surjective y).imp fun p hp ↦ (ha p).trans hp)
  have hΔ : (Ideal.Quotient.mkₐ R _).comp (c.comp (IsScalarTower.toAlgHom R P A)) =
      IsScalarTower.toAlgHom R P
        ((P ⧸ L) ⧸ RingHom.ker (Ideal.Quotient.factorₐ R hL).toRingHom) := by
    ext p
    refine Ideal.Quotient.eq.mpr ((RingHom.sub_mem_ker_iff _).mpr ?_)
    exact (AlgHom.congr_fun hc (algebraMap P A p)).trans (ha p)
  refine ⟨-derivationToSquareZeroOfLift _ hsq _ hΔ, fun i hi ↦ ?_⟩
  rw [Derivation.neg_apply, Submodule.coe_neg, derivationToSquareZeroOfLift_apply]
  simp [(RingHom.mem_ker).mp hi]

/-- Let `A` satisfy `AlgLiftsResTrivSmall R A` and let `P → A` be a surjection from a Noetherian
ring with kernel `I`. Every linear map `I → κ` is the restriction of a derivation of `P`. -/
private lemma exists_derivation_eq_of_algLifts {R A : Type u} [CommRing R] [CommRing A]
    [Algebra R A] [IsLocalRing A] (h : AlgLiftsResTrivSmall R A) {P : Type u} [CommRing P]
    [Algebra R P] [Algebra P A] [IsScalarTower R P A] [IsNoetherianRing P]
    (hP : Function.Surjective (algebraMap P A))
    (o : RingHom.ker (algebraMap P A) →ₗ[P] IsLocalRing.ResidueField A) :
    ∃ D : Derivation R P (IsLocalRing.ResidueField A),
      ∀ i : RingHom.ker (algebraMap P A), D i = o i := by
  obtain rfl | ho := eq_or_ne o 0
  · exact ⟨0, fun _ ↦ rfl⟩
  have hκ (p : P) (hp : p ∈ (IsLocalRing.maximalIdeal A).comap (algebraMap P A))
      (x : IsLocalRing.ResidueField A) : p • x = 0 := by
    rw [← algebraMap_smul A, Algebra.smul_def, IsLocalRing.ResidueField.algebraMap_eq,
      (IsLocalRing.residue_eq_zero_iff _).mpr hp, zero_mul]
  have hsimple : IsSimpleModule P (IsLocalRing.ResidueField A) := by
    rw [isSimpleModule_iff_isSimpleModule_of_algebraMap_surjective (S := A) hP]
    exact isSimpleModule_iff_isCoatom.mpr (IsLocalRing.maximalIdeal.isMaximal A).out
  have : ((IsLocalRing.maximalIdeal A).comap (algebraMap P A)).IsMaximal :=
    Ideal.comap_isMaximal_of_surjective _ hP
  obtain ⟨L, L', hL, hI, hL', ⟨_, _⟩, ⟨_, _⟩, θ, hθ⟩ := exists_small_quotient R
    (Ideal.ker_le_comap _) hκ (o.surjective_of_ne_zero ho)
  have hsq : RingHom.ker (Ideal.Quotient.factorₐ R hL).toRingHom ^ 2 = ⊥ := by
    rw [eq_bot_iff, pow_two, Ideal.mul_le]
    intro x hx y hy
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
    have : p • (⟨y, hy⟩ : RingHom.ker (Ideal.Quotient.factorₐ R hL).toRingHom) = 0 :=
      θ.injective (by rw [map_smul, hκ p (hL' (Ideal.Quotient.eq_zero_iff_mem.mp hx)), map_zero])
    exact congrArg Subtype.val this
  have hlen : Module.length (P ⧸ L) (RingHom.ker (Ideal.Quotient.factorₐ R hL).toRingHom) = 1 := by
    rw [← Module.length_eq_of_surjective (S := P) Ideal.Quotient.mk_surjective, θ.length_eq]
    exact Module.length_eq_one_iff.mpr hsimple
  obtain ⟨D, hD⟩ := exists_derivation_of_small_quotient h hP hL hsq hlen hI
  exact ⟨θ.toLinearMap.compDer D, fun i ↦
    (congrArg θ (Subtype.ext (hD i i.2))).trans (hθ i)⟩

/-- Let `A` satisfy `AlgLiftsResTrivSmall R A` and let `P → A` be a surjection from a Noetherian
formally smooth `R`-algebra with finite free differentials. Then `A` is formally smooth over `R`. -/
private lemma formallySmooth_of_algLifts_of_surjective {R A : Type u} [CommRing R] [CommRing A]
    [Algebra R A] [IsLocalRing A] (h : AlgLiftsResTrivSmall R A) {P : Type u} [CommRing P]
    [Algebra R P] [Algebra P A] [IsScalarTower R P A] [IsNoetherianRing P]
    [Algebra.FormallySmooth R P] [Module.Free P (Ω[P⁄R])] [Module.Finite P (Ω[P⁄R])]
    (hP : Function.Surjective (algebraMap P A)) : Algebra.FormallySmooth R A := by
  rw [Algebra.FormallySmooth.iff_injective_cotangentComplexBaseChange_residueField P hP
    (IsNoetherian.noetherian _), injective_iff_map_eq_zero]
  intro z hz
  refine (Module.forall_dual_apply_eq_zero_iff (IsLocalRing.ResidueField A) z).mp fun μ ↦ ?_
  -- on the kernel, `μ` is the restriction of a derivation `D`; so it factors through the map
  obtain ⟨D, hD⟩ := exists_derivation_eq_of_algLifts h hP
    ((μ.restrictScalars P).comp (TensorProduct.mk P _ _ 1))
  have : μ = (D.liftKaehlerDifferential.liftBaseChange (IsLocalRing.ResidueField A)).comp
      (KaehlerDifferential.cotangentComplexBaseChange R A P _) := by
    ext i
    simpa [KaehlerDifferential.cotangentComplexBaseChange_tmul] using (hD i).symm
  rw [this, LinearMap.comp_apply, hz, map_zero]

/-- An algebra essentially of finite type is a quotient of a localization of a polynomial ring in
finitely many variables. -/
private lemma exists_localization_mvPolynomial_surjective (R A : Type*) [CommRing R] [CommRing A]
    [Algebra R A] [Algebra.EssFiniteType R A] :
    ∃ (n : ℕ) (W : Submonoid (MvPolynomial (Fin n) R)) (f : Localization W →ₐ[R] A),
      Function.Surjective f := by
  let M := Algebra.EssFiniteType.submonoid R A
  obtain ⟨n, g, hg⟩ := (Algebra.FiniteType.iff_quotient_mvPolynomial'' (R := R)
    (S := Algebra.EssFiniteType.subalgebra R A)).mp inferInstance
  let W := M.comap g.toRingHom
  let f : Localization W →ₐ[R] A := IsLocalization.liftAlgHom (M := W)
    (f := (Algebra.EssFiniteType.subalgebra R A).val.comp g)
    fun w ↦ IsLocalization.map_units A (⟨g w, w.2⟩ : M)
  refine ⟨n, W, f, fun a ↦ ?_⟩
  obtain ⟨⟨x, s⟩, hxs⟩ := IsLocalization.surj M a
  obtain ⟨b, rfl⟩ := hg x
  obtain ⟨w, hw⟩ := hg s
  refine ⟨IsLocalization.mk' _ b (⟨w, by simp [W, hw]⟩ : W), ?_⟩
  refine (IsLocalization.lift_mk'_spec ..).mpr ?_
  simpa [hw, mul_comm] using hxs.symm

/-- Let `R → A` be a local homomorphism, essentially of finite type, of a Noetherian local ring to a
local ring. If maps from `A` lift along the small extensions of Artinian local rings with trivial
residue field extension, then `A` is formally smooth over `R`. See also [EGA, 0 20.4.9],
[EGA, 0 22.1.3], [EGA, 0 22.1.4], [SGA, 1 III 2.1], [SGA, 1 III 2.2]. -/
@[stacks 02HT "(4) implies (1), for a local algebra"]
theorem formallySmooth_of_algLifts_essFiniteType (R A : Type u)
    [CommRing R] [CommRing A] [Algebra R A]
    [IsNoetherianRing R] [IsLocalRing A]
    [Algebra.EssFiniteType R A]
    (h : AlgLiftsResTrivSmall R A) :
    Algebra.FormallySmooth R A := by
  obtain ⟨n, W, f, hf⟩ := exists_localization_mvPolynomial_surjective R A
  let P := Localization W
  let : Algebra P A := f.toAlgebra
  have : IsScalarTower R P A := .of_algebraMap_eq fun r ↦ (f.commutes r).symm
  have : Algebra.FormallySmooth R P := .instLocalization W
  have : IsNoetherianRing P := IsLocalization.isNoetherianRing W P inferInstance
  have := KaehlerDifferential.isLocalizedModule_map R (MvPolynomial (Fin n) R) P W
  have : Module.Finite (MvPolynomial (Fin n) R) (Ω[MvPolynomial (Fin n) R⁄R]) :=
    .of_basis (KaehlerDifferential.mvPolynomialBasis R (Fin n))
  have : Module.Free P (Ω[P⁄R]) := Module.free_of_isLocalizedModule W
    (KaehlerDifferential.map R R (MvPolynomial (Fin n) R) P)
  have : Module.Finite P (Ω[P⁄R]) := Module.Finite.of_isLocalizedModule W
    (KaehlerDifferential.map R R (MvPolynomial (Fin n) R) P)
  exact formallySmooth_of_algLifts_of_surjective h hf

/-- Let `S` be locally Noetherian and `f` locally of finite type. If `𝒪_{X,x}` is formally smooth
over `𝒪_{S,f(x)}`, then `f` is smooth at `x`. See also [EGA, 0 22.6.4], [EGA, IV 17.5.1],
[EGA, IV 6.8.6]. -/
theorem formallySmooth_stalkMap_smoothAt
    {X S : Scheme.{u}} (f : X ⟶ S) (x : X)
    [IsLocallyNoetherian S] [LocallyOfFiniteType f]
    (hfs : letI : Algebra (S.presheaf.stalk (f.base x)) (X.presheaf.stalk x) :=
        (f.stalkMap x).hom.toAlgebra
      Algebra.FormallySmooth (S.presheaf.stalk (f.base x)) (X.presheaf.stalk x)) :
    SmoothAt f x := by
  have : LocallyOfFinitePresentation f :=
    AlgebraicGeometry.instLocallyOfFinitePresentationOfIsLocallyNoetherianOfLocallyOfFiniteType f
  let U : X.Opens := f.smoothLocus
  refine ⟨U, Scheme.Hom.mem_smoothLocus.mpr hfs, ?_⟩
  have : LocallyOfFinitePresentation (f.resLE ⊤ U le_top) :=
    (inferInstance : LocallyOfFinitePresentation
      (f.resLE ⊤ U (le_top.trans_eq (Scheme.Hom.preimage_top f).symm)))
  rw [← Scheme.Hom.smoothLocus_eq_top_iff, eq_top_iff]
  exact fun y _ ↦ Scheme.Hom.mem_smoothLocus.mpr
    ((formallySmooth_resLE_stalkMap_iff f U y).mpr (Scheme.Hom.mem_smoothLocus.mp y.2))

end InfinitesimalLifting
