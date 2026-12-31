/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/EssentialFiniteness/ColimitFinitePresentation/BaseChangeLocalization.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.CommutativeAlgebra.EssentialFiniteness.ColimitFinitePresentation.LocalRingColimit
import Preliminaries.CommutativeAlgebra.FinitePresentation.ModuleDescent.SubringDescent
import Mathlib.LinearAlgebra.TensorProduct.DirectLimit
import Preliminaries.Tags.EgaSgaAttribute

/-!
# Local algebras essentially of finite presentation as directed colimits

## Main definitions

* `IsLocalizationAtPrimeOfBaseChange`: for a directed system of ring maps `R_λ → S_λ` and `λ ≤ μ`,
  the ring `S_μ` is a localization of `S_λ ⊗_{R_λ} R_μ` at a prime.

## Main results

* `IsLocalRing.exists_directedSystem_of_isLocalization`: a local homomorphism `R → S` of local
  rings, essentially of finite presentation, is the colimit of a directed system of local
  homomorphisms `R_λ → S_λ` of local rings, with `R_λ` essentially of finite type over `ℤ` and `S_λ`
  over `R_λ`, such that `S_μ` is a localization of `S_λ ⊗_{R_λ} R_μ` at a prime.

## References

* [Stacks Project, Tag 00QV](https://stacks.math.columbia.edu/tag/00QV)
-/

@[expose] public section

open scoped TensorProduct

universe u

/-- For a directed system of ring maps `ψ i : R_i → S_i` and `i ≤ j`: the canonical map
`S_i ⊗_{R_i} R_j → S_j` is a localization at a prime. -/
def IsLocalizationAtPrimeOfBaseChange
    {Λ : Type u} [Preorder Λ]
    {Robj : Λ → Type u} {Sobj : Λ → Type u}
    [∀ i, CommRing (Robj i)] [∀ i, CommRing (Sobj i)]
    (fR : ∀ i j, i ≤ j → Robj i →+* Robj j)
    (fS : ∀ i j, i ≤ j → Sobj i →+* Sobj j)
    (ψ : ∀ i, Robj i →+* Sobj i)
    (comm : ∀ i j (hij : i ≤ j), (ψ j).comp (fR i j hij) = (fS i j hij).comp (ψ i))
    (i j : Λ) (hij : i ≤ j) : Prop :=
  letI : Algebra (Robj i) (Sobj i) := (ψ i).toAlgebra
  letI : Algebra (Robj i) (Robj j) := (fR i j hij).toAlgebra
  letI : Algebra (Robj i) (Sobj j) := ((ψ j).comp (fR i j hij)).toAlgebra
  letI : Algebra (Sobj i) (Sobj j) := (fS i j hij).toAlgebra
  letI : Algebra (Robj j) (Sobj j) := (ψ j).toAlgebra
  haveI : IsScalarTower (Robj i) (Sobj i) (Sobj j) :=
    IsScalarTower.of_algebraMap_eq (fun x ↦ by
      change ((ψ j).comp (fR i j hij)) x = (fS i j hij) ((ψ i) x)
      rw [comm i j hij]; rfl)
  haveI : IsScalarTower (Robj i) (Robj j) (Sobj j) :=
    IsScalarTower.of_algebraMap_eq (fun _ ↦ rfl)
  let g1 : Sobj i →ₐ[Robj i] Sobj j := IsScalarTower.toAlgHom _ _ _
  let g2 : Robj j →ₐ[Robj i] Sobj j := IsScalarTower.toAlgHom _ _ _
  let can : (Sobj i) ⊗[Robj i] (Robj j) →ₐ[Robj i] Sobj j :=
    Algebra.TensorProduct.productMap g1 g2
  letI : Algebra ((Sobj i) ⊗[Robj i] (Robj j)) (Sobj j) := can.toRingHom.toAlgebra
  ∃ (p : Ideal ((Sobj i) ⊗[Robj i] (Robj j))) (_ : p.IsPrime),
    IsLocalization.AtPrime (Sobj j) p

/-- Let `P` be the colimit of a directed system of `K`-modules `G i`. An element of `G i ⊗ M` which
is zero in `P ⊗ M` is zero at a later stage. -/
theorem TensorProduct.exists_rTensor_eq_zero {K Λ : Type*} [CommRing K] [Preorder Λ]
    [IsDirected Λ (· ≤ ·)] {G : Λ → Type*} [∀ i, AddCommGroup (G i)]
    [∀ i, Module K (G i)] {P M : Type*} [AddCommGroup P] [Module K P] [AddCommGroup M] [Module K M]
    (f : ∀ i j, i ≤ j → G i →ₗ[K] G j) [DirectedSystem G fun i j h ↦ f i j h] (g : ∀ i, G i →ₗ[K] P)
    (hg : ∀ i j h x, g j (f i j h x) = g i x) (hsurj : ∀ x, ∃ i y, g i y = x)
    (hinj : ∀ i, Function.Injective (g i)) {i : Λ} {x : G i ⊗[K] M} (hx : (g i).rTensor M x = 0) :
    ∃ j h, (f i j h).rTensor M x = 0 := by
  classical
  let l := Module.DirectLimit.lift K Λ G f g hg
  let e : Module.DirectLimit G f ≃ₗ[K] P :=
    .ofBijective l ⟨Module.DirectLimit.lift_injective _ _ hinj, fun x ↦ by
      obtain ⟨i, y, rfl⟩ := hsurj x
      exact ⟨_, Module.DirectLimit.lift_of _ _ y⟩⟩
  have hge : g i = e.toLinearMap ∘ₗ Module.DirectLimit.of K Λ G f i :=
    LinearMap.ext fun y ↦ (Module.DirectLimit.lift_of (Hg := hg) g y).symm
  rw [hge, LinearMap.rTensor_comp_apply] at hx
  have hx' := (LinearEquiv.rTensor M e).map_eq_zero_iff.1 hx
  apply Module.DirectLimit.of.zero_exact (f := fun i j h ↦ (f i j h).rTensor M)
  rw [← TensorProduct.directLimitLeft_rTensor_of, hx', map_zero]

/-- Let `B → C → S` be ring homomorphisms and let `S` be a local ring which is a localization of `B`
at a prime `q`. If every element of `C` times an element of `B ∖ q` comes from `B`, then `S` is a
localization of `C` at a prime. -/
theorem IsLocalization.AtPrime.exists_of_forall_exists_mul_eq {B C S : Type*} [CommRing B]
    [CommRing C] [CommRing S] [Algebra B S] [Algebra C S] [IsLocalRing S] (θ : B →+* C)
    (hθ : ∀ b, algebraMap C S (θ b) = algebraMap B S b) (q : Ideal B) [q.IsPrime]
    [IsLocalization.AtPrime S q] (h : ∀ x, ∃ n ∉ q, ∃ b, θ n * x = θ b) :
    ∃ (p : Ideal C) (_ : p.IsPrime), IsLocalization.AtPrime S p := by
  have hn {n : B} (hn : n ∉ q) : θ n ∈ ((IsLocalRing.maximalIdeal S).comap
      (algebraMap C S)).primeCompl :=
    IsLocalRing.notMem_maximalIdeal.2 (hθ n ▸ IsLocalization.map_units S (⟨n, hn⟩ : q.primeCompl))
  refine ⟨(IsLocalRing.maximalIdeal S).comap (algebraMap C S), inferInstance, ?_, fun z ↦ ?_,
    fun {x y} hxy ↦ ?_⟩
  · exact fun y ↦ IsLocalRing.notMem_maximalIdeal.1 y.2
  · obtain ⟨⟨b, n⟩, hb⟩ := IsLocalization.surj q.primeCompl z
    exact ⟨⟨θ b, θ n, hn n.2⟩, by simpa only [hθ] using hb⟩
  · obtain ⟨n, hnq, b, hb⟩ := h (x - y)
    have : algebraMap B S b = 0 := by rw [← hθ, ← hb, map_mul, map_sub, hxy, sub_self, mul_zero]
    obtain ⟨c, hc⟩ := (IsLocalization.map_eq_zero_iff q.primeCompl S b).1 this
    refine ⟨⟨θ c, hn c.2⟩ * ⟨θ n, hn hnq⟩, sub_eq_zero.1 ?_⟩
    rw [← mul_sub, Submonoid.coe_mul, mul_assoc]
    exact (congrArg (θ c * ·) hb).trans (by rw [← map_mul, hc, map_zero])

/-- Let `A → A'` be a homomorphism of `K`-algebras and `B` an algebra over `A ⊗[K] P`. Then there is
a map `A' ⊗[K] P → B ⊗[A] A'` that agrees on `A ⊗[K] P` with the structure map of `B`. -/
private theorem exists_algHom_tensorProduct {K A A' P B : Type*} [CommRing K] [CommRing A]
    [CommRing A'] [CommRing P] [CommRing B] [Algebra K A] [Algebra K A'] [Algebra K P]
    [Algebra A A'] [IsScalarTower K A A'] [Algebra (A ⊗[K] P) B] [Algebra A B]
    (hB : ∀ a, algebraMap A B a = algebraMap (A ⊗[K] P) B (a ⊗ₜ 1)) :
    ∃ θ : A' ⊗[K] P →+* B ⊗[A] A',
      (∀ a p, θ (a ⊗ₜ p) = algebraMap (A ⊗[K] P) B (1 ⊗ₜ p) ⊗ₜ a) ∧
        ∀ z, θ (Algebra.TensorProduct.map (IsScalarTower.toAlgHom K A A') (.id K P) z) =
          algebraMap (A ⊗[K] P) B z ⊗ₜ 1 := by
  let _ : Algebra K B := ((algebraMap A B).comp (algebraMap K A)).toAlgebra
  have : IsScalarTower K A B := .of_algebraMap_eq fun _ ↦ rfl
  let ι : A' →ₐ[K] B ⊗[A] A' :=
    (Algebra.TensorProduct.includeRight : A' →ₐ[A] B ⊗[A] A').restrictScalars K
  let κ : A ⊗[K] P →ₐ[K] B ⊗[A] A' :=
    { __ := Algebra.TensorProduct.includeLeftRingHom.comp (algebraMap (A ⊗[K] P) B)
      commutes' k := congrArg (· ⊗ₜ 1) (hB (algebraMap K A k)).symm }
  have hκ x : κ x = algebraMap _ B x ⊗ₜ 1 := rfl
  let θ := Algebra.TensorProduct.productMap ι (κ.comp Algebra.TensorProduct.includeRight)
  have hθ (a : A') (p : P) : θ (a ⊗ₜ p) = algebraMap (A ⊗[K] P) B (1 ⊗ₜ p) ⊗ₜ a := by
    simp [θ, ι, hκ]
  refine ⟨θ.toRingHom, hθ, fun z ↦ ?_⟩
  induction z with
  | add x y hx hy => rw [map_add, map_add, hx, hy, map_add, TensorProduct.add_tmul]
  | tmul a p =>
    have h : algebraMap _ B (a ⊗ₜ[K] p) = a • algebraMap (A ⊗[K] P) B (1 ⊗ₜ p) := by
      rw [Algebra.smul_def, hB, ← map_mul, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
    rw [h, TensorProduct.smul_tmul, ← Algebra.algebraMap_eq_smul_one]
    exact hθ _ p

/-- Let `A → A'` be a homomorphism of `K`-algebras, let `B` be a localization of `A ⊗[K] P`, and let
`B'` be a localization of `A' ⊗[K] P` at a prime. Then `B'` is a localization of `B ⊗[A] A'` at a
prime. -/
theorem IsLocalization.AtPrime.exists_of_tensorProduct {K A A' P B B' : Type*} [CommRing K]
    [CommRing A] [CommRing A'] [CommRing P] [CommRing B] [CommRing B'] [Algebra K A] [Algebra K A']
    [Algebra K P] [Algebra A A'] [IsScalarTower K A A'] [Algebra (A ⊗[K] P) B]
    (M : Submonoid (A ⊗[K] P)) [IsLocalization M B] [Algebra (A' ⊗[K] P) B']
    (q : Ideal (A' ⊗[K] P)) [q.IsPrime] [IsLocalization.AtPrime B' q] [Algebra A B] [Algebra A' B']
    [Algebra B B'] [Algebra (B ⊗[A] A') B']
    (hB : ∀ a, algebraMap A B a = algebraMap (A ⊗[K] P) B (a ⊗ₜ 1))
    (hB' : ∀ a, algebraMap A' B' a = algebraMap (A' ⊗[K] P) B' (a ⊗ₜ 1))
    (hBB' : ∀ x, algebraMap B B' (algebraMap (A ⊗[K] P) B x) = algebraMap (A' ⊗[K] P) B'
      (Algebra.TensorProduct.map (IsScalarTower.toAlgHom K A A') (.id K P) x))
    (hC : ∀ x a, algebraMap (B ⊗[A] A') B' (x ⊗ₜ a) = algebraMap _ _ x * algebraMap _ _ a) :
    ∃ (p : Ideal (B ⊗[A] A')) (_ : p.IsPrime), IsLocalization.AtPrime B' p := by
  have : IsLocalRing B' := IsLocalization.AtPrime.isLocalRing B' q
  let f := Algebra.TensorProduct.map (IsScalarTower.toAlgHom K A A') (.id K P)
  obtain ⟨θ, hθt, hθ⟩ := exists_algHom_tensorProduct (A' := A') hB
  refine exists_of_forall_exists_mul_eq θ (fun b ↦ ?_) q fun x ↦ ?_
  · induction b with
    | add x y hx hy => rw [map_add, map_add, hx, hy, map_add]
    | tmul a p =>
      have : a ⊗ₜ[K] p = f (1 ⊗ₜ p) * a ⊗ₜ 1 := by simp [f]
      change algebraMap _ B' (θ (a ⊗ₜ p)) = _
      rw [hθt, hC, hBB', hB', this, map_mul]
  · induction x with
    | add x y hx hy =>
      obtain ⟨n, hn, b, hb⟩ := hx
      obtain ⟨n', hn', b', hb'⟩ := hy
      refine ⟨n * n', Ideal.IsPrime.mul_notMem inferInstance hn hn', n' * b + n * b', ?_⟩
      simp only [map_add, map_mul, ← hb, ← hb']
      ring
    | tmul s a =>
      obtain ⟨b, u, rfl⟩ := IsLocalization.exists_mk'_eq M s
      refine ⟨f u, fun hu ↦ ?_, f b * a ⊗ₜ 1, ?_⟩
      · have := (IsLocalization.map_units B u).map (algebraMap B B')
        rw [hBB'] at this
        exact (IsLocalization.AtPrime.isUnit_to_map_iff B' q _).1 this hu
      · have : (algebraMap (A ⊗[K] P) B u ⊗ₜ 1 : B ⊗[A] A') * IsLocalization.mk' _ b u ⊗ₜ a =
            algebraMap (A ⊗[K] P) B b ⊗ₜ 1 * θ (a ⊗ₜ 1) := by
          simp [hθt, ← Algebra.TensorProduct.one_def,
            mul_comm (algebraMap _ B _) (IsLocalization.mk' ..)]
        rw [map_mul, hθ, hθ]
        exact this

/-- Let `G i` be a directed system of `K`-algebras, and let `H i` be a localization of `G i ⊗ P` at
a prime, compatibly in `i`. Then `H j` is a localization of `H i ⊗ G j` at a prime. -/
theorem isLocalizationAtPrimeOfBaseChange_of_tensorProduct {K : Type*} [CommRing K] {Λ : Type u}
    [Preorder Λ] {G H : Λ → Type u} [∀ i, CommRing (G i)] [∀ i, Algebra K (G i)]
    [∀ i, CommRing (H i)] {P : Type*} [CommRing P] [Algebra K P] [∀ i, Algebra (G i ⊗[K] P) (H i)]
    (q : ∀ i, Ideal (G i ⊗[K] P)) [∀ i, (q i).IsPrime] [∀ i, IsLocalization.AtPrime (H i) (q i)]
    (f : ∀ i j, i ≤ j → G i →ₐ[K] G j) (F : ∀ i j, i ≤ j → H i →+* H j) (ψ : ∀ i, G i →+* H i)
    (hψ : ∀ i a, ψ i a = algebraMap (G i ⊗[K] P) (H i) (a ⊗ₜ 1))
    (hF : ∀ i j h x, F i j h (algebraMap (G i ⊗[K] P) (H i) x) =
      algebraMap (G j ⊗[K] P) (H j) (Algebra.TensorProduct.map (f i j h) (.id K P) x))
    (comm : ∀ i j h, (ψ j).comp (f i j h).toRingHom = (F i j h).comp (ψ i)) (i j : Λ) (h : i ≤ j) :
    IsLocalizationAtPrimeOfBaseChange (fun i j h ↦ (f i j h).toRingHom) F ψ comm i j h := by
  let _ := (ψ i).toAlgebra
  let _ := (f i j h).toRingHom.toAlgebra
  let _ := ((ψ j).comp (f i j h).toRingHom).toAlgebra
  let _ := (F i j h).toAlgebra
  let _ := (ψ j).toAlgebra
  have : IsScalarTower (G i) (H i) (H j) :=
    .of_algebraMap_eq fun x ↦ DFunLike.congr_fun (comm i j h) x
  have : IsScalarTower (G i) (G j) (H j) := .of_algebraMap_eq fun _ ↦ rfl
  let _ : Algebra (H i ⊗[G i] G j) (H j) := (Algebra.TensorProduct.productMap
    (IsScalarTower.toAlgHom (G i) (H i) (H j)) (IsScalarTower.toAlgHom _ _ _)).toRingHom.toAlgebra
  have : IsScalarTower K (G i) (G j) := .of_algebraMap_eq fun x ↦ ((f i j h).commutes x).symm
  exact IsLocalization.AtPrime.exists_of_tensorProduct (K := K) (P := P) (q i).primeCompl (q j)
    (hψ i) (hψ j) (hF i j h) fun _ _ ↦ rfl

namespace IsLocalRing.LocalizationComap

variable {K A A' P S : Type*} [CommRing K] [CommRing A] [CommRing A'] [CommRing P] [CommRing S]
  [Algebra K A] [Algebra K A'] [Algebra K P] [Algebra K S] [IsLocalRing S]
  {β : A ⊗[K] P →ₐ[K] S} {β' : A' ⊗[K] P →ₐ[K] S}

/-- The map from `A` to the localization of `A ⊗ P`. -/
noncomputable def includeLeft (β : A ⊗[K] P →ₐ[K] S) : A →ₐ[K] LocalizationComap β :=
  (IsScalarTower.toAlgHom K (A ⊗[K] P) _).comp Algebra.TensorProduct.includeLeft

/-- `toRing β` sends the image of `a ∈ A` to `β (a ⊗ 1)`. -/
lemma toRing_includeLeft (β : A ⊗[K] P →ₐ[K] S) (a : A) :
    toRing β (includeLeft β a) = β (a ⊗ₜ 1) :=
  toRing_algebraMap ..

/-- `map` is compatible with the maps from `A` and `A'`. -/
lemma map_includeLeft (f : A →ₐ[K] A') (h : β'.comp (Algebra.TensorProduct.map f (.id K P)) = β)
    (a : A) : map _ h (includeLeft β a) = includeLeft β' (f a) := by
  simp [includeLeft]

/-- If `P` is of finite type, the localization of `A ⊗ P` is essentially of finite type over `A`. -/
lemma essFiniteType_includeLeft [Algebra.FiniteType K P] (β : A ⊗[K] P →ₐ[K] S) :
    (includeLeft β).toRingHom.EssFiniteType := by
  have : Algebra.EssFiniteType (A ⊗[K] P) (LocalizationComap β) :=
    .of_isLocalization _ ((maximalIdeal S).comap β).primeCompl
  exact RingHom.essFiniteType_algebraMap.2 (.comp A (A ⊗[K] P) (LocalizationComap β))

/-- If `a ↦ β (a ⊗ 1)` factors as a local map `A → R` followed by a local map `R → S`, then the map
from `A` to the localization is local. -/
lemma isLocalHom_includeLeft {R : Type*} [CommRing R] [Algebra K R] [Algebra R S]
    [IsLocalHom (algebraMap R S)] (g : A →ₐ[K] R) [IsLocalHom g.toRingHom]
    (hg : ∀ a, β (a ⊗ₜ 1) = algebraMap R S (g a)) : IsLocalHom (includeLeft β).toRingHom := by
  have h : (toRing β).toRingHom.comp (includeLeft β).toRingHom =
      (algebraMap R S).comp g.toRingHom := RingHom.ext fun a ↦ (toRing_includeLeft β a).trans (hg a)
  have : IsLocalHom ((toRing β).toRingHom.comp (includeLeft β).toRingHom) :=
    h ▸ RingHom.isLocalHom_comp _ _
  exact isLocalHom_of_comp _ (toRing β).toRingHom

section Colimit

variable {Λ : Type*} [Preorder Λ] {G : Λ → Type*} [∀ i, CommRing (G i)] [∀ i, Algebra K (G i)]
  (f : ∀ i j, i ≤ j → G i →ₐ[K] G j)

variable (P) in
/-- The base change of a directed system of algebras is a directed system. -/
lemma _root_.DirectedSystem.tensorProduct_map [DirectedSystem G fun i j h ↦ f i j h] :
    DirectedSystem (fun i ↦ G i ⊗[K] P)
      fun i j h ↦ Algebra.TensorProduct.map (f i j h) (.id K P) where
  map_self i x := by
    induction x with
    | add x y hx hy => rw [map_add, hx, hy]
    | tmul a p => simp [DirectedSystem.map_self (f := (f · · ·))]
  map_map k j i hij hjk x := by
    induction x with
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul a p => simp [DirectedSystem.map_map (f := (f · · ·))]

/-- Let `R` be the directed union of `K`-algebras `G i`, let `T ≃ R ⊗[K] P`, and let `S` be a local
ring which is a localization of `T`. Then `S` is the colimit of the localizations of `G i ⊗ P`. -/
theorem exists_ringEquiv_directLimit_tensorProduct [Nonempty Λ] [IsDirected Λ (· ≤ ·)]
    [DirectedSystem G fun i j h ↦ f i j h] {R T : Type*} [CommRing R] [Algebra K R] [CommRing T]
    [Algebra T S] (M : Submonoid T) [IsLocalization M S] (g : ∀ i, G i →ₐ[K] R)
    (hg : ∀ i j h x, g j (f i j h x) = g i x) (hsurj : ∀ x, ∃ i y, g i y = x)
    (hinj : ∀ i, Function.Injective (g i)) (e : R ⊗[K] P ≃+* T) {β : ∀ i, G i ⊗[K] P →ₐ[K] S}
    (hβe : ∀ i x, algebraMap T S (e (Algebra.TensorProduct.map (g i) (.id K P) x)) = β i x)
    (hβ : ∀ i j h, (β j).comp (Algebra.TensorProduct.map (f i j h) (.id K P)) = β i) :
    ∃ e : Ring.DirectLimit (fun i ↦ LocalizationComap (β i)) (fun i j h ↦ map _ (hβ i j h)) ≃+* S,
      ∀ i x, e (Ring.DirectLimit.of _ _ i x) = toRing (β i) x := by
  classical
  have := DirectedSystem.tensorProduct_map P f
  have hgf i j h (x : G i ⊗[K] P) : Algebra.TensorProduct.map (g j) (.id K P)
      (Algebra.TensorProduct.map (f i j h) (.id K P) x) =
        Algebra.TensorProduct.map (g i) (.id K P) x := by
    induction x with
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul a p => simp [hg]
  refine exists_ringEquiv_directLimit (fun i j h ↦ Algebra.TensorProduct.map (f i j h) (.id K P))
    hβ M (fun i ↦ e.toRingHom.comp (Algebra.TensorProduct.map (g i) (.id K P)).toRingHom)
    (fun i j h x ↦ congrArg e (hgf i j h x)) hβe (fun t ↦ ?_) fun i x hx ↦ ?_
  · obtain ⟨z, rfl⟩ := e.surjective t
    suffices ∃ i x, Algebra.TensorProduct.map (g i) (.id K P) x = z by
      obtain ⟨i, x, rfl⟩ := this
      exact ⟨i, x, rfl⟩
    induction z with
    | add x y hx hy =>
      obtain ⟨i, x, rfl⟩ := hx
      obtain ⟨j, y, rfl⟩ := hy
      obtain ⟨k, hik, hjk⟩ := exists_ge_ge i j
      exact ⟨k, Algebra.TensorProduct.map (f i k hik) (.id K P) x +
        Algebra.TensorProduct.map (f j k hjk) (.id K P) y, by rw [map_add, hgf, hgf]⟩
    | tmul a p =>
      obtain ⟨i, y, rfl⟩ := hsurj a
      exact ⟨i, y ⊗ₜ p, by simp⟩
  · have : DirectedSystem G fun i j h ↦ (f i j h).toLinearMap :=
      inferInstanceAs (DirectedSystem G fun i j h ↦ f i j h)
    exact TensorProduct.exists_rTensor_eq_zero (fun i j h ↦ (f i j h).toLinearMap)
      (fun i ↦ (g i).toLinearMap) hg hsurj hinj (e.map_eq_zero_iff.1 hx)

end Colimit

end IsLocalRing.LocalizationComap

open IsLocalRing LocalizationComap in
open Classical in
private theorem _root_.IsLocalRing.exists_directedSystem_of_isLocalization_aux {R S : Type u}
    [CommRing R] [CommRing S] [IsLocalRing S] [Algebra R S] [IsLocalHom (algebraMap R S)]
    {R₀ : Subring R} {P : Type u} [CommRing P] [Algebra (↥R₀) P] [Algebra.FiniteType (↥R₀) P]
    {Λ : Type u} [Preorder Λ] [Nonempty Λ] [IsDirected Λ fun (x1 x2 : Λ) ↦ x1 ≤ x2] {G : Λ → Type u}
    [(i : Λ) → CommRing (G i)] [∀ (i : Λ), IsLocalRing (G i)] [(i : Λ) → Algebra (↥R₀) (G i)]
    {f : (i j : Λ) → i ≤ j → G i →ₐ[↥R₀] G j} {g : (i : Λ) → G i →ₐ[↥R₀] R}
    [hdir : DirectedSystem G fun (i j : Λ) (h : i ≤ j) ↦ (⇑(f i j h) : G i → G j)]
    [hf : ∀ (i j : Λ) (h : i ≤ j), IsLocalHom (f i j h).toRingHom]
    [∀ (i : Λ), IsLocalHom (g i).toRingHom] [hess : ∀ (i : Λ), Algebra.EssFiniteType ℤ (G i)]
    {eR : (Ring.DirectLimit G fun (i j : Λ) (h : i ≤ j) ↦ (⇑(f i j h).toRingHom : G i → G j)) ≃+* R}
    (heR : ∀ (i : Λ) (x : G i),
      (eR :
            (Ring.DirectLimit G fun (i j : Λ) (h : i ≤ j) ↦
                (⇑(f i j h).toRingHom : G i → G j)) →
              R)
          ((Ring.DirectLimit.of G
                (fun (i j : Λ) (h : i ≤ j) ↦ (⇑(f i j h).toRingHom : G i → G j)) i :
              G i →
                Ring.DirectLimit G fun (i j : Λ) (h : i ≤ j) ↦
                  (⇑(f i j h).toRingHom : G i → G j))
            x) =
        ((g i).toRingHom : G i → R) x) {β : (s : Λ) → G s ⊗[↥R₀] P →ₐ[↥R₀] S}
    (hβ : ∀ (i j : Λ) (h : i ≤ j),
      (β j).comp (Algebra.TensorProduct.map (f i j h) (AlgHom.id (↥R₀) P)) = β i)
    {eS : (Ring.DirectLimit (fun (i : Λ) ↦ LocalizationComap (β i)) fun (i j : Λ) (h : i ≤ j) ↦
        (⇑(map (Algebra.TensorProduct.map (f i j h) (AlgHom.id (↥R₀) P)) (hβ i j h)) :
          LocalizationComap (β i) → LocalizationComap (β j))) ≃+*
      S} (heS : ∀ (i : Λ) (x : LocalizationComap (β i)),
      (eS :
            (Ring.DirectLimit (fun (i : Λ) ↦ LocalizationComap (β i))
                fun (i j : Λ) (h : i ≤ j) ↦
                (⇑(map (Algebra.TensorProduct.map (f i j h) (AlgHom.id (↥R₀) P)) (hβ i j h)) :
                  LocalizationComap (β i) → LocalizationComap (β j))) →
              S)
          ((Ring.DirectLimit.of (fun (i : Λ) ↦ LocalizationComap (β i))
                (fun (i j : Λ) (h : i ≤ j) ↦
                  (⇑(map (Algebra.TensorProduct.map (f i j h) (AlgHom.id (↥R₀) P)) (hβ i j h)) :
                    LocalizationComap (β i) → LocalizationComap (β j)))
                i :
              LocalizationComap (β i) →
                Ring.DirectLimit (fun (i : Λ) ↦ LocalizationComap (β i))
                  fun (i j : Λ) (h : i ≤ j) ↦
                  (⇑(map (Algebra.TensorProduct.map (f i j h) (AlgHom.id (↥R₀) P)) (hβ i j h)) :
                    LocalizationComap (β i) → LocalizationComap (β j)))
            x) =
        (toRing (β i) : LocalizationComap (β i) → S) x) (hψ : ∀ (i : Λ) (a : G i),
      (β i : G i ⊗[↥R₀] P → S) (a ⊗ₜ[↥R₀] 1) = (algebraMap R S : R → S) ((g i : G i → R) a))
    [DirectedSystem (fun (i : Λ) ↦ G i ⊗[↥R₀] P) fun (i j : Λ) (h : i ≤ j) ↦
      (⇑(Algebra.TensorProduct.map (f i j h) (AlgHom.id (↥R₀) P)) : G i ⊗[↥R₀] P → G j ⊗[↥R₀] P)] :
    ∃ (Λ : Type u) (_x : Preorder Λ) (_ : Nonempty Λ) (_ :
      IsDirected Λ fun (x1 x2 : Λ) ↦ x1 ≤ x2) (Robj : Λ → Type u) (Sobj : Λ → Type u) (_x_3 :
      (i : Λ) → CommRing (Robj i)) (_x_4 : (i : Λ) → CommRing (Sobj i)) (_ :
      ∀ (i : Λ), IsLocalRing (Robj i)) (_ : ∀ (i : Λ), IsLocalRing (Sobj i)) (fR :
      (i j : Λ) → i ≤ j → Robj i →+* Robj j) (fS : (i j : Λ) → i ≤ j → Sobj i →+* Sobj j) (ψ :
      (i : Λ) → Robj i →+* Sobj i) (comm :
      ∀ (i j : Λ) (hij : i ≤ j), (ψ j).comp (fR i j hij) = (fS i j hij).comp (ψ i)),
      (DirectedSystem Robj fun (i j : Λ) (h : i ≤ j) ↦ (⇑(fR i j h) : Robj i → Robj j)) ∧
        (DirectedSystem Sobj fun (i j : Λ) (h : i ≤ j) ↦ (⇑(fS i j h) : Sobj i → Sobj j)) ∧
          (∀ (i j : Λ) (hij : i ≤ j), IsLocalHom (fR i j hij)) ∧
            (∀ (i j : Λ) (hij : i ≤ j), IsLocalHom (fS i j hij)) ∧
              (∀ (i : Λ), IsLocalHom (ψ i)) ∧
                (∃ (eR :
                    (Ring.DirectLimit Robj fun (i j : Λ) (h : i ≤ j) ↦
                        (⇑(fR i j h) : Robj i → Robj j)) ≃+*
                      R)
                    (eS :
                    (Ring.DirectLimit Sobj fun (i j : Λ) (h : i ≤ j) ↦
                        (⇑(fS i j h) : Sobj i → Sobj j)) ≃+*
                      S),
                    (algebraMap R S).comp eR.toRingHom =
                      eS.toRingHom.comp (Ring.DirectLimit.map ψ comm)) ∧
                  (∀ (i : Λ), Algebra.EssFiniteType ℤ (Robj i)) ∧
                    (∀ (i : Λ), (ψ i).EssFiniteType) ∧
                      ∀ (i j : Λ) (hij : i ≤ j),
                        IsLocalizationAtPrimeOfBaseChange fR fS ψ comm i j hij := by
  classical
  refine ⟨Λ, inferInstance, inferInstance, inferInstance, G, fun i ↦ LocalizationComap (β i),
    inferInstance, inferInstance, inferInstance, inferInstance, fun i j h ↦ (f i j h).toRingHom,
    fun i j h ↦ (map _ (hβ i j h)).toRingHom, fun i ↦ (includeLeft (β i)).toRingHom,
    fun i j h ↦ RingHom.ext fun x ↦ (map_includeLeft _ (hβ i j h) x).symm, hdir,
    directedSystem _ hβ, hf, fun _ _ _ ↦ isLocalHom_map _ _,
    fun i ↦ isLocalHom_includeLeft (g i) (hψ i), ⟨eR, eS, ?_⟩, hess,
    fun i ↦ essFiniteType_includeLeft _, ?_⟩
  · exact Ring.DirectLimit.comp_eq_comp_map _ _ _ _ _ fun i x ↦
      (congrArg _ (heR i x)).trans <| (hψ i x).symm.trans <|
        (toRing_includeLeft _ x).symm.trans (heS i _).symm
  · exact isLocalizationAtPrimeOfBaseChange_of_tensorProduct
      (fun i ↦ (maximalIdeal S).comap (β i)) f _ _ (fun _ _ ↦ rfl)
      (fun i j h x ↦ map_algebraMap _ (hβ i j h) x) _

open IsLocalRing LocalizationComap in
/-- Let `R → S` be a local homomorphism of local rings and `S` a localization of a finitely
presented `R`-algebra. There is a directed system of local homomorphisms `R_λ → S_λ` of local rings
such that:

1. its colimit is `R → S`;
2. each `R_λ` is essentially of finite type over `ℤ`;
3. each `S_λ` is essentially of finite type over `R_λ`;
4. for `λ ≤ μ`, `S_μ` is a localization of `S_λ ⊗_{R_λ} R_μ` at a prime. -/
@[sga "3 X 4.4" "Proof step b)"]
theorem _root_.IsLocalRing.exists_directedSystem_of_isLocalization
    (R S : Type u) [CommRing R] [CommRing S] [IsLocalRing R] [IsLocalRing S]
    [Algebra R S] (φ : R →+* S) (hφ : IsLocalHom φ)
    (T : Type u) [CommRing T] [Algebra R T] [Algebra T S] [IsScalarTower R T S]
    (hTfp : Algebra.FinitePresentation R T)
    (M : Submonoid T) (hM : IsLocalization M S)
    (hφalg : φ = algebraMap R S) :
    ∃ (Λ : Type u) (_ : Preorder Λ) (_ : Nonempty Λ) (_ : IsDirected Λ (· ≤ ·))
      (Robj : Λ → Type u) (Sobj : Λ → Type u)
      (_ : ∀ i, CommRing (Robj i)) (_ : ∀ i, CommRing (Sobj i))
      (_ : ∀ i, IsLocalRing (Robj i)) (_ : ∀ i, IsLocalRing (Sobj i))
      (fR : ∀ i j, i ≤ j → Robj i →+* Robj j)
      (fS : ∀ i j, i ≤ j → Sobj i →+* Sobj j)
      (ψ : ∀ i, Robj i →+* Sobj i)
      (comm : ∀ i j (hij : i ≤ j), (ψ j).comp (fR i j hij) = (fS i j hij).comp (ψ i)),
      (DirectedSystem Robj (fun i j h ↦ (fR i j h : Robj i → Robj j))) ∧
      (DirectedSystem Sobj (fun i j h ↦ (fS i j h : Sobj i → Sobj j))) ∧
      (∀ i j (hij : i ≤ j), IsLocalHom (fR i j hij)) ∧
      (∀ i j (hij : i ≤ j), IsLocalHom (fS i j hij)) ∧
      (∀ i, IsLocalHom (ψ i)) ∧
      (∃ (eR : Ring.DirectLimit Robj (fun i j h ↦ (fR i j h : Robj i → Robj j)) ≃+* R)
         (eS : Ring.DirectLimit Sobj (fun i j h ↦ (fS i j h : Sobj i → Sobj j)) ≃+* S),
         φ.comp eR.toRingHom = eS.toRingHom.comp (Ring.DirectLimit.map ψ comm)) ∧
      (∀ i, Algebra.EssFiniteType ℤ (Robj i)) ∧
      (∀ i, (ψ i).EssFiniteType) ∧
      (∀ i j (hij : i ≤ j),
        IsLocalizationAtPrimeOfBaseChange fR fS ψ comm i j hij) := by
  classical
  subst hφalg
  obtain ⟨R₀, P, -, _, _, _, _, _, -, -, -, -, hR₀, _, -, _, -⟩ :=
    Algebra.exists_subring_finiteType_int_isPushout_isBaseChange (R := R) (S := T) T
  obtain ⟨Λ, _, _, _, G, _, _, _, f, g, hdir, hf, hg, hgf, hsurj, hinj, hess⟩ :=
    exists_directedSystem_algebra R₀ R
  let e := Algebra.IsPushout.equiv R₀ R P T
  obtain ⟨eR, heR⟩ := Ring.DirectLimit.exists_ringEquiv_of_surjective
    (fun i j h ↦ (f i j h).toRingHom) (fun i ↦ (g i).toRingHom) hgf hsurj
    fun i x hx ↦ ⟨i, le_rfl, (congrArg _ (hinj i (hx.trans (map_zero (g i)).symm))).trans
      (map_zero _)⟩
  obtain ⟨β, hβe⟩ : ∃ β : ∀ s, G s ⊗[R₀] P →ₐ[R₀] S, ∀ s x,
      algebraMap T S (e (Algebra.TensorProduct.map (g s) (.id R₀ P) x)) = β s x :=
    ⟨fun s ↦ (IsScalarTower.toAlgHom R₀ T S).comp ((e.toAlgHom.restrictScalars R₀).comp
      (Algebra.TensorProduct.map (g s) (.id R₀ P))), fun _ _ ↦ rfl⟩
  have hβ (i j : Λ) (h : i ≤ j) :
      (β j).comp (Algebra.TensorProduct.map (f i j h) (.id R₀ P)) = β i :=
    Algebra.TensorProduct.ext' fun a p ↦ by simp [← hβe, hgf]
  obtain ⟨eS, heS⟩ := exists_ringEquiv_directLimit_tensorProduct f M g hgf hsurj hinj e.toRingEquiv
    hβe hβ
  have hψ i a : β i (a ⊗ₜ 1) = algebraMap R S (g i a) := by
    simp [← hβe, e, Algebra.IsPushout.equiv_tmul, ← IsScalarTower.algebraMap_apply]
  have := DirectedSystem.tensorProduct_map P f
  exact _root_.IsLocalRing.exists_directedSystem_of_isLocalization_aux (R := R) (S := S)
      (R₀ := R₀) (P := P) (Λ := Λ) (G := G) (f := f) (g := g) (eR := eR) (β := β)
      (eS := eS) heR hβ heS hψ
