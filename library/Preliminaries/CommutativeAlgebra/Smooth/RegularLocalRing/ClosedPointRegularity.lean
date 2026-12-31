/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/Smooth/RegularLocalRing/ClosedPointRegularity.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Preliminaries.Topology.Dimension.Equidimensional
public import Preliminaries.CommutativeAlgebra.CohenMacaulay.Support
public import Mathlib.RingTheory.Finiteness.ModuleFinitePresentation
public import Mathlib.RingTheory.Henselian
public import Mathlib.RingTheory.RegularLocalRing.Polynomial
public import Mathlib.RingTheory.Smooth.Local
public import Preliminaries.CommutativeAlgebra.RegularLocalRing.Basic
public import Preliminaries.CommutativeAlgebra.Smooth.CotangentAtMaximalIdeal

/-!
# Smoothness at a closed point over an algebraically closed field

## Main results

* `Algebra.isSmoothAt_tfae_of_isAlgClosed`: let `S` be of finite type over an algebraically closed
  field `k` and `𝔪` a maximal ideal. Then `S` is smooth at `𝔪` if and only if `S_𝔪` is regular, if
  and only if `dim_{κ(𝔪)} (Ω_{S/k} ⊗ κ(𝔪)) = dim S_𝔪`.

## References

* [Stacks Project, Tag 00TS](https://stacks.math.columbia.edu/tag/00TS)
-/

@[expose] public section

universe u v w

namespace DCAG.Smooth.ClosedPointRegularity

open TensorProduct IsLocalRing

/-- For a maximal ideal `𝔪` of `S` the map `𝔪/𝔪² → 𝔪S_𝔪/(𝔪S_𝔪)²` is bijective. -/
private theorem bijective_mapCotangent {S : Type*} [CommRing S] (𝔪 : Ideal S) [𝔪.IsMaximal]
    (Sₘ : Type*) [CommRing Sₘ] [Algebra S Sₘ] [IsLocalization.AtPrime Sₘ 𝔪] [IsLocalRing Sₘ]
    (h : 𝔪 ≤ (maximalIdeal Sₘ).comap (Algebra.ofId S Sₘ)) :
    Function.Bijective (𝔪.mapCotangent (maximalIdeal Sₘ) (Algebra.ofId S Sₘ) h) := by
  have hmax : 𝔪.map (algebraMap S Sₘ) = maximalIdeal Sₘ :=
    IsLocalization.AtPrime.map_eq_maximalIdeal 𝔪 Sₘ
  constructor
  · -- `𝔪²` is primary, hence the contraction of its extension
    have hrad : (𝔪 ^ 2).radical = 𝔪 := 𝔪.radical_pow two_ne_zero |>.trans
      (Ideal.IsPrime.radical inferInstance)
    have hprim : (𝔪 ^ 2).IsPrimary := Ideal.isPrimary_of_isMaximal_radical (by rwa [hrad])
    have hcomap := IsLocalization.under_map_of_isPrimary_disjoint 𝔪.primeCompl Sₘ hprim
      (Set.disjoint_left.mpr fun s hs hs' ↦ hs (Ideal.pow_le_self two_ne_zero hs'))
    refine (injective_iff_map_eq_zero _).mpr fun z hz ↦ ?_
    obtain ⟨x, rfl⟩ := 𝔪.toCotangent_surjective z
    have hx : algebraMap S Sₘ x ∈ maximalIdeal Sₘ ^ 2 := (Ideal.toCotangent_eq_zero _ _).mp hz
    rw [← hmax, ← Ideal.map_pow] at hx
    exact (𝔪.toCotangent_eq_zero x).mpr (hcomap.le hx)
  · intro w
    obtain ⟨⟨y, hy⟩, rfl⟩ := (maximalIdeal Sₘ).toCotangent_surjective w
    obtain ⟨⟨⟨a, ha⟩, ⟨s, hs⟩⟩, key⟩ :=
      (IsLocalization.mem_map_algebraMap_iff 𝔪.primeCompl Sₘ).mp (hmax.ge hy)
    obtain ⟨t, i, hi, hti⟩ := Ideal.IsMaximal.exists_inv (inferInstance : 𝔪.IsMaximal) hs
    refine ⟨𝔪.toCotangent ⟨t * a, 𝔪.mul_mem_left _ ha⟩, ?_⟩
    rw [Ideal.mapCotangent_toCotangent, Ideal.toCotangent_eq, pow_two]
    have hti' : algebraMap S Sₘ t * algebraMap S Sₘ s + algebraMap S Sₘ i = 1 := by
      rw [← map_mul, ← map_add, hti, map_one]
    have hcalc : Algebra.ofId S Sₘ (t * a) - y = -(y * algebraMap S Sₘ i) := by
      rw [Algebra.ofId_apply, map_mul]
      linear_combination -algebraMap S Sₘ t * key + y * hti'
    exact hcalc ▸ neg_mem (Ideal.mul_mem_mul hy (h hi))

/-- For a maximal ideal `𝔪` of `S` the spaces `𝔪/𝔪²` and `𝔪S_𝔪/(𝔪S_𝔪)²` have the same dimension. -/
private theorem finrank_cotangent_eq_finrank_cotangentSpace {S : Type*} [CommRing S]
    (𝔪 : Ideal S) [𝔪.IsMaximal] (Sₘ : Type*) [CommRing Sₘ] [Algebra S Sₘ]
    [IsLocalization.AtPrime Sₘ 𝔪] [IsLocalRing Sₘ] :
    Module.finrank (S ⧸ 𝔪) 𝔪.Cotangent = Module.finrank (ResidueField Sₘ) (CotangentSpace Sₘ) := by
  let e := LinearEquiv.ofBijective _ (bijective_mapCotangent 𝔪 Sₘ
    (Ideal.map_le_iff_le_comap.mp (IsLocalization.AtPrime.map_eq_maximalIdeal 𝔪 Sₘ).le))
  have h := lift_rank_eq_of_equiv_equiv (IsLocalization.AtPrime.equivQuotMaximalIdeal 𝔪 Sₘ)
    e.toAddEquiv (IsLocalization.AtPrime.equivQuotMaximalIdeal 𝔪 Sₘ).bijective fun c m ↦ by
      obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective c
      exact (map_smul e x m).trans ((algebraMap_smul Sₘ x (e m)).symm.trans
        (algebraMap_smul (ResidueField Sₘ) (algebraMap S Sₘ x) (e m)).symm)
  exact (Cardinal.toNat_lift _).symm.trans
    ((congrArg Cardinal.toNat h).trans (Cardinal.toNat_lift _))

/-- A linear map `f : V → W` of finite-dimensional vector spaces is injective if and only if
`dim V + dim (W / range f) = dim W`. -/
private theorem injective_iff_finrank_add_finrank_quotient_range {κ V W : Type*} [Field κ]
    [AddCommGroup V] [Module κ V] [AddCommGroup W] [Module κ W]
    [FiniteDimensional κ V] [FiniteDimensional κ W] (f : V →ₗ[κ] W) :
    Function.Injective f ↔
      Module.finrank κ V + Module.finrank κ (W ⧸ LinearMap.range f) = Module.finrank κ W := by
  have h1 : Module.finrank κ (W ⧸ LinearMap.range f) + Module.finrank κ (LinearMap.range f)
      = Module.finrank κ W := Submodule.finrank_quotient_add_finrank _
  have h2 : Module.finrank κ (LinearMap.range f) + Module.finrank κ (LinearMap.ker f)
      = Module.finrank κ V := LinearMap.finrank_range_add_finrank_ker f
  rw [← LinearMap.ker_eq_bot, ← Submodule.finrank_eq_zero (R := κ) (M := V)]
  lia

/-- For a module `M` over `A` the dimension of `K ⊗_A M` does not change under an extension of the
field `K`. -/
private theorem finrank_baseChange_eq_of_field {A : Type*} [CommRing A] (K K' : Type*) [Field K]
    [Field K'] [Algebra A K] [Algebra A K'] [Algebra K K'] [IsScalarTower A K K'] (M : Type*)
    [AddCommGroup M] [Module A M] :
    Module.finrank K' (K' ⊗[A] M) = Module.finrank K (K ⊗[A] M) := by
  rw [← (AlgebraTensorModule.cancelBaseChange A K K' K' M).finrank_eq, Module.finrank_baseChange]

/-- Let `S` be of finite type over an algebraically closed field `k` and let `𝔪` be a maximal ideal.
Then `Ω_{S_𝔪/k} ⊗ κ(𝔪)` has the dimension of `𝔪S_𝔪/(𝔪S_𝔪)²`. -/
private theorem finrank_kaehler_baseChange_residueField
    (k S : Type*) [Field k] [IsAlgClosed k] [CommRing S] [Algebra k S] [Algebra.FiniteType k S]
    (𝔪 : Ideal S) [𝔪.IsMaximal] (Sₘ : Type*) [CommRing Sₘ] [Algebra S Sₘ] [Algebra k Sₘ]
    [IsScalarTower k S Sₘ] [IsLocalization.AtPrime Sₘ 𝔪] [IsLocalRing Sₘ] :
    Module.finrank (ResidueField Sₘ) (ResidueField Sₘ ⊗[Sₘ] Ω[Sₘ⁄k])
      = Module.finrank (ResidueField Sₘ) (CotangentSpace Sₘ) := by
  have hbc : IsBaseChange Sₘ (KaehlerDifferential.map k k S Sₘ) :=
    IsLocalizedModule.isBaseChange 𝔪.primeCompl Sₘ _
  let e : ResidueField Sₘ ⊗[Sₘ] Ω[Sₘ⁄k] ≃ₗ[ResidueField Sₘ] ResidueField Sₘ ⊗[S] Ω[S⁄k] :=
    (AlgebraTensorModule.congr (.refl _ _) hbc.equiv.symm).trans
      (AlgebraTensorModule.cancelBaseChange S Sₘ (ResidueField Sₘ) (ResidueField Sₘ) Ω[S⁄k])
  let : Field (S ⧸ 𝔪) := Ideal.Quotient.field 𝔪
  let : Algebra (S ⧸ 𝔪) (ResidueField Sₘ) :=
    (IsLocalization.AtPrime.equivQuotMaximalIdeal 𝔪 Sₘ).toRingEquiv.toRingHom.toAlgebra
  have : IsScalarTower S (S ⧸ 𝔪) (ResidueField Sₘ) := .of_algebraMap_eq fun _ ↦ rfl
  rw [e.finrank_eq, finrank_baseChange_eq_of_field (S ⧸ 𝔪),
    finrank_kaehler_baseChange_eq_finrank_cotangent k S 𝔪]
  exact finrank_cotangent_eq_finrank_cotangentSpace 𝔪 Sₘ

/-- For a finitely generated ideal `I` of a local ring `A` and a local quotient `B` of `A`, the
fibre `κ(B) ⊗_A I` has dimension the minimal number of generators of `I`. -/
private theorem finrank_baseChange_eq_spanFinrank {A B : Type*} [CommRing A] [CommRing B]
    [IsLocalRing A] [IsLocalRing B] [Algebra A B] (hsurj : Function.Surjective (algebraMap A B))
    (I : Ideal A) (hI : I.FG) :
    Module.finrank (ResidueField B) (ResidueField B ⊗[A] I) = I.spanFinrank := by
  have : IsLocalHom (algebraMap A B) := .of_surjective _ hsurj
  rw [finrank_baseChange_eq_of_field (ResidueField A),
    ← TensorProduct.spanFinrank_top_eq_of_residueField I hI]
  exact Module.finrank_eq_spanFinrank_of_free (R := ResidueField A) (M := ResidueField A ⊗[A] I)

/-- Let `A → B` be a surjection onto a local ring with kernel `I`. The cokernel of
`κ(B) ⊗ I → κ(B) ⊗ Ω_{A/k}` has the dimension of `κ(B) ⊗ Ω_{B/k}`. -/
private theorem finrank_quotient_range_cotangentComplexBaseChange
    (k A B : Type*) [Field k] [CommRing A] [CommRing B] [Algebra k A] [Algebra k B]
    [Algebra A B] [IsScalarTower k A B] [IsLocalRing B]
    (hsurj : Function.Surjective (algebraMap A B)) :
    Module.finrank (ResidueField B)
        ((ResidueField B ⊗[A] Ω[A⁄k]) ⧸ LinearMap.range
          (KaehlerDifferential.cotangentComplexBaseChange k B A (ResidueField B)))
      = Module.finrank (ResidueField B) (ResidueField B ⊗[B] Ω[B⁄k]) := by
  let P : Algebra.Extension k B :=
    { Ring := A, σ := Function.surjInv hsurj, algebraMap_σ := Function.surjInv_eq hsurj }
  let Φ : ResidueField B ⊗[B] P.CotangentSpace ≃ₗ[ResidueField B] ResidueField B ⊗[A] Ω[A⁄k] :=
    AlgebraTensorModule.cancelBaseChange A B (ResidueField B) (ResidueField B) Ω[A⁄k]
  let F := P.cotangentComplex.baseChange (ResidueField B)
  let G := P.toKaehler.baseChange (ResidueField B)
  have hG : Function.Surjective G :=
    LinearMap.lTensor_surjective _ Algebra.Extension.toKaehler_surjective
  have hexact : Function.Exact F G := lTensor_exact _
    Algebra.Extension.exact_cotangentComplex_toKaehler Algebra.Extension.toKaehler_surjective
  have hrange : (LinearMap.range F).map Φ.toLinearMap = LinearMap.range
      (KaehlerDifferential.cotangentComplexBaseChange k B A (ResidueField B)) := by
    rw [Algebra.Extension.cotangentComplexBaseChange_eq_lTensor_cotangentComplex P
      (ResidueField B), LinearMap.range_comp, LinearMap.range_comp, LinearEquiv.range,
      Submodule.map_top]
  rw [← (Submodule.Quotient.equiv _ _ Φ hrange).finrank_eq, ← hexact.linearMap_ker_eq]
  exact (LinearMap.quotKerEquivOfSurjective G hG).finrank_eq

/-- Let `A` be a Noetherian local `k`-algebra, formally smooth with finite free differentials, and
let `B = A/I`. Then `B` is formally smooth over `k` if and only if the least number of generators of
`I` and `dim (κ(B) ⊗ Ω_{B/k})` add up to the rank of `Ω_{A/k}`. See also [EGA, 0 22.6.4],
[SGA, 1 II 4.10]. -/
private theorem formallySmooth_iff_spanFinrank_add_finrank_kaehler
    (k A B : Type*) [Field k] [CommRing A] [CommRing B] [Algebra k A] [Algebra k B]
    [Algebra A B] [IsScalarTower k A B] [IsLocalRing A] [IsLocalRing B] [IsNoetherianRing A]
    [Algebra.FormallySmooth k A] [Module.Free A Ω[A⁄k]] [Module.Finite A Ω[A⁄k]]
    (hsurj : Function.Surjective (algebraMap A B)) :
    Algebra.FormallySmooth k B ↔
      (RingHom.ker (algebraMap A B)).spanFinrank
        + Module.finrank (ResidueField B) (ResidueField B ⊗[B] Ω[B⁄k])
        = Module.finrank A Ω[A⁄k] := by
  have hFG : (RingHom.ker (algebraMap A B)).FG := IsNoetherian.noetherian _
  rw [Algebra.FormallySmooth.iff_injective_cotangentComplexBaseChange_residueField A hsurj hFG,
    injective_iff_finrank_add_finrank_quotient_range,
    finrank_quotient_range_cotangentComplexBaseChange k A B hsurj,
    finrank_baseChange_eq_spanFinrank hsurj _ hFG,
    Module.finrank_baseChange (S := A)]

/-- The Krull dimension of a Noetherian local ring is at most the dimension of its cotangent
space. -/
private theorem ringKrullDim_le_finrank_cotangentSpace (R : Type*) [CommRing R] [IsLocalRing R]
    [IsNoetherianRing R] :
    ringKrullDim R ≤ (Module.finrank (ResidueField R) (CotangentSpace R) : WithBot ℕ∞) := by
  rw [← spanFinrank_maximalIdeal_eq_finrank_cotangentSpace]
  exact ringKrullDim_le_spanFinrank_maximalIdeal R

/-- For a surjection `A → B` of Noetherian local rings with kernel `I`, `dim A` is at most `dim B`
plus the least number of generators of `I`. -/
private theorem ringKrullDim_le_ringKrullDim_add_spanFinrank_ker {A B : Type*} [CommRing A]
    [CommRing B] [IsLocalRing A] [IsNoetherianRing A] [Nontrivial B] {f : A →+* B}
    (hf : Function.Surjective f) :
    ringKrullDim A ≤ ringKrullDim B + ((RingHom.ker f).spanFinrank : WithBot ℕ∞) := by
  rw [← ringKrullDim_eq_of_ringEquiv (RingHom.quotientKerEquivOfSurjective hf)]
  refine ringKrullDim_le_ringKrullDim_quotient_add_spanFinrank _ ?_
  rw [IsLocalRing.ringJacobson_eq_maximalIdeal A]
  exact IsLocalRing.le_maximalIdeal (RingHom.ker_ne_top f)

/-- Let `A` be a regular local `k`-algebra, formally smooth with `Ω_{A/k}` free of rank `dim A`, and
let `B` be a quotient of `A` with `dim (κ(B) ⊗ Ω_{B/k}) = dim 𝔪_B/𝔪_B²`. Then `B` is formally smooth
over `k` if and only if it is regular. -/
private theorem formallySmooth_iff_isRegularLocalRing
    (k A B : Type*) [Field k] [CommRing A] [CommRing B] [Algebra k A] [Algebra k B]
    [Algebra A B] [IsScalarTower k A B] [IsRegularLocalRing A] [IsLocalRing B]
    [IsNoetherianRing B] [Algebra.FormallySmooth k A] [Module.Free A Ω[A⁄k]]
    [Module.Finite A Ω[A⁄k]] (hsurj : Function.Surjective (algebraMap A B))
    (hn : (Module.finrank A Ω[A⁄k] : WithBot ℕ∞) = ringKrullDim A)
    (hcot : Module.finrank (ResidueField B) (ResidueField B ⊗[B] Ω[B⁄k])
      = Module.finrank (ResidueField B) (CotangentSpace B)) :
    Algebra.FormallySmooth k B ↔ IsRegularLocalRing B := by
  have : IsNoetherianRing A := IsRegularLocalRing.toIsNoetherian
  obtain ⟨d, hd⟩ := DCAG.RegularLocalRing.KernelRegularity.exists_natCast_eq_ringKrullDim B
  rw [formallySmooth_iff_spanFinrank_add_finrank_kaehler k A B hsurj, hcot,
    IsRegularLocalRing.iff_finrank_cotangentSpace]
  have hB := ringKrullDim_le_finrank_cotangentSpace B
  have hA := ringKrullDim_le_ringKrullDim_add_spanFinrank_ker hsurj
  rw [hd] at hB ⊢
  rw [← hn, hd] at hA
  norm_cast at hA hB ⊢
  refine ⟨fun h ↦ by lia, fun h ↦ ?_⟩
  -- if `B` is regular, then `I` is generated by `dim A - dim B` elements
  have : IsRegularLocalRing B := (IsRegularLocalRing.iff_finrank_cotangentSpace B).mpr
    (by rw [h, hd])
  have h4 : ringKrullDim B + ((RingHom.ker (RingHom.id B)).spanFinrank : WithBot ℕ∞)
      = ringKrullDim B := by
    rw [(RingHom.injective_iff_ker_eq_bot _).mp Function.injective_id, Submodule.spanFinrank_bot,
      Nat.cast_zero, add_zero]
  have h2 := ((IsRegularLocalRing.exists_isRegular_ker_tfae (f := algebraMap A B)
    (g := RingHom.id B) hsurj Function.surjective_id).out 4 2).mp h4
  rw [RingHom.id_comp, ← hn, hd] at h2
  norm_cast at h2
  lia

/-- Let `T` be of finite type over an algebraically closed field `k` and let `𝔮` be a maximal ideal
such that `T_𝔮` is regular and `Ω_{T_𝔮/k}` is free. Then its rank is `dim T_𝔮`. -/
private theorem finrank_kaehler_eq_ringKrullDim (k T : Type*) [Field k] [IsAlgClosed k] [CommRing T]
    [Algebra k T] [Algebra.FiniteType k T] (𝔮 : Ideal T) [𝔮.IsMaximal]
    [IsRegularLocalRing (Localization.AtPrime 𝔮)]
    [Module.Free (Localization.AtPrime 𝔮) Ω[Localization.AtPrime 𝔮⁄k]] :
    (Module.finrank (Localization.AtPrime 𝔮) Ω[Localization.AtPrime 𝔮⁄k] : WithBot ℕ∞) =
      ringKrullDim (Localization.AtPrime 𝔮) := by
  rw [← Module.finrank_baseChange (R := ResidueField (Localization.AtPrime 𝔮)),
    finrank_kaehler_baseChange_residueField k T 𝔮 (Localization.AtPrime 𝔮)]
  exact (IsRegularLocalRing.iff_finrank_cotangentSpace _).mp inferInstance

/-- Let `S` be of finite type over an algebraically closed field `k` and let `𝔪` be a maximal ideal.
Then `S_𝔪` is formally smooth over `k` if and only if it is regular. See also [EGA, 0 19.6.4],
[SGA, 1 II 5.9]. -/
private theorem formallySmooth_iff_isRegularLocalRing_localizationAtPrime
    (k S : Type*) [Field k] [IsAlgClosed k] [CommRing S] [Algebra k S] [Algebra.FiniteType k S]
    (𝔪 : Ideal S) [𝔪.IsMaximal] :
    Algebra.FormallySmooth k (Localization.AtPrime 𝔪)
      ↔ IsRegularLocalRing (Localization.AtPrime 𝔪) := by
  obtain ⟨m, π, hπ⟩ := Algebra.FiniteType.iff_quotient_mvPolynomial''.mp
    (inferInstance : Algebra.FiniteType k S)
  let 𝔮 := 𝔪.comap (π : MvPolynomial (Fin m) k →+* S)
  have : 𝔮.IsMaximal := Ideal.comap_isMaximal_of_surjective _ hπ
  let := (Localization.localAlgHom (R := k) 𝔮 𝔪 π rfl).toRingHom.toAlgebra
  have : IsScalarTower k (Localization.AtPrime 𝔮) (Localization.AtPrime 𝔪) :=
    .of_algebraMap_eq' (Localization.localAlgHom (R := k) 𝔮 𝔪 π rfl).comp_algebraMap.symm
  have hsurj : Function.Surjective (algebraMap (Localization.AtPrime 𝔮) (Localization.AtPrime 𝔪)) :=
    (RingHom.surjectiveOnStalks_of_surjective
      (f := (π : MvPolynomial (Fin m) k →+* S)) hπ).localRingHom_surjective 𝔮 𝔪 rfl
  have hbc : IsBaseChange (Localization.AtPrime 𝔮)
      (KaehlerDifferential.map k k (MvPolynomial (Fin m) k) (Localization.AtPrime 𝔮)) :=
    IsLocalizedModule.isBaseChange 𝔮.primeCompl _ _
  have : Module.Free (Localization.AtPrime 𝔮) Ω[Localization.AtPrime 𝔮⁄k] := .of_equiv hbc.equiv
  have : Module.Finite (Localization.AtPrime 𝔮) Ω[Localization.AtPrime 𝔮⁄k] := .equiv hbc.equiv
  have : IsNoetherianRing S := Algebra.FiniteType.isNoetherianRing k S
  exact formallySmooth_iff_isRegularLocalRing k (Localization.AtPrime 𝔮) (Localization.AtPrime 𝔪)
    hsurj (finrank_kaehler_eq_ringKrullDim k _ 𝔮)
    (finrank_kaehler_baseChange_residueField k S 𝔪 (Localization.AtPrime 𝔪))

open TensorProduct in
/-- Let `S` be of finite type over an algebraically closed field `k` and let `𝔪` be a maximal ideal.
The following are equivalent:

1. `S_𝔪` is regular;
2. `dim_{κ(𝔪)} (Ω_{S/k} ⊗ κ(𝔪)) ≤ dim S_𝔪`;
3. `dim_{κ(𝔪)} (Ω_{S/k} ⊗ κ(𝔪)) = dim S_𝔪`;
4. `S_g` is smooth over `k` for some `g ∉ 𝔪`;
5. `S` is smooth over `k` at `𝔪`. See also [EGA, 0 22.6.7], [EGA, IV 17.15.9], [SGA, 1 II 5.3],
[SGA, 1 II 5.5], [SGA, 1 II 5.9], [EGA, IV 17.15.5]. -/
@[stacks 00TS]
theorem _root_.Algebra.isSmoothAt_tfae_of_isAlgClosed {k S : Type*} [Field k] [IsAlgClosed k]
    [CommRing S] [Algebra k S] [Algebra.FiniteType k S] (𝔪 : Ideal S) [𝔪.IsMaximal]
    (Sₘ : Type*) [CommRing Sₘ] [Algebra S Sₘ] [IsLocalization.AtPrime Sₘ 𝔪] :
    List.TFAE
      [IsRegularLocalRing Sₘ,
       (Module.finrank (S ⧸ 𝔪) ((S ⧸ 𝔪) ⊗[S] Ω[S⁄k]) : WithBot ℕ∞) ≤ ringKrullDim Sₘ,
       (Module.finrank (S ⧸ 𝔪) ((S ⧸ 𝔪) ⊗[S] Ω[S⁄k]) : WithBot ℕ∞) = ringKrullDim Sₘ,
       ∃ g ∉ 𝔪, Algebra.Smooth k (Localization.Away g),
       Algebra.IsSmoothAt k 𝔪] := by
  have hfp : Algebra.FinitePresentation k S := Algebra.FinitePresentation.of_finiteType.mp ‹_›
  have hnoeth : IsNoetherianRing S := Algebra.FiniteType.isNoetherianRing k S
  have hloc : IsLocalRing Sₘ := IsLocalization.AtPrime.isLocalRing Sₘ 𝔪
  have hnm : IsNoetherianRing Sₘ := IsLocalization.isNoetherianRing 𝔪.primeCompl Sₘ hnoeth
  have e : Sₘ ≃ₐ[S] Localization.AtPrime 𝔪 :=
    IsLocalization.algEquiv 𝔪.primeCompl Sₘ (Localization.AtPrime 𝔪)
  have key : Module.finrank (S ⧸ 𝔪) ((S ⧸ 𝔪) ⊗[S] Ω[S⁄k])
      = Module.finrank (ResidueField Sₘ) (CotangentSpace Sₘ) := by
    rw [finrank_kaehler_baseChange_eq_finrank_cotangent k S 𝔪]
    exact finrank_cotangent_eq_finrank_cotangentSpace 𝔪 Sₘ
  tfae_have 1 ↔ 3 := by
    rw [IsRegularLocalRing.iff_finrank_cotangentSpace, key]
  tfae_have 3 → 2 := fun h ↦ le_of_eq h
  tfae_have 2 → 3 := fun h ↦
    le_antisymm h (key ▸ ringKrullDim_le_finrank_cotangentSpace Sₘ)
  tfae_have 1 ↔ 5 := by
    rw [show IsRegularLocalRing Sₘ ↔ IsRegularLocalRing (Localization.AtPrime 𝔪) from
      ⟨fun _ ↦ IsRegularLocalRing.of_ringEquiv (R := Sₘ) e.toRingEquiv,
        fun _ ↦ IsRegularLocalRing.of_ringEquiv e.symm.toRingEquiv⟩]
    exact (formallySmooth_iff_isRegularLocalRing_localizationAtPrime k S 𝔪).symm
  tfae_have 5 → 4 := fun h ↦ Algebra.IsSmoothAt.exists_notMem_smooth k 𝔪
  tfae_have 4 → 5 := fun ⟨g, hg, hs⟩ ↦
    Algebra.basicOpen_subset_smoothLocus_iff_smooth.mpr hs
      (show (⟨𝔪, inferInstance⟩ : PrimeSpectrum S) ∈ PrimeSpectrum.basicOpen g by simpa using hg)
  tfae_finish

end DCAG.Smooth.ClosedPointRegularity
