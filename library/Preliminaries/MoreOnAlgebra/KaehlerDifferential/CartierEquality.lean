/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/FieldTheory/KaehlerDifferential/CartierEquality.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import Preliminaries.Topology.Sober.Defs
public import Preliminaries.Topology.Dimension.SpecializingSurjection
public import Preliminaries.CommutativeAlgebra.Catenary.Basic
public import Mathlib.Algebra.Module.LinearMap.Index
public import Mathlib.FieldTheory.FinTrdeg
public import Mathlib.RingTheory.Extension.Cotangent.Basic
public import Mathlib.RingTheory.Flat.Equalizer
public import Mathlib.RingTheory.RegularLocalRing.Polynomial
public import Preliminaries.CommutativeAlgebra.CompleteIntersection.RelativeConormal
public import Preliminaries.CommutativeAlgebra.FormallySmooth.Field
public import Preliminaries.CommutativeAlgebra.Kaehler.JacobiZariski
public import Preliminaries.CommutativeAlgebra.KrullDimension.FiniteTypeOverField
public import Preliminaries.Tags.StacksAttribute

/-!
# Cartier's equality for field extensions

Let `K/k` be a finitely generated extension of fields.  The Kähler differentials and the first
homology of the naive cotangent complex of `K` over `k` are finite-dimensional, and the difference
of their dimensions is the transcendence degree of `K/k`.  For a commutative square of fields the
kernels and cokernels of the maps between these spaces satisfy a similar equality.  It follows from
the Jacobi--Zariski sequences of the two towers in the square, which are exact on the left as well.

## Main results

* `trdeg_eq_finrank_kaehlerDifferential_sub_finrank_h1Cotangent`: Cartier's equality.
* `jacobiZariski_exact_of_fieldExtensions`: the six-term exact Jacobi--Zariski sequence of a tower
  of fields.
* `finrank_ker_sub_finrank_coker_kaehlerDifferential_map_sub_h1Cotangent_map`: the equality for a
  commutative square of fields.

## Implementation notes

A finitely generated extension of fields is one with `Algebra.EssFiniteType`
(`IntermediateField.fg_top_iff`).  Its transcendence degree is finite and written as
`Cardinal.toNat (Algebra.trdeg k K)`.  Differences of dimensions are taken in the integers.

## References

* [Stacks Project, Tag 07E1](https://stacks.math.columbia.edu/tag/07E1)
* [Stacks Project, Tag 07E2](https://stacks.math.columbia.edu/tag/07E2)
* [Stacks Project, Tag 07E3](https://stacks.math.columbia.edu/tag/07E3)
* [Matsumura, *Commutative Algebra*, Section 39][MatCA]
-/

@[expose] public section

/-! ### Cartier's equality -/

section Cartier

open TensorProduct

universe u v

/-- The first cotangent homology of an algebra of finite type over a Noetherian ring is finite. -/
private lemma finite_h1_of_finiteType
    (k : Type u) (A : Type v) [CommRing k] [IsNoetherianRing k] [CommRing A] [Algebra k A]
    [Algebra.FiniteType k A] : Module.Finite A (Algebra.H1Cotangent k A) := by
  let : Algebra.FinitePresentation k A :=
    (Algebra.FinitePresentation.of_finiteType (R := k) (A := A)).mp inferInstance
  let : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing k A
  let P := Algebra.Presentation.ofFinitePresentation k A
  let : Module.Finite A P.toExtension.Cotangent :=
    Algebra.Extension.Cotangent.finite P.fg_ker
  have : Module.Finite A P.toExtension.H1Cotangent := by
    change Module.Finite A (LinearMap.ker P.toExtension.cotangentComplex)
    infer_instance
  exact Module.Finite.of_surjective P.equivH1Cotangent.toLinearMap
    P.equivH1Cotangent.surjective

/-- The first cotangent homology of a finitely generated extension of fields is finite. -/
@[ega "0 21.7.1" "finite rank of Υ_{L/K}"]
private lemma finite_h1_of_essFiniteType
    (k : Type u) (K : Type v) [Field k] [Field K] [Algebra k K]
    [Algebra.EssFiniteType k K] : FiniteDimensional K (Algebra.H1Cotangent k K) := by
  let A := Algebra.EssFiniteType.subalgebra k K
  let M := Algebra.EssFiniteType.submonoid k K
  let : IsLocalization M K := Algebra.EssFiniteType.isLocalization k K
  let : Module.Finite A (Algebra.H1Cotangent k A) := finite_h1_of_finiteType k A
  have : Module.Finite K (K ⊗[A] (Algebra.H1Cotangent k A)) := inferInstance
  exact Module.Finite.of_surjective
    (Algebra.tensorH1CotangentOfIsLocalization k K M).toLinearMap
    (Algebra.tensorH1CotangentOfIsLocalization k K M).surjective

/-- The Euler characteristic of an exact sequence `0 → ker f → C → V → W → 0`. -/
private lemma finrank_sub_finrank_ker_of_exact {F C V W : Type*} [Field F]
    [AddCommGroup C] [Module F C] [AddCommGroup V] [Module F V] [AddCommGroup W] [Module F W]
    [FiniteDimensional F C] [FiniteDimensional F V] (f : C →ₗ[F] V) (g : V →ₗ[F] W)
    (hex : Function.Exact f g) (hsurj : Function.Surjective g) :
    (Module.finrank F W : ℤ) - Module.finrank F (LinearMap.ker f) =
      Module.finrank F V - Module.finrank F C := by
  have h₁ := f.finrank_range_add_finrank_ker
  have h₂ := g.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, hex.linearMap_ker_eq] at h₂
  lia

/-- For a localization `K` of a relative global complete intersection `A` with `n` variables and `c`
equations, the difference of the two dimensions is `n - c`. -/
private lemma finrank_sub_finrank_h1Cotangent_of_presentation (k : Type u) (K : Type v) (A : Type*)
    [Field k] [Field K] [CommRing A] [Algebra k A] [Algebra A K] [Algebra k K]
    [IsScalarTower k A K] (M : Submonoid A) [IsLocalization M K]
    {n c : ℕ} (P : Algebra.Presentation k A (Fin n) (Fin c))
    [P.IsRelativeGlobalCompleteIntersection] :
    (Module.finrank K Ω[K⁄k] : ℤ) - Module.finrank K (Algebra.H1Cotangent k K) = n - c := by
  let : Algebra.FormallyEtale A K := .of_isLocalization M
  let : Module.Flat A K := IsLocalization.flat K M
  let f := P.toExtension.cotangentComplex
  let g := P.toExtension.toKaehler
  obtain ⟨b, _⟩ := P.exists_basis_cotangent_relation
  have : Module.Finite A P.toExtension.Cotangent := .of_basis b
  have : Module.Finite A P.toExtension.CotangentSpace := .of_basis P.cotangentSpaceBasis
  have hEuler := finrank_sub_finrank_ker_of_exact (f.baseChange K) (g.baseChange K)
    (by simpa [LinearMap.baseChange_eq_lTensor] using
      Module.Flat.lTensor_exact K P.toExtension.exact_cotangentComplex_toKaehler)
    (g.baseChange_surjective K P.toExtension.toKaehler_surjective)
  have hker : Module.finrank K (LinearMap.ker (f.baseChange K)) =
      Module.finrank K (Algebra.H1Cotangent k K) :=
    ((LinearMap.tensorKerEquiv K K f).symm.trans ((P.equivH1Cotangent.baseChange A K).trans
      (Algebra.tensorH1CotangentOfIsLocalization k K M))).finrank_eq
  rwa [hker, (KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale k A K).finrank_eq,
    Module.finrank_eq_card_basis (P.cotangentSpaceBasis.baseChange K),
    Module.finrank_eq_card_basis (b.baseChange K), Fintype.card_fin, Fintype.card_fin] at hEuler

/-- A domain of finite type over a field is a global complete intersection after inverting one
nonzero element. -/
private lemma exists_globalCompleteIntersection_away
    (k A : Type*) [Field k] [CommRing A] [IsDomain A] [Algebra k A]
    [Algebra.FiniteType k A] :
    ∃ g : A, g ≠ 0 ∧ IsGlobalCompleteIntersection k (Localization.Away g) := by
  classical
  have : Algebra.FinitePresentation k A :=
    (Algebra.FinitePresentation.of_finiteType (R := k) (A := A)).mp inferInstance
  let P := (Algebra.Presentation.ofFinitePresentation k A).toGenerators
  let p : Ideal P.Ring := (⊥ : Ideal A).comap (algebraMap P.Ring A)
  have : p.IsPrime := Ideal.comap_isPrime _ _
  let R := Localization.AtPrime p
  have : IsRegularLocalRing R := inferInstance
  let c := (IsLocalRing.maximalIdeal R).spanFinrank
  have hc : p.height = c := by
    have h := IsRegularLocalRing.spanFinrank_maximalIdeal (R := R)
    rw [IsLocalization.AtPrime.ringKrullDim_eq_height p R] at h
    exact_mod_cast h.symm
  obtain ⟨g, hg, hG⟩ :=
    P.exists_isGlobalCompleteIntersection_away_of_spanFinrank_ker_map_le k A ⊥ c
      (by simpa using hc) R (by
        change (p.map (algebraMap P.Ring R)).spanFinrank ≤ c
        rw [IsLocalization.AtPrime.map_eq_maximalIdeal p R])
  exact ⟨g, hg, hG⟩

/-- A nonzero global complete intersection over a field has a presentation as a relative one, whose
numbers of variables and equations give the dimension. -/
private lemma exists_relativePresentation_of_isGlobalCompleteIntersection
    (k A : Type*) [Field k] [CommRing A] [Nontrivial A] [Algebra k A]
    (h : IsGlobalCompleteIntersection k A) :
    ∃ (n c : ℕ) (P : Algebra.Presentation k A (Fin n) (Fin c)),
      P.IsRelativeGlobalCompleteIntersection ∧
      ringKrullDim A + (c : WithBot ℕ∞) = n := by
  classical
  obtain h | ⟨n, c, f, e, hcn, hdim⟩ := h
  · exact False.elim (not_subsingleton A h)
  let P := (Algebra.Presentation.naive (v := f)).ofAlgEquiv e.symm
  have hd : ringKrullDim A + (c : WithBot ℕ∞) = n := by
    rw [hdim, ← Nat.cast_add, Nat.sub_add_cancel hcn]
  refine ⟨n, c, P, ⟨fun p _ _ ↦ ?_⟩, hd⟩
  let e' : p.Fiber A ≃ₐ[k] A :=
    (Algebra.TensorProduct.congr p.algEquivResidueFieldOfField.symm
      (AlgEquiv.refl (R := k) (A₁ := A))).trans (Algebra.TensorProduct.lid k A)
  simpa only [Nat.card_fin, e'.toRingEquiv.ringKrullDim] using hd

/-- A field that is a localization of `A`, with `A` inside, is the fraction field of `A`. -/
private lemma isFractionRing_of_field_localization
    (A K : Type*) [CommRing A] [Field K] [Algebra A K] [FaithfulSMul A K]
    (M : Submonoid A) [IsLocalization M K] : IsFractionRing A K := by
  apply IsFractionRing.of_field
  intro z
  obtain ⟨⟨x, y⟩, h⟩ := IsLocalization.surj M z
  exact ⟨x, y, (eq_div_iff (IsLocalization.map_units K y).ne_zero).mpr h⟩

/-- A finitely generated extension of `k` is the fraction field of a global complete intersection.
-/
private lemma exists_globalCompleteIntersection_fractionRing
    (k : Type u) (K : Type v) [Field k] [Field K] [Algebra k K] [Algebra.EssFiniteType k K] :
    ∃ (A : Type v) (_ : CommRing A) (_ : IsDomain A) (_ : Algebra k A)
      (_ : Algebra A K) (_ : IsScalarTower k A K),
      IsFractionRing A K ∧ IsGlobalCompleteIntersection k A := by
  classical
  let A := Algebra.EssFiniteType.subalgebra k K
  have : IsFractionRing A K :=
    isFractionRing_of_field_localization A K (Algebra.EssFiniteType.submonoid k K)
  obtain ⟨g, hg, hG⟩ := exists_globalCompleteIntersection_away k A
  let B := Localization.Away g
  have hgK : IsUnit (algebraMap A K g) :=
    isUnit_iff_ne_zero.mpr (map_ne_zero_iff _ (IsFractionRing.injective A K) |>.mpr hg)
  let f : B →ₐ[A] K := IsLocalization.Away.liftAlgHom g (f := Algebra.ofId A K) hgK
  let : Algebra B K := f.toRingHom.toAlgebra
  have : IsScalarTower A B K := IsScalarTower.of_algebraMap_eq' f.comp_algebraMap.symm
  have : IsScalarTower k B K := IsScalarTower.to₁₃₄ k A B K
  have : IsDomain B := IsLocalization.isDomain_of_le_nonZeroDivisors B
    (Submonoid.powers_le.mpr (mem_nonZeroDivisors_iff_ne_zero.mpr hg))
  have : IsFractionRing B K :=
    IsFractionRing.isFractionRing_of_isDomain_of_isLocalization (Submonoid.powers g) B K
  exact ⟨B, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, hG⟩

/-- Cartier's equality without the finiteness. -/
private lemma cartier_rank_identity
    (k : Type u) (K : Type v) [Field k] [Field K] [Algebra k K]
    [Algebra.EssFiniteType k K] :
    (Cardinal.toNat (Algebra.trdeg k K) : ℤ) =
      (Module.finrank K Ω[K⁄k] : ℤ) - Module.finrank K (Algebra.H1Cotangent k K) := by
  classical
  obtain ⟨A, _, _, _, _, _, hfrac, hG⟩ :=
    exists_globalCompleteIntersection_fractionRing k K
  have : IsFractionRing A K := hfrac
  have : Algebra.FiniteType k A := hG.finiteType
  obtain ⟨n, c, P, hP, hd⟩ :=
    exists_relativePresentation_of_isGlobalCompleteIntersection k A hG
  have : P.IsRelativeGlobalCompleteIntersection := hP
  have hdim := (ringKrullDim_eq_trdeg_and_ringKrullDim_localization_eq_trdeg.{u, v, v, 0}
    k A K).1
  have htr : Cardinal.toENat (Algebra.trdeg k K) =
      (Cardinal.toNat (Algebra.trdeg k K) : ℕ∞) :=
    Cardinal.toENat_eq_natCast.mpr (Cardinal.cast_toNat_of_lt_aleph0 (trdeg_lt_aleph0 k K)).symm
  rw [hdim, htr] at hd
  have h : Cardinal.toNat (Algebra.trdeg k K) + c = n := by exact_mod_cast hd
  rw [finrank_sub_finrank_h1Cotangent_of_presentation k K A (nonZeroDivisors A) P]
  lia

/-- Cartier's equality.  For a finitely generated extension of fields `K/k`, the module of Kähler
differentials and the first homology of the naive cotangent complex are finite-dimensional, and the
difference of their dimensions is the transcendence degree. -/
@[stacks 07E1, ega "0 21.7.1", ega "0 21.7.2" "special case"]
theorem trdeg_eq_finrank_kaehlerDifferential_sub_finrank_h1Cotangent
    (k : Type u) (K : Type v) [Field k] [Field K] [Algebra k K]
    [Algebra.EssFiniteType k K] :
    FiniteDimensional K Ω[K⁄k] ∧
      FiniteDimensional K (Algebra.H1Cotangent k K) ∧
        (Cardinal.toNat (Algebra.trdeg k K) : ℤ) =
          (Module.finrank K Ω[K⁄k] : ℤ) - Module.finrank K (Algebra.H1Cotangent k K) := by
  exact ⟨inferInstance, finite_h1_of_essFiniteType k K, cartier_rank_identity k K⟩

end Cartier

/-! ### The Jacobi--Zariski sequence of a tower of fields -/

section JacobiZariski

open Algebra MvPolynomial TensorProduct

universe u₁ u₂ u₃

section Naturality

variable (R S T U : Type*) [CommRing R] [CommRing S] [CommRing T] [CommRing U]
  [Algebra R S] [Algebra R T] [Algebra S T] [IsScalarTower R S T]
  [Algebra R U] [Algebra S U] [Algebra T U]
  [IsScalarTower R S U] [IsScalarTower S T U]

omit [IsScalarTower S T U] in
/-- The canonical map between tautological polynomial presentations renames variables. -/
private lemma defaultHom_toAlgHom_self (x : MvPolynomial T S) :
    (Generators.defaultHom (Generators.self S T) (Generators.self S U)).toAlgHom x =
      rename (algebraMap T U) x := by
  apply AlgHom.congr_fun
  ext i : 1
  simp [Generators.Hom.toAlgHom_X, Generators.defaultHom, Generators.self,
    Generators.σ]

/-- The coefficient differential commutes with renaming along the algebra map. -/
private lemma δAux_rename (x : MvPolynomial T S) :
    Generators.H1Cotangent.δAux R (Generators.self S U) (rename (algebraMap T U) x) =
      AlgebraTensorModule.map (Algebra.linearMap T U) (LinearMap.id : Ω[S⁄R] →ₗ[S] Ω[S⁄R])
        (Generators.H1Cotangent.δAux R (Generators.self S T) x) := by
  induction x using MvPolynomial.induction_on with
  | C s => simp [Generators.H1Cotangent.δAux_C]
  | add x y hx hy => simp only [map_add, hx, hy]
  | mul_X x i hx =>
    simp only [map_mul, rename_X, Generators.H1Cotangent.δAux_mul,
      Generators.H1Cotangent.δAux_X, smul_zero, zero_add, hx]
    rw [← @IsScalarTower.algebraMap_smul (Generators.self S U).Ring U,
      ← @IsScalarTower.algebraMap_smul (Generators.self S T).Ring T]
    simp only [Generators.algebraMap_apply, aeval_X, Generators.self_val, id_eq]
    rw [@IsScalarTower.algebraMap_smul T U, map_smul]

/-- Naturality of the connecting map in the last algebra of a tower. -/
private lemma δ_map_baseChange (x : H1Cotangent S T) :
    H1Cotangent.δ R S U (H1Cotangent.map S S T U x) =
      AlgebraTensorModule.map (Algebra.linearMap T U) (LinearMap.id : Ω[S⁄R] →ₗ[S] Ω[S⁄R])
        (H1Cotangent.δ R S T x) := by
  obtain ⟨x, hx⟩ := x
  obtain ⟨x, rfl⟩ := Extension.Cotangent.mk_surjective x
  refine (Generators.H1Cotangent.δ_eq_δAux (Generators.self S U) (Generators.self R S)
    ⟨_, _⟩ _).trans (.trans ?_ (congrArg _
    (Generators.H1Cotangent.δ_eq_δAux (Generators.self S T) (Generators.self R S) x hx).symm))
  refine (congrArg _ (defaultHom_toAlgHom_self S T U _)).trans ?_
  exact δAux_rename R S T U x.1

/-- If the first cotangent homology of `T` over `R` vanishes and `U` is flat over `T`, then that of
`T` over `S`, extended to `U`, injects into that of `U` over `S`. -/
private theorem liftBaseChange_injective_of_subsingleton_h1Cotangent
    [Module.Flat T U] [Subsingleton (H1Cotangent R T)] :
    Function.Injective ((H1Cotangent.map S S T U).liftBaseChange U) := by
  have hδ : Function.Injective (H1Cotangent.δ R S T) := by
    rw [← LinearMap.ker_eq_bot, (H1Cotangent.exact_map_δ R S T).linearMap_ker_eq]
    exact LinearMap.range_eq_bot.mpr (Subsingleton.elim _ _)
  have hbase : Function.Injective ((H1Cotangent.δ R S T).baseChange U) :=
    Module.Flat.lTensor_preserves_injective_linearMap _ hδ
  let e := AlgebraTensorModule.cancelBaseChange S T U U Ω[S⁄R]
  have hcomm :
      H1Cotangent.δ R S U ∘ₗ (H1Cotangent.map S S T U).liftBaseChange U =
        e.toLinearMap ∘ₗ (H1Cotangent.δ R S T).baseChange U := by
    apply AlgebraTensorModule.ext
    intro u x
    simp only [LinearMap.coe_comp, Function.comp_apply, LinearMap.liftBaseChange_tmul,
      map_smul, δ_map_baseChange R S T U, LinearMap.baseChange_tmul]
    generalize H1Cotangent.δ R S T x = z
    induction z using TensorProduct.inductionOn with
    | add x y hx hy => simp only [map_add, tmul_add, smul_add, hx, hy]
    | tmul t w =>
      simp only [e, AlgebraTensorModule.map_tmul, Algebra.linearMap_apply, LinearMap.id_apply,
        LinearEquiv.coe_coe, AlgebraTensorModule.cancelBaseChange_tmul, smul_tmul',
        Algebra.smul_def, algebraMap_self, RingHom.id_apply, mul_comm]
  intro x y h
  apply hbase
  apply e.injective
  exact (LinearMap.congr_fun hcomm x).symm.trans
    ((congrArg (H1Cotangent.δ R S U) h).trans (LinearMap.congr_fun hcomm y))

end Naturality

/-- For a tower of fields the first map of the Jacobi--Zariski sequence is injective: every field is
formally smooth over its prime field. -/
private theorem liftBaseChange_injective_of_fields
    (K L M : Type*) [Field K] [Field L] [Field M]
    [Algebra K L] [Algebra L M] [Algebra K M] [IsScalarTower K L M] :
    Function.Injective ((H1Cotangent.map K K L M).liftBaseChange M) := by
  obtain ⟨p, hp⟩ := CharP.exists K
  let := hp
  have : CharP L p := charP_of_injective_algebraMap (algebraMap K L).injective p
  have : CharP M p := charP_of_injective_algebraMap (algebraMap K M).injective p
  rcases CharP.char_is_prime_or_zero K p with hp | rfl
  · let : Fact p.Prime := ⟨hp⟩
    let : Algebra (ZMod p) K := ZMod.algebra K p
    let : Algebra (ZMod p) L := ZMod.algebra L p
    let : Algebra (ZMod p) M := ZMod.algebra M p
    have : Algebra.FormallySmooth (ZMod p) L := Algebra.formallySmooth_of_perfectField _ _
    exact liftBaseChange_injective_of_subsingleton_h1Cotangent (ZMod p) K L M
  · have : CharZero K := CharP.charP_to_charZero K
    have : CharZero L := CharP.charP_to_charZero L
    have : CharZero M := CharP.charP_to_charZero M
    have : Algebra.FormallySmooth ℚ L := Algebra.formallySmooth_of_perfectField _ _
    exact liftBaseChange_injective_of_subsingleton_h1Cotangent ℚ K L M

/-- For a tower of fields `M/L/K` the Jacobi--Zariski sequence

`0 → H₁(L_{L/K}) ⊗[L] M → H₁(L_{M/K}) → H₁(L_{M/L}) → M ⊗[L] Ω[L⁄K] → Ω[M⁄K] → Ω[M⁄L] → 0`

is exact. -/
@[stacks 07E2]
theorem jacobiZariski_exact_of_fieldExtensions
    (K : Type u₁) (L : Type u₂) (M : Type u₃)
    [Field K] [Field L] [Field M]
    [Algebra K L] [Algebra L M] [Algebra K M] [IsScalarTower K L M] :
    let i := (Algebra.H1Cotangent.map K K L M).liftBaseChange M
    let p := Algebra.H1Cotangent.map K L M M
    let δ := Algebra.H1Cotangent.δ K L M
    let d := KaehlerDifferential.mapBaseChange K L M
    let q := KaehlerDifferential.map K L M M
    Function.Injective i ∧
      Function.Exact i p ∧
      Function.Exact p δ ∧
      Function.Exact δ d ∧
      Function.Exact d q ∧
      Function.Surjective q := by
  dsimp only
  exact ⟨liftBaseChange_injective_of_fields K L M,
    H1Cotangent.exact_liftBaseChange_map_of_flat K L M,
    H1Cotangent.exact_map_δ K L M,
    H1Cotangent.exact_δ_mapBaseChange K L M,
    KaehlerDifferential.exact_mapBaseChange_map K L M,
    KaehlerDifferential.map_surjective K L M⟩

end JacobiZariski

/-! ### Commutative squares of fields -/

section Square

attribute [local instance] SMulCommClass.of_commMonoid

open scoped TensorProduct

universe u₁ u₂ u₃ u₄

/-- In an exact sequence the kernel of the map after a finite-dimensional space is so. -/
private lemma finiteDimensional_ker_of_exact_left
    {F M N P : Type*} [DivisionRing F] [AddCommGroup M] [Module F M]
    [AddCommGroup N] [Module F N] [AddCommGroup P] [Module F P]
    (f : M →ₗ[F] N) (g : N →ₗ[F] P) (h : Function.Exact f g)
    [FiniteDimensional F M] : FiniteDimensional F (LinearMap.ker g) := by
  rw [h.linearMap_ker_eq]
  infer_instance

/-- In an exact sequence the cokernel of the map before a finite-dimensional space is so. -/
private lemma finiteDimensional_coker_of_exact_right
    {F M N P : Type*} [DivisionRing F] [AddCommGroup M] [Module F M]
    [AddCommGroup N] [Module F N] [AddCommGroup P] [Module F P]
    (f : M →ₗ[F] N) (g : N →ₗ[F] P) (h : Function.Exact f g)
    [FiniteDimensional F P] : FiniteDimensional F (N ⧸ LinearMap.range f) := by
  rw [← h.linearMap_ker_eq]
  exact FiniteDimensional.of_injective g.quotKerEquivRange.toLinearMap
    g.quotKerEquivRange.injective

/-- For an exact pair `f, g`, the cokernel of `f` has the dimension of the range of `g`. -/
private lemma finrank_quotient_range_eq_of_exact
    {F A B C : Type*} [DivisionRing F] [AddCommGroup A] [Module F A]
    [AddCommGroup B] [Module F B] [AddCommGroup C] [Module F C]
    {f : A →ₗ[F] B} {g : B →ₗ[F] C} (hex : Function.Exact f g) :
    Module.finrank F (B ⧸ f.range) = Module.finrank F g.range := by
  rw [← hex.linearMap_ker_eq]
  exact g.quotKerEquivRange.finrank_eq

/-- The indices of the second and the last map of a six-term exact sequence. -/
private lemma index_right_sub_left_of_exact_six
    {F A X B C Y D : Type*} [DivisionRing F]
    [AddCommGroup A] [Module F A] [AddCommGroup X] [Module F X]
    [AddCommGroup B] [Module F B] [AddCommGroup C] [Module F C]
    [AddCommGroup Y] [Module F Y] [AddCommGroup D] [Module F D]
    [FiniteDimensional F A] [FiniteDimensional F C]
    (a : A →ₗ[F] X) (g : X →ₗ[F] B) (d : B →ₗ[F] C)
    (c : C →ₗ[F] Y) (o : Y →ₗ[F] D)
    (ha : Function.Injective a) (ho : Function.Surjective o)
    (hag : Function.Exact a g) (hgd : Function.Exact g d)
    (hdc : Function.Exact d c) (hco : Function.Exact c o) :
    o.index - g.index = Module.finrank F C - Module.finrank F A := by
  rw [LinearMap.index_of_surjective ho, LinearMap.index_eq_finrank_sub]
  have hra : Module.finrank F a.range = Module.finrank F A :=
    (LinearEquiv.ofInjective a ha).finrank_eq.symm
  have hqd := finrank_quotient_range_eq_of_exact hgd
  have hrc := Submodule.finrank_quotient_add_finrank d.range
  rw [finrank_quotient_range_eq_of_exact hdc] at hrc
  rw [hco.linearMap_ker_eq, hag.linearMap_ker_eq, hra, hqd]
  lia

/-- The indices of the first and the fourth map of a six-term exact sequence. -/
private lemma index_middle_sub_first_of_exact_six
    {F A X B C Y D : Type*} [DivisionRing F]
    [AddCommGroup A] [Module F A] [AddCommGroup X] [Module F X]
    [AddCommGroup B] [Module F B] [AddCommGroup C] [Module F C]
    [AddCommGroup Y] [Module F Y] [AddCommGroup D] [Module F D]
    [FiniteDimensional F B] [FiniteDimensional F D]
    (a : A →ₗ[F] X) (g : X →ₗ[F] B) (d : B →ₗ[F] C)
    (c : C →ₗ[F] Y) (o : Y →ₗ[F] D)
    (ha : Function.Injective a) (ho : Function.Surjective o)
    (hag : Function.Exact a g) (hgd : Function.Exact g d)
    (hdc : Function.Exact d c) (hco : Function.Exact c o) :
    c.index - a.index = Module.finrank F B - Module.finrank F D := by
  rw [LinearMap.index_eq_finrank_sub, LinearMap.index_of_injective ha]
  have hB := Submodule.finrank_quotient_add_finrank g.range
  rw [finrank_quotient_range_eq_of_exact hgd] at hB
  have hD : Module.finrank F o.range = Module.finrank F D :=
    (LinearEquiv.ofTop o.range (LinearMap.range_eq_top.mpr ho)).finrank_eq
  rw [hdc.linearMap_ker_eq, finrank_quotient_range_eq_of_exact hag,
    finrank_quotient_range_eq_of_exact hco, hD]
  lia

/-- The kernel and the cokernel of a composition of maps with finite-dimensional kernels and
cokernels are finite-dimensional. -/
private lemma finiteDimensional_ker_coker_comp {F U V W : Type*} [DivisionRing F]
    [AddCommGroup U] [Module F U] [AddCommGroup V] [Module F V] [AddCommGroup W] [Module F W]
    (f : U →ₗ[F] V) (g : V →ₗ[F] W)
    [FiniteDimensional F f.ker] [FiniteDimensional F (V ⧸ f.range)]
    [FiniteDimensional F g.ker] [FiniteDimensional F (W ⧸ g.range)] :
    FiniteDimensional F (g ∘ₗ f).ker ∧ FiniteDimensional F (W ⧸ (g ∘ₗ f).range) := by
  rw [LinearMap.ker_comp, LinearMap.range_comp]
  exact ⟨inferInstance, inferInstance⟩

/-- The linear algebra of a commutative square.  Two six-term exact sequences

`0 → A → X → B → C → Y → D → 0` and `0 → A' → X → B' → C' → Y → D' → 0`

have the same second and fifth terms.  Then the compositions `A' → X → B` and `C' → Y → D` have
finite-dimensional kernels and cokernels, and the difference of their indices is given by the other
terms. -/
private lemma index_comp_sub_index_comp {F A X B C Y D A' B' C' D' : Type*} [DivisionRing F]
    [AddCommGroup A] [Module F A] [AddCommGroup X] [Module F X] [AddCommGroup B] [Module F B]
    [AddCommGroup C] [Module F C] [AddCommGroup Y] [Module F Y] [AddCommGroup D] [Module F D]
    [AddCommGroup A'] [Module F A'] [AddCommGroup B'] [Module F B']
    [AddCommGroup C'] [Module F C'] [AddCommGroup D'] [Module F D']
    [FiniteDimensional F A] [FiniteDimensional F C] [FiniteDimensional F B']
    [FiniteDimensional F D']
    {a : A →ₗ[F] X} {g : X →ₗ[F] B} {d : B →ₗ[F] C} {c : C →ₗ[F] Y} {o : Y →ₗ[F] D}
    {a' : A' →ₗ[F] X} {g' : X →ₗ[F] B'} {d' : B' →ₗ[F] C'} {c' : C' →ₗ[F] Y} {o' : Y →ₗ[F] D'}
    (h : Function.Injective a ∧ Function.Exact a g ∧ Function.Exact g d ∧ Function.Exact d c ∧
      Function.Exact c o ∧ Function.Surjective o)
    (h' : Function.Injective a' ∧ Function.Exact a' g' ∧ Function.Exact g' d' ∧
      Function.Exact d' c' ∧ Function.Exact c' o' ∧ Function.Surjective o') :
    (FiniteDimensional F (o ∘ₗ c').ker ∧ FiniteDimensional F (D ⧸ (o ∘ₗ c').range)) ∧
      (FiniteDimensional F (g ∘ₗ a').ker ∧ FiniteDimensional F (B ⧸ (g ∘ₗ a').range)) ∧
      (o ∘ₗ c').index - (g ∘ₗ a').index = (Module.finrank F C - Module.finrank F A : ℤ) +
        (Module.finrank F B' - Module.finrank F D') := by
  obtain ⟨ha, hag, hgd, hdc, hco, ho⟩ := h
  obtain ⟨ha', hag', hgd', hdc', hco', ho'⟩ := h'
  have : FiniteDimensional F a'.ker := by rw [LinearMap.ker_eq_bot.mpr ha']; infer_instance
  have : FiniteDimensional F (D ⧸ o.range) := by
    rw [LinearMap.range_eq_top.mpr ho]; infer_instance
  have := finiteDimensional_coker_of_exact_right a' g' hag'
  have := finiteDimensional_ker_of_exact_left a g hag
  have := finiteDimensional_coker_of_exact_right g d hgd
  have := finiteDimensional_ker_of_exact_left d' c' hdc'
  have := finiteDimensional_coker_of_exact_right c' o' hco'
  have := finiteDimensional_ker_of_exact_left c o hco
  refine ⟨finiteDimensional_ker_coker_comp c' o, finiteDimensional_ker_coker_comp a' g, ?_⟩
  rw [LinearMap.index_comp, LinearMap.index_comp]
  have h₁ := index_right_sub_left_of_exact_six a g d c o ha ho hag hgd hdc hco
  have h₂ := index_middle_sub_first_of_exact_six a' g' d' c' o' ha' ho' hag' hgd' hdc' hco'
  lia

/-- Given a commutative square of fields
```
K  → K'
↑    ↑
k  → k'
```
whose horizontal extensions `k'/k` and `K'/K` are finitely generated, the maps
`α : K' ⊗[K] Ω[K⁄k] → Ω[K'⁄k']` and `β : K' ⊗[K] H₁(L_{K/k}) → H₁(L_{K'/k'})` have
finite-dimensional kernels and cokernels.  The alternating sum of the dimensions is the difference
of the transcendence degrees of the horizontal extensions. -/
@[stacks 07E3, ega "0 21.7.1"]
theorem finrank_ker_sub_finrank_coker_kaehlerDifferential_map_sub_h1Cotangent_map
    (k : Type u₁) (K : Type u₂) (k' : Type u₃) (K' : Type u₄)
    [Field k] [Field K] [Field k'] [Field K']
    [Algebra k K] [Algebra k k'] [Algebra K K'] [Algebra k' K'] [Algebra k K']
    [IsScalarTower k K K'] [IsScalarTower k k' K']
    [Algebra.EssFiniteType k k'] [Algebra.EssFiniteType K K'] :
    let α := (KaehlerDifferential.map k k' K K').liftBaseChange K'
    let β := (Algebra.H1Cotangent.map k k' K K').liftBaseChange K'
    FiniteDimensional K' (LinearMap.ker α) ∧
      FiniteDimensional K' (Ω[K'⁄k'] ⧸ LinearMap.range α) ∧
      FiniteDimensional K' (LinearMap.ker β) ∧
      FiniteDimensional K' (Algebra.H1Cotangent k' K' ⧸ LinearMap.range β) ∧
      (Module.finrank K' (LinearMap.ker α) : ℤ) -
          Module.finrank K' (Ω[K'⁄k'] ⧸ LinearMap.range α) -
          Module.finrank K' (LinearMap.ker β) +
          Module.finrank K' (Algebra.H1Cotangent k' K' ⧸ LinearMap.range β) =
      (Cardinal.toNat (Algebra.trdeg k k') : ℤ) -
          Cardinal.toNat (Algebra.trdeg K K') := by
  intro α β
  obtain ⟨_, _, hk⟩ := trdeg_eq_finrank_kaehlerDifferential_sub_finrank_h1Cotangent k k'
  obtain ⟨_, _, hK⟩ := trdeg_eq_finrank_kaehlerDifferential_sub_finrank_h1Cotangent K K'
  have hβ : β = Algebra.H1Cotangent.map k k' K' K' ∘ₗ
      (Algebra.H1Cotangent.map k k K K').liftBaseChange K' := by
    rw [LinearMap.liftBaseChange_comp]
    refine congrArg (LinearMap.liftBaseChange K') ?_
    simp only [Algebra.H1Cotangent.map]
    rw [← Algebra.Extension.H1Cotangent.map_comp]
    exact Algebra.Extension.H1Cotangent.map_eq _ _
  have hα : α = KaehlerDifferential.map k k' K' K' ∘ₗ
      KaehlerDifferential.mapBaseChange k K K' := by
    ext x
    simp [α, KaehlerDifferential.mapBaseChange_tmul, KaehlerDifferential.map_D]
  obtain ⟨⟨h₁, h₂⟩, ⟨h₃, h₄⟩, h⟩ := index_comp_sub_index_comp
    (jacobiZariski_exact_of_fieldExtensions k k' K') (jacobiZariski_exact_of_fieldExtensions k K K')
  rw [← hα] at h₁ h₂ h
  rw [← hβ] at h₃ h₄ h
  refine ⟨h₁, h₂, h₃, h₄, ?_⟩
  simp only [LinearMap.index_eq_finrank_sub, Module.finrank_baseChange] at h
  lia

end Square
