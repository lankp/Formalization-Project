/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/GeometricallyRegular/PurelyInseparableCriterion.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names, proofs, docstrings.
-/
module

public import Mathlib
public import Preliminaries.CommutativeAlgebra.Flat.RegularSequence
public import Preliminaries.CommutativeAlgebra.GeometricallyRegular.FieldExtension
public import Preliminaries.CommutativeAlgebra.NaiveCotangent.H1
public import Preliminaries.CommutativeAlgebra.RegularRing.GlobalDimension
public import Preliminaries.CommutativeAlgebra.Smooth.RegularLocalRing.SeparableResidueRegular
public import Preliminaries.MoreOnAlgebra.KaehlerDifferential.CartierEquality
import Preliminaries.CommutativeAlgebra.Cotangent.H1BaseChange
import Preliminaries.CommutativeAlgebra.Etale.Basic.FirstProperties

/-!
# Geometric regularity over an imperfect base field

Let `A` be a Noetherian local algebra over a field `k` of positive characteristic `p`, with residue
field `K`. This file characterizes geometric regularity of `A` over `k` by regularity after the
finite base changes inside `k^{1/p}`, and by injectivity of the canonical maps
`H₁(L_{K/k}) → 𝔪/𝔪²` and `Ω_{k/𝔽_p} ⊗_k K → Ω_{A/𝔽_p} ⊗_A K`. It also shows that lifts to `A` of
elements of the residue field whose differentials form a basis define a flat map from the
corresponding localized polynomial ring, with regular closed fibre.

## Main results

* `geometricallyRegular_tfae`: the four characterizations of geometric regularity.
* `isLocalRing_tensorProduct_of_isPurelyInseparable`: the base change of a local ring along a
  purely inseparable field extension is local.

## References

* [Stacks Project, Tag 07E5](https://stacks.math.columbia.edu/tag/07E5)
* [Stacks Project, Tag 07E6](https://stacks.math.columbia.edu/tag/07E6)
* [G. Faltings, *Ein einfacher Beweis, dass geometrische Regularität formale Glattheit
  impliziert*][Faltings-einfacher]
-/

@[expose] public section

/-! ### Characterizations of geometric regularity -/

section

open scoped TensorProduct
open Algebra KaehlerDifferential TensorProduct

universe u v w

/-- If `A ⊗[k] L` is regular for every finite extension `L` of `k` in `k^{1/p}`, then `A` is
regular. -/
private lemma isRegularLocalRing_of_first_root_baseChange
    (p : ℕ) [Fact p.Prime] (k : Type u) (A : Type v)
    [Field k] [CharP k p] [CommRing A] [Algebra k A] [IsLocalRing A]
    [Algebra k (PerfectClosure k p)]
    (h : ∀ (L : IntermediateField k (PerfectClosure k p)),
      FiniteDimensional k L →
      (∀ x : L, (x : PerfectClosure k p) ^ p ∈
        Set.range (algebraMap k (PerfectClosure k p))) →
      IsRegularRing (A ⊗[k] L)) : IsRegularLocalRing A := by
  have : IsRegularRing (A ⊗[k] (⊥ : IntermediateField k (PerfectClosure k p))) :=
    h ⊥ inferInstance fun x ↦ by
      obtain ⟨a, ha⟩ := IntermediateField.mem_bot.mp x.2
      exact ⟨a ^ p, by rw [map_pow, ha]⟩
  have : IsRegularRing A := IsRegularRing.of_ringEquiv
    ((Algebra.TensorProduct.congr (AlgEquiv.refl (R := k) (A₁ := A))
      (IntermediateField.botEquiv k (PerfectClosure k p))).trans
      (Algebra.TensorProduct.rid k k A)).toRingEquiv
  exact IsRegularLocalRing.of_isRegularRing_of_isLocalRing A

/-- For a map from an exact sequence `0 → U → V → W` to a sequence `0 → U' → V' → W` that is the
identity on `W`, the map `U → U'` is injective if and only if `V → V'` is. -/
private lemma injective_iff_of_exact_commutative_square
    {R U V U' V' W : Type*} [Ring R]
    [AddCommGroup U] [Module R U] [AddCommGroup V] [Module R V]
    [AddCommGroup U'] [Module R U'] [AddCommGroup V'] [Module R V']
    [AddCommMonoid W] [Module R W]
    (i : U →ₗ[R] V) (j : U' →ₗ[R] V') (q : V →ₗ[R] W)
    (q' : V' →ₗ[R] W) (f : U →ₗ[R] U') (g : V →ₗ[R] V')
    (hi : Function.Injective i) (hj : Function.Injective j)
    (he : Function.Exact i q)
    (hs : g.comp i = j.comp f) (ht : q'.comp g = q) :
    Function.Injective f ↔ Function.Injective g := by
  constructor
  · intro hf
    refine LinearMap.ker_eq_bot.mp (LinearMap.ker_eq_bot'.mpr fun x hx ↦ ?_)
    have hqx : q x = 0 := by
      rw [← ht, LinearMap.comp_apply, hx, map_zero]
    obtain ⟨u, rfl⟩ := (he x).mp hqx
    have hfu : f u = 0 := hj (by
      rw [← LinearMap.comp_apply, ← hs, LinearMap.comp_apply, hx, map_zero])
    rw [(map_eq_zero_iff f hf).mp hfu, map_zero]
  · exact fun hg x y hxy ↦ hi (hg ((DFunLike.congr_fun hs x).trans
      ((congrArg j hxy).trans (DFunLike.congr_fun hs y).symm)))

section Square

variable (R S A T B : Type*) [CommRing R] [CommRing S] [CommRing A] [CommRing T] [CommRing B]
  [Algebra R S] [Algebra R A] [Algebra R T] [Algebra R B]
  [Algebra S A] [Algebra S T] [Algebra S B] [Algebra A B] [Algebra T B]
  [IsScalarTower R S A] [IsScalarTower R S T] [IsScalarTower R A B]
  [IsScalarTower S A B] [IsScalarTower S T B]

/-- The map on polynomials that defines `H1Cotangent.δ` is natural in `S → T`. -/
private lemma δAux_defaultHom (z : MvPolynomial T S) :
    Generators.H1Cotangent.δAux R (Generators.self A B)
        ((Generators.defaultHom (Generators.self S T) (Generators.self A B)).toAlgHom z) =
      (mapBaseChange R S A).baseChange B
        ((AlgebraTensorModule.cancelBaseChange S A B B Ω[S⁄R]).symm
          (TensorProduct.map (IsScalarTower.toAlgHom S T B).toLinearMap LinearMap.id
            (Generators.H1Cotangent.δAux R (Generators.self S T) z))) := by
  induction z using MvPolynomial.induction_on with
  | C r =>
    simp [Generators.H1Cotangent.δAux_C]
  | add z w hz hw => simp only [map_add, hz, hw]
  | mul_X z i hz =>
    simp only [map_mul, Generators.H1Cotangent.δAux_mul, hz, Generators.Hom.toAlgHom_X,
      Generators.defaultHom_val, Function.comp_apply, Generators.self_val, id_eq,
      Generators.self_σ, Generators.H1Cotangent.δAux_X, smul_zero, zero_add]
    generalize Generators.H1Cotangent.δAux R (Generators.self S T) z = y
    induction y with
    | add y y' hy hy' => simp only [smul_add, map_add, hy, hy']
    | tmul t ω =>
      rw [← @IsScalarTower.algebraMap_smul (Generators.self S T).Ring T, smul_tmul',
        ← @IsScalarTower.algebraMap_smul (Generators.self A B).Ring B]
      simp [smul_tmul', Algebra.smul_def]

/-- For a commutative square `S → A → B`, `S → T → B` of `R`-algebras, the maps
`H₁(L_{T/S}) → T ⊗ Ω[S⁄R]` and `H₁(L_{B/A}) → B ⊗ Ω[A⁄R]` commute with the base changes. -/
private lemma h1Cotangent_delta_naturality_square (x : H1Cotangent S T) :
    H1Cotangent.δ R A B (H1Cotangent.map S A T B x) =
      ((mapBaseChange R S A).baseChange B)
        ((AlgebraTensorModule.cancelBaseChange S A B B Ω[S⁄R]).symm
          (TensorProduct.map (IsScalarTower.toAlgHom S T B).toLinearMap LinearMap.id
            (H1Cotangent.δ R S T x))) := by
  obtain ⟨x, hx⟩ := x
  obtain ⟨y, rfl⟩ := Extension.Cotangent.mk_surjective x
  exact (Generators.H1Cotangent.δ_eq_δAux _ _ _ _).trans ((δAux_defaultHom R S A T B y.val).trans
    (congrArg (fun y ↦ (mapBaseChange R S A).baseChange B
      ((AlgebraTensorModule.cancelBaseChange S A B B Ω[S⁄R]).symm
        (TensorProduct.map (IsScalarTower.toAlgHom S T B).toLinearMap LinearMap.id y)))
      (Generators.H1Cotangent.δ_eq_δAux _ _ _ _).symm))

end Square

section Naturality

variable (R S A T : Type*) [CommRing R] [CommRing S] [CommRing A] [CommRing T]
  [Algebra R S] [Algebra R A] [Algebra R T] [Algebra S A] [Algebra S T] [Algebra A T]
  [IsScalarTower R S A] [IsScalarTower R S T] [IsScalarTower R A T]
  [IsScalarTower S A T]

/-- For `R → S → A → T`, the map `H₁(L_{T/S}) → T ⊗ Ω[S⁄R]` commutes with the passage from `S` to
`A`. -/
private lemma h1Cotangent_delta_naturality (x : H1Cotangent S T) :
    H1Cotangent.δ R A T (H1Cotangent.map S A T T x) =
      ((mapBaseChange R S A).baseChange T)
        ((AlgebraTensorModule.cancelBaseChange S A T T Ω[S⁄R]).symm
          (H1Cotangent.δ R S T x)) := by
  have h : (IsScalarTower.toAlgHom S T T).toLinearMap = LinearMap.id := rfl
  rw [h1Cotangent_delta_naturality_square, h, TensorProduct.map_id, LinearMap.id_apply]

/-- If `H₁(L_{T/R}) = 0`, then `H₁(L_{T/S}) → T ⊗ Ω[S⁄R]` is injective. -/
private lemma h1Cotangent_delta_injective [Subsingleton (H1Cotangent R T)] :
    Function.Injective (H1Cotangent.δ R S T) := by
  refine LinearMap.ker_eq_bot.mp (LinearMap.ker_eq_bot'.mpr fun x hx ↦ ?_)
  obtain ⟨z, rfl⟩ := (H1Cotangent.exact_map_δ R S T x).mp hx
  rw [Subsingleton.elim z 0, map_zero]

/-- If `H₁(L_{T/R}) = 0`, then `H₁(L_{T/S}) → H₁(L_{T/A})` is injective if and only if
`T ⊗ Ω[S⁄R] → T ⊗ Ω[A⁄R]` is. -/
private lemma h1Cotangent_map_injective_iff_baseChange_mapBaseChange
    [Subsingleton (H1Cotangent R T)] :
    Function.Injective (H1Cotangent.map S A T T) ↔
      Function.Injective ((mapBaseChange R S A).baseChange T) := by
  let e := AlgebraTensorModule.cancelBaseChange S A T T Ω[S⁄R]
  let g := ((mapBaseChange R S A).baseChange T).comp e.symm.toLinearMap
  have h := injective_iff_of_exact_commutative_square
    (H1Cotangent.δ R S T) (H1Cotangent.δ R A T)
    (mapBaseChange R S T) (mapBaseChange R A T)
    (H1Cotangent.map S A T T) g
    (h1Cotangent_delta_injective R S T) (h1Cotangent_delta_injective R A T)
    (H1Cotangent.exact_δ_mapBaseChange R S T)
    (by ext x; exact (h1Cotangent_delta_naturality R S A T x).symm)
    (by
      ext x
      simp [g, e, ← IsScalarTower.algebraMap_apply S A T])
  refine h.trans ⟨?_, fun hf ↦ hf.comp e.symm.injective⟩
  intro hg x y hxy
  obtain ⟨x, rfl⟩ := e.symm.surjective x
  obtain ⟨y, rfl⟩ := e.symm.surjective y
  exact congrArg e.symm (hg hxy)

end Naturality

/-- For an extension `T` of a perfect field `R`, `H₁(L_{T/R}) = 0`. -/
private lemma subsingleton_h1Cotangent_of_perfectField
    (R T : Type*) [Field R] [PerfectField R] [Field T] [Algebra R T] :
    Subsingleton (H1Cotangent R T) := by
  have hsep : Algebra.IsSeparableExtension R T :=
    ⟨fun L _ ↦ by
      obtain ⟨s, hs, hsep⟩ := exists_isTranscendenceBasis_and_isSeparable_of_perfectField R L
      exact ⟨⟨s, hs, hsep⟩⟩⟩
  exact
    ((Algebra.isSeparableExtension_of_charZero_and_tfae R T).2.out 1 5).mp hsep

/-- Over a perfect field `R` and for a field `T`, the map `H₁(L_{T/S}) → H₁(L_{T/A})` is injective
if and only if `T ⊗ Ω[S⁄R] → T ⊗ Ω[A⁄R]` is. -/
private lemma h1Cotangent_map_injective_iff_of_perfectField
    (R S A T : Type*) [Field R] [PerfectField R] [CommRing S] [CommRing A] [Field T]
    [Algebra R S] [Algebra R A] [Algebra R T] [Algebra S A] [Algebra S T] [Algebra A T]
    [IsScalarTower R S A] [IsScalarTower R S T] [IsScalarTower R A T]
    [IsScalarTower S A T] :
    Function.Injective (H1Cotangent.map S A T T) ↔
      Function.Injective ((mapBaseChange R S A).baseChange T) := by
  have := subsingleton_h1Cotangent_of_perfectField R T
  exact h1Cotangent_map_injective_iff_baseChange_mapBaseChange R S A T

/-- An integral extension of a local ring whose induced map on spectra is injective is local. -/
lemma isLocalRing_of_isIntegral_of_injective_comap
    (R S : Type*) [CommRing R] [CommRing S] [IsLocalRing R] [Nontrivial S]
    [Algebra R S] [Algebra.IsIntegral R S]
    (hinj : Function.Injective (PrimeSpectrum.comap (algebraMap R S))) : IsLocalRing S := by
  obtain ⟨m, hm⟩ := Ideal.exists_maximal (α := S)
  have : m.IsMaximal := hm
  apply IsLocalRing.of_unique_max_ideal
  refine ⟨m, hm, fun q hq ↦ ?_⟩
  have : q.IsMaximal := hq
  refine congrArg PrimeSpectrum.asIdeal
    (hinj (a₁ := ⟨q, inferInstance⟩) (a₂ := ⟨m, inferInstance⟩) (PrimeSpectrum.ext ?_))
  exact (IsLocalRing.isMaximal_iff R).mp
    (Ideal.isMaximal_under_of_isIntegral_of_isMaximal (R := R) q) |>.trans
    ((IsLocalRing.isMaximal_iff R).mp
      (Ideal.isMaximal_under_of_isIntegral_of_isMaximal (R := R) m)).symm

/-- The base change `A ⊗[k] L` of a local ring `A` along a purely inseparable field extension
`L / k` is local. -/
lemma isLocalRing_tensorProduct_of_isPurelyInseparable
    (k A L : Type*) [Field k] [CommRing A] [IsLocalRing A] [Field L]
    [Algebra k A] [Algebra k L] [IsPurelyInseparable k L] :
    IsLocalRing (A ⊗[k] L) :=
  isLocalRing_of_isIntegral_of_injective_comap A _
    (PrimeSpectrum.isHomeomorph_comap_of_isPurelyInseparable k L A).injective

/-- The base change along a purely inseparable field extension has the same Krull dimension. -/
private lemma ringKrullDim_tensorProduct_of_isPurelyInseparable
    (k A L : Type*) [Field k] [CommRing A] [Field L]
    [Algebra k A] [Algebra k L] [IsPurelyInseparable k L] :
    ringKrullDim (A ⊗[k] L) = ringKrullDim A := by
  simpa only [PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim] using
    IsHomeomorph.topologicalKrullDim_eq _
      (PrimeSpectrum.isHomeomorph_comap_of_isPurelyInseparable k L A)

/-- The dimension of the preimage of `p` is at most that of `p` and of the kernel together. -/
private lemma finrank_comap_le
    {F V W : Type*} [DivisionRing F] [AddCommGroup V] [Module F V]
    [AddCommGroup W] [Module F W] (f : V →ₗ[F] W) (p : Submodule F W)
    [FiniteDimensional F p] [FiniteDimensional F f.ker] :
    Module.finrank F (p.comap f) ≤ Module.finrank F p + Module.finrank F f.ker := by
  have h := f.lift_rank_comap_le p
  simpa only [← Module.finrank_eq_rank, Cardinal.lift_natCast, ← Nat.cast_add,
    Nat.cast_le] using h

/-- Let `0 → C → V → W → X` and `C' → V' → W → X'` be exact, with `X → X'` compatible. If `dim C'`
and the dimension of the kernel of `X → X'` add up to at most `dim C`, then `dim V' ≤ dim V`. -/
private lemma finrank_le_of_exact_of_injective
    {F C V C' V' W X X' : Type*} [DivisionRing F]
    [AddCommGroup C] [Module F C] [AddCommGroup V] [Module F V]
    [AddCommGroup C'] [Module F C'] [AddCommGroup V'] [Module F V']
    [AddCommGroup W] [Module F W] [AddCommGroup X] [Module F X]
    [AddCommGroup X'] [Module F X']
    [FiniteDimensional F C']
    [FiniteDimensional F V] [FiniteDimensional F V']
    (i : C →ₗ[F] V) (d : V →ₗ[F] W) (q : W →ₗ[F] X)
    (i' : C' →ₗ[F] V') (d' : V' →ₗ[F] W) (q' : W →ₗ[F] X')
    (α : X →ₗ[F] X') [FiniteDimensional F α.ker]
    (hi : Function.Injective i) (hid : Function.Exact i d) (hdq : Function.Exact d q)
    (hid' : Function.Exact i' d') (hdq' : Function.Exact d' q')
    (hs : q' = α.comp q)
    (hnum : Module.finrank F C' + Module.finrank F α.ker ≤ Module.finrank F C) :
    Module.finrank F V' ≤ Module.finrank F V := by
  have : FiniteDimensional F C := FiniteDimensional.of_injective i hi
  have : FiniteDimensional F q.ker := by
    rw [hdq.linearMap_ker_eq]
    infer_instance
  have hq : Module.finrank F q'.ker ≤ Module.finrank F α.ker + Module.finrank F q.ker := by
    rw [hs, LinearMap.ker_comp]
    exact finrank_comap_le q α.ker
  have hd := d.finrank_range_add_finrank_ker
  have hd' := d'.finrank_range_add_finrank_ker
  rw [← hdq.linearMap_ker_eq, hid.linearMap_ker_eq] at hd
  rw [← hdq'.linearMap_ker_eq, hid'.linearMap_ker_eq] at hd'
  have hi' := LinearMap.finrank_range_le i'
  have hiRank := LinearMap.finrank_range_of_inj hi
  lia

/-- A bound on dimensions from a bound on an alternating sum. -/
private lemma finrank_add_finrank_ker_le_of_index
    {F C C' X X' : Type*} [DivisionRing F]
    [AddCommGroup C] [Module F C] [AddCommGroup C'] [Module F C']
    [AddCommGroup X] [Module F X] [AddCommGroup X'] [Module F X']
    [FiniteDimensional F C] (β : C →ₗ[F] C') (α : X →ₗ[F] X')
    [FiniteDimensional F (C' ⧸ β.range)]
    (h : (Module.finrank F α.ker : ℤ) - Module.finrank F β.ker +
      Module.finrank F (C' ⧸ β.range) ≤ 0) :
    Module.finrank F C' + Module.finrank F α.ker ≤ Module.finrank F C := by
  have : FiniteDimensional F C' := Module.Finite.of_submodule_quotient β.range
  have hβ := β.finrank_range_add_finrank_ker
  have hquot := Submodule.finrank_quotient_add_finrank β.range
  lia

/-- A regular local algebra `A` over `k` is geometrically regular if the maximal ideal of `A ⊗[k] L`
has at most as many generators as that of `A` for every finite purely inseparable extension `L` of
`k`. -/
private lemma geometricallyRegular_of_spanFinrank_tensorProduct_le
    (k : Type u) (A : Type v) [Field k] [CommRing A] [Algebra k A]
    [IsRegularLocalRing A]
    (h : ∀ (L : Type u) [Field L] [Algebra k L] [Module.Finite k L]
      [IsPurelyInseparable k L],
      letI := isLocalRing_tensorProduct_of_isPurelyInseparable k A L
      (IsLocalRing.maximalIdeal (A ⊗[k] L)).spanFinrank ≤
        (IsLocalRing.maximalIdeal A).spanFinrank) : Algebra.IsGeometricallyRegular k A := by
  constructor
  apply (Algebra.forall_isRegularRing_tensorProduct_essFiniteType_iff_finite_isPurelyInseparable
    k A).mpr
  intro L _ _ _ _
  have : IsLocalRing (A ⊗[k] L) := isLocalRing_tensorProduct_of_isPurelyInseparable k A L
  have : IsNoetherianRing (A ⊗[k] L) :=
    isNoetherian_of_tower A (S := A ⊗[k] L) (M := A ⊗[k] L) inferInstance
  have : IsRegularLocalRing (A ⊗[k] L) := by
    apply IsRegularLocalRing.of_spanFinrank_maximalIdeal_le
    rw [ringKrullDim_tensorProduct_of_isPurelyInseparable k A L,
      ← IsRegularLocalRing.spanFinrank_maximalIdeal (R := A)]
    exact_mod_cast h L
  have hiff : IsRegularLocalRing (A ⊗[k] L) ↔ IsRegularRing (A ⊗[k] L) :=
    (IsLocalRing.isRegularRing_tfae (R := A ⊗[k] L)).out 1 3
  have : IsRegularRing (A ⊗[k] L) := hiff.mp inferInstance
  exact IsRegularRing.of_ringEquiv (Algebra.TensorProduct.comm k A L).toRingEquiv

/-- For the residue field `κ` of a local ring `A`, `H₁(L_{κ/A})` is the cotangent space of `A`. -/
private noncomputable def h1CotangentResidueFieldEquiv
    (A : Type*) [CommRing A] [IsLocalRing A] :
    Algebra.H1Cotangent A (IsLocalRing.ResidueField A) ≃ₗ[IsLocalRing.ResidueField A]
      IsLocalRing.CotangentSpace A :=
  ((h1CotangentEquivCotangentOfSurjective A (IsLocalRing.ResidueField A)
    IsLocalRing.residue_surjective).trans
    (Ideal.Cotangent.equivOfEq _ _ (IsLocalRing.ker_residue (R := A)))).extendScalarsOfSurjective
      IsLocalRing.residue_surjective

open IsLocalRing in
/-- The first cotangent homology `H₁(L_{κ/A})` of the residue field `κ` of a Noetherian local
ring `A` is finite-dimensional over `κ`. -/
lemma finite_h1Cotangent_residueField
    (A : Type*) [CommRing A] [IsLocalRing A] [IsNoetherianRing A] :
    Module.Finite (ResidueField A) (Algebra.H1Cotangent A (ResidueField A)) :=
  Module.Finite.equiv (h1CotangentResidueFieldEquiv A).symm

open IsLocalRing in
/-- The dimension of `H₁(L_{κ/A})` is the number of generators of the maximal ideal of `A`. -/
private lemma finrank_h1Cotangent_residueField
    (A : Type*) [CommRing A] [IsLocalRing A] [IsNoetherianRing A] :
    Module.finrank (ResidueField A) (Algebra.H1Cotangent A (ResidueField A)) =
      (maximalIdeal A).spanFinrank :=
  (h1CotangentResidueFieldEquiv A).finrank_eq.trans
    (spanFinrank_maximalIdeal_eq_finrank_cotangentSpace A).symm

section BaseChange

variable (k L A B K T : Type*) [CommRing k] [CommRing L] [CommRing A] [CommRing B] [CommRing K]
  [CommRing T] [Algebra k L] [Algebra k A] [Algebra k B] [Algebra k K] [Algebra k T] [Algebra L B]
  [Algebra L T] [Algebra A B] [Algebra A K] [Algebra A T] [Algebra B T] [Algebra K T]
  [IsScalarTower k L B] [IsScalarTower k A B] [IsScalarTower k A K] [IsScalarTower k A T]
  [IsScalarTower k K T] [IsScalarTower k L T] [IsScalarTower L B T] [IsScalarTower A B T]
  [IsScalarTower A K T] [Algebra.IsPushout k L A B]

/-- Let `B = A ⊗[k] L`. For `A → K → T` and `B → T`, the base change to `T` of `K ⊗ Ω[A⁄k]` is
`T ⊗ Ω[B⁄L]`. -/
private noncomputable def baseChangeKaehlerEquiv :
    (T ⊗[K] (K ⊗[A] Ω[A⁄k])) ≃ₗ[T] (T ⊗[B] Ω[B⁄L]) :=
  (AlgebraTensorModule.cancelBaseChange A K T T Ω[A⁄k]).trans
    ((AlgebraTensorModule.cancelBaseChange A B T T Ω[A⁄k]).symm.trans
      ((tensorKaehlerEquiv k L A B).baseChange B T _ _))

/-- The isomorphism `baseChangeKaehlerEquiv` is compatible with the maps to `Ω[T⁄L]`. -/
private lemma mapBaseChange_comp_baseChangeKaehlerEquiv :
    (mapBaseChange L B T).comp (baseChangeKaehlerEquiv k L A B K T).toLinearMap =
      ((KaehlerDifferential.map k L K T).liftBaseChange T).comp
        ((mapBaseChange k A K).baseChange T) := by
  ext a
  simp [baseChangeKaehlerEquiv, ← IsScalarTower.algebraMap_apply A K T,
    ← IsScalarTower.algebraMap_apply A B T]

include A in
/-- If `B → T` is surjective, then `Ω[K⁄k]` generates `Ω[T⁄L]`. -/
private lemma surjective_liftBaseChange_kaehlerMap (h : Function.Surjective (algebraMap B T)) :
    Function.Surjective ((KaehlerDifferential.map k L K T).liftBaseChange T) := by
  have h' : Function.Surjective ((mapBaseChange L B T).comp
      (baseChangeKaehlerEquiv k L A B K T).toLinearMap) :=
    (mapBaseChange_surjective L B T h).comp (baseChangeKaehlerEquiv k L A B K T).surjective
  rw [mapBaseChange_comp_baseChangeKaehlerEquiv] at h'
  exact Function.Surjective.of_comp h'

end BaseChange

/-- Let `L / k` and `T / K` be finite field extensions, with `k → K` and `L → T`, such that `Ω[T⁄L]`
is generated by `Ω[K⁄k]`. Then `dim H₁(L_{T/L})` and the dimension of the kernel of
`T ⊗ Ω[K⁄k] → Ω[T⁄L]` add up to at most `dim H₁(L_{K/k})`. -/
private lemma finrank_h1Cotangent_add_finrank_ker_le
    (k K L T : Type*) [Field k] [Field K] [Field L] [Field T] [Algebra k K] [Algebra k L]
    [Algebra K T] [Algebra L T] [Algebra k T] [IsScalarTower k K T] [IsScalarTower k L T]
    [Module.Finite k L] [Module.Finite K T] [FiniteDimensional K (H1Cotangent k K)]
    (hsurj : Function.Surjective ((KaehlerDifferential.map k L K T).liftBaseChange T)) :
    FiniteDimensional T (H1Cotangent L T) ∧
      FiniteDimensional T ((KaehlerDifferential.map k L K T).liftBaseChange T).ker ∧
      Module.finrank T (H1Cotangent L T) +
        Module.finrank T ((KaehlerDifferential.map k L K T).liftBaseChange T).ker ≤
          Module.finrank T (T ⊗[K] H1Cotangent k K) := by
  let β := (H1Cotangent.map k L K T).liftBaseChange T
  obtain ⟨hα, _, _, hβ, hnum⟩ :=
    finrank_ker_sub_finrank_coker_kaehlerDifferential_map_sub_h1Cotangent_map k K L T
  have : FiniteDimensional T (H1Cotangent L T ⧸ β.range) := hβ
  have : FiniteDimensional T (H1Cotangent L T) := Module.Finite.of_submodule_quotient β.range
  refine ⟨this, hα, finrank_add_finrank_ker_le_of_index β _ ?_⟩
  rw [LinearMap.range_eq_top.mpr hsurj] at hnum
  simpa only [Module.finrank_eq_zero_of_subsingleton, sub_zero, trdeg_eq_zero, map_zero,
    Nat.cast_zero] using hnum.le

open IsLocalRing in
/-- Let `L / k` be finite and purely inseparable. If `H₁(L_{κ/k}) → 𝔪/𝔪²` is injective for the
residue field `κ` of `A`, then the maximal ideal of `A ⊗[k] L` has at most as many generators as
that of `A`. -/
private lemma spanFinrank_tensorProduct_le_of_injective_h1Cotangent_map
    (k A L : Type*) [Field k] [CommRing A] [Algebra k A]
    [IsNoetherianRing A] [IsLocalRing A] [Field L] [Algebra k L]
    [Module.Finite k L] [IsPurelyInseparable k L]
    (hinj : Function.Injective (H1Cotangent.map k A (ResidueField A) (ResidueField A))) :
    letI := isLocalRing_tensorProduct_of_isPurelyInseparable k A L
    (maximalIdeal (A ⊗[k] L)).spanFinrank ≤ (maximalIdeal A).spanFinrank := by
  let B := A ⊗[k] L
  have : IsLocalRing B := isLocalRing_tensorProduct_of_isPurelyInseparable k A L
  have : IsNoetherianRing B := isNoetherian_of_tower A (S := B) (M := B) inferInstance
  have : IsLocalHom (algebraMap A B) := DCAG.LocalHom.isLocalHom_of_isIntegral A B
  let K := ResidueField A
  let T := ResidueField B
  let : Algebra L B := Algebra.TensorProduct.rightAlgebra
  have : IsScalarTower k L B := inferInstance
  have : Algebra.IsPushout k L A B := Algebra.IsPushout.symm inferInstance
  let e := baseChangeKaehlerEquiv k L A B K T
  let α := (KaehlerDifferential.map k L K T).liftBaseChange T
  have : FiniteDimensional K (H1Cotangent A K) := finite_h1Cotangent_residueField A
  have : FiniteDimensional K (H1Cotangent k K) := FiniteDimensional.of_injective _ hinj
  have : FiniteDimensional T (H1Cotangent B T) := finite_h1Cotangent_residueField B
  obtain ⟨_, _, hn⟩ := finrank_h1Cotangent_add_finrank_ker_le k K L T
    (surjective_liftBaseChange_kaehlerMap k L A B K T residue_surjective)
  have h := finrank_le_of_exact_of_injective ((H1Cotangent.map k A K K).baseChange T)
    ((H1Cotangent.δ k A K).baseChange T) ((mapBaseChange k A K).baseChange T)
    (H1Cotangent.map L B T T) (e.symm.toLinearMap.comp (H1Cotangent.δ L B T))
    ((mapBaseChange L B T).comp e.toLinearMap) α
    (Module.Flat.lTensor_preserves_injective_linearMap (M := T) _ hinj)
    (Module.Flat.lTensor_exact T (H1Cotangent.exact_map_δ k A K))
    (Module.Flat.lTensor_exact T (H1Cotangent.exact_δ_mapBaseChange k A K))
    ((H1Cotangent.exact_map_δ L B T).comp_injective e.symm e.symm.injective (map_zero _))
    ((e.symm.conj_exact_iff_exact _ _).mpr (H1Cotangent.exact_δ_mapBaseChange L B T))
    (mapBaseChange_comp_baseChangeKaehlerEquiv k L A B K T) hn
  rw [Module.finrank_baseChange] at h
  exact (finrank_h1Cotangent_residueField B).symm.trans_le
    (h.trans_eq (finrank_h1Cotangent_residueField A))

/-- In a commutative square with surjective horizontal maps `q` and `q'`, the indices of the
vertical maps differ by the difference of the dimensions of the kernels of `q` and `q'`. -/
private lemma index_eq_of_surjective_square
    {F V V' W W' : Type*} [DivisionRing F]
    [AddCommGroup V] [Module F V] [AddCommGroup V'] [Module F V']
    [AddCommGroup W] [Module F W] [AddCommGroup W'] [Module F W']
    (q : V →ₗ[F] W) (q' : V' →ₗ[F] W') (β : V →ₗ[F] V') (γ : W →ₗ[F] W')
    (hq : Function.Surjective q) (hq' : Function.Surjective q')
    (hcomm : q'.comp β = γ.comp q)
    [FiniteDimensional F q.ker] [FiniteDimensional F q'.ker]
    [FiniteDimensional F β.ker] [FiniteDimensional F (V' ⧸ β.range)]
    [FiniteDimensional F γ.ker] [FiniteDimensional F (W' ⧸ γ.range)] :
    β.index = γ.index + Module.finrank F q.ker - Module.finrank F q'.ker := by
  have : FiniteDimensional F (W ⧸ q.range) := by
    rw [LinearMap.range_eq_top.mpr hq]; infer_instance
  have : FiniteDimensional F (W' ⧸ q'.range) := by
    rw [LinearMap.range_eq_top.mpr hq']; infer_instance
  have h := congrArg LinearMap.index hcomm
  rw [LinearMap.index_comp, LinearMap.index_comp,
    LinearMap.index_of_surjective hq, LinearMap.index_of_surjective hq'] at h
  lia

/-- In a commutative square, `V → V'` has a finite-dimensional kernel if `V → W` and `W → W'` have.
-/
private lemma finiteDimensional_ker_of_surjective_square
    {F V V' W W' : Type*} [DivisionRing F]
    [AddCommGroup V] [Module F V] [AddCommGroup V'] [Module F V']
    [AddCommGroup W] [Module F W] [AddCommGroup W'] [Module F W']
    (q : V →ₗ[F] W) (q' : V' →ₗ[F] W') (β : V →ₗ[F] V') (γ : W →ₗ[F] W')
    (hcomm : q'.comp β = γ.comp q)
    [FiniteDimensional F q.ker] [FiniteDimensional F γ.ker] :
    FiniteDimensional F β.ker := by
  have : FiniteDimensional F (γ.comp q).ker := by
    rw [LinearMap.ker_comp]; infer_instance
  exact Submodule.finiteDimensional_of_le (show β.ker ≤ (γ.comp q).ker by
    rw [← hcomm]; exact LinearMap.ker_le_ker_comp β q')

/-- If `M → N → P → Q → 0` is exact and `Q` is flat, then `T ⊗ M → T ⊗ N → T ⊗ P` is exact. -/
private lemma lTensor_exact_of_flat_cokernel
    {R M N P Q : Type*} [CommRing R]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    [AddCommGroup P] [Module R P] [AddCommGroup Q] [Module R Q]
    [Module.Flat R Q]
    (f : M →ₗ[R] N) (g : N →ₗ[R] P) (h : P →ₗ[R] Q)
    (hfg : Function.Exact f g) (hgh : Function.Exact g h)
    (hh : Function.Surjective h) (T : Type*) [AddCommGroup T] [Module R T] :
    Function.Exact (f.lTensor T) (g.lTensor T) := by
  have hsub : Function.Exact g.range.subtype h := by
    rw [LinearMap.exact_iff, Submodule.range_subtype]
    exact hgh.linearMap_ker_eq
  have hj : Function.Injective (g.range.subtype.lTensor T) :=
    LinearMap.lTensor_injective_of_exact_of_flat h hh g.range.subtype
      g.range.injective_subtype hsub T
  have hfg' : Function.Exact f g.rangeRestrict := by
    intro x
    rw [Subtype.ext_iff]
    exact hfg x
  have hg : g = g.range.subtype.comp g.rangeRestrict := rfl
  rw [hg, LinearMap.lTensor_comp]
  exact (lTensor_exact T hfg' g.surjective_rangeRestrict).comp_injective _ hj (map_zero _)

/-- For `A` flat over `k`, `H₁(L_{B/A})` for `B = A ⊗[k] L` is the base change of `H₁(L_{L/k})`. -/
private lemma isBaseChange_h1Cotangent_tensorProduct
    (k L A : Type*) [CommRing k] [CommRing L] [CommRing A] [Algebra k L] [Algebra k A]
    [Module.Flat k A] :
    letI : Algebra L (A ⊗[k] L) := Algebra.TensorProduct.rightAlgebra
    IsBaseChange (A ⊗[k] L) (H1Cotangent.map k A L (A ⊗[k] L)) := by
  let : Algebra L (A ⊗[k] L) := Algebra.TensorProduct.rightAlgebra
  apply DCAG.Cotangent.H1BaseChange.isBaseChange_of_isBaseChange_of_isPushout
    (R := k) (R' := A)
  exact IsBaseChange.of_equiv (Algebra.tensorH1CotangentOfFlat k L A)
    (by intro x; simp [Algebra.tensorH1CotangentOfFlat_tmul])

/-- If `M → N → P` is exact and `P` is finite-dimensional, then so is the cokernel of `M → N`. -/
private lemma finiteDimensional_coker_of_exact
    {F M N P : Type*} [DivisionRing F]
    [AddCommGroup M] [Module F M] [AddCommGroup N] [Module F N]
    [AddCommGroup P] [Module F P] [FiniteDimensional F P]
    (f : M →ₗ[F] N) (g : N →ₗ[F] P) (he : Function.Exact f g) :
    FiniteDimensional F (N ⧸ f.range) := by
  rw [← he.linearMap_ker_eq]
  exact FiniteDimensional.of_injective g.quotKerEquivRange.toLinearMap
    g.quotKerEquivRange.injective

/-- If `M → N → P → 0` is exact, then the cokernel of `M → N` has the dimension of `P`. -/
private lemma finrank_coker_of_exact_of_surjective
    {F M N P : Type*} [DivisionRing F]
    [AddCommGroup M] [Module F M] [AddCommGroup N] [Module F N]
    [AddCommGroup P] [Module F P]
    (f : M →ₗ[F] N) (g : N →ₗ[F] P) (he : Function.Exact f g)
    (hg : Function.Surjective g) :
    Module.finrank F (N ⧸ f.range) = Module.finrank F P := by
  rw [← he.linearMap_ker_eq]
  exact (g.quotKerEquivOfSurjective hg).finrank_eq

/-- If `M → N → P` is exact and the kernel of `N → P` has the dimension of `M`, then `M → N` is
injective. -/
private lemma injective_of_exact_of_finrank_eq
    {F M N P : Type*} [DivisionRing F]
    [AddCommGroup M] [Module F M] [AddCommGroup N] [Module F N]
    [AddCommGroup P] [Module F P] [FiniteDimensional F M]
    (f : M →ₗ[F] N) (g : N →ₗ[F] P) (he : Function.Exact f g)
    (hd : Module.finrank F g.ker = Module.finrank F M) : Function.Injective f := by
  apply LinearMap.ker_eq_bot.mp
  apply Submodule.finrank_eq_zero.mp
  have h := f.finrank_range_add_finrank_ker
  rw [he.linearMap_ker_eq] at hd
  lia

section PerfectBase

open IsLocalRing

variable (R : Type*) [Field R] [PerfectField R]

/-- Let `A` be a Noetherian local algebra over a perfect field `R`, with residue field `κ`. The
dimension of the kernel of `κ ⊗ Ω[A⁄R] → Ω[κ⁄R]` is the number of generators of the maximal ideal
of `A`. -/
private lemma finrank_ker_mapBaseChange_residueField (A : Type*) [CommRing A] [IsLocalRing A]
    [IsNoetherianRing A] [Algebra R A] :
    FiniteDimensional (ResidueField A) (mapBaseChange R A (ResidueField A)).ker ∧
      Module.finrank (ResidueField A) (mapBaseChange R A (ResidueField A)).ker =
        (maximalIdeal A).spanFinrank := by
  have := subsingleton_h1Cotangent_of_perfectField R (ResidueField A)
  have := finite_h1Cotangent_residueField A
  rw [(H1Cotangent.exact_δ_mapBaseChange R A (ResidueField A)).linearMap_ker_eq]
  exact ⟨inferInstance, (LinearMap.finrank_range_of_inj (h1Cotangent_delta_injective R A _)).trans
    (finrank_h1Cotangent_residueField A)⟩

/-- The same after an extension `T` of the residue field. -/
private lemma finrank_ker_baseChange_mapBaseChange_residueField (A T : Type*) [CommRing A]
    [IsLocalRing A] [IsNoetherianRing A] [Algebra R A] [Field T] [Algebra (ResidueField A) T] :
    FiniteDimensional T ((mapBaseChange R A (ResidueField A)).baseChange T).ker ∧
      Module.finrank T ((mapBaseChange R A (ResidueField A)).baseChange T).ker =
        (maximalIdeal A).spanFinrank := by
  have := subsingleton_h1Cotangent_of_perfectField R (ResidueField A)
  have := finite_h1Cotangent_residueField A
  have h : Function.Exact ((H1Cotangent.δ R A (ResidueField A)).baseChange T)
      ((mapBaseChange R A (ResidueField A)).baseChange T) :=
    Module.Flat.lTensor_exact T (H1Cotangent.exact_δ_mapBaseChange R A (ResidueField A))
  have hinj : Function.Injective ((H1Cotangent.δ R A (ResidueField A)).baseChange T) :=
    Module.Flat.lTensor_preserves_injective_linearMap (M := T) _ (h1Cotangent_delta_injective R A _)
  rw [h.linearMap_ker_eq]
  exact ⟨inferInstance, (LinearMap.finrank_range_of_inj hinj).trans
    (Module.finrank_baseChange.trans (finrank_h1Cotangent_residueField A))⟩

/-- For a finite extension `T / K` of fields over a perfect field `R`, the map
`T ⊗ Ω[K⁄R] → Ω[T⁄R]` has index zero. -/
private lemma index_liftBaseChange_map_eq_zero (K T : Type*) [Field K] [Field T] [Algebra R K]
    [Algebra R T] [Algebra K T] [IsScalarTower R K T] [Module.Finite K T] :
    FiniteDimensional T ((KaehlerDifferential.map R R K T).liftBaseChange T).ker ∧
      FiniteDimensional T (Ω[T⁄R] ⧸ ((KaehlerDifferential.map R R K T).liftBaseChange T).range) ∧
      ((KaehlerDifferential.map R R K T).liftBaseChange T).index = 0 := by
  have := subsingleton_h1Cotangent_of_perfectField R K
  have := subsingleton_h1Cotangent_of_perfectField R T
  obtain ⟨h, h', _, _, hindex⟩ :=
    finrank_ker_sub_finrank_coker_kaehlerDifferential_map_sub_h1Cotangent_map R K R T
  refine ⟨h, h', ?_⟩
  simpa only [LinearMap.index_eq_finrank_sub, Module.finrank_eq_zero_of_subsingleton,
    trdeg_eq_zero, map_zero, Nat.cast_zero, sub_zero, add_zero] using hindex

/-- Let `A → B` be a local homomorphism of Noetherian local algebras over a perfect field `R`, whose
maximal ideals need the same number of generators and whose residue field extension is finite. If
`T ⊗ Ω[A⁄R] → T ⊗ Ω[B⁄R]`, for the residue field `T` of `B`, has a finite-dimensional cokernel, then
it has index zero. -/
private lemma index_baseChange_mapBaseChange_eq_zero (A B : Type*) [CommRing A] [CommRing B]
    [IsLocalRing A] [IsLocalRing B] [IsNoetherianRing A] [IsNoetherianRing B] [Algebra R A]
    [Algebra R B] [Algebra A B] [IsScalarTower R A B] [IsLocalHom (algebraMap A B)]
    [Module.Finite (ResidueField A) (ResidueField B)]
    (h : (maximalIdeal A).spanFinrank = (maximalIdeal B).spanFinrank)
    [FiniteDimensional (ResidueField B) (ResidueField B ⊗[B] Ω[B⁄R] ⧸
      ((mapBaseChange R A B).baseChange (ResidueField B)).range)] :
    FiniteDimensional (ResidueField B) ((mapBaseChange R A B).baseChange (ResidueField B)).ker ∧
      ((mapBaseChange R A B).baseChange (ResidueField B)).index = 0 := by
  let K := ResidueField A
  let T := ResidueField B
  let β := (mapBaseChange R A B).baseChange T
  let γ := (KaehlerDifferential.map R R K T).liftBaseChange T
  let e : (T ⊗[K] (K ⊗[A] Ω[A⁄R])) ≃ₗ[T] (T ⊗[B] (B ⊗[A] Ω[A⁄R])) :=
    (AlgebraTensorModule.cancelBaseChange A K T T Ω[A⁄R]).trans
      (AlgebraTensorModule.cancelBaseChange A B T T Ω[A⁄R]).symm
  let q := ((mapBaseChange R A K).baseChange T).comp e.symm.toLinearMap
  have hq : Function.Surjective q := (LinearMap.lTensor_surjective T
    (mapBaseChange_surjective R A K residue_surjective)).comp e.symm.surjective
  have hcomm : (mapBaseChange R B T).comp β = γ.comp q := by
    ext a
    simp [β, γ, q, e, ← IsScalarTower.algebraMap_apply A B T,
      ← IsScalarTower.algebraMap_apply A K T]
  obtain ⟨_, hA⟩ := finrank_ker_baseChange_mapBaseChange_residueField R A T
  obtain ⟨_, hB⟩ := finrank_ker_mapBaseChange_residueField R B
  let eq : q.ker ≃ₗ[T] ((mapBaseChange R A K).baseChange T).ker :=
    (e.symm.submoduleMap q.ker).trans (LinearEquiv.ofEq _ _ (by
      rw [LinearMap.ker_comp]
      exact Submodule.map_comap_eq_of_surjective e.symm.surjective _))
  have : FiniteDimensional T q.ker := Module.Finite.equiv eq.symm
  obtain ⟨_, _, hγ⟩ := index_liftBaseChange_map_eq_zero R K T
  have : FiniteDimensional T β.ker :=
    finiteDimensional_ker_of_surjective_square q (mapBaseChange R B T) β γ hcomm
  refine ⟨this, ?_⟩
  rw [index_eq_of_surjective_square q (mapBaseChange R B T) β γ hq
    (mapBaseChange_surjective R B T residue_surjective) hcomm, hγ, eq.finrank_eq, hA, hB, h]
  lia

end PerfectBase

/-- For a finite purely inseparable extension `L / k` and `B = A ⊗[k] L`, the base changes of
`H₁(L_{B/A})` and of `Ω[B⁄A]` to an extension `T` of `L` have the same dimension. -/
private lemma finrank_baseChange_h1Cotangent_eq (k A L T : Type*) [Field k] [CommRing A] [Field L]
    [Algebra k A] [Algebra k L] [Module.Finite k L] [IsPurelyInseparable k L] [Field T]
    [Algebra (A ⊗[k] L) T] :
    Module.Finite (A ⊗[k] L) (H1Cotangent A (A ⊗[k] L)) ∧
      Module.Finite (A ⊗[k] L) Ω[A ⊗[k] L⁄A] ∧ Module.Flat (A ⊗[k] L) Ω[A ⊗[k] L⁄A] ∧
      Module.finrank T (T ⊗[A ⊗[k] L] H1Cotangent A (A ⊗[k] L)) =
        Module.finrank T (T ⊗[A ⊗[k] L] Ω[A ⊗[k] L⁄A]) := by
  let B := A ⊗[k] L
  let : Algebra L B := Algebra.TensorProduct.rightAlgebra
  let : Algebra L T := ((algebraMap B T).comp (algebraMap L B)).toAlgebra
  have : IsScalarTower L B T := .of_algebraMap_eq fun _ ↦ rfl
  obtain ⟨_, _, hdim⟩ := trdeg_eq_finrank_kaehlerDifferential_sub_finrank_h1Cotangent k L
  let eΩ := tensorKaehlerEquiv k A L B
  let eH := (isBaseChange_h1Cotangent_tensorProduct k L A).equiv
  refine ⟨Module.Finite.equiv eH, Module.Finite.equiv eΩ, Module.Flat.of_linearEquiv eΩ.symm, ?_⟩
  have hΩ := (eΩ.baseChange B T _ _).finrank_eq
  have hH := (eH.baseChange B T _ _).finrank_eq
  rw [(AlgebraTensorModule.cancelBaseChange L B T T Ω[L⁄k]).finrank_eq,
    Module.finrank_baseChange] at hΩ
  rw [(AlgebraTensorModule.cancelBaseChange L B T T (H1Cotangent k L)).finrank_eq,
    Module.finrank_baseChange] at hH
  simp only [trdeg_eq_zero, map_zero, Nat.cast_zero] at hdim
  exact hH.symm.trans (Eq.trans (by lia) hΩ)

open IsLocalRing in
/-- Let `A` be a regular local algebra over a perfect field `R`, and `L / k` finite and purely
inseparable with `A ⊗[k] L` regular. Then `H₁(L_{B/A}) → B ⊗ Ω[A⁄R]`, for `B = A ⊗[k] L`, stays
injective after the base change to the residue field of `B`. -/
private lemma injective_delta_baseChange_of_regular_tensorProduct
    (R k A L : Type*) [Field R] [PerfectField R] [Field k] [CommRing A] [Field L]
    [Algebra R k] [Algebra R A] [Algebra k A] [IsScalarTower R k A]
    [Algebra k L] [Module.Finite k L] [IsPurelyInseparable k L]
    [IsRegularLocalRing A] [IsRegularRing (A ⊗[k] L)] :
    letI := isLocalRing_tensorProduct_of_isPurelyInseparable k A L
    Function.Injective ((H1Cotangent.δ R A (A ⊗[k] L)).baseChange (ResidueField (A ⊗[k] L))) := by
  let B := A ⊗[k] L
  have : IsLocalRing B := isLocalRing_tensorProduct_of_isPurelyInseparable k A L
  have : IsRegularLocalRing B := IsRegularLocalRing.of_isRegularRing_of_isLocalRing B
  have : IsLocalHom (algebraMap A B) := DCAG.LocalHom.isLocalHom_of_isIntegral A B
  let T := ResidueField B
  have hsame : (maximalIdeal A).spanFinrank = (maximalIdeal B).spanFinrank := by
    have h := ringKrullDim_tensorProduct_of_isPurelyInseparable k A L
    rw [← IsRegularLocalRing.spanFinrank_maximalIdeal (R := A),
      ← IsRegularLocalRing.spanFinrank_maximalIdeal (R := B)] at h
    exact_mod_cast h.symm
  obtain ⟨_, _, _, hrank⟩ := finrank_baseChange_h1Cotangent_eq k A L T
  let β := (mapBaseChange R A B).baseChange T
  have hβr : Function.Exact β ((KaehlerDifferential.map R A B B).baseChange T) :=
    lTensor_exact T (exact_mapBaseChange_map R A B) (KaehlerDifferential.map_surjective R A B)
  have : FiniteDimensional T (T ⊗[B] Ω[B⁄R] ⧸ β.range) := finiteDimensional_coker_of_exact _ _ hβr
  obtain ⟨_, hβ⟩ := index_baseChange_mapBaseChange_eq_zero R A B hsame
  refine injective_of_exact_of_finrank_eq _ β (lTensor_exact_of_flat_cokernel
    (H1Cotangent.δ R A B) (mapBaseChange R A B) (KaehlerDifferential.map R A B B)
    (H1Cotangent.exact_δ_mapBaseChange R A B) (exact_mapBaseChange_map R A B)
    (KaehlerDifferential.map_surjective R A B) T) ?_
  rw [LinearMap.index_eq_finrank_sub, finrank_coker_of_exact_of_surjective β _ hβr
    (LinearMap.lTensor_surjective T (KaehlerDifferential.map_surjective R A B))] at hβ
  exact (Nat.cast_injective (R := ℤ) (sub_eq_zero.mp hβ)).trans hrank.symm

/-- Let `k → A → B → T` and `k → L → B` be `R`-algebra maps with `B ⊗ H₁(L_{L/k}) = H₁(L_{B/A})`
after the base change to `T`, and let `T` be flat over `L`. If `T ⊗ H₁(L_{B/A}) → T ⊗ Ω[A⁄R]` is
injective, then an element of `T ⊗ Ω[k⁄R]` that vanishes in `T ⊗ Ω[A⁄R]` and in `T ⊗ Ω[L⁄R]` is
zero. -/
private lemma eq_zero_of_mapBaseChange_eq_zero (R k A L B T : Type*) [CommRing R] [CommRing k]
    [CommRing A] [CommRing L] [CommRing B] [CommRing T] [Algebra R k] [Algebra R A] [Algebra R L]
    [Algebra R B] [Algebra k A] [Algebra k L] [Algebra k B] [Algebra k T] [Algebra A B]
    [Algebra A T] [Algebra L B] [Algebra L T] [Algebra B T] [IsScalarTower R k A]
    [IsScalarTower R k L] [IsScalarTower R A B] [IsScalarTower k A B] [IsScalarTower k L B]
    [IsScalarTower k A T] [IsScalarTower k L T] [IsScalarTower A B T] [IsScalarTower L B T]
    [Module.Flat L T] (e : T ⊗[L] H1Cotangent k L ≃ₗ[T] T ⊗[B] H1Cotangent A B)
    (he : ∀ x, e (1 ⊗ₜ x) = 1 ⊗ₜ H1Cotangent.map k A L B x)
    (hd : Function.Injective ((H1Cotangent.δ R A B).baseChange T)) (v : T ⊗[k] Ω[k⁄R])
    (hv : (mapBaseChange R k A).baseChange T
      ((AlgebraTensorModule.cancelBaseChange k A T T Ω[k⁄R]).symm v) = 0)
    (hw : (mapBaseChange R k L).baseChange T
      ((AlgebraTensorModule.cancelBaseChange k L T T Ω[k⁄R]).symm v) = 0) : v = 0 := by
  let c := AlgebraTensorModule.cancelBaseChange k L T T Ω[k⁄R]
  let d := (AlgebraTensorModule.cancelBaseChange A B T T Ω[A⁄R]).toLinearMap.comp
    ((H1Cotangent.δ R A B).baseChange T)
  let f := ((mapBaseChange R k A).baseChange T).comp
    (AlgebraTensorModule.cancelBaseChange k A T T Ω[k⁄R]).symm.toLinearMap
  have hcomm : d.comp e.toLinearMap =
      f.comp (c.toLinearMap.comp ((H1Cotangent.δ R k L).baseChange T)) := by
    ext x
    change d (e (1 ⊗ₜ[L] x)) = f (c (1 ⊗ₜ[L] H1Cotangent.δ R k L x))
    simp only [d, he, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearMap.baseChange_tmul]
    rw [h1Cotangent_delta_naturality_square R k A L B]
    generalize H1Cotangent.δ R k L x = y
    induction y with
    | tmul a z => simp [c, f]
    | add x y hx hy => simpa [tmul_add] using congrArg₂ (· + ·) hx hy
  obtain ⟨x, hx⟩ := (Module.Flat.lTensor_exact T (H1Cotangent.exact_δ_mapBaseChange R k L)
    (c.symm v)).mp hw
  have hcx : c ((H1Cotangent.δ R k L).baseChange T x) = v :=
    (congrArg c hx).trans (c.apply_symm_apply v)
  have hdx : d (e x) = 0 := (DFunLike.congr_fun hcomm x).trans ((congrArg f hcx).trans hv)
  have hx0 : x = 0 := e.injective ((hd ((AlgebraTensorModule.cancelBaseChange A B T T _).injective
    (hdx.trans (map_zero _).symm |>.trans (congrArg _ (map_zero _).symm)))).trans (map_zero e).symm)
  rw [← hcx, hx0, map_zero, map_zero]

open IsLocalRing in
/-- Let `A` be a regular local algebra over a perfect field `R`, and `L / k` finite and purely
inseparable with `A ⊗[k] L` regular and residue field `T`. An element of `T ⊗ Ω[k⁄R]` that vanishes
in `T ⊗ Ω[A⁄R]` and in `T ⊗ Ω[L⁄R]` is zero. -/
private lemma eq_zero_of_mapBaseChange_eq_zero_of_regular_tensorProduct
    (R k A L : Type*) [Field R] [PerfectField R] [Field k] [CommRing A] [Field L]
    [Algebra R k] [Algebra R A] [Algebra k A] [IsScalarTower R k A]
    [Algebra k L] [Algebra R L] [IsScalarTower R k L]
    [Module.Finite k L] [IsPurelyInseparable k L]
    [IsRegularLocalRing A] [IsRegularRing (A ⊗[k] L)] :
    letI := isLocalRing_tensorProduct_of_isPurelyInseparable k A L
    letI : Algebra L (A ⊗[k] L) := Algebra.TensorProduct.rightAlgebra
    let T := ResidueField (A ⊗[k] L)
    ∀ v : T ⊗[k] Ω[k⁄R],
      (mapBaseChange R k A).baseChange T
        ((AlgebraTensorModule.cancelBaseChange k A T T Ω[k⁄R]).symm v) = 0 →
      (mapBaseChange R k L).baseChange T
        ((AlgebraTensorModule.cancelBaseChange k L T T Ω[k⁄R]).symm v) = 0 → v = 0 := by
  let B := A ⊗[k] L
  have : IsLocalRing B := isLocalRing_tensorProduct_of_isPurelyInseparable k A L
  let : Algebra L B := Algebra.TensorProduct.rightAlgebra
  have : IsScalarTower R k B := IsScalarTower.to₁₂₄ R k A B
  have : IsScalarTower R L B := IsScalarTower.to₁₃₄ R k L B
  have hbc : IsBaseChange B (H1Cotangent.map k A L B) :=
    isBaseChange_h1Cotangent_tensorProduct k L A
  exact eq_zero_of_mapBaseChange_eq_zero R k A L B (ResidueField B)
    ((AlgebraTensorModule.cancelBaseChange L B _ _ (H1Cotangent k L)).symm.trans
      (hbc.equiv.baseChange B _ _ _))
    (fun x ↦ by simp [hbc.equiv_tmul])
    (injective_delta_baseChange_of_regular_tensorProduct R k A L)

/-- For finitely many elements of `k` there is a finite extension of `k` in `k^{1/p}` that contains
their `p`-th roots. -/
private lemma exists_finite_first_root_extension
    (p : ℕ) [Fact p.Prime] (k : Type u) [Field k] [CharP k p]
    [Algebra k (PerfectClosure k p)] (s : Finset k) :
    ∃ L : IntermediateField k (PerfectClosure k p), FiniteDimensional k L ∧
      (∀ x : L, (x : PerfectClosure k p) ^ p ∈ Set.range (algebraMap k (PerfectClosure k p))) ∧
      (∀ a ∈ s, ∃ b : L, b ^ p = algebraMap k L a) := by
  classical
  let E := PerfectClosure k p
  let b : k → E := fun a ↦ (frobeniusEquiv E p).symm (algebraMap k E a)
  have hb (a : k) : b a ^ p = algebraMap k E a :=
    (frobeniusEquiv E p).apply_symm_apply (algebraMap k E a)
  let U : IntermediateField k E :=
    { (algebraMap k E).fieldRange.comap (frobenius E p) with
      algebraMap_mem' := fun a ↦ ⟨a ^ p, by simp [frobenius_def]⟩ }
  let L := IntermediateField.adjoin k (b '' (s : Set k))
  have hle : L ≤ U := IntermediateField.adjoin_le_iff.mpr (by
    rintro _ ⟨a, ha, rfl⟩
    exact ⟨a, (hb a).symm⟩)
  have hfin : FiniteDimensional k L := IntermediateField.finiteDimensional_adjoin (by
    rintro _ ⟨a, ha, rfl⟩
    exact IsIntegral.of_pow (Fact.out : p.Prime).pos (hb a ▸ isIntegral_algebraMap))
  refine ⟨L, hfin, fun x ↦ hle x.2, fun a ha ↦ ?_⟩
  exact ⟨⟨b a, IntermediateField.subset_adjoin k _ ⟨a, ha, rfl⟩⟩, Subtype.val_injective (hb a)⟩

/-- An extension of `k` whose elements have their `p`-th powers in `k` is purely inseparable. -/
private lemma isPurelyInseparable_of_first_root_extension
    (p : ℕ) [Fact p.Prime] (k E : Type*) [Field k] [CharP k p] [Field E] [Algebra k E]
    (L : IntermediateField k E)
    (h : ∀ x : L, (x : E) ^ p ∈ Set.range (algebraMap k E)) :
    IsPurelyInseparable k L := by
  apply (isPurelyInseparable_iff_pow_mem k p).mpr
  intro x
  obtain ⟨a, ha⟩ := h x
  refine ⟨1, a, ?_⟩
  apply Subtype.val_injective
  change algebraMap k E a = (x : E) ^ (p ^ 1)
  simpa only [pow_one] using ha

/-- Every element of `K ⊗[k] Ω[k⁄R]` is a sum of elements `x_a ⊗ da`. -/
private lemma exists_finsupp_sum_tmul_D_eq (R k K : Type*) [CommRing R] [CommRing k] [CommRing K]
    [Algebra R k] [Algebra k K] (u : K ⊗[k] Ω[k⁄R]) :
    ∃ c : k →₀ K, (c.sum fun a x ↦ x ⊗ₜ[k] D R k a) = u := by
  have h : Submodule.span K (Set.range fun a : k ↦ (1 : K) ⊗ₜ[k] D R k a) = ⊤ := by
    simpa only [Submodule.baseChange_span, Submodule.baseChange_top, ← Set.range_comp,
      Function.comp_def, TensorProduct.mk_apply] using
      congrArg (Submodule.baseChange K) (span_range_derivation R k)
  obtain ⟨c, hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp (h.ge (Submodule.mem_top (x := u)))
  exact ⟨c, by simpa [smul_tmul'] using hc⟩

/-- The differential of a `p`-th power is zero in characteristic `p`. -/
private lemma D_pow_char_eq_zero (R L : Type*) [CommRing R] [CommRing L] [Algebra R L] (p : ℕ)
    [CharP L p] (b : L) : D R L (b ^ p) = 0 := by
  rw [Derivation.leibniz_pow, ← Nat.cast_smul_eq_nsmul L, CharP.cast_eq_zero, zero_smul]

/-- For `k → A → K → T`, the map `T ⊗ Ω[k⁄R] → T ⊗ Ω[A⁄R]` is the base change of
`K ⊗ Ω[k⁄R] → K ⊗ Ω[A⁄R]`. -/
private lemma mapBaseChange_baseChange_cancelBaseChange (R k A K T : Type*) [CommRing R]
    [CommRing k] [CommRing A] [CommRing K] [CommRing T] [Algebra R k] [Algebra R A] [Algebra k A]
    [Algebra k K] [Algebra k T] [Algebra A K] [Algebra A T] [Algebra K T] [IsScalarTower R k A]
    [IsScalarTower k A K] [IsScalarTower k A T] [IsScalarTower k K T] [IsScalarTower A K T]
    (x : K ⊗[k] Ω[k⁄R]) :
    (mapBaseChange R k A).baseChange T ((AlgebraTensorModule.cancelBaseChange k A T T Ω[k⁄R]).symm
        (AlgebraTensorModule.cancelBaseChange k K T T Ω[k⁄R] (1 ⊗ₜ x))) =
      AlgebraTensorModule.cancelBaseChange A K T T Ω[A⁄R] (1 ⊗ₜ (mapBaseChange R k A).baseChange K
        ((AlgebraTensorModule.cancelBaseChange k A K K Ω[k⁄R]).symm x)) := by
  induction x with
  | tmul a z => simp
  | add x y hx hy => simpa [tmul_add] using congrArg₂ (· + ·) hx hy

/-- The image in `T ⊗ Ω[L⁄R]` of a sum of elements `x_a ⊗ da`, for `a ∈ k`, is zero if `da = 0` in
`Ω[L⁄R]` for these `a`. -/
private lemma mapBaseChange_eq_zero_of_D_eq_zero (R k L K T : Type*) [CommRing R] [CommRing k]
    [CommRing L] [CommRing K] [CommRing T] [Algebra R k] [Algebra R L] [Algebra k L] [Algebra k K]
    [Algebra k T] [Algebra L T] [Algebra K T] [IsScalarTower R k L] [IsScalarTower k L T]
    [IsScalarTower k K T] {c : k →₀ K} {u : K ⊗[k] Ω[k⁄R]}
    (hc : (c.sum fun a x ↦ x ⊗ₜ[k] D R k a) = u)
    (h : ∀ a ∈ c.support, D R L (algebraMap k L a) = 0) :
    (mapBaseChange R k L).baseChange T ((AlgebraTensorModule.cancelBaseChange k L T T Ω[k⁄R]).symm
      (AlgebraTensorModule.cancelBaseChange k K T T Ω[k⁄R] (1 ⊗ₜ u))) = 0 := by
  rw [← hc, Finsupp.sum, tmul_sum, map_sum, map_sum, map_sum]
  exact Finset.sum_eq_zero fun a ha ↦ by simp [h a ha]

open IsLocalRing in
/-- Let `A` be a regular local algebra over a perfect field `R`, with residue field `κ`, and `L / k`
finite and purely inseparable with `A ⊗[k] L` regular. Let `u` be a sum of elements `x_a ⊗ da` of
`κ ⊗ Ω[k⁄R]` with `da = 0` in `Ω[L⁄R]`. If `u` vanishes in `κ ⊗ Ω[A⁄R]`, then it is zero. -/
private lemma eq_zero_of_mapBaseChange_eq_zero_of_D_eq_zero
    (R k A L : Type*) [Field R] [PerfectField R] [Field k] [CommRing A] [Field L]
    [Algebra R k] [Algebra R A] [Algebra k A] [IsScalarTower R k A]
    [Algebra k L] [Algebra R L] [IsScalarTower R k L] [Module.Finite k L] [IsPurelyInseparable k L]
    [IsRegularLocalRing A] [IsRegularRing (A ⊗[k] L)] {c : k →₀ ResidueField A}
    {u : ResidueField A ⊗[k] Ω[k⁄R]} (hc : (c.sum fun a x ↦ x ⊗ₜ[k] D R k a) = u)
    (h : ∀ a ∈ c.support, D R L (algebraMap k L a) = 0)
    (hu : (mapBaseChange R k A).baseChange (ResidueField A)
      ((AlgebraTensorModule.cancelBaseChange k A (ResidueField A) (ResidueField A)
        Ω[k⁄R]).symm u) = 0) : u = 0 := by
  let B := A ⊗[k] L
  have : IsLocalRing B := isLocalRing_tensorProduct_of_isPurelyInseparable k A L
  have : IsLocalHom (algebraMap A B) := DCAG.LocalHom.isLocalHom_of_isIntegral A B
  let : Algebra L B := Algebra.TensorProduct.rightAlgebra
  let K := ResidueField A
  let T := ResidueField B
  let e := AlgebraTensorModule.cancelBaseChange k K T T Ω[k⁄R]
  have he : e (1 ⊗ₜ u) = 0 := by
    refine eq_zero_of_mapBaseChange_eq_zero_of_regular_tensorProduct R k A L _ ?_
      (mapBaseChange_eq_zero_of_D_eq_zero R k L K T hc h)
    refine (mapBaseChange_baseChange_cancelBaseChange R k A K T u).trans ?_
    exact (congrArg (fun z ↦ AlgebraTensorModule.cancelBaseChange A K T T Ω[A⁄R] (1 ⊗ₜ z)) hu).trans
      (by rw [tmul_zero, map_zero])
  exact Module.Flat.tensorProduct_mk_injective K _ T
    ((e.injective (he.trans (map_zero e).symm)).trans (tmul_zero _ _).symm)

open IsLocalRing in
/-- Let `A` be a local algebra over a field `k` of characteristic `p` such that `A ⊗[k] L` is
regular for every finite extension `L` of `k` in `k^{1/p}`. Then `κ ⊗ Ω[k⁄𝔽_p] → κ ⊗ Ω[A⁄𝔽_p]` is
injective for the residue field `κ` of `A`. -/
private lemma injective_mapBaseChange_of_first_root_baseChange
    (p : ℕ) [Fact p.Prime] (k : Type u) (A : Type v)
    [Field k] [CharP k p] [CommRing A] [Algebra k A] [IsLocalRing A]
    [Algebra (ZMod p) k] [Algebra (ZMod p) A] [IsScalarTower (ZMod p) k A]
    [Algebra k (PerfectClosure k p)]
    (hreg : ∀ (L : IntermediateField k (PerfectClosure k p)),
      FiniteDimensional k L →
      (∀ x : L, (x : PerfectClosure k p) ^ p ∈ Set.range (algebraMap k (PerfectClosure k p))) →
      IsRegularRing (A ⊗[k] L)) :
    Function.Injective ((mapBaseChange (ZMod p) k A).baseChange (ResidueField A)) := by
  have : IsRegularLocalRing A := isRegularLocalRing_of_first_root_baseChange p k A hreg
  let K := ResidueField A
  let c := AlgebraTensorModule.cancelBaseChange k A K K Ω[k⁄ZMod p]
  refine LinearMap.ker_eq_bot.mp (LinearMap.ker_eq_bot'.mpr fun u hu ↦ ?_)
  obtain ⟨x, hx⟩ := exists_finsupp_sum_tmul_D_eq (ZMod p) k K (c u)
  obtain ⟨L, hLfin, hLroot, hroots⟩ := exists_finite_first_root_extension p k x.support
  have : IsPurelyInseparable k L := isPurelyInseparable_of_first_root_extension p k _ L hLroot
  have : IsRegularRing (A ⊗[k] L) := hreg L hLfin hLroot
  let : Algebra (ZMod p) L := ((algebraMap k L).comp (algebraMap (ZMod p) k)).toAlgebra
  have : IsScalarTower (ZMod p) k L := IsScalarTower.of_algebraMap_eq' rfl
  have : CharP L p := charP_of_injective_algebraMap (algebraMap k L).injective p
  have h := eq_zero_of_mapBaseChange_eq_zero_of_D_eq_zero (ZMod p) k A L hx
    (fun a ha ↦ by
      obtain ⟨b, hb⟩ := hroots a ha
      rw [← hb, D_pow_char_eq_zero])
    (by rw [c.symm_apply_apply, hu])
  exact c.injective (h.trans (map_zero c).symm)

/-- Let `A` be a Noetherian local algebra over a field `k` of positive characteristic `p`.
The following are equivalent:

1. `A` is geometrically regular over `k`;
2. `A ⊗[k] k'` is regular for every finite intermediate field `k'` of `k¹ᵖ`;
3. `A` is regular and the canonical map from `H¹(L_(K/k))` to `𝔪/𝔪²` is injective;
4. `A` is regular and the canonical map from `Ω[k/ZMod p] ⊗[k] K` to
   `Ω[A/ZMod p] ⊗[A] K` is injective,

where `K` is the residue field of `A`. -/
@[stacks 07E5, ega "0 22.5.8" "b) ⇔ b'), char p"]
theorem geometricallyRegular_tfae
    (p : ℕ) [Fact p.Prime] (k : Type u) (A : Type v)
    [Field k] [CharP k p] [CommRing A] [Algebra k A]
    [IsNoetherianRing A] [IsLocalRing A] :
    letI : Algebra (ZMod p) k := ZMod.algebra k p
    letI : Algebra (ZMod p) A :=
      ((algebraMap k A).comp (algebraMap (ZMod p) k)).toAlgebra
    letI : IsScalarTower (ZMod p) k A := IsScalarTower.of_algebraMap_eq' rfl
    letI : Algebra k (PerfectClosure k p) := (PerfectClosure.of k p).toAlgebra
    List.TFAE [
      Algebra.IsGeometricallyRegular k A,
      (∀ (k' : IntermediateField k (PerfectClosure k p)),
        FiniteDimensional k k' →
        (∀ x : k', (x : PerfectClosure k p) ^ p ∈
          Set.range (algebraMap k (PerfectClosure k p))) →
        IsRegularRing (A ⊗[k] k')),
      IsRegularLocalRing A ∧
        Function.Injective
          (Algebra.H1Cotangent.map k A (IsLocalRing.ResidueField A)
            (IsLocalRing.ResidueField A)),
      IsRegularLocalRing A ∧
        Function.Injective
          ((KaehlerDifferential.mapBaseChange (ZMod p) k A).baseChange
            (IsLocalRing.ResidueField A))] := by
  let : Algebra (ZMod p) k := ZMod.algebra k p
  let : Algebra (ZMod p) A :=
    ((algebraMap k A).comp (algebraMap (ZMod p) k)).toAlgebra
  have : IsScalarTower (ZMod p) k A := IsScalarTower.of_algebraMap_eq' rfl
  let : Algebra k (PerfectClosure k p) := (PerfectClosure.of k p).toAlgebra
  tfae_have 1 → 2 := by
    intro h L hfin _
    have : Algebra.IsGeometricallyRegular k A := h
    have : FiniteDimensional k L := hfin
    have : IsRegularRing (L ⊗[k] A) :=
      Algebra.isRegularRing_tensorProduct_of_isGeometricallyRegular k A L
    exact IsRegularRing.of_ringEquiv (Algebra.TensorProduct.comm k L A).toRingEquiv
  tfae_have 2 → 4 := by
    intro h
    exact ⟨isRegularLocalRing_of_first_root_baseChange p k A h,
      injective_mapBaseChange_of_first_root_baseChange p k A h⟩
  tfae_have 3 → 1 := by
    rintro ⟨_, hinj⟩
    exact geometricallyRegular_of_spanFinrank_tensorProduct_le k A fun L _ _ _ _ ↦
      spanFinrank_tensorProduct_le_of_injective_h1Cotangent_map k A L hinj
  tfae_have 3 ↔ 4 := and_congr_right fun _ ↦
    h1Cotangent_map_injective_iff_of_perfectField (ZMod p) k A (IsLocalRing.ResidueField A)
  tfae_finish

end
