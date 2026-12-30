/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/Smooth/RegularLocalRing/SeparableResidueRegular.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: names of modules.
-/
module

import Mathlib.RingTheory.RegularLocalRing.Polynomial
import Mathlib.RingTheory.Finiteness.ModuleFinitePresentation
import Mathlib.FieldTheory.SeparablyGenerated
import Mathlib.RingTheory.Smooth.Local
import Mathlib.Tactic.Monotonicity.Lemmas

import Preliminaries.CommutativeAlgebra.Kaehler.BaseChange
import Preliminaries.CommutativeAlgebra.Smooth.CotangentAtMaximalIdeal
public import Preliminaries.CommutativeAlgebra.Separable.PerfectField
public import Preliminaries.CommutativeAlgebra.RegularLocalRing.FlatLocalHom
public import Preliminaries.CommutativeAlgebra.KrullDimension.BaseChange
public import Preliminaries.CommutativeAlgebra.RingHom.FinitePresentation
public import Preliminaries.CommutativeAlgebra.Syntomic.Defs
public import Preliminaries.CommutativeAlgebra.Smooth.LocusBaseChange
public import Preliminaries.CommutativeAlgebra.Separable.Defs
import Preliminaries.Tags.EgaSgaAttribute
public import Preliminaries.CommutativeAlgebra.Smooth.RegularLocalRing.LocalDimensionCriterion

/-!
# Smoothness at a point with separable residue field

## Main results

* `Algebra.isSmoothAt_iff_isRegularLocalRing`: if `κ(𝔮)` is separable over the field `k`, a
  `k`-algebra `S` of finite type is smooth at `𝔮` if and only if `S_𝔮` is regular.

## References

* [Stacks Project, Tag 00P1](https://stacks.math.columbia.edu/tag/00P1)
* [Stacks Project, Tag 00RT](https://stacks.math.columbia.edu/tag/00RT)
* [Stacks Project, Tag 00RU](https://stacks.math.columbia.edu/tag/00RU)
* [Stacks Project, Tag 00TT](https://stacks.math.columbia.edu/tag/00TT)
* [Stacks Project, Tag 00TU](https://stacks.math.columbia.edu/tag/00TU)
* [Stacks Project, Tag 00TV](https://stacks.math.columbia.edu/tag/00TV)
* [Stacks Project, Tag 030O](https://stacks.math.columbia.edu/tag/030O)
-/

@[expose] public section

@[expose] public section

open Module TensorProduct KaehlerDifferential IsLocalRing

/-- **Dimension count for a right-exact sequence.** If `M →ₗ N →ₗ P` is exact with `N →ₗ P`
surjective, then `dim N ≤ dim M + dim P`. The left-hand map is only asked to be `R`-linear for a
ring `R` mapping onto the field `κ` of scalars: such a map between `κ`-modules is automatically
`κ`-linear, by `LinearMap.extendScalarsOfSurjective`. -/
private theorem finrank_le_add_of_exact {R κ M N P : Type*} [CommRing R] [Field κ] [Algebra R κ]
    [AddCommGroup M] [Module R M] [Module κ M] [IsScalarTower R κ M] [Module.Finite κ M]
    [AddCommGroup N] [Module R N] [Module κ N] [IsScalarTower R κ N] [Module.Finite κ N]
    [AddCommGroup P] [Module κ P] (hRκ : Function.Surjective (algebraMap R κ))
    {f : M →ₗ[R] N} {g : N →ₗ[κ] P} (hfg : Function.Exact f g) (hg : Function.Surjective g) :
    finrank κ N ≤ finrank κ M + finrank κ P := by
  have hker : LinearMap.ker g = LinearMap.range (f.extendScalarsOfSurjective hRκ) :=
    LinearMap.exact_iff.mp hfg
  have h1 : finrank κ (LinearMap.ker g) ≤ finrank κ M := by
    rw [hker]; exact LinearMap.finrank_range_le _
  have h2 : finrank κ (N ⧸ LinearMap.ker g) = finrank κ P :=
    LinearEquiv.finrank_eq (g.quotKerEquivOfSurjective hg)
  have h3 := Submodule.finrank_quotient_add_finrank (R := κ) (LinearMap.ker g)
  omega

/-- The fibre at a prime of the module of differentials may be computed on the localization:
if `R` is a localization of the `k`-algebra `S` and `κ` is an `R`-algebra which is a field, then
`κ ⊗_S Ω_{S/k}` and `κ ⊗_R Ω_{R/k}` have the same dimension over `κ`. This is Stacks 00RT (2),
`omega_localization_total`, read after base change to `κ`. -/
private theorem finrank_tensor_kaehlerDifferential_eq_of_isLocalization
    (k S R κ : Type*) [Field k] [CommRing S] [CommRing R] [Field κ]
    [Algebra k S] [Algebra k R] [Algebra S R] [IsScalarTower k S R]
    (M : Submonoid S) [IsLocalization M R]
    [Algebra S κ] [Algebra R κ] [IsScalarTower S R κ] :
    finrank κ (κ ⊗[S] Ω[S⁄k]) = finrank κ (κ ⊗[R] Ω[R⁄k]) := by
  have hbc : IsBaseChange R (KaehlerDifferential.map k k S R) :=
    (isLocalizedModule_iff_isBaseChange M R _).mp (omega_localization_total k S M R)
  exact (LinearEquiv.finrank_eq
    ((AlgebraTensorModule.congr (LinearEquiv.refl κ κ) hbc.equiv.symm).trans
      (AlgebraTensorModule.cancelBaseChange S R κ κ Ω[S⁄k]))).symm

/-- **The conormal estimate.** For a Noetherian local `k`-algebra `R` with residue field `κ`, the
fibre `κ ⊗_R Ω_{R/k}` has dimension at most `dim_κ 𝔪/𝔪² + dim_κ Ω_{κ/k}`. This is exactness of
the conormal sequence of Stacks 00RU; the source's equality would in addition need injectivity on
`𝔪/𝔪²`, which is Stacks 00TU. -/
private theorem finrank_tensor_kaehlerDifferential_le_cotangentSpace_add
    (k R : Type*) [Field k] [CommRing R] [IsLocalRing R] [IsNoetherianRing R] [Algebra k R]
    [Module.Finite R Ω[R⁄k]] :
    finrank (ResidueField R) (ResidueField R ⊗[R] Ω[R⁄k]) ≤
      finrank (ResidueField R) (CotangentSpace R)
        + finrank (ResidueField R) Ω[ResidueField R⁄k] := by
  have hsurj : Function.Surjective (algebraMap R (ResidueField R)) := Ideal.Quotient.mk_surjective
  -- `kerCotangentToTensor` lives on `RingHom.ker (R → κ)`, which is `𝔪` only propositionally.
  obtain ⟨d, hd⟩ : ∃ d : (maximalIdeal R).Cotangent →ₗ[R] ResidueField R ⊗[R] Ω[R⁄k],
      Function.Exact d (mapBaseChange k R (ResidueField R)) := by
    rw [show maximalIdeal R = RingHom.ker (algebraMap R (ResidueField R)) from Ideal.mk_ker.symm]
    refine ⟨kerCotangentToTensor k R _, fun y ↦ ?_⟩
    rw [Set.mem_range, ← LinearMap.mem_range, range_kerCotangentToTensor k R _ hsurj]
    exact Iff.rfl
  exact finrank_le_add_of_exact hsurj hd (mapBaseChange_surjective k R _ hsurj)

/-- The module of differentials of an algebra is spanned by the differentials of any set of
algebra generators: if `Algebra.adjoin R s = ⊤` then `Ω[S⁄R]` is spanned over `S` by `d s`. -/
@[ega "0 20.4.7"]
private theorem KaehlerDifferential.span_image_D_of_adjoin_eq_top
    {R S : Type*} [CommRing R] [CommRing S] [Algebra R S] {s : Set S}
    (hs : Algebra.adjoin R s = ⊤) :
    Submodule.span S (KaehlerDifferential.D R S '' s) = ⊤ := by
  set N := Submodule.span S (KaehlerDifferential.D R S '' s)
  -- `d` composed with `Ω[S⁄R] → Ω[S⁄R]/N` is a derivation vanishing on `s`, hence on `adjoin R s`.
  have h0 : Set.EqOn (N.mkQ.compDer (KaehlerDifferential.D R S)) 0 s := fun x hx ↦ by
    simpa [Submodule.Quotient.mk_eq_zero] using
      (Submodule.subset_span ⟨x, hx, rfl⟩ : KaehlerDifferential.D R S x ∈ N)
  have h := Derivation.eqOn_adjoin (D1 := N.mkQ.compDer (KaehlerDifferential.D R S)) (D2 := 0) h0
  rw [eq_top_iff, ← span_range_derivation R S, Submodule.span_le]
  rintro x ⟨y, rfl⟩
  simpa [Submodule.Quotient.mk_eq_zero] using h (hs ▸ Algebra.mem_top (R := R) (x := y))

open scoped IntermediateField.algebraAdjoinAdjoin in
/-- The differentials of the subextension `k(s) ⊆ K` generated by a set `s` are spanned by the
differentials of the elements of `s`: `k(s)` is the fraction field of `k[s]`, and differentials
localize. -/
private theorem KaehlerDifferential.span_range_map_D_adjoin_eq_top
    {k K : Type*} [Field k] [Field K] [Algebra k K] (s : Set K) :
    Submodule.span (IntermediateField.adjoin k s)
      (Set.range fun x : s => KaehlerDifferential.map k k (Algebra.adjoin k s)
        (IntermediateField.adjoin k s)
          (KaehlerDifferential.D k (Algebra.adjoin k s) ⟨(x : K), Algebra.subset_adjoin x.2⟩)) =
      ⊤ := by
  set A := Algebra.adjoin k s
  set L := IntermediateField.adjoin k s
  have hι : (Set.range fun x : s ↦ (⟨(x : K), Algebra.subset_adjoin x.2⟩ : A))
      = ((↑) : A → K) ⁻¹' s :=
    Set.eq_of_subset_of_subset (fun _ ⟨x, hx⟩ ↦ hx ▸ x.2) fun a ha ↦ ⟨⟨a, ha⟩, rfl⟩
  rw [show (Set.range fun x : s ↦ KaehlerDifferential.map k k A L
        (KaehlerDifferential.D k A ⟨(x : K), Algebra.subset_adjoin x.2⟩))
      = KaehlerDifferential.map k k A L '' (KaehlerDifferential.D k A '' (((↑) : A → K) ⁻¹' s)) by
    rw [← hι, ← Set.range_comp, ← Set.range_comp]; rfl]
  exact _root_.span_eq_top_of_isLocalizedModule L (nonZeroDivisors A) _
    (span_image_D_of_adjoin_eq_top Algebra.adjoin_adjoin_coe_preimage)

/-- Differentials do not grow along a separable algebraic extension: if `K/L` is separable
algebraic then `dim_K Ω_{K/k} ≤ dim_L Ω_{L/k}`. Indeed `K` is formally unramified over `L`, so
`Ω_{K/L} = 0` and the exact sequence `K ⊗_L Ω_{L/k} → Ω_{K/k} → Ω_{K/L} → 0` of Stacks 00RU makes
`Ω_{K/k}` a quotient of `K ⊗_L Ω_{L/k}`. -/
private theorem finrank_kaehlerDifferential_le_of_isSeparable (k L K : Type*) [Field k] [Field L]
    [Field K] [Algebra k L] [Algebra k K] [Algebra L K] [IsScalarTower k L K]
    [Algebra.IsSeparable L K] [Module.Finite L Ω[L⁄k]] :
    finrank K Ω[K⁄k] ≤ finrank L Ω[L⁄k] := by
  have : Algebra.FormallyUnramified L K := Algebra.FormallyUnramified.of_isSeparable L K
  have : Subsingleton Ω[K⁄L] := Algebra.FormallyUnramified.subsingleton_kaehlerDifferential
  have hsurj : Function.Surjective (KaehlerDifferential.mapBaseChange k L K) :=
    fun x ↦ (KaehlerDifferential.exact_mapBaseChange_map k L K x).mp (Subsingleton.elim _ _)
  calc finrank K Ω[K⁄k] ≤ finrank K (K ⊗[L] Ω[L⁄k]) :=
        LinearMap.finrank_le_finrank_of_surjective hsurj
    _ = finrank L Ω[L⁄k] := Module.finrank_baseChange ..

open scoped IntermediateField.algebraAdjoinAdjoin in
/-- A separating transcendence basis `s` of `K/k` bounds the dimension of the differentials by the
transcendence degree: `Ω_{L/k}` is spanned by the `#s` differentials of the elements of `s`, where
`L = k(s)`, and `K` is separable algebraic over `L`, so `Ω_{K/k}` is no bigger. -/
private theorem finrank_kaehlerDifferential_le_trdeg_of_isTranscendenceBasis
    {k K : Type*} [Field k] [Field K] [Algebra k K] {s : Set K}
    (hs : IsTranscendenceBasis k ((↑) : s → K))
    (hsep : Algebra.IsSeparable (IntermediateField.adjoin k s) K) :
    (finrank K Ω[K⁄k] : ℕ∞) ≤ Cardinal.toENat (Algebra.trdeg k K) := by
  rcases Set.finite_or_infinite s with hfin | hinf
  · have := hfin.fintype
    set L := IntermediateField.adjoin k s
    have hspanL := KaehlerDifferential.span_range_map_D_adjoin_eq_top (k := k) s
    have : Module.Finite L Ω[L⁄k] :=
      Module.finite_def.mpr (Submodule.fg_def.mpr ⟨_, Set.finite_range _, hspanL⟩)
    calc (finrank K Ω[K⁄k] : ℕ∞)
        ≤ (Fintype.card s : ℕ∞) :=
          Nat.cast_le.mpr ((finrank_kaehlerDifferential_le_of_isSeparable k L K).trans
            (finrank_le_of_span_eq_top hspanL))
      _ = Cardinal.toENat (Algebra.trdeg k K) := by rw [← hs.cardinalMk_eq_trdeg]; simp
  · rw [← hs.cardinalMk_eq_trdeg,
      Cardinal.toENat_eq_top.mpr (Cardinal.infinite_iff.mp hinf.to_subtype)]
    exact le_top

/-- Separable generation, Definition 030O (1), only depends on the extension up to isomorphism:
a separating transcendence basis transports along an isomorphism `K ≃ₐ[k] K'`. -/
private theorem Algebra.IsSeparablyGenerated.of_algEquiv {k K K' : Type*} [Field k] [Field K]
    [Field K'] [Algebra k K] [Algebra k K'] [Algebra.IsSeparablyGenerated k K] (e : K ≃ₐ[k] K') :
    Algebra.IsSeparablyGenerated k K' := by
  obtain ⟨s, hs, hsep⟩ :=
    Algebra.IsSeparablyGenerated.isSeparable (k := k) (K := K)
  have hmap : (IntermediateField.adjoin k s).map (e : K →ₐ[k] K')
      = IntermediateField.adjoin k (e '' s) := IntermediateField.adjoin_map k s _
  refine ⟨e '' s, (e.isTranscendenceBasis hs).to_subtype_range'
    (by rw [Set.range_comp, Subtype.range_coe]), ?_⟩
  exact Algebra.IsSeparable.of_equiv_equiv
    ((IntermediateField.intermediateFieldMap e (IntermediateField.adjoin k s)).trans
      (IntermediateField.equivOfEq hmap)).toRingEquiv e.toRingEquiv (by ext x; rfl)

/-- For a finitely generated separable field extension `K/k` — separability in the sense of
Definition 030O (2) — the module of differentials has dimension at most the transcendence degree.
The extension is one of its own finitely generated subextensions, so separable generation of `⊤`
transports to `K`. -/
private theorem finrank_kaehlerDifferential_le_trdeg (k K : Type*) [Field k] [Field K]
    [Algebra k K] [Algebra.EssFiniteType k K] [Algebra.IsSeparableExtension k K] :
    (finrank K Ω[K⁄k] : ℕ∞) ≤ Cardinal.toENat (Algebra.trdeg k K) := by
  have : Algebra.EssFiniteType k (⊤ : IntermediateField k K) :=
    (Algebra.EssFiniteType.iff_of_algEquiv
      (IntermediateField.topEquiv (F := k) (E := K))).mpr inferInstance
  have : Algebra.IsSeparablyGenerated k K :=
    .of_algEquiv (IntermediateField.topEquiv (F := k) (E := K))
  obtain ⟨s, hs, hsep⟩ :=
    Algebra.IsSeparablyGenerated.isSeparable (k := k) (K := K)
  exact finrank_kaehlerDifferential_le_trdeg_of_isTranscendenceBasis hs hsep

/-- **The fibre estimate that carries Stacks 00TV.** For a prime `𝔮` of a finite type `k`-algebra
`S` whose residue field is separable over `k` and whose local ring is regular,
`dim_κ (κ ⊗_S Ω_{S/k}) ≤ height 𝔮 + trdeg_k κ(𝔮)`. By Lemma 00P1 the right-hand side is the local
dimension `dim_𝔮 S`, so this is the second condition of Lemma 00TT. -/
private theorem finrank_tensor_kaehlerDifferential_le_height_add_trdeg
    {k S : Type*} [Field k] [CommRing S] [Algebra k S] [Algebra.FiniteType k S] (I : Ideal S)
    [I.IsPrime] [Algebra.IsSeparableExtension k I.ResidueField]
    (hreg : IsRegularLocalRing (Localization.AtPrime I)) :
    (finrank I.ResidueField (I.ResidueField ⊗[S] Ω[S⁄k]) : ℕ∞)
      ≤ I.height + Cardinal.toENat (Algebra.trdeg k I.ResidueField) := by
  have : IsNoetherianRing (Localization.AtPrime I) := hreg.toIsNoetherian
  have : Algebra.EssFiniteType k (Localization.AtPrime I) :=
    Algebra.EssFiniteType.comp k S (Localization.AtPrime I)
  have : Algebra.EssFiniteType k I.ResidueField :=
    Algebra.EssFiniteType.comp k (Localization.AtPrime I) I.ResidueField
  have hdim : (finrank I.ResidueField (CotangentSpace (Localization.AtPrime I)) : ℕ∞)
      = I.height := by
    have h := (IsRegularLocalRing.iff_finrank_cotangentSpace (Localization.AtPrime I)).mp hreg
    rw [IsLocalization.AtPrime.ringKrullDim_eq_height I (Localization.AtPrime I)] at h
    exact_mod_cast h
  rw [finrank_tensor_kaehlerDifferential_eq_of_isLocalization k S (Localization.AtPrime I)
    I.ResidueField I.primeCompl]
  calc (finrank I.ResidueField
          (I.ResidueField ⊗[Localization.AtPrime I] Ω[Localization.AtPrime I⁄k]) : ℕ∞)
      ≤ (finrank I.ResidueField (CotangentSpace (Localization.AtPrime I)) : ℕ∞)
          + (finrank I.ResidueField Ω[I.ResidueField⁄k] : ℕ∞) := by
        exact_mod_cast finrank_tensor_kaehlerDifferential_le_cotangentSpace_add k
          (Localization.AtPrime I)
    _ ≤ I.height + Cardinal.toENat (Algebra.trdeg k I.ResidueField) := by
        rw [hdim]; exact add_le_add le_rfl (finrank_kaehlerDifferential_le_trdeg k I.ResidueField)

namespace DCAG.Smooth.SeparableResidueRegular

/-- **Smoothness at a prime with separable residue field is regularity** (Stacks 00TV). Let `k` be
a field, let `S` be a finite type `k`-algebra, let `𝔮 ⊆ S` be a prime whose residue field `κ(𝔮)`
is separable over `k`, and let `Sq` be a model of `S_𝔮`. Then `S` is smooth at `𝔮` over `k` if and
only if `S_𝔮` is a regular local ring. -/
@[stacks 00TV "`κ(𝔮)` is `Ideal.ResidueField q`, and its separability over `k` is
`Algebra.IsSeparableExtension`, Definition 030O (2); that does not presuppose algebraicity, so it
is not `Algebra.IsSeparable`. `S_𝔮` is an arbitrary model `Sq`, pinned by
`IsLocalization.AtPrime Sq q`; regularity is `IsRegularLocalRing` (Definition 00KU) and smoothness
at `𝔮` is `Algebra.IsSmoothAt`. The two-item enumeration is an `Iff`. Finite generation of
`κ(𝔮)/k` is not assumed, being a consequence of `Algebra.FiniteType k S`.",
  ega "IV 17.15.1" "last assertion",
  ega "0 22.6.7" "separable residue field",
  sga "1 II 5.4" "affine local, κ(q)/k sep",
  sga "1 II 5.10" "affine case",
  sga "1 II 5.3" "regular ⇒ smooth", sga "1 II 5.9" "(i) <=> smooth in (ii)", ega "IV 17.15.9" "a)"]
public theorem _root_.Algebra.isSmoothAt_iff_isRegularLocalRing
    {k S : Type*} [Field k] [CommRing S] [Algebra k S] [Algebra.FiniteType k S]
    (q : Ideal S) [q.IsPrime] [Algebra.IsSeparableExtension k q.ResidueField]
    (Sq : Type*) [CommRing Sq] [Algebra S Sq] [IsLocalization.AtPrime Sq q] :
    Algebra.IsSmoothAt k q ↔ IsRegularLocalRing Sq := by
  obtain ⟨x, rfl⟩ : ∃ x : PrimeSpectrum S, x.asIdeal = q := ⟨⟨q, ‹q.IsPrime›⟩, rfl⟩
  have H := Algebra.isSmoothAt_tfae_topologicalKrullDimAt_and_isRegularLocalRing (k := k) x Sq
  refine ⟨H.2, fun hreg ↦ (H.1.out 2 1).mp ?_⟩
  rw [PrimeSpectrum.topologicalKrullDimAt_eq_height_add_trdeg_residueField k x]
  exact_mod_cast finrank_tensor_kaehlerDifferential_le_height_add_trdeg x.asIdeal
    (IsRegularLocalRing.of_ringEquiv
      (IsLocalization.algEquiv x.asIdeal.primeCompl Sq
        (Localization.AtPrime x.asIdeal)).toRingEquiv)

end DCAG.Smooth.SeparableResidueRegular

end

@[expose] public section

end
