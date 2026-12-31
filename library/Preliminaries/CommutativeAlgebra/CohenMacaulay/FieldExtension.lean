/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/CohenMacaulay/FieldExtension.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

import Mathlib.Tactic.ReduceModChar
import Mathlib.Tactic.Polynomial.Basic
import Mathlib.RingTheory.MvPolynomial.IrreducibleQuadratic
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.FieldTheory.FinTrdeg
import Mathlib.Tactic.ENatToNat
import Std.Tactic.BVDecide.Normalize.Prop

public import Preliminaries.CommutativeAlgebra.CohenMacaulay.Module.DepthCoheight
public import Preliminaries.CommutativeAlgebra.CohenMacaulay.Module.GoodElement
public import Preliminaries.CommutativeAlgebra.CohenMacaulay.Module.DimensionDrop
public import Preliminaries.CommutativeAlgebra.CohenMacaulay.Module.RegularSequenceExtension
public import Preliminaries.CommutativeAlgebra.CohenMacaulay.MvPolynomial
public import Preliminaries.CommutativeAlgebra.CohenMacaulay.FlatLocalHom
import Preliminaries.Tags.EgaSgaAttribute
public import Preliminaries.CommutativeAlgebra.Depth.RingEquiv

/-!
# Cohen–Macaulayness and field extensions

## Main results

* `Algebra.TensorProduct.isNoetherianRing_and_isCohenMacaulay_of_essFiniteType`: for field
  extensions `K/k` and `L/k`, one of them finitely generated, `K ⊗[k] L` is Noetherian and
  Cohen–Macaulay.

## References

* [Stacks Project, Tag 00ND](https://stacks.math.columbia.edu/tag/00ND)
* [Stacks Project, Tag 00NF](https://stacks.math.columbia.edu/tag/00NF)
* [Stacks Project, Tag 00R5](https://stacks.math.columbia.edu/tag/00R5)
* [Stacks Project, Tag 045M](https://stacks.math.columbia.edu/tag/045M)
* [Stacks Project, Tag 0AAH](https://stacks.math.columbia.edu/tag/0AAH)
-/

@[expose] public section

open scoped TensorProduct

namespace DCAG.CohenMacaulayTensor

open Module RingTheory.Sequence

/-- A ring all of whose local rings `R_𝔭` are Cohen–Macaulay in the sense of Definition 00NF,
`depth_{𝔭R_𝔭}(R_𝔭) = dim R_𝔭`, is a Cohen–Macaulay ring in the sense of Definition 0AAH, that is
`R` is a Cohen–Macaulay module over itself. The two readings differ only in bookkeeping:
`LocalizedModule 𝔭.primeCompl R` is `R_𝔭`-linearly isomorphic to `Localization.AtPrime 𝔭`, and
`dim Supp(R_𝔭) = dim R_𝔭`. -/
private theorem isCohenMacaulay_self_of_forall_isMaximalCohenMacaulay (R : Type*) [CommRing R]
    (h : ∀ (p : Ideal R) [p.IsPrime],
      Module.IsMaximalCohenMacaulay (Localization.AtPrime p) (Localization.AtPrime p)) :
    Module.IsCohenMacaulay R R := by
  intro p _
  have e : LocalizedModule p.asIdeal.primeCompl R ≃ₗ[Localization.AtPrime p.asIdeal]
      Localization.AtPrime p.asIdeal :=
    (IsLocalizedModule.linearEquiv p.asIdeal.primeCompl
      (LocalizedModule.mkLinearMap p.asIdeal.primeCompl R)
      (Algebra.linearMap R (Localization.AtPrime p.asIdeal))).extendScalarsOfIsLocalization
        p.asIdeal.primeCompl (Localization.AtPrime p.asIdeal)
  rw [Module.depth_eq_depth_of_linearEquiv _ e, Module.supportDim_eq_of_equiv e,
    Module.supportDim_self_eq_ringKrullDim]
  exact h p.asIdeal

/-- A field is a Cohen–Macaulay local ring: both its depth and its dimension are `0`. -/
private alias isMaximalCohenMacaulay_self_of_isField :=
  _root_.isMaximalCohenMacaulay_self_of_isField

/-- Along an integral algebra map the height of a prime is at most the height of its contraction:
`Spec` of an integral algebra is strictly monotone on prime spectra, by
`Ideal.IsIntegral.under_lt_under`. -/
private lemma height_le_height_comap_of_isIntegral {A B : Type*} [CommRing A] [CommRing B]
    [Algebra A B] [Algebra.IsIntegral A B] (q : Ideal B) [q.IsPrime] :
    q.height ≤ (q.comap (algebraMap A B)).height := by
  have hstrict : StrictMono (PrimeSpectrum.comap (algebraMap A B)) := fun _ _ hpp' =>
    Ideal.IsIntegral.under_lt_under hpp'
  have h := Order.height_le_height_apply_of_strictMono _ hstrict (⟨q, ‹q.IsPrime›⟩ :
    PrimeSpectrum B)
  rwa [← PrimeSpectrum.height_eq_orderHeight, ← PrimeSpectrum.height_eq_orderHeight] at h

/-- The height inequality along an integral algebra map, read as the inequality of dimensions
`dim B_𝔮 ≤ dim A_𝔭` between the local rings at a prime and at its contraction. This is the second
alternative in the hypothesis of Stacks 00R5. -/
private lemma ringKrullDim_localizationAtPrime_le_of_isIntegral {A B : Type*} [CommRing A]
    [CommRing B] [Algebra A B] [Algebra.IsIntegral A B] (q : Ideal B) [q.IsPrime] :
    ringKrullDim (Localization.AtPrime q)
      ≤ ringKrullDim (Localization.AtPrime (q.comap (algebraMap A B))) := by
  rw [IsLocalization.AtPrime.ringKrullDim_eq_height q (Localization.AtPrime q),
    IsLocalization.AtPrime.ringKrullDim_eq_height (q.comap (algebraMap A B))
      (Localization.AtPrime (q.comap (algebraMap A B)))]
  exact_mod_cast height_le_height_comap_of_isIntegral q

/-- **Cohen–Macaulayness descends along a finite flat ring map**, prime by prime. This is Stacks
00R5 applied to the flat local homomorphism `R_𝔭 → S_𝔮`, with `𝔭` the contraction of `𝔮`. The
alternative of 00R5 used is the dimension inequality, not finiteness: `S_𝔮` need not be a finite
`R_𝔭`-module even though `S` is a finite `R`-module. -/
@[ega "IV 6.11.9" "Final conclusion"]
private theorem isMaximalCohenMacaulay_localizationAtPrime_of_finite_flat {R S : Type*}
    [CommRing R] [CommRing S] [Algebra R S] [IsNoetherianRing R] [Module.Finite R S]
    [Module.Flat R S]
    (hR : ∀ (p : Ideal R) [p.IsPrime],
      Module.IsMaximalCohenMacaulay (Localization.AtPrime p) (Localization.AtPrime p))
    (q : Ideal S) [q.IsPrime] :
    Module.IsMaximalCohenMacaulay (Localization.AtPrime q) (Localization.AtPrime q) := by
  have : IsNoetherianRing S := IsNoetherianRing.of_finite R S
  have : q.LiesOver (q.comap (algebraMap R S)) := ⟨rfl⟩
  let _ := Localization.AtPrime.algebraOfLiesOver (q.comap (algebraMap R S)) q
  exact (Module.isMaximalCohenMacaulay_self_and_ringKrullDim_eq_of_flat (hR _)
    (Or.inr (ringKrullDim_localizationAtPrime_le_of_isIntegral q))).1

/-- **A localisation of a polynomial ring in finitely many variables over a field is Noetherian
and Cohen–Macaulay**, prime by prime. This is Stacks 00ND: its conclusion is stated at an abstract
`IsLocalization.AtPrime`, and `G_𝔭` is a localisation of `L[t_1, …, t_r]` at the contraction of
`𝔭`. -/
@[ega "IV 6.11.9" "special case", ega "IV 6.3.6" "special case"]
private theorem isMaximalCohenMacaulay_localizationAtPrime_of_isLocalization_mvPolynomial
    (L : Type*) [Field L] {σ : Type*} [Finite σ] {G : Type*} [CommRing G]
    [Algebra (MvPolynomial σ L) G] (M : Submonoid (MvPolynomial σ L)) [IsLocalization M G]
    (p : Ideal G) [p.IsPrime] :
    Module.IsMaximalCohenMacaulay (Localization.AtPrime p) (Localization.AtPrime p) := by
  have hL : ∀ (r : Ideal L) [r.IsPrime],
      Module.IsMaximalCohenMacaulay (Localization.AtPrime r) (Localization.AtPrime r) :=
    fun _ _ => isMaximalCohenMacaulay_self_of_isField _ (IsArtinianRing.isField_of_isDomain _)
  have : IsLocalization.AtPrime (Localization.AtPrime p)
      (p.comap (algebraMap (MvPolynomial σ L) G)) :=
    IsLocalization.isLocalization_isLocalization_atPrime_isLocalization M
      (Localization.AtPrime p) p
  exact Module.IsMaximalCohenMacaulay.of_isLocalization_atPrime_mvPolynomial hL
    (p.comap (algebraMap (MvPolynomial σ L) G)) (Localization.AtPrime p)

/-- Cancelling the base change `K ⊗[↥F] (↥F ⊗[k] L) ≃ K ⊗[k] L` restricts along the inclusion of
the right factor to the map `↥F ⊗[k] L → K ⊗[k] L` induced by `↥F → K`. This is the compatibility
that makes `(↥F ⊗[k] L) ⊗[↥F] K ≃ K ⊗[k] L` an isomorphism of `↥F ⊗[k] L`-algebras, the
`↥F ⊗[k] L`-algebra structure on `K ⊗[k] L` being the one given by that induced map. -/
private lemma cancelBaseChange_comp_includeRight {k K : Type*} [Field k] [Field K] [Algebra k K]
    (F : IntermediateField k K) (L : Type*) [Field L] [Algebra k L] :
    ((Algebra.TensorProduct.cancelBaseChange k (↥F) (↥F) K L).toAlgHom.restrictScalars k).comp
        ((Algebra.TensorProduct.includeRight (R := ↥F) (A := K)
          (B := ↥F ⊗[k] L)).restrictScalars k)
      = Algebra.TensorProduct.map F.val (AlgHom.id k L) := by
  ext f <;> simp [Algebra.smul_def]

/-- **Cohen–Macaulayness of `K ⊗[k] L` at each prime, given a subfield over which `K` is
finite.** If `k ⊆ F ⊆ K` with `K` finite over `F`, then `K ⊗[k] L` is finite and flat over
`F ⊗[k] L`, because `K ⊗[k] L = K ⊗[F] (F ⊗[k] L)` is a base change of the finite `F`-module `K`;
so Cohen–Macaulayness descends from `F ⊗[k] L` by Stacks 00R5.

The conclusion is stated for a ring `B` merely isomorphic to `K ⊗[k] L`, so that the caller may
absorb `Algebra.TensorProduct.comm` into the `F ⊗[k] L`-algebra structure on `B` instead of
transporting `Module.IsMaximalCohenMacaulay` along a ring isomorphism. -/
private theorem isMaximalCohenMacaulay_localizationAtPrime_of_intermediateField
    {k K : Type*} [Field k] [Field K] [Algebra k K] (F : IntermediateField k K)
    [Module.Finite F K] (L : Type*) [Field L] [Algebra k L] [IsNoetherianRing (↥F ⊗[k] L)]
    (hCM : ∀ (p : Ideal (↥F ⊗[k] L)) [p.IsPrime],
      Module.IsMaximalCohenMacaulay (Localization.AtPrime p) (Localization.AtPrime p))
    {B : Type*} [CommRing B] (e : B ≃+* K ⊗[k] L) (q : Ideal B) [q.IsPrime] :
    Module.IsMaximalCohenMacaulay (Localization.AtPrime q) (Localization.AtPrime q) := by
  let : Algebra (↥F ⊗[k] L) B :=
    (e.symm.toRingHom.comp
      (Algebra.TensorProduct.map F.val (AlgHom.id k L)).toRingHom).toAlgebra
  let η₁ := Algebra.TensorProduct.comm (↥F) (↥F ⊗[k] L) K
  let η₂ := Algebra.TensorProduct.cancelBaseChange k (↥F) (↥F) K L
  let Θ : ((↥F ⊗[k] L) ⊗[↥F] K) ≃ₐ[↥F ⊗[k] L] B :=
    AlgEquiv.ofRingEquiv (f := (η₁.trans η₂).toRingEquiv.trans e.symm) fun g => by
      change e.symm (η₂ (η₁ (algebraMap (↥F ⊗[k] L) ((↥F ⊗[k] L) ⊗[↥F] K) g))) = _
      rw [show algebraMap (↥F ⊗[k] L) ((↥F ⊗[k] L) ⊗[↥F] K) g = g ⊗ₜ[↥F] 1 from rfl,
        show η₁ (g ⊗ₜ[↥F] (1 : K)) = Algebra.TensorProduct.includeRight g from
          Algebra.TensorProduct.comm_tmul ..]
      exact congrArg e.symm (DFunLike.congr_fun (cancelBaseChange_comp_includeRight F L) g)
  have : Module.Finite (↥F ⊗[k] L) ((↥F ⊗[k] L) ⊗[↥F] K) :=
    Module.Finite.base_change (↥F) (↥F ⊗[k] L) K
  have : Module.Flat (↥F ⊗[k] L) ((↥F ⊗[k] L) ⊗[↥F] K) :=
    Module.Flat.baseChange (↥F) (↥F ⊗[k] L) K
  have : Module.Finite (↥F ⊗[k] L) B := Module.Finite.equiv Θ.toLinearEquiv
  have : Module.Flat (↥F ⊗[k] L) B := Module.Flat.of_linearEquiv Θ.symm.toLinearEquiv
  exact isMaximalCohenMacaulay_localizationAtPrime_of_finite_flat (fun p _ => hCM p) q

section MvPolynomialAlgebra

attribute [local instance] MvPolynomial.algebraMvPolynomial

/-- **`k(t_1, …, t_r) ⊗[k] L` is a localisation of `L[t_1, …, t_r]`**, at the image of the nonzero
polynomials of `k[t_1, …, t_r]`.

Here `k(t_1, …, t_r)` is the subfield `F = k(x_i)` of `K` generated by a finite algebraically
independent family `x : σ → K`, so that `F` is `k`-isomorphic to the fraction field `F₀` of
`k[t_1, …, t_r]` by `AlgebraicIndependent.aevalEquivField`, and
`L[t_1, …, t_r] ⊗_{k[t_1, …, t_r]} F₀` is a localisation of `L[t_1, …, t_r]` by
`IsLocalization.tensor`. The two are identified by the base change
`k[t_1, …, t_r] ⊗[k] L = L[t_1, …, t_r]`, which is `Algebra.IsPushout.equiv`. -/
@[ega "IV 4.2.1.4" "Clause of Remark 4.2.1.4"]
private theorem exists_isLocalization_mvPolynomial_tensorProduct_adjoin
    {k : Type*} [Field k] {K : Type*} [Field K] [Algebra k K] {σ : Type*}
    {x : σ → K} (hx : AlgebraicIndependent k x) (L : Type*) [Field L] [Algebra k L] :
    ∃ (M : Submonoid (MvPolynomial σ L))
      (_ : Algebra (MvPolynomial σ L) (↥(IntermediateField.adjoin k (Set.range x)) ⊗[k] L)),
      IsLocalization M (↥(IntermediateField.adjoin k (Set.range x)) ⊗[k] L) := by
  let ψ : MvPolynomial σ L ≃ₐ[MvPolynomial σ k] MvPolynomial σ k ⊗[k] L :=
    (Algebra.IsPushout.equiv k (MvPolynomial σ k) L (MvPolynomial σ L)).symm
  let h : (MvPolynomial σ L ⊗[MvPolynomial σ k] FractionRing (MvPolynomial σ k))
      ≃+* (↥(IntermediateField.adjoin k (Set.range x)) ⊗[k] L) :=
    (((Algebra.TensorProduct.comm (MvPolynomial σ k) (MvPolynomial σ L)
        (FractionRing (MvPolynomial σ k))).trans
      ((Algebra.TensorProduct.congr AlgEquiv.refl ψ).trans
        (Algebra.TensorProduct.cancelBaseChange k (MvPolynomial σ k) (MvPolynomial σ k)
          (FractionRing (MvPolynomial σ k)) L))).toRingEquiv).trans
      (Algebra.TensorProduct.congr hx.aevalEquivField AlgEquiv.refl).toRingEquiv
  exact ⟨Algebra.algebraMapSubmonoid (MvPolynomial σ L) (nonZeroDivisors (MvPolynomial σ k)), _,
    (IsLocalization.isLocalization_iff_of_ringEquiv _ h).mp inferInstance⟩

/-- **The geometric input of Stacks 045M.** Let `K/k` be a field extension of finite type and
`L/k` any field extension. Then a ring `B` isomorphic to `K ⊗[k] L` is Cohen–Macaulay at each of
its primes.

This is where the source's construction enters: `K` is a finite extension of the subfield
`F = k(t_1, …, t_r)` generated by a transcendence basis — finite because `K/F` is algebraic and
still of finite type — and `F ⊗[k] L` is a localisation of `L[t_1, …, t_r]`, hence Noetherian and
Cohen–Macaulay at each of its primes. -/
@[ega "IV 6.7.1.1"]
private theorem isMaximalCohenMacaulay_localizationAtPrime_tensorProduct_of_ringEquiv
    (k K L : Type*) [Field k] [Field K] [Field L] [Algebra k K] [Algebra k L]
    [Algebra.EssFiniteType k K] {B : Type*} [CommRing B] (e : B ≃+* K ⊗[k] L)
    (q : Ideal B) [q.IsPrime] :
    Module.IsMaximalCohenMacaulay (Localization.AtPrime q) (Localization.AtPrime q) := by
  obtain ⟨s, hs⟩ := exists_finset_isTranscendenceBasis k K
  set F := IntermediateField.adjoin k (Set.range (Subtype.val : ↥s → K))
  obtain ⟨M, _, _⟩ := exists_isLocalization_mvPolynomial_tensorProduct_adjoin hs.1 L
  have : Algebra.IsAlgebraic ↥F K := hs.isAlgebraic_field
  have : Algebra.EssFiniteType ↥F K := Algebra.EssFiniteType.of_comp k _ K
  have : Module.Finite ↥F K := Algebra.finite_of_essFiniteType_of_isAlgebraic
  have : IsNoetherianRing (↥F ⊗[k] L) := IsLocalization.isNoetherianRing M _ inferInstance
  exact isMaximalCohenMacaulay_localizationAtPrime_of_intermediateField F L
    (fun p _ => isMaximalCohenMacaulay_localizationAtPrime_of_isLocalization_mvPolynomial L M p)
    e q

end MvPolynomialAlgebra

/-- **Stacks 045M.** Let `k` be a field and let `K/k` and `L/k` be field extensions one of which
is of finite type as a field extension. Then `K ⊗[k] L` is a Noetherian Cohen–Macaulay ring. -/
@[stacks 045M "Finite generation of a field extension is `Algebra.EssFiniteType`
(`IntermediateField.fg_top_iff`), and \"one of them\" is the disjunction `h`. Cohen-Macaulayness
of the ring (Definition 00NC) is `Module.IsCohenMacaulay R R` for `R = K ⊗[k] L`, the notion of
tag 0AAH for `R` over itself, which at each prime is Cohen-Macaulayness of `R_𝔭`.", ega "IV 6.7.1.1"]
public theorem _root_.Algebra.TensorProduct.isNoetherianRing_and_isCohenMacaulay_of_essFiniteType
    (k K L : Type*) [Field k] [Field K] [Field L] [Algebra k K] [Algebra k L]
    (h : Algebra.EssFiniteType k K ∨ Algebra.EssFiniteType k L) :
    IsNoetherianRing (K ⊗[k] L) ∧ Module.IsCohenMacaulay (K ⊗[k] L) (K ⊗[k] L) := by
  rcases h with hK | hL
  · have := hK
    have := Algebra.EssFiniteType.isNoetherianRing L (L ⊗[k] K)
    exact ⟨isNoetherianRing_of_ringEquiv _ (Algebra.TensorProduct.comm k K L).symm.toRingEquiv,
      isCohenMacaulay_self_of_forall_isMaximalCohenMacaulay _ fun q _ =>
        isMaximalCohenMacaulay_localizationAtPrime_tensorProduct_of_ringEquiv k K L
          (RingEquiv.refl (K ⊗[k] L)) q⟩
  · have := hL
    exact ⟨Algebra.EssFiniteType.isNoetherianRing K (K ⊗[k] L),
      isCohenMacaulay_self_of_forall_isMaximalCohenMacaulay _ fun q _ =>
        isMaximalCohenMacaulay_localizationAtPrime_tensorProduct_of_ringEquiv k L K
          (Algebra.TensorProduct.comm k K L).toRingEquiv q⟩

end DCAG.CohenMacaulayTensor

open scoped TensorProduct

namespace DCAG.CohenMacaulay.BaseFieldExtension

open IsLocalRing RingTheory.Sequence

open scoped TensorProduct

attribute [local instance] Algebra.TensorProduct.rightAlgebra
attribute [local instance] Localization.AtPrime.algebraOfLiesOver

/-- Cohen–Macaulayness of a local ring depends only on its isomorphism class. -/
public lemma isMaximalCohenMacaulay_self_congr {A B : Type*} [CommRing A] [CommRing B]
    [IsLocalRing A] [IsLocalRing B] (e : A ≃+* B) :
    Module.IsMaximalCohenMacaulay A A ↔ Module.IsMaximalCohenMacaulay B B := by
  simp only [Module.IsMaximalCohenMacaulay, Module.depth_self_eq_of_ringEquiv e,
    ringKrullDim_eq_of_ringEquiv e]

/-- A ring is Cohen–Macaulay (Definition 00NC) exactly when each of its localisations at a prime
is a Cohen–Macaulay local ring (Definition 00N8): for `M = R` the support of the localisation is
its whole spectrum, so `dim Supp(R_𝔭) = dim R_𝔭`. -/
theorem isCohenMacaulay_self_iff {B : Type*} [CommRing B] :
    Module.IsCohenMacaulay B B ↔ ∀ (P : Ideal B) [P.IsPrime],
      Module.IsMaximalCohenMacaulay (Localization.AtPrime P) (Localization.AtPrime P) := by
  refine ⟨fun h P hP => ?_,
    DCAG.CohenMacaulayTensor.isCohenMacaulay_self_of_forall_isMaximalCohenMacaulay B⟩
  have hmem : (⟨P, hP⟩ : PrimeSpectrum B) ∈ Module.support B B :=
    Module.mem_support_iff.mpr (inferInstanceAs (Nontrivial (Localization.AtPrime P)))
  have := h _ hmem
  rwa [Module.supportDim_self_eq_ringKrullDim] at this

end DCAG.CohenMacaulay.BaseFieldExtension

end

