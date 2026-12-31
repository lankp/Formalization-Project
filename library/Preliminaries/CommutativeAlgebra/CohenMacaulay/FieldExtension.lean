/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/CohenMacaulay/FieldExtension.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.CommutativeAlgebra.CohenMacaulay.Module.DepthCoheight
import Mathlib.Tactic.Polynomial.Basic
import Mathlib.RingTheory.MvPolynomial.IrreducibleQuadratic
import Mathlib.FieldTheory.FinTrdeg
import Std.Tactic.BVDecide.Normalize.Prop

public import Preliminaries.CommutativeAlgebra.CohenMacaulay.MvPolynomial
public import Preliminaries.CommutativeAlgebra.CohenMacaulay.FlatLocalHom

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

/-- Along an integral algebra map the height of a prime is at most the height of its contraction:
`Spec` of an integral algebra is strictly monotone on prime spectra, by
`Ideal.IsIntegral.under_lt_under`. -/
private lemma height_le_height_comap_of_isIntegral {A B : Type*} [CommRing A] [CommRing B]
    [Algebra A B] [Algebra.IsIntegral A B] (q : Ideal B) [q.IsPrime] :
    q.height ≤ (q.comap (algebraMap A B)).height := by
  have hstrict : StrictMono (PrimeSpectrum.comap (algebraMap A B)) := fun _ _ hpp' ↦
    Ideal.IsIntegral.under_lt_under hpp'
  have h := Order.height_le_height_apply_of_strictMono _ hstrict (⟨q, ‹q.IsPrime›⟩ :
    PrimeSpectrum B)
  rwa [← PrimeSpectrum.height_eq_orderHeight, ← PrimeSpectrum.height_eq_orderHeight] at h

/-- If `B` is integral over `A` and `𝔮` is a prime of `B` over `𝔭`, then `dim B_𝔮 ≤ dim A_𝔭`. -/
private lemma ringKrullDim_localizationAtPrime_le_of_isIntegral {A B : Type*} [CommRing A]
    [CommRing B] [Algebra A B] [Algebra.IsIntegral A B] (q : Ideal B) [q.IsPrime] :
    ringKrullDim (Localization.AtPrime q)
      ≤ ringKrullDim (Localization.AtPrime (q.comap (algebraMap A B))) := by
  rw [IsLocalization.AtPrime.ringKrullDim_eq_height q (Localization.AtPrime q),
    IsLocalization.AtPrime.ringKrullDim_eq_height (q.comap (algebraMap A B))
      (Localization.AtPrime (q.comap (algebraMap A B)))]
  exact_mod_cast height_le_height_comap_of_isIntegral q

/-- If `S` is finite and flat over `R` and the local rings of `R` are Cohen–Macaulay, so are those
of `S`. -/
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

/-- A localization of a polynomial ring in finitely many variables over a field is Noetherian, and
its local rings are Cohen–Macaulay. -/
@[ega "IV 6.11.9" "special case", ega "IV 6.3.6" "special case"]
private theorem isMaximalCohenMacaulay_localizationAtPrime_of_isLocalization_mvPolynomial
    (L : Type*) [Field L] {σ : Type*} [Finite σ] {G : Type*} [CommRing G]
    [Algebra (MvPolynomial σ L) G] (M : Submonoid (MvPolynomial σ L)) [IsLocalization M G]
    (p : Ideal G) [p.IsPrime] :
    Module.IsMaximalCohenMacaulay (Localization.AtPrime p) (Localization.AtPrime p) := by
  have hL : ∀ (r : Ideal L) [r.IsPrime],
      Module.IsMaximalCohenMacaulay (Localization.AtPrime r) (Localization.AtPrime r) :=
    fun _ _ ↦ isMaximalCohenMacaulay_self_of_isField _ (IsArtinianRing.isField_of_isDomain _)
  have : IsLocalization.AtPrime (Localization.AtPrime p)
      (p.comap (algebraMap (MvPolynomial σ L) G)) :=
    IsLocalization.isLocalization_isLocalization_atPrime_isLocalization M
      (Localization.AtPrime p) p
  exact Module.IsMaximalCohenMacaulay.of_isLocalization_atPrime_mvPolynomial hL
    (p.comap (algebraMap (MvPolynomial σ L) G)) (Localization.AtPrime p)

/-- The isomorphism `K ⊗[↥F] (↥F ⊗[k] L) ≃ K ⊗[k] L`, restricted to the right factor, is the map
`↥F ⊗[k] L → K ⊗[k] L` induced by `↥F → K`. -/
private lemma cancelBaseChange_comp_includeRight {k K : Type*} [Field k] [Field K] [Algebra k K]
    (F : IntermediateField k K) (L : Type*) [Field L] [Algebra k L] :
    ((Algebra.TensorProduct.cancelBaseChange k (↥F) (↥F) K L).toAlgHom.restrictScalars k).comp
        ((Algebra.TensorProduct.includeRight (R := ↥F) (A := K)
          (B := ↥F ⊗[k] L)).restrictScalars k)
      = Algebra.TensorProduct.map F.val (AlgHom.id k L) := by
  ext f <;> simp [Algebra.smul_def]

/-- Let `k ⊆ F ⊆ K` be fields with `K` finite over `F`. If the local rings of `F ⊗[k] L` are
Cohen–Macaulay, so are those of a ring isomorphic to `K ⊗[k] L`. -/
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
    AlgEquiv.ofRingEquiv (f := (η₁.trans η₂).toRingEquiv.trans e.symm) fun g ↦ by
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
  exact isMaximalCohenMacaulay_localizationAtPrime_of_finite_flat (fun p _ ↦ hCM p) q

section MvPolynomialAlgebra

attribute [local instance] MvPolynomial.algebraMvPolynomial

/-- If `t_1, …, t_r ∈ K` are algebraically independent over `k`, then `k(t_1, …, t_r) ⊗[k] L` is a
localization of `L[t_1, …, t_r]`. -/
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

/-- Let `K/k` be a field extension of finite type and `L/k` any field extension. Then a ring `B`
isomorphic to `K ⊗[k] L` is Cohen–Macaulay at each of its primes. -/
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
    (fun p _ ↦ isMaximalCohenMacaulay_localizationAtPrime_of_isLocalization_mvPolynomial L M p)
    e q

end MvPolynomialAlgebra

/-- **Stacks 045M.** Let `k` be a field and let `K/k` and `L/k` be field extensions one of which
is of finite type as a field extension. Then `K ⊗[k] L` is a Noetherian Cohen–Macaulay ring. -/
@[stacks 045M, ega "IV 6.7.1.1"]
theorem _root_.Algebra.TensorProduct.isNoetherianRing_and_isCohenMacaulay_of_essFiniteType
    (k K L : Type*) [Field k] [Field K] [Field L] [Algebra k K] [Algebra k L]
    (h : Algebra.EssFiniteType k K ∨ Algebra.EssFiniteType k L) :
    IsNoetherianRing (K ⊗[k] L) ∧ Module.IsCohenMacaulay (K ⊗[k] L) (K ⊗[k] L) := by
  rcases h with hK | hL
  · have := hK
    have := Algebra.EssFiniteType.isNoetherianRing L (L ⊗[k] K)
    exact ⟨isNoetherianRing_of_ringEquiv _ (Algebra.TensorProduct.comm k K L).symm.toRingEquiv,
      isCohenMacaulay_self_of_forall_isMaximalCohenMacaulay _ fun q _ ↦
        isMaximalCohenMacaulay_localizationAtPrime_tensorProduct_of_ringEquiv k K L
          (RingEquiv.refl (K ⊗[k] L)) q⟩
  · have := hL
    exact ⟨Algebra.EssFiniteType.isNoetherianRing K (K ⊗[k] L),
      isCohenMacaulay_self_of_forall_isMaximalCohenMacaulay _ fun q _ ↦
        isMaximalCohenMacaulay_localizationAtPrime_tensorProduct_of_ringEquiv k L K
          (Algebra.TensorProduct.comm k K L).toRingEquiv q⟩

end DCAG.CohenMacaulayTensor

open scoped TensorProduct

namespace DCAG.CohenMacaulay.BaseFieldExtension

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

open IsLocalRing RingTheory.Sequence

open scoped TensorProduct

attribute [local instance] Algebra.TensorProduct.rightAlgebra
attribute [local instance] Localization.AtPrime.algebraOfLiesOver

end DCAG.CohenMacaulay.BaseFieldExtension
