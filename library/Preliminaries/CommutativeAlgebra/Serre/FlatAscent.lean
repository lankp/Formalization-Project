/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/Serre/FlatAscent.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Preliminaries.CommutativeAlgebra.Depth.AlgebraMap
public import Preliminaries.CommutativeAlgebra.Depth.FlatLocalHom
public import Preliminaries.CommutativeAlgebra.Depth.RingEquiv
public import Preliminaries.CommutativeAlgebra.KrullDimension.QuotientHeight
public import Preliminaries.CommutativeAlgebra.LocalRing.MinimalGenerators
public import Preliminaries.CommutativeAlgebra.Serre.Defs
public import Preliminaries.Tags.EgaSgaAttribute

/-!
# Serre's conditions along a flat ring map

## Main results

* `min_le_depth_atPrime_of_flat`: for a flat map `R → S` of Noetherian rings, `S` satisfies `(S_k)`
  if `R` and all fibre rings do.
* `HasPropertyRk.of_flat_of_fiber`: the same for `(R_k)`.

## References

* [Stacks Project, Tag 00LI](https://stacks.math.columbia.edu/tag/00LI)
* [Stacks Project, Tag 00ON](https://stacks.math.columbia.edu/tag/00ON)
* [Stacks Project, Tag 0339](https://stacks.math.columbia.edu/tag/0339)
* [Stacks Project, Tag 033A](https://stacks.math.columbia.edu/tag/033A)
-/

@[expose] public section

universe u v

/-- Let `A → B` be a flat local map of Noetherian local rings. Then
`dim B = dim A + dim B / 𝔪_A B`. -/
theorem ringKrullDim_eq_add_ringKrullDim_quotient_map_maximalIdeal
    (A B : Type*) [CommRing A] [CommRing B] [Algebra A B] [IsNoetherianRing A] [IsNoetherianRing B]
    [IsLocalRing A] [IsLocalRing B] [Module.Flat A B] [IsLocalHom (algebraMap A B)] :
    ringKrullDim B = ringKrullDim A
      + ringKrullDim (B ⧸ (IsLocalRing.maximalIdeal A).map (algebraMap A B)) := by
  have : Algebra.HasGoingDown A B := .of_flat
  have : (IsLocalRing.maximalIdeal B).LiesOver (IsLocalRing.maximalIdeal A) :=
    IsLocalRing.ResidueField.instLiesOverMaximalIdeal
  rw [IsLocalRing.ringKrullDim_quotient_eq_height_map_maximalIdeal
      (IsLocalRing.map_maximalIdeal_lt_top (algebraMap A B)).ne,
    ← IsLocalRing.maximalIdeal_height_eq_ringKrullDim,
    ← IsLocalRing.maximalIdeal_height_eq_ringKrullDim,
    Ideal.height_eq_height_add_of_liesOver_of_hasGoingDown (IsLocalRing.maximalIdeal A)
      (IsLocalRing.maximalIdeal B)]
  rfl

/-- Let `A → B` be a flat local map of Noetherian local rings. If `A` and `B / 𝔪_A B` are regular,
then `B` is regular. See also [EGA, IV 6.5.2], [EGA, IV 7.5.1.1], [SGA, 6 X 7.7], [EGA, IV 17.5.8],
[SGA, 1 I 9.1]. -/
@[ega "0 17.3.3", ega "IV 6.5.1"]
theorem isRegularLocalRing_of_flat_of_regular_closedFibre
    (A B : Type*) [CommRing A] [CommRing B] [Algebra A B]
    [IsNoetherianRing A] [IsNoetherianRing B]
    [IsLocalRing A] [IsLocalRing B] [Module.Flat A B]
    [IsLocalHom (algebraMap A B)]
    (hA : IsRegularLocalRing A)
    (hfib : IsRegularLocalRing
      (B ⧸ Ideal.map (algebraMap A B) (IsLocalRing.maximalIdeal A))) :
    IsRegularLocalRing B := by
  apply IsRegularLocalRing.of_spanFinrank_maximalIdeal_le
  rw [ringKrullDim_eq_add_ringKrullDim_quotient_map_maximalIdeal A B,
    ← hA.spanFinrank_maximalIdeal, ← hfib.spanFinrank_maximalIdeal,
    ← IsLocalRing.map_maximalIdeal_of_surjective _ Ideal.Quotient.mk_surjective]
  have h := Ideal.spanFinrank_le_add_spanFinrank_map_quotientMk
    (IsLocalRing.map_maximalIdeal_le (algebraMap A B))
  have h' := Ideal.spanFinrank_map_le_of_fg (algebraMap A B)
    (IsNoetherian.noetherian (IsLocalRing.maximalIdeal A))
  exact_mod_cast h.trans (by gcongr)

/-- Transport of a localization at a prime along an equality of primes. -/
noncomputable def Localization.AtPrime.algEquivOfEq {S : Type*} [CommRing S] {r q : Ideal S}
    [r.IsPrime] [q.IsPrime] (h : r = q) :
    Localization.AtPrime r ≃ₐ[S] Localization.AtPrime q :=
  Localization.localAlgEquiv r q .refl h

open scoped TensorProduct in
/-- The localization of the fibre ring `S ⊗_R κ(p)` at a prime is `S_r ⧸ p S_r` for its contraction
`r` to `S`. -/
noncomputable def localizationFibreRingAlgEquiv
    {R S : Type*} [CommRing R] [CommRing S] [Algebra R S] (p : Ideal R) [p.IsPrime]
    (q' : Ideal (S ⊗[R] IsLocalRing.ResidueField (Localization.AtPrime p))) [q'.IsPrime]
    (r : Ideal S) [r.IsPrime]
    (hr : q'.comap (algebraMap S (S ⊗[R] IsLocalRing.ResidueField (Localization.AtPrime p))) = r) :
    letI Sr := Localization.AtPrime r
    letI pS := p.map (algebraMap R S)
    Localization.AtPrime q' ≃ₐ[R] Sr ⧸ pS.map (algebraMap S Sr) := by
  let e : p.Fiber S ≃ₐ[R] S ⊗[R] p.ResidueField := Algebra.TensorProduct.comm R p.ResidueField S
  obtain rfl : (q'.comap e).comap Algebra.TensorProduct.includeRight = r := by
    rw [← hr]
    ext x
    simp [e]
  exact (Localization.localAlgEquiv (q'.comap e) q' e rfl).symm.trans
    (Ideal.Fiber.algEquivAux₂ p (q'.comap e))

/-- The extension of the maximal ideal of `R_p` to a ring `B` over it is the extension of `p`. -/
private theorem map_maximalIdeal_atPrime_eq_map
    {R B : Type*} [CommRing R] [CommRing B] [Algebra R B] (p : Ideal R) [p.IsPrime]
    [Algebra (Localization.AtPrime p) B] [IsScalarTower R (Localization.AtPrime p) B] :
    (IsLocalRing.maximalIdeal (Localization.AtPrime p)).map
      (algebraMap (Localization.AtPrime p) B) = p.map (algebraMap R B) := by
  rw [← Localization.AtPrime.map_eq_maximalIdeal, Ideal.map_map, ← IsScalarTower.algebraMap_eq]

section Fibre

attribute [local instance] Localization.AtPrime.algebraOfLiesOver

variable {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]

/-- The closed fibre of `R_p → S_q`, for a prime `q` of `S` over `p`, is a localization of the
fibre ring `κ(p) ⊗_R S` at a prime. -/
private theorem exists_localization_fiber_equiv (q : Ideal S) [q.IsPrime] :
    ∃ (Q : Ideal ((q.under R).Fiber S)) (_ : Q.IsPrime), Nonempty (Localization.AtPrime Q ≃+*
      Localization.AtPrime q ⧸ (IsLocalRing.maximalIdeal (Localization.AtPrime (q.under R))).map
        (algebraMap (Localization.AtPrime (q.under R)) (Localization.AtPrime q))) := by
  let P := PrimeSpectrum.primesOverOrderIsoFiber R S (q.under R) ⟨q, inferInstance, inferInstance⟩
  have hP : P.asIdeal.comap (Algebra.TensorProduct.includeRight : S →ₐ[R] _) = q := by
    rw [← PrimeSpectrum.coe_primesOverOrderIsoFiber_symm_apply, OrderIso.symm_apply_apply]
  refine ⟨P.asIdeal, P.isPrime, ⟨(Ideal.Fiber.algEquivAux₂ (q.under R) P.asIdeal).toRingEquiv.trans
    (Ideal.quotientEquiv _ _ (Localization.AtPrime.algEquivOfEq hP).toRingEquiv ?_)⟩⟩
  rw [map_maximalIdeal_atPrime_eq_map, Ideal.map_map, Ideal.map_map]
  congr 1
  ext x
  simp [IsScalarTower.algebraMap_apply R S (Localization.AtPrime _)]

/-- The map `R_p → S_q` is local for a prime `q` of `S` over `p`. -/
private theorem isLocalHom_algebraMap_atPrime (q : Ideal S) [q.IsPrime] :
    IsLocalHom (algebraMap (Localization.AtPrime (q.under R)) (Localization.AtPrime q)) := by
  rw [Localization.AtPrime.algebraMap_eq]
  exact Localization.isLocalHom_localRingHom _ _ _ Ideal.LiesOver.over

/-- Let `φ : R → S` be a flat ring map between Noetherian rings and fix `k ≥ 0`. If every
fibre ring `κ(p) ⊗[R] S` has property `(R_k)` and `R` has property `(R_k)`, then `S` has
property `(R_k)`. See also [EGA, IV 6.5.3], [EGA, IV 7.3.8], [SGA, 6 X 7.7], [EGA, IV 17.5.8]. -/
@[stacks 033A]
theorem HasPropertyRk.of_flat_of_fiber
    (R S : Type*) [CommRing R] [CommRing S] [Algebra R S]
    [IsNoetherianRing R] [IsNoetherianRing S] [Module.Flat R S]
    (k : ℕ)
    (hfib : ∀ (p : Ideal R) [p.IsPrime], HasPropertyRk (p.Fiber S) k)
    (hR : HasPropertyRk R k) :
    HasPropertyRk S k := by
  intro q _ hq
  have := isLocalHom_algebraMap_atPrime (R := R) q
  have hdim := ringKrullDim_eq_add_ringKrullDim_quotient_map_maximalIdeal
    (Localization.AtPrime (q.under R)) (Localization.AtPrime q)
  obtain ⟨Q, _, ⟨E⟩⟩ := exists_localization_fiber_equiv (R := R) q
  rw [← ringKrullDim_eq_of_ringEquiv E, IsLocalization.AtPrime.ringKrullDim_eq_height q,
    IsLocalization.AtPrime.ringKrullDim_eq_height (q.under R),
    IsLocalization.AtPrime.ringKrullDim_eq_height Q] at hdim
  have hdim' : q.height = (q.under R).height + Q.height := by exact_mod_cast hdim
  have := hfib (q.under R) Q ((le_add_self.trans_eq hdim'.symm).trans hq)
  exact isRegularLocalRing_of_flat_of_regular_closedFibre (Localization.AtPrime (q.under R)) _
    (hR _ ((le_self_add.trans_eq hdim'.symm).trans hq)) (.of_ringEquiv E)

end Fibre

namespace DCAG.Serre.DepthConditionAscent

open IsLocalRing RingTheory.Sequence

attribute [local instance] Localization.AtPrime.algebraOfLiesOver

/-- `min k (x + y) ≤ min k x + min k y` in `ℕ∞`. -/
lemma min_add_le_add_min (k x y : ℕ∞) : min k (x + y) ≤ min k x + min k y := by
  rcases le_total k x with hx | hx
  · rw [min_eq_left hx]
    exact (min_le_left _ _).trans le_self_add
  · rw [min_eq_right hx]
    rcases le_total k y with hy | hy
    · rw [min_eq_left hy]
      exact (min_le_left _ _).trans le_add_self
    · rw [min_eq_right hy]
      exact min_le_right _ _

/-- Serre's condition at the maximal ideal of the target of a flat local homomorphism follows from
the conditions on the source and on the fibre. -/
lemma min_le_depth_self_of_flat {A B : Type*} [CommRing A] [CommRing B] [IsLocalRing A]
    [IsLocalRing B] [IsNoetherianRing A] [IsNoetherianRing B] [Algebra A B]
    [IsLocalHom (algebraMap A B)] [Module.Flat A B] {k : ℕ}
    (hA : min (k : WithBot ℕ∞) (ringKrullDim A) ≤
      (Module.depth A (maximalIdeal A) A : WithBot ℕ∞))
    (hfib : min (k : WithBot ℕ∞) (ringKrullDim (B ⧸ (maximalIdeal A).map (algebraMap A B))) ≤
      (Module.depth B (maximalIdeal B) (B ⧸ (maximalIdeal A).map (algebraMap A B)) :
        WithBot ℕ∞)) :
    min (k : WithBot ℕ∞) (ringKrullDim B) ≤
      (Module.depth B (maximalIdeal B) B : WithBot ℕ∞) := by
  have hItop : (maximalIdeal A).map (algebraMap A B) ≠ ⊤ :=
    (IsLocalRing.map_maximalIdeal_lt_top (algebraMap A B)).ne
  have hLO : (maximalIdeal B).LiesOver (maximalIdeal A) :=
    ⟨(IsLocalRing.maximalIdeal_comap (algebraMap A B)).symm⟩
  have hdepth := Module.depth_self_eq_depth_self_add_depth_quotient_map_maximalIdeal A B
  have hheight : (maximalIdeal B).height ≤ (maximalIdeal A).height +
      ((maximalIdeal B).map (Ideal.Quotient.mk ((maximalIdeal A).map (algebraMap A B)))).height :=
    Ideal.height_le_height_add_of_liesOver _ _
  rw [← IsLocalRing.maximalIdeal_height_eq_ringKrullDim] at hA ⊢
  rw [ringKrullDim_quotient_eq_height_map_maximalIdeal hItop] at hfib
  rw [hdepth]
  have key : min (k : ℕ∞) (maximalIdeal B).height ≤
      Module.depth A (maximalIdeal A) A +
        Module.depth B (maximalIdeal B) (B ⧸ (maximalIdeal A).map (algebraMap A B)) := by
    refine ((min_le_min le_rfl hheight).trans (min_add_le_add_min ..)).trans (add_le_add ?_ ?_)
    · exact_mod_cast hA
    · exact_mod_cast hfib
  exact_mod_cast key

/-- Let `R → S` be a flat map of Noetherian rings. If `R` and all fibre rings `κ(𝔭) ⊗_R S` satisfy
`(S_k)`, then `S` satisfies `(S_k)`. See also [EGA, IV 6.4.1], [EGA, IV 12.1.5]. -/
@[stacks 0339]
theorem _root_.min_le_depth_atPrime_of_flat {R : Type u} {S : Type v} [CommRing R]
    [CommRing S]
    [Algebra R S] [IsNoetherianRing R] [IsNoetherianRing S] [Module.Flat R S] {k : ℕ}
    (hfibre : ∀ (p : Ideal R) [p.IsPrime] (Q : Ideal (p.Fiber S)) [Q.IsPrime],
      min (k : WithBot ℕ∞) (ringKrullDim (Localization.AtPrime Q)) ≤
        (Module.depth (Localization.AtPrime Q)
          (IsLocalRing.maximalIdeal (Localization.AtPrime Q)) (Localization.AtPrime Q) :
            WithBot ℕ∞))
    (hR : ∀ (p : Ideal R) [p.IsPrime],
      min (k : WithBot ℕ∞) (ringKrullDim (Localization.AtPrime p)) ≤
        (Module.depth (Localization.AtPrime p)
          (IsLocalRing.maximalIdeal (Localization.AtPrime p)) (Localization.AtPrime p) :
            WithBot ℕ∞)) :
    ∀ (q : Ideal S) [q.IsPrime],
      min (k : WithBot ℕ∞) (ringKrullDim (Localization.AtPrime q)) ≤
        (Module.depth (Localization.AtPrime q)
          (IsLocalRing.maximalIdeal (Localization.AtPrime q)) (Localization.AtPrime q) :
            WithBot ℕ∞) := by
  intro q _
  obtain ⟨Q, _, ⟨E⟩⟩ := exists_localization_fiber_equiv (R := R) q
  have := isLocalHom_algebraMap_atPrime (R := R) q
  refine min_le_depth_self_of_flat (hR (q.under R)) ?_
  have hsurj := Ideal.Quotient.mk_surjective (I := (maximalIdeal (Localization.AtPrime
    (q.under R))).map (algebraMap (Localization.AtPrime (q.under R)) (Localization.AtPrime q)))
  have : IsLocalRing (Localization.AtPrime q ⧸ (maximalIdeal (Localization.AtPrime
      (q.under R))).map (algebraMap (Localization.AtPrime (q.under R)) (Localization.AtPrime q))) :=
    E.isLocalRing
  rw [Module.depth_eq_depth_map_algebraMap hsurj, Ideal.Quotient.algebraMap_eq,
    IsLocalRing.map_maximalIdeal_of_surjective _ hsurj, ← Module.depth_self_eq_of_ringEquiv E,
    ← ringKrullDim_eq_of_ringEquiv E]
  exact hfibre (q.under R) Q

end DCAG.Serre.DepthConditionAscent
