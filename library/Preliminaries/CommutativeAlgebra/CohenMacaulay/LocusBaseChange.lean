/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/CohenMacaulay/LocusBaseChange.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.CommutativeAlgebra.CohenMacaulay.FieldExtension
import Preliminaries.Tags.EgaSgaAttribute
public import Preliminaries.CommutativeAlgebra.Depth.RingEquiv
public import Preliminaries.CommutativeAlgebra.Depth.AlgebraMap
public import Preliminaries.CommutativeAlgebra.FinitePresentation.FiniteTypeDescent
public import Preliminaries.CommutativeAlgebra.LocalRing.ResidueField.FiberBaseChange

@[expose] public section

/-!
# The Cohen–Macaulay locus in the fibres commutes with base change

For `R → S` of finite type, `R → R'` arbitrary and `S' = R' ⊗_R S`, the set `W'` of primes of `S'`
whose fibre ring over `R'` is Cohen–Macaulay is the preimage of the corresponding set `W` for `S`
over `R` under `f : Spec S' → Spec S`. The file also shows that for a field `k`, a finite type
`k`-algebra `S` and a field extension `K/k`, the local ring of `S` at a prime `𝔮` is
Cohen–Macaulay if and only if the local ring of `K ⊗_k S` at a prime lying over `𝔮` is.

## Main results

* `Algebra.IsPushout.isMaximalCohenMacaulay_iff`: for a field extension `K/k` and a finite type
  `k`-algebra `S`, the local ring `S_𝔮` is Cohen–Macaulay if and only if the local ring of
  `K ⊗_k S` at a prime lying over `𝔮` is.

## References

* [StacksProject 00RK](https://stacks.math.columbia.edu/tag/00RK), Lemma 10.130.8
* [StacksProject 00RJ](https://stacks.math.columbia.edu/tag/00RJ), Lemma 10.130.7
* [StacksProject 045J](https://stacks.math.columbia.edu/tag/045J)
* [StacksProject 045M](https://stacks.math.columbia.edu/tag/045M)
* [StacksProject 045N](https://stacks.math.columbia.edu/tag/045N)
-/

@[expose] public section

/-! ### Cohen–Macaulayness under base change to a field extension -/

namespace DCAG.CohenMacaulay.FiniteTypeBaseChange

open IsLocalRing RingTheory.Sequence

open scoped TensorProduct

attribute [local instance] Algebra.TensorProduct.rightAlgebra
attribute [local instance] Localization.AtPrime.algebraOfLiesOver

/-- A Cohen–Macaulay ring is Cohen–Macaulay at each of its primes. -/
public lemma isMaximalCohenMacaulay_localization_atPrime {B : Type*} [CommRing B]
    (h : Module.IsCohenMacaulay B B) (P : Ideal B) [P.IsPrime] :
    Module.IsMaximalCohenMacaulay (Localization.AtPrime P) (Localization.AtPrime P) := by
  have hmem : (⟨P, ‹P.IsPrime›⟩ : PrimeSpectrum B) ∈ Module.support B B :=
    Module.mem_support_iff.mpr (inferInstanceAs (Nontrivial (Localization.AtPrime P)))
  have := h _ hmem
  rwa [Module.supportDim_self_eq_ringKrullDim] at this

/-- A localization at a prime of a Cohen–Macaulay ring is Cohen–Macaulay, read through a ring
isomorphism. -/
public lemma isMaximalCohenMacaulay_localization_of_ringEquiv {B C : Type*} [CommRing B]
    [CommRing C] (e : B ≃+* C) (h : Module.IsCohenMacaulay C C) (P : Ideal B) [P.IsPrime] :
    Module.IsMaximalCohenMacaulay (Localization.AtPrime P) (Localization.AtPrime P) := by
  have hP : P = (P.comap (e.symm : C →+* B)).comap (e : B →+* C) := by
    rw [Ideal.comap_comap]; simp
  exact (BaseFieldExtension.isMaximalCohenMacaulay_self_congr
    (Localization.localRingEquiv P (P.comap (e.symm : C →+* B)) e hP)).mpr
      (isMaximalCohenMacaulay_localization_atPrime h _)

/-- **Cohen–Macaulayness across a base field extension, for the concrete tensor product.** Let `k`
be a field, `S` a `k`-algebra with `K ⊗[k] S` Noetherian, `K/k` a field extension, `𝔮 ⊆ S` a prime
and `𝔮_K ⊆ K ⊗[k] S` a prime lying over it, and assume that one of the field extensions `κ(𝔮)/k`,
`K/k` is essentially of finite type. Then `S_𝔮` is Cohen–Macaulay if and only if
`(K ⊗[k] S)_{𝔮_K}` is. -/
@[ega "IV 6.7.1" "Clause (i), special case",
  ega "IV 6.7.1.1" "more general",
  sga "3 VIA 1.1.1" "special case"]
private theorem isMaximalCohenMacaulay_localizationAtPrime_iff (k S K : Type*) [Field k]
    [CommRing S] [Algebra k S] [Field K] [Algebra k K] [IsNoetherianRing (K ⊗[k] S)]
    (q : Ideal S) [q.IsPrime] (qK : Ideal (K ⊗[k] S)) [qK.IsPrime]
    (hqK : q = qK.comap Algebra.TensorProduct.includeRight.toRingHom)
    (hfg : Algebra.EssFiniteType k q.ResidueField ∨ Algebra.EssFiniteType k K) :
    Module.IsMaximalCohenMacaulay (Localization.AtPrime q) (Localization.AtPrime q) ↔
      Module.IsMaximalCohenMacaulay (Localization.AtPrime qK) (Localization.AtPrime qK) := by
  have : Module.Flat S (K ⊗[k] S) :=
    Module.Flat.of_linearEquiv (Algebra.TensorProduct.commRight k S K).symm.toLinearEquiv
  have : qK.LiesOver q := ⟨hqK⟩
  have : IsLocalHom (algebraMap (Localization.AtPrime q) (Localization.AtPrime qK)) := by
    rw [Localization.AtPrime.algebraMap_eq]
    exact Localization.isLocalHom_localRingHom _ _ _ Ideal.LiesOver.over
  rw [Module.isMaximalCohenMacaulay_self_iff_of_flat (Localization.AtPrime q)
    (Localization.AtPrime qK)]
  refine (and_iff_left ?_).symm
  set Q : Ideal (q.Fiber (K ⊗[k] S)) :=
    ((PrimeSpectrum.primesOverOrderIsoFiber S (K ⊗[k] S) q)
      ⟨qK, inferInstance, inferInstance⟩).asIdeal with hQdef
  have hQ : Q.comap (Algebra.TensorProduct.includeRight :
      (K ⊗[k] S) →ₐ[S] q.Fiber (K ⊗[k] S)) = qK := by
    rw [hQdef, ← PrimeSpectrum.coe_primesOverOrderIsoFiber_symm_apply, OrderIso.symm_apply_apply]
  set P := Q.comap (Algebra.TensorProduct.includeRight :
    (K ⊗[k] S) →ₐ[S] q.Fiber (K ⊗[k] S)) with hPdef
  have e2 := Localization.localAlgEquiv (R := S) P qK
    (AlgEquiv.refl : (K ⊗[k] S) ≃ₐ[S] (K ⊗[k] S)) (by rw [hQ]; ext x; simp)
  have e1 := Ideal.Fiber.algEquivAux₂ q Q
  have hIeq : (maximalIdeal (Localization.AtPrime q)).map
      (algebraMap (Localization.AtPrime q) (Localization.AtPrime qK)) =
      q.map (algebraMap S (Localization.AtPrime qK)) := by
    rw [← Localization.AtPrime.map_eq_maximalIdeal, Ideal.map_map, ← IsScalarTower.algebraMap_eq]
  have hmapE : ((q.map (algebraMap S (K ⊗[k] S))).map (algebraMap (K ⊗[k] S)
        (Localization.AtPrime P))).map (e2 : _ →+* Localization.AtPrime qK) =
      q.map (algebraMap S (Localization.AtPrime qK)) := by
    have hcomp : (e2 : _ →+* Localization.AtPrime qK).comp
        (algebraMap S (Localization.AtPrime P)) = algebraMap S (Localization.AtPrime qK) :=
      RingHom.ext e2.commutes
    rw [Ideal.map_map, Ideal.map_map, RingHom.comp_assoc,
      ← IsScalarTower.algebraMap_eq S (K ⊗[k] S) (Localization.AtPrime P), hcomp]
  have E := e1.toRingEquiv.trans
    (Ideal.quotientEquiv _ _ e2.toRingEquiv (hIeq.trans hmapE.symm))
  have hnt : Nontrivial (Localization.AtPrime qK ⧸
      (maximalIdeal (Localization.AtPrime q)).map
        (algebraMap (Localization.AtPrime q) (Localization.AtPrime qK))) :=
    Ideal.Quotient.nontrivial_iff.mpr (IsLocalRing.map_maximalIdeal_lt_top _).ne
  have hlocF : IsLocalRing (Localization.AtPrime qK ⧸
      (maximalIdeal (Localization.AtPrime q)).map
        (algebraMap (Localization.AtPrime q) (Localization.AtPrime qK))) :=
    .of_surjective' _ Ideal.Quotient.mk_surjective
  have hsurj : Function.Surjective (algebraMap (Localization.AtPrime qK)
      (Localization.AtPrime qK ⧸ (maximalIdeal (Localization.AtPrime q)).map
        (algebraMap (Localization.AtPrime q) (Localization.AtPrime qK)))) := by
    rw [Ideal.Quotient.algebraMap_eq]
    exact Ideal.Quotient.mk_surjective
  rw [Module.depth_eq_depth_map_algebraMap hsurj,
    IsLocalRing.map_maximalIdeal_of_surjective _ hsurj, ← Module.depth_self_eq_of_ringEquiv E,
    ← ringKrullDim_eq_of_ringEquiv E]
  exact isMaximalCohenMacaulay_localization_of_ringEquiv
    (((Algebra.TensorProduct.congr (AlgEquiv.refl : q.ResidueField ≃ₐ[S] q.ResidueField)
        (Algebra.TensorProduct.commRight k S K).symm).toRingEquiv).trans
      (Algebra.TensorProduct.cancelBaseChange k S q.ResidueField q.ResidueField K).toRingEquiv)
    (Algebra.TensorProduct.isNoetherianRing_and_isCohenMacaulay_of_essFiniteType k
      q.ResidueField K hfg).2 Q

end DCAG.CohenMacaulay.FiniteTypeBaseChange

open scoped TensorProduct

namespace Algebra.IsPushout

/-- Let `k` be a field, let `S` be a finite type `k`-algebra, let `K/k` be a field extension and
let `T = K ⊗_k S` be the base change, presented as a pushout square. Let `𝔮K` be a prime of `T`
lying over the prime `𝔮` of `S`, and let `Sq = S_𝔮` and `TqK = T_{𝔮K}` be the local rings at
them. Then `S_𝔮` is Cohen–Macaulay if and only if `T_{𝔮K}` is Cohen–Macaulay. -/
@[stacks 00RJ "Cohen-Macaulayness of a Noetherian local ring `A` (Definition 00N8) is
`Module.IsMaximalCohenMacaulay A A` (tag 00NF); the base change `K ⊗_k S` is an arbitrary pushout
square of `k`-algebras `Algebra.IsPushout k K S T`, as in the sibling 00P4; the two local rings
are abstract `IsLocalization.AtPrime`s; and `𝔮_K` lying over `𝔮` is `Ideal.LiesOver`. See the
module docstring.", ega "IV 6.7.1" "(i), CM, affine", sga "3 VIA 1.1.1" "special case"]
public theorem isMaximalCohenMacaulay_iff (k K S T : Type*) [Field k] [Field K] [CommRing S]
    [CommRing T] [Algebra k K] [Algebra k S] [Algebra k T] [Algebra K T] [Algebra S T]
    [IsScalarTower k K T] [IsScalarTower k S T] [Algebra.IsPushout k K S T]
    [Algebra.FiniteType k S] (𝔮 : Ideal S) [𝔮.IsPrime] (𝔮K : Ideal T) [𝔮K.IsPrime]
    [𝔮K.LiesOver 𝔮] (Sq : Type*) [CommRing Sq] [Algebra S Sq] [IsLocalization.AtPrime Sq 𝔮]
    [IsLocalRing Sq] (TqK : Type*) [CommRing TqK] [Algebra T TqK]
    [IsLocalization.AtPrime TqK 𝔮K] [IsLocalRing TqK] :
    Module.IsMaximalCohenMacaulay Sq Sq ↔ Module.IsMaximalCohenMacaulay TqK TqK := by
  rw [DCAG.CohenMacaulay.BaseFieldExtension.isMaximalCohenMacaulay_self_congr
      (IsLocalization.algEquiv 𝔮.primeCompl Sq (Localization.AtPrime 𝔮)).toRingEquiv,
    DCAG.CohenMacaulay.BaseFieldExtension.isMaximalCohenMacaulay_self_congr
      (IsLocalization.algEquiv 𝔮K.primeCompl TqK (Localization.AtPrime 𝔮K)).toRingEquiv]
  set e : K ⊗[k] S ≃+* T := (Algebra.IsPushout.equiv k K S T).toRingEquiv with hedef
  have he : (e : K ⊗[k] S →+* T).comp
      (Algebra.TensorProduct.includeRight : S →ₐ[k] K ⊗[k] S).toRingHom = algebraMap S T := by
    refine RingHom.ext fun s ↦ ?_
    rw [hedef]
    simpa using Algebra.IsPushout.equiv_tmul k K S T 1 s
  set qK : Ideal (K ⊗[k] S) := 𝔮K.comap (e : K ⊗[k] S →+* T) with hqKdef
  have : qK.IsPrime := hqKdef ▸ Ideal.comap_isPrime _ _
  rw [← DCAG.CohenMacaulay.BaseFieldExtension.isMaximalCohenMacaulay_self_congr
    (Localization.localRingEquiv qK 𝔮K e rfl)]
  have : IsNoetherianRing (K ⊗[k] S) :=
    Algebra.FiniteType.isNoetherianRing K (K ⊗[k] S)
  refine DCAG.CohenMacaulay.FiniteTypeBaseChange.isMaximalCohenMacaulay_localizationAtPrime_iff
    k S K 𝔮 qK ?_ (Or.inl ?_)
  · rw [hqKdef, Ideal.comap_comap, he]
    exact Ideal.LiesOver.over
  · exact Algebra.EssFiniteType.of_surjective
      (IsScalarTower.toAlgHom k (Localization.AtPrime 𝔮) 𝔮.ResidueField)
      Ideal.Quotient.mk_surjective

end Algebra.IsPushout

end

@[expose] public section

end
