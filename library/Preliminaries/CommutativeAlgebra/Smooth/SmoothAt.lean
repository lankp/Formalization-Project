/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/Smooth/SmoothAt.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

import Mathlib.RingTheory.Smooth.Fiber
import Mathlib.Tactic.ENatToNat

import Preliminaries.CommutativeAlgebra.Etale.ResidueFieldExtension
public import Preliminaries.CommutativeAlgebra.Module.LocallyFree.FiniteProjective
public import Preliminaries.CommutativeAlgebra.CompleteIntersection.RelativeConormal
import Preliminaries.Tags.EgaSgaAttribute

/-!
# Smoothness at a prime

## Main results

* `Algebra.exists_notMem_smooth_of_isSmoothAt_fiber`: let `S` be of finite presentation over `R`
  near a prime `q` over `p`, with `S_q` flat over `R`. If the fibre over `p` is smooth at the point
  given by `q`, then `S_g` is smooth over `R` for some `g ∉ q`.

## References

* [Stacks Project, Tag 00TB](https://stacks.math.columbia.edu/tag/00TB)
* [Stacks Project, Tag 00TF](https://stacks.math.columbia.edu/tag/00TF)
-/

@[expose] public section

-- Stacks tag 00TB: https://stacks.math.columbia.edu/tag/00TB

@[expose] public section

end

namespace DCAG.Smooth.FlatFibreCriterion

open TensorProduct IsLocalRing

/-- The local ring of the fibre `κ(p) ⊗_R S` at a prime `Q` is `κ(p) ⊗_{R_p} S_q`, where `q` is
the prime of `S` corresponding to `Q`. So smoothness of the fibre at `Q` is formal smoothness of
`κ(p) ⊗_{R_p} S_q` over `κ(p)`. -/
private lemma formallySmooth_residueField_tensor_of_isSmoothAt_fiber {R S : Type*} [CommRing R]
    [CommRing S] [Algebra R S] (p : Ideal R) [p.IsPrime] (Q : Ideal (p.Fiber S)) [Q.IsPrime]
    [Algebra.IsSmoothAt p.ResidueField Q] (q : Ideal S) [q.IsPrime] [q.LiesOver p]
    [Algebra (Localization.AtPrime p) (Localization.AtPrime q)]
    [IsScalarTower R (Localization.AtPrime p) (Localization.AtPrime q)]
    (hq : Q.comap (Algebra.TensorProduct.includeRight : S →ₐ[R] p.Fiber S) = q) :
    Algebra.FormallySmooth p.ResidueField
      (p.ResidueField ⊗[Localization.AtPrime p] Localization.AtPrime q) := by
  subst hq
  exact Algebra.FormallySmooth.of_equiv (AlgEquiv.extendScalarsOfSurjective residue_surjective
    ((((Ideal.Fiber.localizationAlgEquivQuotient p Q).trans
      (Ideal.quotientEquivAlgOfEq (Localization.AtPrime p)
        (DCAG.Etale.SeparableResidueAtPrime.map_algebraMap_eq_map_maximalIdeal p _))).trans
      ((Algebra.TensorProduct.quotIdealMapEquivTensorQuot _
        (maximalIdeal (Localization.AtPrime p))).restrictScalars
          (Localization.AtPrime p))).trans (Algebra.TensorProduct.comm _ _ p.ResidueField)))

/-- A prime avoiding `a` stays prime in the localization away from `a`. -/
public lemma isPrime_map_algebraMap_of_notMem {A B : Type*} [CommRing A] [CommRing B]
    [Algebra A B] {a : A} [IsLocalization.Away a B] (p : Ideal A) [p.IsPrime]
    (ha : a ∉ p) : (p.map (algebraMap A B)).IsPrime :=
  IsLocalization.isPrime_of_isPrime_disjoint (.powers a) _ _ inferInstance
    ((Ideal.disjoint_powers_iff_notMem_of_isPrime a).mpr ha)

/-- Localizing away from `a ∉ p` and then at the extended prime is localizing at `p`: a model of
the localization of `A` at `p` is also a model of the localization of `A[1/a]` at `p·A[1/a]`. -/
public lemma isLocalization_atPrime_map_of_notMem {A B C : Type*} [CommRing A] [CommRing B]
    [CommRing C] [Algebra A B] {a : A} [IsLocalization.Away a B] {p : Ideal A} [p.IsPrime]
    (ha : a ∉ p) [Algebra A C] [IsLocalization.AtPrime C p] [Algebra B C]
    [IsScalarTower A B C] [(p.map (algebraMap A B)).IsPrime] :
    IsLocalization.AtPrime C (p.map (algebraMap A B)) := by
  have hle : Submonoid.powers a ≤ p.primeCompl := Submonoid.powers_le.mpr ha
  have hcomap : (p.map (algebraMap A B)).comap (algebraMap A B) = p :=
    IsLocalization.under_map_of_isPrime_disjoint (Submonoid.powers a) _ inferInstance
      ((Ideal.disjoint_powers_iff_notMem_of_isPrime a).mpr ha)
  have : IsLocalization (Submonoid.map (algebraMap A B) p.primeCompl) C :=
    IsLocalization.isLocalization_of_submonoid_le B C (Submonoid.powers a) p.primeCompl hle
  refine IsLocalization.isLocalization_of_is_exists_mul_mem C
    (Submonoid.map (algebraMap A B) p.primeCompl) _ ?_ ?_
  · rintro _ ⟨s, hs, rfl⟩ hmem
    exact hs (hcomap ▸ Ideal.mem_comap.mpr hmem)
  · intro x
    refine ⟨algebraMap A B (a ^ (IsLocalization.Away.sec a (x : B)).2), _, ?_,
      by rw [mul_comm]; exact (IsLocalization.Away.sec_spec a (x : B)).symm⟩
    intro hmem
    have hx : algebraMap A B (IsLocalization.Away.sec a (x : B)).1 ∈
        p.map (algebraMap A B) := Ideal.mem_map_of_mem _ hmem
    rw [← IsLocalization.Away.sec_spec a (x : B)] at hx
    rcases (inferInstance : (p.map (algebraMap A B)).IsPrime).mem_or_mem hx with h | h
    · exact x.2 h
    · exact hle ⟨_, rfl⟩ (hcomap ▸ Ideal.mem_comap.mpr h)

/-- **Stacks 00TF, localized at `q`.** Let `R → S` be of finite presentation, let `q` be a prime of
`S` lying over `p`, and let `Sq` be a localization of `S` at `q`. If `S_q` is flat over `R` and
`κ(p) ⊗_{R_p} S_q` is formally smooth over `κ(p)`, then `S_q` is formally smooth over `R`.

This is `Algebra.IsSmoothAt.of_formallySmooth_fiber` with `Module.Flat R S` and formal smoothness
of the whole fibre `κ(p) ⊗_R S` replaced by their values at `q`; the proof is Mathlib's, since it
only ever uses flatness of `R_p → S_q`. -/
@[ega "0 19.7.1" "b ⇒ a"]
private lemma formallySmooth_of_flat_of_formallySmooth_residueField_tensor {R S : Type*}
    [CommRing R] [CommRing S] [Algebra R S] [Algebra.FinitePresentation R S] (p : Ideal R)
    [p.IsPrime] (q : Ideal S) [q.IsPrime] [q.LiesOver p] (Sq : Type*) [CommRing Sq]
    [Algebra S Sq] [IsLocalization.AtPrime Sq q] [Algebra R Sq] [IsScalarTower R S Sq]
    [Algebra (Localization.AtPrime p) Sq] [IsScalarTower R (Localization.AtPrime p) Sq]
    [IsLocalRing Sq] [IsLocalHom (algebraMap (Localization.AtPrime p) Sq)] [Module.Flat R Sq]
    [Algebra.FormallySmooth (ResidueField (Localization.AtPrime p))
      (ResidueField (Localization.AtPrime p) ⊗[Localization.AtPrime p] Sq)] :
    Algebra.FormallySmooth R Sq := by
  let Rp := Localization.AtPrime p
  let Sp := Localization (Algebra.algebraMapSubmonoid S p.primeCompl)
  have : Module.Flat Rp Sq := (Module.flat_iff_of_isLocalization Rp p.primeCompl Sq).mpr ‹_›
  let f : Sp →ₐ[S] Sq := IsLocalization.liftAlgHom
      (M := Algebra.algebraMapSubmonoid S p.primeCompl) (f := Algebra.ofId _ _) (by
    rintro ⟨_, x, hx, rfl⟩
    exact IsLocalization.map_units (M := q.primeCompl) Sq ⟨algebraMap R S x,
      by simp_all [q.over_def p]⟩)
  algebraize [f.toRingHom]
  have : IsScalarTower R Sp Sq := .to₁₃₄ _ S _ _
  have : IsScalarTower Rp Sp Sq := .of_algebraMap_eq' <| by
    apply IsLocalization.ringHom_ext p.primeCompl
    simp only [RingHom.comp_assoc, ← IsScalarTower.algebraMap_eq]
  have : IsLocalization (Algebra.algebraMapSubmonoid Sp q.primeCompl) Sq :=
    .isLocalization_of_submonoid_le _ _ (Algebra.algebraMapSubmonoid S p.primeCompl) _
      (by rintro _ ⟨x, hx, rfl⟩; simp_all [q.over_def p])
  have : Algebra.FinitePresentation Rp Sp := by
    have : Algebra.IsPushout R Rp S Sp :=
      .symm <| Algebra.isPushout_of_isLocalization p.primeCompl _ _ _
    exact .equiv (Algebra.IsPushout.equiv R Rp S Sp)
  have := Algebra.FormallySmooth.of_formallySmooth_residueField_tensor
    (R := Rp) (S := Sq) (P := Sp) (Algebra.algebraMapSubmonoid _ q.primeCompl)
  exact .comp R Rp Sq

/-- **Stacks 00TF at `q`.** With the hypotheses of 00TF and `g ∉ q` such that `R → S_g` is of
finite presentation, `R → S_g` is smooth at the prime `q S_g`.

This is the whole content of 00TF; what is left is Definition 00TB. Both halves of the criterion
are applied to `S_g` rather than to `S`, with the *same* local ring `S_q`, which is licensed by
`isLocalization_atPrime_map_of_notMem`. -/
private lemma isSmoothAt_map_of_isSmoothAt_fiber {R S : Type*} [CommRing R] [CommRing S]
    [Algebra R S] (p : Ideal R) [p.IsPrime] (Q : Ideal (p.Fiber S)) [Q.IsPrime]
    [Algebra.IsSmoothAt p.ResidueField Q] (q : Ideal S) [q.IsPrime]
    [Module.Flat R (Localization.AtPrime q)]
    (hq : Q.comap (Algebra.TensorProduct.includeRight : S →ₐ[R] p.Fiber S) = q)
    {g : S} (hgq : g ∉ q) [Algebra.FinitePresentation R (Localization.Away g)]
    [(Ideal.map (algebraMap S (Localization.Away g)) q).IsPrime] :
    Algebra.IsSmoothAt R (Ideal.map (algebraMap S (Localization.Away g)) q) := by
  have : q.LiesOver p := by subst hq; infer_instance
  let : Algebra (Localization.AtPrime p) (Localization.AtPrime q) :=
    Localization.AtPrime.algebraOfLiesOver p q
  -- Hypothesis (3), read as formal smoothness of `κ(p) ⊗_{R_p} S_q` over `κ(p)`.
  have := formallySmooth_residueField_tensor_of_isSmoothAt_fiber p Q q hq
  -- The prime `q S_g` lies over `p`, and `S_q` is the local ring of `S_g` at it.
  have : (Ideal.map (algebraMap S (Localization.Away g)) q).LiesOver q :=
    IsLocalization.liesOver_map_of_isPrime_disjoint (Submonoid.powers g) _
      ((Ideal.disjoint_powers_iff_notMem_of_isPrime g).mpr hgq)
  have : (Ideal.map (algebraMap S (Localization.Away g)) q).LiesOver p := .trans _ q _
  let : Algebra (Localization.Away g) (Localization.AtPrime q) :=
    IsLocalization.localizationAlgebraOfSubmonoidLe _ _ (Submonoid.powers g) q.primeCompl
      (Submonoid.powers_le.mpr hgq)
  have : IsScalarTower S (Localization.Away g) (Localization.AtPrime q) :=
    IsLocalization.localization_isScalarTower_of_submonoid_le ..
  have : IsScalarTower R (Localization.Away g) (Localization.AtPrime q) := .to₁₃₄ _ S _ _
  have : IsLocalization.AtPrime (Localization.AtPrime q)
      (Ideal.map (algebraMap S (Localization.Away g)) q) :=
    isLocalization_atPrime_map_of_notMem (B := Localization.Away g)
      (C := Localization.AtPrime q) hgq
  have : Algebra.FormallySmooth R (Localization.AtPrime q) :=
    formallySmooth_of_flat_of_formallySmooth_residueField_tensor p
      (Ideal.map (algebraMap S (Localization.Away g)) q) (Localization.AtPrime q)
  exact .of_equiv ((IsLocalization.algEquiv
    (Ideal.map (algebraMap S (Localization.Away g)) q).primeCompl (Localization.AtPrime q)
      (Localization.AtPrime (Ideal.map (algebraMap S (Localization.Away g)) q))).restrictScalars R)

/-- Definition 00TB from `Algebra.IsSmoothAt`: if `R → S_g` is of finite presentation and smooth at
the prime `q S_g`, for some `g ∉ q`, then some localization of `S` itself at an element outside `q`
is smooth over `R`.

`Algebra.IsSmoothAt.exists_notMem_smooth` produces an element `f` of `S_g`; writing `f = a / g^n`
with `a ∈ S`, the localization of `S_g` at `f` is the localization of `S` at `g a`. -/
private lemma exists_notMem_smooth_of_isSmoothAt_map {R S : Type*} [CommRing R] [CommRing S]
    [Algebra R S] (q : Ideal S) [q.IsPrime] {g : S} (hgq : g ∉ q)
    [Algebra.FinitePresentation R (Localization.Away g)]
    [(Ideal.map (algebraMap S (Localization.Away g)) q).IsPrime]
    [Algebra.IsSmoothAt R (Ideal.map (algebraMap S (Localization.Away g)) q)] :
    ∃ g ∉ q, Algebra.Smooth R (Localization.Away g) := by
  obtain ⟨f, hf, hfsm⟩ := Algebra.IsSmoothAt.exists_notMem_smooth R
    (Ideal.map (algebraMap S (Localization.Away g)) q)
  have hassoc := IsLocalization.Away.associated_sec_fst (S := Localization.Away g) g f
  have : IsLocalization.Away (g * (IsLocalization.Away.sec g f).1) (Localization.Away f) :=
    .mul_of_associated _ _ f hassoc
  exact ⟨g * (IsLocalization.Away.sec g f).1, ‹q.IsPrime›.mul_notMem hgq fun hmem ↦
    hf ((Ideal.mem_iff_of_associated hassoc).mp (Ideal.mem_map_of_mem _ hmem)),
    .of_equiv ((Localization.algEquiv (Submonoid.powers (g * (IsLocalization.Away.sec g f).1))
      (Localization.Away f)).restrictScalars R).symm⟩

/-- **Flat with a smooth fibre implies smooth, at a prime.** Let `R → S` be a ring map, let `q` be
a prime of `S` and let `Q` be the prime of the fibre `κ(p) ⊗_R S` corresponding to `q`, where `p`
is the prime of `R` under `q`. Assume that `R → S_g` is of finite presentation for some `g ∉ q`,
that `S_q` is flat over `R` — equivalently, that the local homomorphism `R_p → S_q` is flat — and
that the fibre is smooth over `κ(p)` at `Q`. Then `R → S` is smooth at `q`: there is a `g ∈ S`,
`g ∉ q`, with `R → S_g` smooth (Definition 00TB).

Note that `q` lies over `p` automatically, this being part of `hq`. -/
@[stacks 00TF "Smoothness at `q` in the conclusion is spelled out as Definition 00TB, `∃ g ∉ q`
with `Localization.Away g` smooth over `R`, while smoothness of the fibre at `Q` is Mathlib's
`Algebra.IsSmoothAt`; the two notions agree under hypothesis (1), so this is the weakest hypothesis
with the strongest conclusion. The fibre is `Ideal.Fiber` and `Q` is pinned as the prime
corresponding to `q` by `hq`, the inverse of `PrimeSpectrum.preimageEquivFiber`. Flatness of
`R_p → S_q` is stated over `R`, which for the `R_p`-algebra `S_q` is the same condition
(`Module.flat_iff_of_isLocalization`). This is the full generality of the tag; upstream's
`Algebra.IsSmoothAt.of_formallySmooth_fiber` is the case of all three hypotheses imposed globally.", sga "1 II 2.1" "(a) + (b) ⇒ smooth", sga "3 VIB 3.10" "special case"]
public theorem _root_.Algebra.exists_notMem_smooth_of_isSmoothAt_fiber {R S : Type*} [CommRing R]
    [CommRing S] [Algebra R S] (p : Ideal R) [p.IsPrime] (Q : Ideal (p.Fiber S)) [Q.IsPrime]
    [Algebra.IsSmoothAt p.ResidueField Q] (q : Ideal S) [q.IsPrime]
    [Module.Flat R (Localization.AtPrime q)]
    (hq : Q.comap (Algebra.TensorProduct.includeRight : S →ₐ[R] p.Fiber S) = q)
    (hfp : ∃ g ∉ q, Algebra.FinitePresentation R (Localization.Away g)) :
    ∃ g ∉ q, Algebra.Smooth R (Localization.Away g) := by
  obtain ⟨g, hgq, hfpg⟩ := hfp
  have : (Ideal.map (algebraMap S (Localization.Away g)) q).IsPrime :=
    isPrime_map_algebraMap_of_notMem q hgq
  have := isSmoothAt_map_of_isSmoothAt_fiber p Q q hq hgq
  exact exists_notMem_smooth_of_isSmoothAt_map q hgq

end DCAG.Smooth.FlatFibreCriterion

@[expose] public section

end

