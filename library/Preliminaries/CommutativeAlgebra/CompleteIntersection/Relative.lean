/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/CompleteIntersection/Relative.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.CommutativeAlgebra.CompleteIntersection.Defs
public import Preliminaries.CommutativeAlgebra.KrullDimension.BaseChange
public import Preliminaries.CommutativeAlgebra.RelativeDimension.Defs
public import Preliminaries.CommutativeAlgebra.Syntomic.BaseChange
import Preliminaries.CommutativeAlgebra.CompleteIntersection.AtPrime.LocalCriterion
import Preliminaries.CommutativeAlgebra.CompleteIntersection.AtPrime.GlobalFromLocal
import Preliminaries.CommutativeAlgebra.CompleteIntersection.AtPrime.Criterion
import Preliminaries.CommutativeAlgebra.CompleteIntersection.Basic
import Preliminaries.CommutativeAlgebra.RelativeDimension.Basic
import Preliminaries.CommutativeAlgebra.RelativeDimension.Semicontinuity

/-!
# Relative global complete intersections

A presentation `S = R[x_1, …, x_n]/(f_1, …, f_c)` is a relative global complete intersection if
every nonempty fibre of `Spec(S) → Spec(R)` has dimension `n - c`.

## Main definitions

* `Algebra.Presentation.localizationAwayComp`: the presentation
  `S_g = R[x_1, …, x_{n+1}]/(f_1, …, f_c, h x_{n+1} - 1)` for `h ↦ g`.
* `Algebra.Presentation.localizationAwayCompOfMulMem`: the same with `f_1, …, f_c` replaced by
  elements `f'_1, …, f'_c` of the kernel `I` with `h I ⊆ (f'_1, …, f'_c)`.

## Main results

* `Algebra.Presentation.IsRelativeGlobalCompleteIntersection.baseChange`,
  `Algebra.Presentation.IsRelativeGlobalCompleteIntersection.localizationAwayComp`,
  `Algebra.Presentation.IsRelativeGlobalCompleteIntersection.localizationBase`: the notion is stable
  under base change, localization of `S` and localization of `R`.
* `baseChange_and_localization_away_and_base`, in the namespace
  `Algebra.IsRelativeGlobalCompleteIntersection`: the same for the ring map `R → S`.
* `Algebra.Presentation.natCard_le_ringKrullDim_add_natCard`: a nonzero algebra over a field with
  `n` generators and `c` relations has dimension at least `n - c`.
* `Algebra.Presentation.exists_sub_one_mem_map_isRelativeGlobalCompleteIntersection`,
  `Algebra.Presentation.exists_isUnit_fiber_isRelativeGlobalCompleteIntersection`,
  `Algebra.Presentation.exists_notMem_isRelativeGlobalCompleteIntersection`: if the fibres have
  dimension `n - c` over `V(I)`, over a prime `𝔭` of `R`, or at a prime `𝔮` of `S`, then `S_g` is a
  relative global complete intersection for some `g` with `g ↦ 1 ∈ S/IS`, `g` a unit in
  `S ⊗_R κ(𝔭)`, or `g ∉ 𝔮`.
-/

@[expose] public section

universe u v u' v' w t

namespace DCAG.CompleteIntersection.Stability

open Syntomic.BaseChange

attribute [local instance] Ideal.residueFieldAlgebra
attribute [local instance] Ideal.isScalarTower_residueField
attribute [local instance] isScalarTower_baseChange_fiber
attribute [local instance] fiberAlgebra
attribute [local instance] isScalarTower_residueField_fiber
attribute [local instance] isPushout_fiber

open scoped TensorProduct

/-! ### The dimension condition -/

/-! ### Principal localizations of global complete intersections -/

/-- The isomorphism of `R`-algebras of `A` onto `R[x_i]/(f_j)` given by a presentation of `A`
over `R`, with the quotient taken by the span of the relations. -/
private noncomputable def presentationQuotientEquiv {R A : Type*} [CommRing R] [CommRing A]
    [Algebra R A] {ι σ : Type*} (P : Algebra.Presentation R A ι σ) :
    A ≃ₐ[R] MvPolynomial ι R ⧸ Ideal.span (Set.range P.relation) :=
  (P.quotientEquiv.restrictScalars R).symm.trans
    (Ideal.quotientEquivAlgOfEq R P.span_range_relation_eq_ker.symm)

/-- A nonzero localization away from one element of a global complete intersection over a field
has the dimension of the ring itself: if `A` is presented over a field by `n` variables and `c`
relations with `dim A + c = n`, then `dim A_g = dim A` whenever `A_g` is nonzero. -/
private theorem ringKrullDim_localizationAway_eq {k A : Type*} [Field k] [CommRing A] [Algebra k A]
    {n c : ℕ} (P : Algebra.Presentation k A (Fin n) (Fin c))
    (hdim : ringKrullDim A + (c : WithBot ℕ∞) = (n : WithBot ℕ∞)) (g : A)
    [Nontrivial (Localization.Away g)] :
    ringKrullDim (Localization.Away g) = ringKrullDim A := by
  have : Algebra.FinitePresentation k A := P.finitePresentation_of_isFinite
  obtain ⟨m, hm, hmc⟩ := WithBot.exists_natCast_eq_of_add_natCast_eq hdim
  have hnc : n - c = m := by lia
  rw [hm, ringKrullDim_localizationAway_quotient_span_range k A g n c P.relation
    (presentationQuotientEquiv P) (by rw [hm, hnc]) (not_subsingleton _), hnc]

/-! ### The fibre of a base change -/

section Fiber

attribute [local instance] Algebra.TensorProduct.rightAlgebra

variable (R R' S S' : Type*) [CommRing R] [CommRing R'] [CommRing S] [CommRing S']
  [Algebra R R'] [Algebra R S] [Algebra R S'] [Algebra R' S'] [Algebra S S']
  [IsScalarTower R R' S'] [IsScalarTower R S S'] [Algebra.IsPushout R R' S S']
  (p : Ideal R) [p.IsPrime] (p' : Ideal R') [p'.IsPrime] [p'.LiesOver p]

omit [Algebra.IsPushout R R' S S'] in
/-- If the fibre of `Spec(S') → Spec(R')` over `p'` is nonempty, then so is the fibre of
`Spec(S) → Spec(R)` over `p`. -/
private theorem nontrivial_fiber [Nontrivial (p'.Fiber S')] : Nontrivial (p.Fiber S) :=
  (fiberMap R R' S S' p p').toRingHom.domain_nontrivial

/-- The fibres of a base change have the same dimension as the fibres of the original map: the
fibre of `Spec(S') → Spec(R')` over `p'` has the dimension of the fibre of `Spec(S) → Spec(R)`
over `p`. -/
private theorem ringKrullDim_fiber_eq [Algebra.FiniteType p.ResidueField (p.Fiber S)] :
    ringKrullDim (p.Fiber S) = ringKrullDim (p'.Fiber S') :=
  Algebra.IsPushout.ringKrullDim_eq p.ResidueField p'.ResidueField (p.Fiber S) (p'.Fiber S')

end Fiber

/-! ### The fibre of a localization away from one element -/

section FiberLocalization

attribute [local instance] Algebra.TensorProduct.rightAlgebra

variable {R S : Type*} [CommRing R] [CommRing S] [Algebra R S] (g : S) (S' : Type*) [CommRing S']
  [Algebra S S'] [Algebra R S'] [IsScalarTower R S S'] [IsLocalization.Away g S']
  (p : Ideal R) [p.IsPrime]

/-- The fibre of a localization is a localization of the fibre: the fibre `κ(p) ⊗_R S_g` of
`R → S_g` at a prime `p` of `R` is the localization of the fibre `κ(p) ⊗_R S` of `R → S` away from
the image of `g`. -/
private noncomputable def fiberLocalizationAwayRingEquiv :
    p.Fiber S' ≃+* Localization.Away (algebraMap S (p.Fiber S) g) :=
  (Algebra.IsPushout.cancelBaseChangeAlg R p.ResidueField S (p.Fiber S) S').symm.toRingEquiv.trans
    (IsLocalization.algEquiv (Submonoid.powers (algebraMap S (p.Fiber S) g))
      (p.Fiber S ⊗[S] S') (Localization.Away (algebraMap S (p.Fiber S) g))).toRingEquiv

/-- If the fibre of `Spec(S_g) → Spec(R)` over `p` is nonempty, then so is the localization of the
fibre of `Spec(S) → Spec(R)` over `p` away from the image of `g`. -/
private theorem nontrivial_localizationAway_fiber [Nontrivial (p.Fiber S')] :
    Nontrivial (Localization.Away (algebraMap S (p.Fiber S) g)) :=
  (fiberLocalizationAwayRingEquiv g S' p).toEquiv.nontrivial_congr.mp ‹_›

include g in
/-- If the fibre of `Spec(S_g) → Spec(R)` over `p` is nonempty, then so is the fibre of
`Spec(S) → Spec(R)` over `p`. -/
private theorem nontrivial_fiber_of_isLocalizationAway [Nontrivial (p.Fiber S')] :
    Nontrivial (p.Fiber S) :=
  have := nontrivial_localizationAway_fiber g S' p
  (algebraMap (p.Fiber S) (Localization.Away (algebraMap S (p.Fiber S) g))).domain_nontrivial

end FiberLocalization

/-! ### Stability under base change and localization -/

/-- The base change of a relative global complete intersection along an
arbitrary ring map `R → R'` is a relative global complete intersection over `R'`, presented by the
base changed presentation, with the same number of variables and of relations. -/
private theorem baseChange_aux (R S R' S' : Type*) [CommRing R] [CommRing S] [CommRing R']
    [CommRing S'] [Algebra R S] [Algebra R R'] [Algebra R S'] [Algebra S S'] [Algebra R' S']
    [IsScalarTower R R' S'] [IsScalarTower R S S'] [Algebra.IsPushout R S R' S']
    [Algebra.IsRelativeGlobalCompleteIntersection R S] :
    Algebra.IsRelativeGlobalCompleteIntersection R' S' := by
  have : Algebra.IsPushout R R' S S' := Algebra.IsPushout.symm inferInstance
  obtain ⟨n, c, P, hP⟩ := ‹Algebra.IsRelativeGlobalCompleteIntersection R S›.out
  refine ⟨n, c, (P.baseChange R').ofAlgEquiv (Algebra.IsPushout.equiv R R' S S'), ⟨?_⟩⟩
  intro q _ hq
  have : Nontrivial ((q.under R).Fiber S) := nontrivial_fiber R R' S S' (q.under R) q
  have : Algebra.FinitePresentation (q.under R).ResidueField ((q.under R).Fiber S) :=
    (P.baseChange (q.under R).ResidueField).finitePresentation_of_isFinite
  rw [← ringKrullDim_fiber_eq R R' S S' (q.under R) q]
  exact hP.ringKrullDim_fiber_add_card_eq_card (q.under R) ‹_›

/-- The equivalence `Fin (n + 1) ≃ Unit ⊕ Fin n` sending `0` to the unit and `i + 1` to `i`. -/
private def finSuccEquivUnitSum (n : ℕ) : Fin (n + 1) ≃ Unit ⊕ Fin n :=
  (finCongr (Nat.add_comm n 1)).trans
    (finSumFinEquiv.symm.trans (Equiv.sumCongr finOneEquiv (Equiv.refl (Fin n))))

/-- A localization `S_g` of a relative global complete intersection away from
one element is a relative global complete intersection over `R`, presented by `n + 1` variables and
`c + 1` relations. -/
private theorem of_isLocalizationAway_aux {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]
    [Algebra.IsRelativeGlobalCompleteIntersection R S] (g : S) (S' : Type*) [CommRing S']
    [Algebra S S'] [Algebra R S'] [IsScalarTower R S S'] [IsLocalization.Away g S'] :
    Algebra.IsRelativeGlobalCompleteIntersection R S' := by
  obtain ⟨n, c, P, hP⟩ := ‹Algebra.IsRelativeGlobalCompleteIntersection R S›.out
  refine ⟨n + 1, c + 1, (((Algebra.Presentation.localizationAway S' g).comp P).reindex
    (finSuccEquivUnitSum n) (finSuccEquivUnitSum c)), ⟨?_⟩⟩
  intro p _ hp
  have := nontrivial_localizationAway_fiber g S' p
  have := nontrivial_fiber_of_isLocalizationAway g S' p
  have hdim : ringKrullDim (p.Fiber S) + (c : WithBot ℕ∞) = (n : WithBot ℕ∞) := by
    simpa using hP.ringKrullDim_fiber_add_card_eq_card p ‹_›
  rw [ringKrullDim_eq_of_ringEquiv (fiberLocalizationAwayRingEquiv g S' p),
    ringKrullDim_localizationAway_eq (P.baseChange p.ResidueField) hdim]
  simp [← hdim, add_assoc]

/-- A relative global complete intersection over `R` whose structure map factors through a
localization `Rₘ` of `R` is a relative global complete intersection over `Rₘ`. -/
private theorem localization_base_aux {R : Type*} [CommRing R] (M : Submonoid R) {S : Type*}
    [CommRing S] [Algebra R S] [Algebra.IsRelativeGlobalCompleteIntersection R S] {Rₘ : Type*}
    [CommRing Rₘ] [Algebra R Rₘ] [IsLocalization M Rₘ] [Algebra Rₘ S] [IsScalarTower R Rₘ S] :
    Algebra.IsRelativeGlobalCompleteIntersection Rₘ S := by
  have : IsLocalization (Algebra.algebraMapSubmonoid S M) S := by
    refine IsLocalization.of_le_isUnit ?_
    rintro x ⟨y, hy, rfl⟩
    rw [IsScalarTower.algebraMap_apply R Rₘ S]
    exact (IsLocalization.map_units Rₘ ⟨y, hy⟩).map (algebraMap Rₘ S)
  have : Algebra.IsPushout R S Rₘ S := Algebra.isPushout_of_isLocalization M Rₘ S S
  exact baseChange_aux R S Rₘ S

/-- Let `S` be a relative global complete intersection over `R`.

1. `R' ⊗_R S` is one over `R'` for every `R`-algebra `R'`.
2. `S_g` is one over `R` for every `g ∈ S`.
3. If `R → S` factors through a localization `Rₘ` of `R`, then `S` is one over `Rₘ`. -/
theorem
    _root_.Algebra.IsRelativeGlobalCompleteIntersection.baseChange_and_localization_away_and_base
      (R : Type u) (S : Type v)
    [CommRing R] [CommRing S] [Algebra R S]
    [Algebra.IsRelativeGlobalCompleteIntersection R S] :
    (∀ (R' : Type u') (S' : Type v') [CommRing R'] [CommRing S'] [Algebra R R'] [Algebra R S']
        [Algebra S S'] [Algebra R' S'] [IsScalarTower R R' S'] [IsScalarTower R S S']
        [Algebra.IsPushout R S R' S'], Algebra.IsRelativeGlobalCompleteIntersection R' S') ∧
      (∀ (g : S) (S' : Type w) [CommRing S'] [Algebra S S'] [Algebra R S'] [IsScalarTower R S S']
        [IsLocalization.Away g S'], Algebra.IsRelativeGlobalCompleteIntersection R S') ∧
      (∀ (M : Submonoid R) (Rₘ : Type t) [CommRing Rₘ] [Algebra R Rₘ] [IsLocalization M Rₘ]
        [Algebra Rₘ S] [IsScalarTower R Rₘ S],
          Algebra.IsRelativeGlobalCompleteIntersection Rₘ S) :=
  ⟨fun R' S' _ _ _ _ _ _ _ _ _ ↦ baseChange_aux R S R' S',
    fun g S' _ _ _ _ _ ↦ of_isLocalizationAway_aux g S',
    fun M _Rₘ _ _ _ _ _ ↦ localization_base_aux M⟩

end DCAG.CompleteIntersection.Stability

namespace Algebra.IsRelativeGlobalCompleteIntersection

/-- A base change of a relative global complete intersection is one. -/
theorem baseChange (R : Type u) (S : Type v) [CommRing R] [CommRing S] [Algebra R S]
    (R' : Type u') (S' : Type v') [CommRing R'] [CommRing S'] [Algebra R R'] [Algebra R S']
    [Algebra S S'] [Algebra R' S'] [IsScalarTower R R' S'] [IsScalarTower R S S']
    [Algebra.IsPushout R S R' S'] [Algebra.IsRelativeGlobalCompleteIntersection R S] :
    Algebra.IsRelativeGlobalCompleteIntersection R' S' :=
  (baseChange_and_localization_away_and_base.{u, v, u', v', v, v} R S).1 R' S'

end Algebra.IsRelativeGlobalCompleteIntersection

/-! ### Principal localizations whose fibres have the expected dimension -/

namespace Algebra.Presentation

open MvPolynomial

variable {R S : Type*} [CommRing R] [CommRing S] [Algebra R S] {ι σ : Type*}

/-- For a presentation `S = R[xᵢ]/(fⱼ)`, the kernel of `R[yₖ, xᵢ] → S[yₖ]`, `yₖ ↦ yₖ`,
`xᵢ ↦ xᵢ mod (fⱼ)`, is generated by the `fⱼ`. -/
theorem ker_aeval_sumElim (P : Algebra.Presentation R S ι σ) (ι' : Type*) :
    RingHom.ker (aeval (R := R) (S₁ := MvPolynomial ι' S) (Sum.elim X (C ∘ P.val))) =
      Ideal.span (Set.range fun j ↦ rename Sum.inr (P.relation j)) := by
  have heq : aeval (R := R) (S₁ := MvPolynomial ι' S) (Sum.elim X (C ∘ P.val)) =
      (mapAlgHom (aeval P.val)).comp (sumAlgEquiv R ι' ι).toAlgHom := by
    ext i : 1
    cases i <;> simp
  have hC : Ideal.map (C : MvPolynomial ι R →+* MvPolynomial ι' (MvPolynomial ι R))
      (RingHom.ker (aeval (R := R) P.val)) =
      Ideal.map ((sumAlgEquiv R ι' ι).toAlgHom.comp (rename Sum.inr))
        (RingHom.ker (aeval (R := R) P.val)) := by
    rw [sumAlgEquiv_comp_rename_inr, ← Ideal.map_coe (IsScalarTower.toAlgHom R (MvPolynomial ι R)
      (MvPolynomial ι' (MvPolynomial ι R))), IsScalarTower.coe_toAlgHom, MvPolynomial.algebraMap_eq]
  rw [heq, ← AlgHom.comap_ker, ker_mapAlgHom, hC, ← Ideal.map_mapₐ, Ideal.comap_map_of_bijective]
  · rw [← P.ker_eq_ker_aeval_val, ← P.span_range_relation_eq_ker, Ideal.map_span,
      ← Set.range_comp, Function.comp_def]
  · simpa using AlgEquiv.bijective (sumAlgEquiv R ι' ι)

variable (P : Algebra.Presentation R S ι σ) (h : P.Ring) (T : Type*) [CommRing T] [Algebra S T]
  [Algebra R T] [IsScalarTower R S T] [IsLocalization.Away (algebraMap P.Ring S h) T]

/-- Two elements that agree modulo `J` generate the same ideal together with `J`. -/
theorem span_singleton_sup_eq_of_sub_mem {A : Type*} [CommRing A] {a b : A} {J : Ideal A}
    (h : a - b ∈ J) : Ideal.span {b} ⊔ J = Ideal.span {a} ⊔ J := by
  refine le_antisymm (sup_le ?_ le_sup_right) (sup_le ?_ le_sup_right)
  · rw [Ideal.span_singleton_le_iff_mem, ← sub_sub_cancel a b]
    exact Ideal.sub_mem _ (Ideal.mem_sup_left (Ideal.mem_span_singleton_self _))
      (Ideal.mem_sup_right h)
  · rw [Ideal.span_singleton_le_iff_mem, ← sub_add_cancel a b]
    exact Ideal.add_mem _ (Ideal.mem_sup_right h)
      (Ideal.mem_sup_left (Ideal.mem_span_singleton_self _))

/-- Given a presentation `S = R[x_1, …, x_n]/(f_1, …, f_c)` and `h ∈ R[x_1, …, x_n]` with image
`g ∈ S`, the presentation `S_g = R[x_1, …, x_n, x_{n+1}]/(f_1, …, f_c, h x_{n+1} - 1)`, with the
new variable indexed by `Unit`. -/
noncomputable def localizationAwayComp : Algebra.Presentation R T (Unit ⊕ ι) (Unit ⊕ σ) where
  toGenerators := (Generators.localizationAway T (algebraMap P.Ring S h)).comp P.toGenerators
  relation := Sum.elim (fun _ ↦ rename Sum.inr h * X (Sum.inl ()) - 1)
    fun j ↦ rename Sum.inr (P.relation j)
  span_range_relation_eq_ker := by
    refine Eq.trans ?_
      ((Presentation.localizationAway T (algebraMap P.Ring S h)).span_range_relation_eq_ker_comp P)
    rw [Set.Sum.elim_range, Set.Sum.elim_range, Ideal.span_union,
      Ideal.span_union, Set.range_const, Set.range_unique
        (f := (Presentation.localizationAway T (algebraMap P.Ring S h)).compRelationAux P)]
    set a := (Presentation.localizationAway T (algebraMap P.Ring S h)).compRelationAux P default
    have ha : aeval (R := R) (S₁ := MvPolynomial Unit S) (Sum.elim X (C ∘ P.val)) a =
        C (algebraMap P.Ring S h) * X () - 1 := by
      have := comp_aeval_relation_inl (Presentation.localizationAway T (algebraMap P.Ring S h)) P ()
      rwa [Presentation.comp_relation, Sum.elim_inl, localizationAway_relation] at this
    have hdiff : a - (rename Sum.inr h * X (Sum.inl ()) - 1) ∈
        Ideal.span (Set.range fun j ↦ rename Sum.inr (P.relation j)) := by
      have hC : aeval (R := R) (S₁ := MvPolynomial Unit S) (Sum.elim X (C ∘ P.val))
          (rename Sum.inr h) = C (algebraMap P.Ring S h) := by
        rw [aeval_rename, Sum.elim_comp_inr, P.algebraMap_apply, ← MvPolynomial.algebraMap_eq,
          ← IsScalarTower.toAlgHom_apply R S (MvPolynomial Unit S), comp_aeval_apply]
        rfl
      rw [← ker_aeval_sumElim, RingHom.mem_ker, map_sub, ha, map_sub, map_mul, hC, aeval_X, map_one]
      simp
    exact span_singleton_sup_eq_of_sub_mem hdiff

end Algebra.Presentation

/-! ### Stability of the presentations of a relative global complete intersection -/

/-- A nonzero algebra presented over a field by `n` variables and `c` relations has dimension at
least `n - c`, written additively: `n ≤ dim A + c`. -/
theorem Algebra.Presentation.natCard_le_ringKrullDim_add_natCard {k A : Type*} [Field k]
    [CommRing A] [Algebra k A] [Nontrivial A] {ι σ : Type*} [Finite ι] [Finite σ]
    (P : Algebra.Presentation k A ι σ) :
    ((Nat.card ι : ℕ) : WithBot ℕ∞) ≤ ringKrullDim A + ((Nat.card σ : ℕ) : WithBot ℕ∞) := by
  set P' := P.reindex (Finite.equivFin ι).symm (Finite.equivFin σ).symm
  let e := DCAG.CompleteIntersection.Stability.presentationQuotientEquiv P'
  have hnt : Nontrivial (MvPolynomial (Fin (Nat.card ι)) k ⧸ Ideal.span (Set.range P'.relation)) :=
    e.toEquiv.symm.nontrivial
  have hge := MvPolynomial.le_ringKrullDim_quotient_span_range k _ _ P'.relation hnt
  rw [← ringKrullDim_eq_of_ringEquiv e.toRingEquiv] at hge
  calc ((Nat.card ι : ℕ) : WithBot ℕ∞)
      ≤ ((Nat.card ι - Nat.card σ : ℕ) : WithBot ℕ∞) + ((Nat.card σ : ℕ) : WithBot ℕ∞) := by
        norm_cast
        lia
    _ ≤ ringKrullDim A + ((Nat.card σ : ℕ) : WithBot ℕ∞) := by gcongr

/-- A principal localization with fibres of dimension at most `n - c` is a relative global
complete intersection: let `S = R[x_1, …, x_n]/(f_1, …, f_c)` with `c ≤ n`, let `h ∈ R[x_i]` have
image `g ∈ S`, and suppose every fibre of `Spec(S_g) → Spec(R)` has dimension at most `n - c`. Then
`S_g = R[x_1, …, x_n, x_{n+1}]/(f_1, …, f_c, h x_{n+1} - 1)` is a relative global complete
intersection. -/
theorem Algebra.Presentation.isRelativeGlobalCompleteIntersection_localizationAwayComp
    {R S : Type*} [CommRing R] [CommRing S] [Algebra R S] {ι σ : Type*} [Finite ι] [Finite σ]
    (P : Algebra.Presentation R S ι σ) (h : P.Ring) (hcn : Nat.card σ ≤ Nat.card ι)
    (hfib : ∀ (p : Ideal R) [p.IsPrime],
      ringKrullDim (p.Fiber (Localization.Away (algebraMap P.Ring S h))) ≤
        ((Nat.card ι - Nat.card σ : ℕ) : WithBot ℕ∞)) :
    (P.localizationAwayComp h
      (Localization.Away (algebraMap P.Ring S h))).IsRelativeGlobalCompleteIntersection := by
  refine ⟨fun p _ hnt ↦ ?_⟩
  have hge := ((P.localizationAwayComp h (Localization.Away (algebraMap P.Ring S h))).baseChange
    p.ResidueField).natCard_le_ringKrullDim_add_natCard
  simp only [Nat.card_sum, Nat.card_unique] at hge ⊢
  refine le_antisymm ?_ hge
  calc ringKrullDim (p.Fiber (Localization.Away (algebraMap P.Ring S h))) +
        ((1 + Nat.card σ : ℕ) : WithBot ℕ∞)
      ≤ ((Nat.card ι - Nat.card σ : ℕ) : WithBot ℕ∞) + ((1 + Nat.card σ : ℕ) : WithBot ℕ∞) :=
        by gcongr; exact hfib p
    _ = ((1 + Nat.card ι : ℕ) : WithBot ℕ∞) := by
        norm_cast
        lia

/-- If the fibre over `p = q ∩ R` has dimension `d`, then `dim_q(S/R) ≤ d`. -/
private theorem relativeDimensionAt_le_of_ringKrullDim_fiber_eq {R S : Type*} [CommRing R]
    [CommRing S] [Algebra R S] (q : Ideal S) [q.IsPrime] (p : Ideal R) [p.IsPrime]
    (hqp : q.under R = p) {d : WithBot ℕ∞} (hd : ringKrullDim (p.Fiber S) = d) :
    Algebra.relativeDimensionAt R q ≤ d := by
  obtain ⟨Q, hQp, hQ⟩ := Ideal.Fiber.exists_comap_includeRight_eq q p hqp
  rw [Algebra.relativeDimensionAt_eq_topologicalKrullDimAt q p hqp Q hQ, ← hd,
    ← PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim,
    TopologicalSpace.topologicalKrullDim_eq_iSup_topologicalKrullDimAt]
  exact le_iSup (topologicalKrullDimAt (PrimeSpectrum (p.Fiber S))) ⟨Q, hQp⟩

/-- The contraction of a prime of the fibre `p.Fiber S` to `S`, and then to `R`, is `p`. -/
private theorem under_comap_includeRight {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]
    (p : Ideal R) [p.IsPrime] (m : Ideal (p.Fiber S)) [m.IsPrime] :
    (m.comap (Algebra.TensorProduct.includeRight : S →ₐ[R] p.Fiber S)).under R = p := by
  refine Eq.trans ?_ (Ideal.over_def m p).symm
  ext r
  rw [Ideal.under, Ideal.under, Ideal.mem_comap, Ideal.mem_comap, Ideal.mem_comap,
    AlgHom.commutes]

/-- The fibres of a principal localization are bounded by the relative dimension: if
`dim_𝔮(S/R) ≤ N` at every prime `𝔮` of `S` with `g ∉ 𝔮`, then every fibre of
`Spec(S_g) → Spec(R)` has dimension at most `N`. -/
theorem Algebra.ringKrullDim_fiber_away_le_of_relativeDimensionAt_le {R S : Type*} [CommRing R]
    [CommRing S] [Algebra R S] (g : S) {N : WithBot ℕ∞}
    (hN : ∀ (q : Ideal S) [q.IsPrime], g ∉ q → Algebra.relativeDimensionAt R q ≤ N)
    (p : Ideal R) [p.IsPrime] : ringKrullDim (p.Fiber (Localization.Away g)) ≤ N := by
  rw [← PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim,
    TopologicalSpace.topologicalKrullDim_eq_iSup_topologicalKrullDimAt]
  refine iSup_le fun x ↦ ?_
  have hloc := Algebra.relativeDimensionAt_comap_eq (R := R) g (Localization.Away g)
    (x.asIdeal.comap (Algebra.TensorProduct.includeRight :
      Localization.Away g →ₐ[R] p.Fiber (Localization.Away g)))
  rw [← Algebra.relativeDimensionAt_eq_topologicalKrullDimAt _ p
    (under_comap_includeRight p x.asIdeal)
    x.asIdeal rfl, ← hloc]
  refine hN _ fun hg ↦ ?_
  exact x.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem x.asIdeal hg
    ((IsLocalization.Away.algebraMap_isUnit (S := Localization.Away g) g).map
      (Algebra.TensorProduct.includeRight :
        Localization.Away g →ₐ[R] p.Fiber (Localization.Away g))))

private theorem exists_sub_one_mem_map_aux1
    {R S : Type*} [CommRing R] [CommRing S] [Algebra R S] {ι σ : Type*} [Finite ι] [Finite σ]
    {P : Algebra.Presentation R S ι σ} {I : Ideal R}
    (hV : ∀ (q : Ideal S) [q.IsPrime], I.map (algebraMap R S) ≤ q →
      Nat.card σ ≤ Nat.card ι ∧ Algebra.relativeDimensionAt R q ≤
      ((Nat.card ι - Nat.card σ : ℕ) : WithBot ℕ∞)) (hcn : ¬Nat.card σ ≤ Nat.card ι) :
    ∃ (h : P.Ring),
      (algebraMap P.Ring S) h - 1 ∈ Ideal.map (algebraMap R S) I ∧
        (P.localizationAwayComp h (Localization.Away
          ((algebraMap P.Ring S) h))).IsRelativeGlobalCompleteIntersection := by
  have htop : I.map (algebraMap R S) = ⊤ := by
    by_contra hne
    obtain ⟨m, hm, hle⟩ := Ideal.exists_le_maximal _ hne
    exact hcn (hV m hle).1
  refine ⟨0, by rw [htop]; trivial, ⟨fun p _ hnt ↦ absurd hnt ?_⟩⟩
  rw [not_nontrivial_iff_subsingleton, map_zero]
  have : Subsingleton (Localization.Away (0 : S)) :=
    IsLocalization.subsingleton (M := Submonoid.powers (0 : S)) (Submonoid.mem_powers 0)
  infer_instance

private theorem exists_sub_one_mem_map_aux2
    {R S : Type*} [CommRing R] [CommRing S] [Algebra R S] {ι σ : Type*} {I : Ideal R}
    (hV : ∀ (q : Ideal S) [q.IsPrime], I.map (algebraMap R S) ≤ q →
      Nat.card σ ≤ Nat.card ι ∧ Algebra.relativeDimensionAt R q ≤
      ((Nat.card ι - Nat.card σ : ℕ) : WithBot ℕ∞)) {J : Ideal S}
    (hJ : {𝔮 : PrimeSpectrum S |
      Algebra.relativeDimensionAt R 𝔮.asIdeal ≤ ↑(Nat.card ι - Nat.card σ)}ᶜ =
      PrimeSpectrum.zeroLocus ↑J) :
    J ⊔ I.map (algebraMap R S) = ⊤ := by
  by_contra hne
  obtain ⟨m, hm, hle⟩ := Ideal.exists_le_maximal _ hne
  have hmZ : (⟨m, hm.isPrime⟩ : PrimeSpectrum S) ∈ PrimeSpectrum.zeroLocus J :=
    fun x hx ↦ hle (Ideal.mem_sup_left hx)
  rw [← hJ] at hmZ
  exact hmZ (hV m (le_sup_right.trans hle)).2

/-- Let `S = R[x_1, …, x_n]/(f_1, …, f_c)`, presented by `P`, and let `I ⊆ R`
be an ideal such that the fibres of `Spec(S/IS) → Spec(R/I)` have dimension `n - c`, that is, every
nonempty fibre of `Spec(S) → Spec(R)` over a prime `𝔭 ⊇ I` has dimension `n - c`. Then there is an
`h ∈ R[x_1, …, x_n]` whose image `g ∈ S` maps to `1 ∈ S/IS`, such that
`S_g = R[x_1, …, x_n, x_{n+1}]/(f_1, …, f_c, h x_{n+1} - 1)` is a relative global complete
intersection with this presentation. -/
@[stacks 00ST "(1)"]
theorem Algebra.Presentation.exists_sub_one_mem_map_isRelativeGlobalCompleteIntersection
    {R S : Type*} [CommRing R] [CommRing S] [Algebra R S] {ι σ : Type*} [Finite ι] [Finite σ]
    (P : Algebra.Presentation R S ι σ) (I : Ideal R)
    (hI : ∀ (p : Ideal R) [p.IsPrime], I ≤ p → Nontrivial (p.Fiber S) →
      ringKrullDim (p.Fiber S) + ((Nat.card σ : ℕ) : WithBot ℕ∞) =
        ((Nat.card ι : ℕ) : WithBot ℕ∞)) :
    ∃ h : P.Ring, algebraMap P.Ring S h - 1 ∈ I.map (algebraMap R S) ∧
      (P.localizationAwayComp h
        (Localization.Away (algebraMap P.Ring S h))).IsRelativeGlobalCompleteIntersection := by
  have := P.finitePresentation_of_isFinite
  have hV : ∀ (q : Ideal S) [q.IsPrime], I.map (algebraMap R S) ≤ q →
      Nat.card σ ≤ Nat.card ι ∧ Algebra.relativeDimensionAt R q ≤
        ((Nat.card ι - Nat.card σ : ℕ) : WithBot ℕ∞) := fun q _ hq ↦ by
    have hnt : Nontrivial ((q.under R).Fiber S) :=
      PrimeSpectrum.nonempty_iff_nontrivial.1
        ⟨PrimeSpectrum.primesOverOrderIsoFiber R S (q.under R) ⟨q, ⟨‹_›, ⟨rfl⟩⟩⟩⟩
    obtain ⟨hcn, hd⟩ := WithBot.le_and_eq_tsub_of_add_natCast_eq
      (hI (q.under R) (Ideal.map_le_iff_le_comap.1 hq) hnt)
    exact ⟨hcn, relativeDimensionAt_le_of_ringKrullDim_fiber_eq q _ rfl hd⟩
  by_cases hcn : Nat.card σ ≤ Nat.card ι
  swap
  · exact exists_sub_one_mem_map_aux1 hV hcn
  obtain ⟨J, hJ⟩ := (PrimeSpectrum.isClosed_iff_zeroLocus_ideal _).1
    (Algebra.isOpen_setOf_relativeDimensionAt_le (R := R) (S := S)
      (Nat.card ι - Nat.card σ)).isClosed_compl
  have htop : J ⊔ I.map (algebraMap R S) = ⊤ :=
    exists_sub_one_mem_map_aux2 hV hJ
  obtain ⟨g, hg, i, hi, hgi⟩ := Submodule.mem_sup.1 (htop ▸ Submodule.mem_top : (1 : S) ∈ _)
  obtain ⟨h, rfl⟩ := P.algebraMap_surjective g
  refine ⟨h, by rw [← hgi, sub_add_cancel_left]; exact neg_mem hi,
    P.isRelativeGlobalCompleteIntersection_localizationAwayComp h hcn
      (Algebra.ringKrullDim_fiber_away_le_of_relativeDimensionAt_le _ fun q _ hq ↦ ?_)⟩
  by_contra hlt
  have hqZ : (⟨q, ‹_›⟩ : PrimeSpectrum S) ∈ PrimeSpectrum.zeroLocus J := hJ ▸ hlt
  exact hq (hqZ hg)

/-- Let `S = R[x_1, …, x_n]/(f_1, …, f_c)`, presented by `P`, and let `𝔮` be a
prime of `S` with `dim_𝔮(S/R) = n - c`. Then there is an `h ∈ R[x_1, …, x_n]` whose image `g ∈ S`
is not in `𝔮`, such that
`S_g = R[x_1, …, x_n, x_{n+1}]/(f_1, …, f_c, h x_{n+1} - 1)` is a relative global complete
intersection with this presentation. -/
@[stacks 00ST "(3)"]
theorem Algebra.Presentation.exists_notMem_isRelativeGlobalCompleteIntersection
    {R S : Type*} [CommRing R] [CommRing S] [Algebra R S] {ι σ : Type*} [Finite ι] [Finite σ]
    (P : Algebra.Presentation R S ι σ) (q : Ideal S) [q.IsPrime]
    (hq : Algebra.relativeDimensionAt R q + ((Nat.card σ : ℕ) : WithBot ℕ∞) =
      ((Nat.card ι : ℕ) : WithBot ℕ∞)) :
    ∃ h : P.Ring, algebraMap P.Ring S h ∉ q ∧
      (P.localizationAwayComp h
        (Localization.Away (algebraMap P.Ring S h))).IsRelativeGlobalCompleteIntersection := by
  have := P.finitePresentation_of_isFinite
  obtain ⟨hcn, hd⟩ := WithBot.le_and_eq_tsub_of_add_natCast_eq hq
  obtain ⟨g, hg, hfib⟩ := Algebra.exists_notMem_ringKrullDim_fiber_le q hd.le
  obtain ⟨h, rfl⟩ := P.algebraMap_surjective g
  exact ⟨h, hg, P.isRelativeGlobalCompleteIntersection_localizationAwayComp h hcn
    fun p _ ↦ hfib p⟩

/-! ### Transport and presentations -/

/-- Being a relative global complete intersection is invariant under `R`-algebra
isomorphism. -/
theorem Algebra.IsRelativeGlobalCompleteIntersection.of_algEquiv {R A B : Type*} [CommRing R]
    [CommRing A] [CommRing B] [Algebra R A] [Algebra R B]
    [Algebra.IsRelativeGlobalCompleteIntersection R A] (e : A ≃ₐ[R] B) :
    Algebra.IsRelativeGlobalCompleteIntersection R B := by
  obtain ⟨n, c, P, hP⟩ := ‹Algebra.IsRelativeGlobalCompleteIntersection R A›.out
  refine ⟨n, c, P.ofAlgEquiv e, ⟨fun p _ hnt ↦ ?_⟩⟩
  let eF : p.Fiber A ≃ₐ[p.ResidueField] p.Fiber B := Algebra.TensorProduct.congr AlgEquiv.refl e
  rw [← ringKrullDim_eq_of_ringEquiv eF.toRingEquiv]
  exact hP.ringKrullDim_fiber_add_card_eq_card p (eF.toEquiv.nontrivial_congr.mpr hnt)

/-- A presentation with finitely many variables and relations which is a relative global complete
intersection exhibits `S` as one. -/
theorem Algebra.IsRelativeGlobalCompleteIntersection.of_presentation {R S : Type*} [CommRing R]
    [CommRing S] [Algebra R S] {ι σ : Type*} [Finite ι] [Finite σ]
    (P : Algebra.Presentation R S ι σ) [hP : P.IsRelativeGlobalCompleteIntersection] :
    Algebra.IsRelativeGlobalCompleteIntersection R S := by
  refine ⟨Nat.card ι, Nat.card σ, P.reindex (Finite.equivFin ι).symm (Finite.equivFin σ).symm,
    ⟨fun p _ hnt ↦ ?_⟩⟩
  simpa using hP.ringKrullDim_fiber_add_card_eq_card p hnt

/-- Renaming the variables along `Sum.inr` carries the ideal generated by `f` into the one generated
by the renamed polynomials. -/
theorem rename_inr_mem_span_range {R ι τ κ : Type*} [CommRing R] {f : κ → MvPolynomial ι R}
    {x : MvPolynomial ι R} (hx : x ∈ Ideal.span (Set.range f)) :
    MvPolynomial.rename (R := R) (Sum.inr : ι → τ ⊕ ι) x ∈
      Ideal.span (Set.range fun j ↦ MvPolynomial.rename (R := R) (Sum.inr : ι → τ ⊕ ι) (f j)) := by
  have := Ideal.mem_map_of_mem (MvPolynomial.rename (R := R) (Sum.inr : ι → τ ⊕ ι)) hx
  rwa [Ideal.map_span, ← Set.range_comp] at this

open MvPolynomial in
/-- Given a presentation `S = R[x_i]/I`, `h ∈ R[x_i]` with image `g ∈ S`, and `f_1, …, f_c ∈ I`
with `h I ⊆ (f_1, …, f_c)`, the presentation
`S_g = R[x_i, x_{n+1}]/(f_1, …, f_c, h x_{n+1} - 1)`: in `S_g` the ideal `I` is generated by the
`f_j`. -/
noncomputable def Algebra.Presentation.localizationAwayCompOfMulMem {R S : Type*} [CommRing R]
    [CommRing S] [Algebra R S] {ι σ : Type*} (P : Algebra.Presentation R S ι σ) (h : P.Ring)
    (T : Type*) [CommRing T] [Algebra S T] [Algebra R T] [IsScalarTower R S T]
    [IsLocalization.Away (algebraMap P.Ring S h) T] {c : ℕ} (f : Fin c → P.Ring)
    (hf : ∀ j, f j ∈ P.ker) (hh : ∀ i, h * P.relation i ∈ Ideal.span (Set.range f)) :
    Algebra.Presentation R T (Unit ⊕ ι) (Unit ⊕ Fin c) where
  toGenerators := (P.localizationAwayComp h T).toGenerators
  relation := Sum.elim (fun _ ↦ rename Sum.inr h * X (Sum.inl ()) - 1)
    fun j ↦ rename Sum.inr (f j)
  span_range_relation_eq_ker := by
    refine Eq.trans ?_ (P.localizationAwayComp h T).span_range_relation_eq_ker
    have hrel : (P.localizationAwayComp h T).relation =
        Sum.elim (fun _ ↦ rename Sum.inr h * X (Sum.inl ()) - 1)
          fun i ↦ rename Sum.inr (P.relation i) := rfl
    rw [hrel, Set.Sum.elim_range, Set.Sum.elim_range, Ideal.span_union, Ideal.span_union]
    refine le_antisymm (sup_le le_sup_left ?_) (sup_le le_sup_left ?_)
    · rw [Ideal.span_le]
      rintro _ ⟨j, rfl⟩
      exact Ideal.mem_sup_right (rename_inr_mem_span_range
        (P.span_range_relation_eq_ker ▸ hf j))
    · rw [Ideal.span_le]
      rintro _ ⟨i, rfl⟩
      have h2 : rename (R := R) Sum.inr (P.relation i) =
          -rename Sum.inr (P.relation i) * (rename Sum.inr h * X (Sum.inl ()) - 1) +
            X (Sum.inl ()) * rename Sum.inr (h * P.relation i) := by
        rw [map_mul]
        ring
      beta_reduce
      rw [SetLike.mem_coe, h2]
      exact Ideal.add_mem _ (Ideal.mem_sup_left (Ideal.mul_mem_left _ _
        (Ideal.subset_span ⟨(), rfl⟩))) (Ideal.mem_sup_right (Ideal.mul_mem_left _ _
          (rename_inr_mem_span_range (hh i))))
