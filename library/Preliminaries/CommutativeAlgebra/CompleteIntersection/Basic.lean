/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/CompleteIntersection/Basic.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.Tags.StacksAttribute
public import Mathlib.Algebra.Lie.OfAssociative
public import Mathlib.RingTheory.Ideal.Height
public import Preliminaries.CommutativeAlgebra.CompleteIntersection.Defs
public import Mathlib.Order.CompletePartialOrder
import Mathlib.RingTheory.Ideal.KrullsHeightTheorem
import Mathlib.RingTheory.KrullDimension.Field
import Mathlib.RingTheory.KrullDimension.Polynomial
public import Mathlib.RingTheory.PicardGroup
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.RingTheory.Spectrum.Prime.Jacobson
import Mathlib.RingTheory.TotallySplit
import Mathlib.RingTheory.WittVector.IsPoly
import Mathlib.Tactic.ENatToNat
import Mathlib.Tactic.ReduceModChar
import Mathlib.Topology.Sheaves.Presheaf
import Preliminaries.Tags.EgaSgaAttribute
public import Preliminaries.CommutativeAlgebra.MvPolynomial.MaximalIdeal

/-!
# Localizations of complete intersections over a field

## Main results

* `isGlobalCompleteIntersection_localization`, `isLocalCompleteIntersection_localization`: a
  localization `S_g` of a global (local) complete intersection over a field is one.
* `MvPolynomial.le_ringKrullDim_quotient_span_range`: a nonzero quotient of `k[x₁, …, x_N]` by `C`
  elements has dimension at least `N - C`.
* `gci_transport`, `lci_transport`: both notions are invariant under isomorphism.
* `localCompleteIntersection_cover_iff`: a set of elements generates the unit ideal if and only if
  its standard opens cover the spectrum.
* `IsGlobalCompleteIntersection.finiteType`: a global complete intersection is of finite type.
-/

@[expose] public section

variable (k : Type*) [Field k]

/-- A global complete intersection over `k` is of finite type over `k`. -/
theorem IsGlobalCompleteIntersection.finiteType {A : Type*} [CommRing A] [Algebra k A]
    (hA : IsGlobalCompleteIntersection k A) : Algebra.FiniteType k A := by
  rcases hA with hsub | ⟨n, c, f, e, -, -⟩
  · have := hsub
    exact Module.Finite.finiteType A
  · exact Algebra.FiniteType.of_surjective e.symm.toAlgHom e.symm.surjective

private theorem exists_algEquiv_localizationAway_quotient_span_range_aux {k : Type*} [Field k]
    {S : Type*} [CommRing S] [Algebra k S] {g : S} {n c : ℕ}
    {QP : Algebra.Presentation k (Localization.Away g) (Unit ⊕ Fin n) (Unit ⊕ Fin c)}
    {eσ : Unit ⊕ Fin c ≃ Fin (c + 1)}
    {ren : MvPolynomial (Unit ⊕ Fin n) k ≃ₐ[k] MvPolynomial (Fin (n + 1)) k} :
    Ideal.span (Set.range (fun i ↦ ren (QP.relation (eσ.symm i))))
      = Ideal.map ren.toAlgHom.toRingHom (Ideal.span (Set.range QP.relation)) := by
  classical
  rw [Ideal.map_span]
  congr 1
  rw [show (fun i ↦ ren (QP.relation (eσ.symm i)))
        = (fun x ↦ ren (QP.relation x)) ∘ eσ.symm from rfl, Set.range_comp,
      eσ.symm.surjective.range_eq, Set.image_univ, ← Set.range_comp]
  rfl

/-- Inverting one element adds one variable and one relation to a presentation: if `S` is
presented over `k` by `n` variables and `c` relations, `S ≃ₐ[k] k[x₁, …, xₙ]/(f₁, …, f_c)`, then
for any `g ∈ S` the localization `S_g` is presented by `n + 1` variables and `c + 1` relations,
`S_g ≃ₐ[k] k[x₁, …, x_{n+1}]/(f₁, …, f_c, x_{n+1}·g' − 1)` with `g'` a preimage of `g`. -/
theorem exists_algEquiv_localizationAway_quotient_span_range
    (S : Type*) [CommRing S] [Algebra k S] (g : S)
    (n c : ℕ) (f : Fin c → MvPolynomial (Fin n) k)
    (e : S ≃ₐ[k] (MvPolynomial (Fin n) k ⧸ Ideal.span (Set.range f))) :
    ∃ f' : Fin (c + 1) → MvPolynomial (Fin (n + 1)) k,
      Nonempty (Localization.Away g ≃ₐ[k]
        (MvPolynomial (Fin (n + 1)) k ⧸ Ideal.span (Set.range f'))) := by
  classical
  let Pnaive : Algebra.Presentation k (MvPolynomial (Fin n) k ⧸ Ideal.span (Set.range f))
      (Fin n) (Fin c) := Algebra.Presentation.naive (v := f)
  let P : Algebra.Presentation k S (Fin n) (Fin c) := Pnaive.ofAlgEquiv e.symm
  let Q : Algebra.Presentation S (Localization.Away g) Unit Unit :=
    Algebra.Presentation.localizationAway (Localization.Away g) g
  let QP : Algebra.Presentation k (Localization.Away g) (Unit ⊕ Fin n) (Unit ⊕ Fin c) := Q.comp P
  let eι : (Unit ⊕ Fin n) ≃ Fin (n + 1) :=
    (Equiv.sumCongr finOneEquiv.symm (Equiv.refl (Fin n))).trans
      (finSumFinEquiv.trans (finCongr (by lia)))
  let eσ : (Unit ⊕ Fin c) ≃ Fin (c + 1) :=
    (Equiv.sumCongr finOneEquiv.symm (Equiv.refl (Fin c))).trans
      (finSumFinEquiv.trans (finCongr (by lia)))
  let ren : MvPolynomial (Unit ⊕ Fin n) k ≃ₐ[k] MvPolynomial (Fin (n + 1)) k :=
    MvPolynomial.renameEquiv k eι
  refine ⟨fun i ↦ ren (QP.relation (eσ.symm i)), ⟨?_⟩⟩
  let qe : QP.Quotient ≃ₐ[k] Localization.Away g := QP.quotientEquiv.restrictScalars k
  let s2 : QP.Quotient ≃ₐ[k]
      (MvPolynomial (Unit ⊕ Fin n) k ⧸ Ideal.span (Set.range QP.relation)) :=
    Ideal.quotientEquivAlgOfEq k QP.span_range_relation_eq_ker.symm
  have hmap : Ideal.span (Set.range (fun i ↦ ren (QP.relation (eσ.symm i))))
      = Ideal.map ren.toAlgHom.toRingHom (Ideal.span (Set.range QP.relation)) :=
    exists_algEquiv_localizationAway_quotient_span_range_aux
  let s3 : (MvPolynomial (Unit ⊕ Fin n) k ⧸ Ideal.span (Set.range QP.relation)) ≃ₐ[k]
      (MvPolynomial (Fin (n + 1)) k ⧸
        Ideal.span (Set.range (fun i ↦ ren (QP.relation (eσ.symm i))))) :=
    Ideal.quotientEquivAlg _ _ ren hmap
  exact (qe.symm.trans s2).trans s3

/-- A nonzero quotient of a polynomial ring in `N` variables over a field by `C` elements has
dimension at least `N - C`. -/
theorem MvPolynomial.le_ringKrullDim_quotient_span_range (N C : ℕ)
    (f : Fin C → MvPolynomial (Fin N) k)
    (hne : Nontrivial (MvPolynomial (Fin N) k ⧸ Ideal.span (Set.range f))) :
    ((N - C : ℕ) : WithBot ℕ∞) ≤
      ringKrullDim (MvPolynomial (Fin N) k ⧸ Ideal.span (Set.range f)) := by
  obtain ⟨M, hM, hfM⟩ := Ideal.exists_le_maximal _ (Ideal.Quotient.nontrivial_iff.mp hne)
  have hmax : (M.map (Ideal.Quotient.mk (Ideal.span (Set.range f)))).IsMaximal :=
    Ideal.IsMaximal.map_of_surjective_of_ker_le Ideal.Quotient.mk_surjective
      (Ideal.mk_ker.trans_le hfM)
  have hk := Ideal.height_le_height_add_encard_of_subset (Set.range f)
    fun x hx ↦ hfM (Ideal.subset_span hx)
  have hC : (Set.range f).encard ≤ (C : ℕ∞) := by
    rw [← Set.image_univ]
    exact (Set.encard_image_le f _).trans (by simp)
  rw [height_maximal_ideal_eq N M hM] at hk
  refine le_trans ?_ (Ideal.height_le_ringKrullDim_of_ne_top hmax.ne_top)
  refine (WithBot.coe_le_coe (α := ℕ∞)).mpr ?_
  rw [ENat.natCast_sub]
  exact tsub_le_iff_right.mpr (hk.trans (add_le_add_right hC _))

/-- A nonzero localization `S_g` of a global complete intersection `S ≅ k[x₁, …, xₙ]/(f₁, …, f_c)`
over `k` has `dim (S_g) ≥ n - c`. -/
theorem le_ringKrullDim_localizationAway_quotient_span_range
    (S : Type*) [CommRing S] [Algebra k S] (g : S)
    (n c : ℕ) (f : Fin c → MvPolynomial (Fin n) k)
    (e : S ≃ₐ[k] (MvPolynomial (Fin n) k ⧸ Ideal.span (Set.range f)))
    (hne : ¬ Subsingleton (Localization.Away g)) :
    ((n - c : ℕ) : WithBot ℕ∞) ≤ ringKrullDim (Localization.Away g) := by
  obtain ⟨f', ⟨e'⟩⟩ := exists_algEquiv_localizationAway_quotient_span_range k S g n c f e
  have : Nontrivial (Localization.Away g) := not_subsingleton_iff_nontrivial.mp hne
  rw [ringKrullDim_eq_of_ringEquiv e'.toRingEquiv, ← Nat.add_sub_add_right n 1 c]
  exact MvPolynomial.le_ringKrullDim_quotient_span_range k _ _ f' e'.symm.toEquiv.nontrivial

/-- A nonzero localization `S_g` of a global complete intersection `S ≅ k[x₁, …, xₙ]/(f₁, …, f_c)`
over `k` with `dim S = n - c` again has dimension `n - c`. -/
theorem ringKrullDim_localizationAway_quotient_span_range
    (S : Type*) [CommRing S] [Algebra k S] [Algebra.FiniteType k S] (g : S)
    (n c : ℕ) (f : Fin c → MvPolynomial (Fin n) k)
    (e : S ≃ₐ[k] (MvPolynomial (Fin n) k ⧸ Ideal.span (Set.range f)))
    (hdim : ringKrullDim S = ((n - c : ℕ) : WithBot ℕ∞))
    (hne : ¬ Subsingleton (Localization.Away g)) :
    ringKrullDim (Localization.Away g) = ((n - c : ℕ) : WithBot ℕ∞) := by
  refine le_antisymm ?_ (le_ringKrullDim_localizationAway_quotient_span_range k S g n c f e hne)
  have hmono : Monotone (PrimeSpectrum.comap (algebraMap S (Localization.Away g))) :=
    fun _ _ h ↦ Ideal.comap_mono h
  exact (Order.krullDim_le_of_strictMono _ (hmono.strictMono_of_injective
    (PrimeSpectrum.localization_comap_injective _ (Submonoid.powers g)))).trans_eq hdim

/-- Being a global complete intersection over `k` is invariant under isomorphism of `k`-algebras:
if `A ≃ₐ[k] B` and `A` is a global complete intersection over `k`, then so is `B`. -/
theorem gci_transport {A B : Type*} [CommRing A] [CommRing B] [Algebra k A] [Algebra k B]
    (e : A ≃ₐ[k] B) (hA : IsGlobalCompleteIntersection k A) :
    IsGlobalCompleteIntersection k B := by
  rcases hA with hsub | ⟨n, c, f, eA, hcn, hdim⟩
  · exact Or.inl (e.toEquiv.symm.subsingleton)
  · exact Or.inr ⟨n, c, f, e.symm.trans eA, hcn,
      (ringKrullDim_eq_of_ringEquiv e.toRingEquiv).symm.trans hdim⟩

/-- Being a local complete intersection over `k` is invariant under isomorphism of `k`-algebras:
if `A ≃ₐ[k] B` and `A` is a local complete intersection over `k`, then so is `B`. -/
theorem lci_transport {A B : Type*} [CommRing A] [CommRing B] [Algebra k A] [Algebra k B]
    (e : A ≃ₐ[k] B) (hA : IsLocalCompleteIntersection k A) :
    IsLocalCompleteIntersection k B := by
  obtain ⟨t, ht, hgci⟩ := hA
  refine ⟨e '' t, by rw [← Ideal.map_span, ht, Ideal.map_top], ?_⟩
  rintro _ ⟨a, ha, rfl⟩
  exact gci_transport k (IsLocalization.algEquivOfAlgEquiv (A := k) (R := A) (P := B)
    (S := Localization.Away a) (Q := Localization.Away (e a))
    (M := Submonoid.powers a) (T := Submonoid.powers (e a)) e
    (Submonoid.map_powers (e : A ≃+* B).toMonoidHom a)) (hgci a ha)

/-- If `S` is a global complete intersection over a field `k`, so is the localization `S_g` for
`g ∈ S`. -/
@[stacks 00SA "part (1): a localization of a global complete intersection over a field is a global
complete intersection over that field"]
theorem isGlobalCompleteIntersection_localization
    (S : Type*) [CommRing S] [Algebra k S] (g : S)
    (hS : IsGlobalCompleteIntersection k S) :
    IsGlobalCompleteIntersection k (Localization.Away g) := by
  have := hS.finiteType
  by_cases hsub : Subsingleton (Localization.Away g)
  · exact Or.inl hsub
  · rcases hS with hSsub | ⟨n, c, f, e, hcn, hdim⟩
    · exact absurd (by have := hSsub; infer_instance) hsub
    · obtain ⟨f', ⟨e'⟩⟩ := exists_algEquiv_localizationAway_quotient_span_range k S g n c f e
      refine Or.inr ⟨n + 1, c + 1, f', e', by lia, ?_⟩
      rw [ringKrullDim_localizationAway_quotient_span_range k S g n c f e hdim hsub]
      congr 1
      lia
