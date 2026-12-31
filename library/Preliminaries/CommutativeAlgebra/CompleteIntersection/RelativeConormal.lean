/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/CompleteIntersection/RelativeConormal.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.RingTheory.MvPolynomial.Ideal
public import Mathlib.CategoryTheory.Monoidal.Tor
public import Mathlib.CategoryTheory.Abelian.Refinements
public import Mathlib.Algebra.Category.ModuleCat.Projective
public import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.RingTheory.KrullDimension.Polynomial
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.Tactic.ENatToNat
import Std.Tactic.BVDecide.Normalize.Prop
public import Preliminaries.CommutativeAlgebra.CohenMacaulay.Equidimensional
public import Preliminaries.CommutativeAlgebra.CohenMacaulay.MvPolynomial
public import Preliminaries.CommutativeAlgebra.CompleteIntersection.AtPrime.LocalCriterion
public import Preliminaries.CommutativeAlgebra.CompleteIntersection.AtPrime.GlobalFromLocal
public import Preliminaries.CommutativeAlgebra.CompleteIntersection.AtPrime.Criterion
public import Preliminaries.CommutativeAlgebra.Flat.LocalCriteria.SquareZeroTor
public import Preliminaries.CommutativeAlgebra.Flat.LocalCriteria.SquareZeroCriterion
public import Preliminaries.CommutativeAlgebra.Flat.LocalCriteria.FibreCriteria
public import Preliminaries.CommutativeAlgebra.Flat.LocalCriteria.TorAndNilpotentDescent
public import Preliminaries.CommutativeAlgebra.KrullDimension.BaseChange
public import Preliminaries.CommutativeAlgebra.MvPolynomial.FiberAtPrime
public import Preliminaries.CommutativeAlgebra.Sequence.Regular.Basic
import Preliminaries.Tags.EgaSgaAttribute

/-!
# Regular sequences, flatness and the conormal module of a relative global complete intersection

Let `S = R[x_1, …, x_n]/(f_1, …, f_c)` be a relative global complete intersection with kernel `I`,
and let `𝔮'` be the prime of `R[x_1, …, x_n]` that corresponds to a prime of `S`.

## Main results

* `f_1, …, f_c` is a regular sequence in `R[x_1, …, x_n]_{𝔮'}`.
* `Algebra.Presentation.flat_localization_quotient_relation`: `R[x_1, …, x_n]_{𝔮'}/(f_1, …, f_i)` is
  flat over `R`.
* `Algebra.Presentation.exists_basis_cotangent_relation`: `I/I²` is free over `S` with basis the
  classes of `f_1, …, f_c`.

## References

* [Stacks Project, Tag 00SV](https://stacks.math.columbia.edu/tag/00SV)
-/

@[expose] public section

open MvPolynomial TensorProduct

universe u

/-! ### The fibre over a field: the relations are a regular sequence -/

/-- An irreducible space is equidimensional: it has exactly one irreducible component. -/
private lemma equidimensional_of_irreducibleSpace (X : Type*) [TopologicalSpace X]
    [IrreducibleSpace X] : TopologicalSpace.Equidimensional X := by
  intro Z hZ W hW
  rw [irreducibleComponents_eq_singleton, Set.mem_singleton_iff] at hZ hW
  rw [hZ, hW]

/-- Let `k` be a field and `f₁, …, f_c ∈ k[xᵢ]` (finitely many variables) cut out a closed subset
of dimension at most `n - c`, `n` the number of variables. Then the `fⱼ` form a regular sequence
in the local ring of `k[xᵢ]` at any prime containing them. -/
private lemma isRegular_of_ringKrullDim_le {k : Type*} [Field k] {ι : Type*} [Finite ι] {c : ℕ}
    (f : Fin c → MvPolynomial ι k)
    (hdim :
      ringKrullDim (MvPolynomial ι k ⧸ Ideal.span (Set.range f)) + (c : WithBot ℕ∞) ≤
        ((Nat.card ι : ℕ) : WithBot ℕ∞))
    (q : Ideal (MvPolynomial ι k)) [q.IsPrime] (hq : Ideal.span (Set.range f) ≤ q) (Sq : Type*)
    [CommRing Sq] [Algebra (MvPolynomial ι k) Sq] [IsLocalization.AtPrime Sq q] :
    RingTheory.Sequence.IsRegular Sq ((List.ofFn f).map (algebraMap (MvPolynomial ι k) Sq)) := by
  have hk :
    ∀ (p : Ideal k) [p.IsPrime],
      Module.IsMaximalCohenMacaulay (Localization.AtPrime p) (Localization.AtPrime p) :=
    fun _ _ ↦ isMaximalCohenMacaulay_self_of_isField _ (IsArtinianRing.isField_of_isDomain _)
  have hS :
    ∀ (p : Ideal (MvPolynomial ι k)) [p.IsPrime],
      Module.IsMaximalCohenMacaulay (Localization.AtPrime p) (Localization.AtPrime p) :=
    fun p _ ↦
    Module.IsMaximalCohenMacaulay.of_isLocalization_atPrime_mvPolynomial hk p
      (Localization.AtPrime p)
  have hd : ringKrullDim (MvPolynomial ι k) = ((Nat.card ι : ℕ) : WithBot ℕ∞) := by
    rw [MvPolynomial.ringKrullDim_of_isNoetherianRing,
      ringKrullDim_eq_zero_of_isField (Semifield.toIsField k), zero_add,
      ENat.card_eq_coe_natCard]
    rfl
  have hlen : (List.ofFn f).length = c := List.length_ofFn
  have hne : Ideal.ofList (List.ofFn f) ≠ ⊤ := by
    rw [Ideal.ofList_ofFn]
    exact fun h ↦ Ideal.IsPrime.ne_top ‹q.IsPrime› (top_le_iff.mp (h ▸ hq))
  refine
    (Module.IsMaximalCohenMacaulay.ringKrullDim_quotient_add_length_eq_and_isRegular (k := k) hS
          (equidimensional_of_irreducibleSpace _) (Nat.card ι) hd (List.ofFn f) hne ?_).2
      q (by rwa [Ideal.ofList_ofFn]) Sq
  rw [Ideal.ofList_ofFn, hlen]
  exact hdim

/-! ### Base change of a polynomial quotient -/

/-- `K ⊗_R (R[xᵢ]/(f₁, …, f_c)) ≅ K[xᵢ]/(f̄₁, …, f̄_c)` as `K`-algebras. -/
lemma nonempty_algEquiv_tensor_quotient {R : Type*} [CommRing R] (K : Type*) [CommRing K]
    [Algebra R K] {ι : Type*} {c : ℕ} (f : Fin c → MvPolynomial ι R) :
    Nonempty
      ((K ⊗[R] (MvPolynomial ι R ⧸ Ideal.span (Set.range f))) ≃ₐ[K]
        (MvPolynomial ι K ⧸
          Ideal.span (Set.range fun i ↦ MvPolynomial.map (algebraMap R K) (f i)))) := by
  refine
    ⟨(Algebra.TensorProduct.tensorQuotientEquiv K (MvPolynomial ι R) K
            (Ideal.span (Set.range f))).trans
        (Ideal.quotientEquivAlg _ _ (MvPolynomial.algebraTensorAlgEquiv R K) ?_)⟩
  rw [Ideal.map_span, Ideal.map_span, ← Set.range_comp, ← Set.range_comp]
  simp [Function.comp_def]

/-! ### Descent to a finite type `ℤ`-subalgebra -/

/-- Finitely many polynomials over `R` are the images of polynomials over a finite type
ℤ-subalgebra of `R`. -/
private lemma exists_fg_subalgebra_map_eq {R : Type*} [CommRing R] {ι : Type*} {n : Type*}
    [Finite n] (g : n → MvPolynomial ι R) :
    ∃ (R₀ : Subalgebra ℤ R) (g₀ : n → MvPolynomial ι R₀),
      IsNoetherianRing R₀ ∧ ∀ i, MvPolynomial.map (algebraMap R₀ R) (g₀ i) = g i := by
  classical
  let _ := Fintype.ofFinite n
  set T : Finset R :=
    Finset.univ.biUnion fun i : n ↦ (g i).support.image fun d ↦ (g i).coeff d with
    hTdef
  set R₀ : Subalgebra ℤ R := Algebra.adjoin ℤ (T : Set R) with hR₀
  have hmem : ∀ (i : n) (d : ι →₀ ℕ), d ∈ (g i).support → (g i).coeff d ∈ R₀ := by
    intro i d hd
    refine Algebra.subset_adjoin ?_
    simp only [Finset.mem_coe, hTdef, Finset.mem_biUnion, Finset.mem_univ, true_and]
    exact ⟨i, Finset.mem_image_of_mem _ hd⟩
  have key : ∀ i, ∃ p : MvPolynomial ι R₀, MvPolynomial.map (algebraMap R₀ R) p = g i := by
    intro i
    refine
      ⟨∑ d ∈ (g i).support,
          MvPolynomial.monomial d
            (if h : d ∈ (g i).support then (⟨(g i).coeff d, hmem i d h⟩ : R₀) else 0),
        ?_⟩
    rw [map_sum]
    conv_rhs => rw [(g i).as_sum]
    refine Finset.sum_congr rfl fun d hd ↦ ?_
    rw [MvPolynomial.map_monomial]
    simp [hd]
  choose g₀ hg₀ using key
  have : Algebra.FiniteType ℤ R₀ := Algebra.FiniteType.adjoin_of_finite T.finite_toSet
  exact ⟨R₀, g₀, Algebra.FiniteType.isNoetherianRing ℤ R₀, hg₀⟩

/-! ### Lists of generators -/

/-- Regularity of the images of a list in `A ⧸ J` depends only on the ideal `J`. -/
lemma isRegular_quotient_congr {A : Type*} [CommRing A] {J₁ J₂ : Ideal A} (h : J₁ = J₂)
    (fs : List A) (H : RingTheory.Sequence.IsRegular (A ⧸ J₂) (fs.map (Ideal.Quotient.mk J₂))) :
    RingTheory.Sequence.IsRegular (A ⧸ J₁) (fs.map (Ideal.Quotient.mk J₁)) := by
  subst h; exact H

/-- The first `i` generators of the image ideal are the image of the first `i` generators. -/
private lemma ofList_take_map_eq_map {A B : Type*} [CommRing A] [CommRing B] [Algebra A B]
    (l : List A) (i : ℕ) :
    Ideal.ofList ((l.map (algebraMap A B)).take i) =
      (Ideal.ofList (l.take i)).map (algebraMap A B) := by
  rw [Ideal.map_ofList, List.map_take]

/-! ### Over a Noetherian base: the relations are a regular sequence with flat partial quotients -/

section Heart

variable {R₀ : Type*} [CommRing R₀] [IsNoetherianRing R₀] {ι : Type*} [Finite ι] {c : ℕ}

omit [IsNoetherianRing R₀] in
/-- Let `f₁, …, f_c ∈ R₀[xᵢ]` lie in a prime `Q`, and let the fibre `κ(p₀)[xᵢ]/(f̄)` over
`p₀ = Q ∩ R₀` have dimension at most `n - c`. Then the `fⱼ` form a regular sequence in the fibre
`R₀[xᵢ]_Q/p₀R₀[xᵢ]_Q`. -/
private lemma isRegular_quotient_maximalIdeal (f : Fin c → MvPolynomial ι R₀)
    (Q : Ideal (MvPolynomial ι R₀)) [Q.IsPrime] (hQ : Ideal.span (Set.range f) ≤ Q)
    (hdim : ringKrullDim (MvPolynomial ι (Q.under R₀).ResidueField ⧸ Ideal.span (Set.range fun i ↦
        MvPolynomial.map (algebraMap R₀ (Q.under R₀).ResidueField) (f i))) +
      (c : WithBot ℕ∞) ≤ ((Nat.card ι : ℕ) : WithBot ℕ∞)) :
    let _ := Localization.AtPrime.algebraOfLiesOver (Q.under R₀) Q
    let I := (IsLocalRing.maximalIdeal (Localization.AtPrime (Q.under R₀))).map
      (algebraMap (Localization.AtPrime (Q.under R₀)) (Localization.AtPrime Q))
    RingTheory.Sequence.IsRegular (Localization.AtPrime Q ⧸ I)
      (((List.ofFn f).map (algebraMap (MvPolynomial ι R₀) (Localization.AtPrime Q))).map
        (Ideal.Quotient.mk I)) := by
  classical
  let _ := Localization.AtPrime.algebraOfLiesOver (Q.under R₀) Q
  refine isRegular_quotient_congr
    (J₂ := Ideal.map (algebraMap R₀ (Localization.AtPrime Q)) (Q.under R₀)) ?_ _ ?_
  · rw [← Localization.AtPrime.map_eq_maximalIdeal, Ideal.map_map, ← IsScalarTower.algebraMap_eq]
  · let := MvPolynomial.FiberAtPrime.algebra Q
    have := MvPolynomial.FiberAtPrime.isLocalization Q
    have := isRegular_of_ringKrullDim_le (fun i ↦ MvPolynomial.FiberAtPrime.residueMap Q (f i))
      hdim (MvPolynomial.FiberAtPrime.basePrime Q)
      (Ideal.span_le.2 (by
        rintro x ⟨i, rfl⟩
        exact MvPolynomial.FiberAtPrime.residueMap_mem_basePrime Q
          (hQ (Ideal.subset_span ⟨i, rfl⟩))))
      (MvPolynomial.FiberAtPrime Q)
    simpa only [List.map_ofFn, Function.comp_def, RingHom.algebraMap_toAlgebra,
      MvPolynomial.FiberAtPrime.ofResidueField_residueMap, MvPolynomial.FiberAtPrime.mk,
      RingHom.comp_apply] using this

/-- Let `R₀` be Noetherian, let `f₁, …, f_c ∈ R₀[xᵢ]` lie in a prime `Q`, and let the fibre
`κ(p₀)[xᵢ]/(f̄)` over `p₀ = Q ∩ R₀` have dimension at most `n - c`. Then the `fⱼ` form a regular
sequence in `R₀[xᵢ]_Q`, and `R₀[xᵢ]_Q/(f₁, …, fᵢ)` is flat over `R₀` for every `i`. -/
@[sga "7 VI 4.14" "partial"]
private lemma isRegular_and_flat_localization (f : Fin c → MvPolynomial ι R₀)
    (Q : Ideal (MvPolynomial ι R₀)) [Q.IsPrime] (hQ : Ideal.span (Set.range f) ≤ Q)
    (p₀ : Ideal R₀) [p₀.IsPrime] (hp₀ : p₀ = Q.under R₀)
    (hdim :
      ringKrullDim
            (MvPolynomial ι p₀.ResidueField ⧸
              Ideal.span
                (Set.range fun i ↦ MvPolynomial.map (algebraMap R₀ p₀.ResidueField) (f i))) +
          (c : WithBot ℕ∞) ≤
        ((Nat.card ι : ℕ) : WithBot ℕ∞)) :
    RingTheory.Sequence.IsRegular (Localization.AtPrime Q)
        ((List.ofFn f).map (algebraMap (MvPolynomial ι R₀) (Localization.AtPrime Q))) ∧
      ∀ i, Module.Flat R₀ (Localization.AtPrime Q ⧸ Ideal.ofList
        (((List.ofFn f).map
          (algebraMap (MvPolynomial ι R₀) (Localization.AtPrime Q))).take i)) := by
  subst hp₀
  let : Algebra (Localization.AtPrime (Q.under R₀)) (Localization.AtPrime Q) :=
    Localization.AtPrime.algebraOfLiesOver (Q.under R₀) Q
  have : IsNoetherianRing (Localization.AtPrime Q) :=
    IsLocalization.isNoetherianRing Q.primeCompl (Localization.AtPrime Q) inferInstance
  have : IsNoetherianRing (Localization.AtPrime (Q.under R₀)) :=
    IsLocalization.isNoetherianRing (Q.under R₀).primeCompl
      (Localization.AtPrime (Q.under R₀)) inferInstance
  have : IsLocalHom (algebraMap (Localization.AtPrime (Q.under R₀)) (Localization.AtPrime Q)) := by
    rw [Localization.AtPrime.algebraMap_eq]
    exact Localization.isLocalHom_localRingHom _ _ _ _
  have : Module.Flat (Localization.AtPrime (Q.under R₀)) (Localization.AtPrime Q) := by
    have h1 : Module.Flat R₀ (Localization.AtPrime Q) := Module.Flat.trans R₀ (MvPolynomial ι R₀) _
    exact (Module.flat_iff_of_isLocalization (Localization.AtPrime (Q.under R₀))
      (Q.under R₀).primeCompl (Localization.AtPrime Q)).2 h1
  obtain ⟨hreg, hflat⟩ :=
    Module.Flat.isRegular_and_flat_quotient_ofList_take_of_isRegular_maximalIdeal
      (isRegular_quotient_maximalIdeal f Q hQ hdim)
  refine ⟨hreg, fun i ↦ ?_⟩
  have := hflat i
  exact Module.Flat.trans R₀ (Localization.AtPrime (Q.under R₀)) _

end Heart

/-! ### Dimension transfer along a change of base ring -/

section BaseChange

attribute [local instance] Algebra.TensorProduct.rightAlgebra

/-- The dimension of `k[x_i]/(f)` is unchanged by extending the field `k ⊆ K` (Stacks 00P3). -/
private lemma ringKrullDim_quotient_map_eq {k K : Type*} [Field k] [Field K] [Algebra k K]
    {ι : Type*} [Finite ι] {c : ℕ} (f : Fin c → MvPolynomial ι k) :
    ringKrullDim (MvPolynomial ι k ⧸ Ideal.span (Set.range f)) =
      ringKrullDim
        (MvPolynomial ι K ⧸
          Ideal.span (Set.range fun i ↦ MvPolynomial.map (algebraMap k K) (f i))) := by
  have h1 :
    ringKrullDim (MvPolynomial ι k ⧸ Ideal.span (Set.range f)) =
      ringKrullDim (K ⊗[k] (MvPolynomial ι k ⧸ Ideal.span (Set.range f))) :=
    Algebra.IsPushout.ringKrullDim_eq k K _ _
  obtain ⟨e⟩ := nonempty_algEquiv_tensor_quotient (R := k) K f
  rw [h1, ringKrullDim_eq_of_ringEquiv e.toRingEquiv]

/-- The fibre dimension over `p₀ = p ∩ R₀` of relations descended to `R₀ ⊆ R` is the fibre dimension
over `p` of the original relations; in particular the bound `dim + c ≤ n` descends. -/
private lemma ringKrullDim_fiber_le_of_algebraMap {R₀ R : Type*} [CommRing R₀] [CommRing R]
    [Algebra R₀ R] {ι : Type*} [Finite ι] {c : ℕ} (f₀ : Fin c → MvPolynomial ι R₀) (p : Ideal R)
    [p.IsPrime]
    (hdim :
      ringKrullDim
            (MvPolynomial ι p.ResidueField ⧸
              Ideal.span
                (Set.range fun i ↦
                  MvPolynomial.map ((algebraMap R p.ResidueField).comp (algebraMap R₀ R))
                    (f₀ i))) +
          (c : WithBot ℕ∞) =
        ((Nat.card ι : ℕ) : WithBot ℕ∞)) :
    ringKrullDim
          (MvPolynomial ι (Ideal.under R₀ p).ResidueField ⧸
            Ideal.span
              (Set.range fun i ↦
                MvPolynomial.map (algebraMap R₀ (Ideal.under R₀ p).ResidueField) (f₀ i))) +
        (c : WithBot ℕ∞) ≤
      ((Nat.card ι : ℕ) : WithBot ℕ∞) := by
  let : Algebra (Ideal.under R₀ p).ResidueField p.ResidueField :=
    (Ideal.ResidueField.map (Ideal.under R₀ p) p (algebraMap R₀ R) rfl).toAlgebra
  have hcomp :
    (algebraMap (Ideal.under R₀ p).ResidueField p.ResidueField).comp
        (algebraMap R₀ (Ideal.under R₀ p).ResidueField) =
      (algebraMap R p.ResidueField).comp (algebraMap R₀ R) := by
    refine RingHom.ext fun r ↦ ?_
    rw [RingHom.comp_apply, RingHom.algebraMap_toAlgebra, Ideal.ResidueField.map_algebraMap,
      RingHom.comp_apply]
  have hmain :=
    ringKrullDim_quotient_map_eq (k := (Ideal.under R₀ p).ResidueField) (K := p.ResidueField)
      (fun i ↦ MvPolynomial.map (algebraMap R₀ _) (f₀ i))
  have hfam :
    (fun i ↦
        MvPolynomial.map (algebraMap (Ideal.under R₀ p).ResidueField p.ResidueField)
          (MvPolynomial.map (algebraMap R₀ (Ideal.under R₀ p).ResidueField) (f₀ i))) =
      fun i ↦ MvPolynomial.map ((algebraMap R p.ResidueField).comp (algebraMap R₀ R)) (f₀ i) := by
    funext i
    rw [MvPolynomial.map_map, hcomp]
  rw [hfam] at hmain
  rw [hmain]
  exact le_of_eq hdim

end BaseChange

/-! ### Descent to a Noetherian base -/

section Descent

variable {R : Type*} [CommRing R] {ι : Type*} {c : ℕ}

/-- Let `f₁, …, f_c ∈ R[xᵢ]` lie in a prime `Q` over which the fibre has dimension `n - c`, and let
`g` be finitely many further polynomials. All of these are defined over a subring `R₀ ⊆ R` of finite
type over `ℤ` such that, at `Q₀ = Q ∩ R₀[xᵢ]`, the `fⱼ` form a regular sequence in `R₀[xᵢ]_{Q₀}`
with partial quotients flat over `R₀`. -/
private lemma exists_descent {R : Type u} [CommRing R] [Finite ι] (f : Fin c → MvPolynomial ι R)
    (Q : Ideal (MvPolynomial ι R)) [Q.IsPrime] (hQ : Ideal.span (Set.range f) ≤ Q)
    (hdim :
      ringKrullDim
            (MvPolynomial ι (Q.under R).ResidueField ⧸
              Ideal.span
                (Set.range fun i ↦
                  MvPolynomial.map (algebraMap R (Q.under R).ResidueField) (f i))) +
          (c : WithBot ℕ∞) =
        ((Nat.card ι : ℕ) : WithBot ℕ∞))
    {m : Type*} [Finite m] (g : m → MvPolynomial ι R) :
    ∃ (R₀ : Type u) (_ : CommRing R₀) (_ : Algebra R₀ R) (f₀ : Fin c → MvPolynomial ι R₀)
      (g₀ : m → MvPolynomial ι R₀), Function.Injective (algebraMap R₀ R) ∧
      (∀ i, MvPolynomial.map (algebraMap R₀ R) (f₀ i) = f i) ∧
      (∀ j, MvPolynomial.map (algebraMap R₀ R) (g₀ j) = g j) ∧
      RingTheory.Sequence.IsRegular
        (Localization.AtPrime (Q.comap (MvPolynomial.map (algebraMap R₀ R))))
        ((List.ofFn f₀).map (algebraMap (MvPolynomial ι R₀)
          (Localization.AtPrime (Q.comap (MvPolynomial.map (algebraMap R₀ R)))))) ∧
      ∀ i, Module.Flat R₀ (Localization.AtPrime (Q.comap (MvPolynomial.map (algebraMap R₀ R))) ⧸
        Ideal.ofList (((List.ofFn f₀).map (algebraMap (MvPolynomial ι R₀)
          (Localization.AtPrime (Q.comap (MvPolynomial.map (algebraMap R₀ R)))))).take i)) := by
  obtain ⟨R₀, g₀, hnoeth, hg₀⟩ := exists_fg_subalgebra_map_eq (Sum.elim f g)
  have := hnoeth
  have hf : ∀ j, MvPolynomial.map (algebraMap R₀ R) (g₀ (Sum.inl j)) = f j :=
    fun j ↦ hg₀ (Sum.inl j)
  set Q₀ := Q.comap (MvPolynomial.map (algebraMap R₀ R)) with hQ₀def
  have hQ₀ : Ideal.span (Set.range fun j ↦ g₀ (Sum.inl j)) ≤ Q₀ := by
    refine Ideal.span_le.2 ?_
    rintro x ⟨j, rfl⟩
    rw [SetLike.mem_coe, hQ₀def, Ideal.mem_comap, hf]
    exact hQ (Ideal.subset_span ⟨j, rfl⟩)
  have hunder : (Q.under R).under R₀ = Q₀.under R₀ := by
    rw [Ideal.under, Ideal.under, Ideal.under, hQ₀def, Ideal.comap_comap, Ideal.comap_comap]
    congr 1
    refine RingHom.ext fun r ↦ ?_
    simp [MvPolynomial.algebraMap_eq]
  have hfam : (fun j ↦ MvPolynomial.map
      ((algebraMap R (Q.under R).ResidueField).comp (algebraMap R₀ R)) (g₀ (Sum.inl j))) =
      fun j ↦ MvPolynomial.map (algebraMap R (Q.under R).ResidueField) (f j) :=
    funext fun j ↦ by rw [← MvPolynomial.map_map, hf]
  have hdim₀ := ringKrullDim_fiber_le_of_algebraMap (R₀ := R₀) (R := R) _ (Q.under R)
    (by rw [hfam]; exact hdim)
  exact ⟨↥R₀, inferInstance, inferInstance, fun j ↦ g₀ (Sum.inl j), fun j ↦ g₀ (Sum.inr j),
    fun _ _ h ↦ Subtype.ext (by simpa using h), hf, fun j ↦ hg₀ (Sum.inr j),
    isRegular_and_flat_localization _ Q₀ hQ₀ _ hunder hdim₀⟩

variable (R₀ : Type*) [CommRing R₀] [Algebra R₀ R] (Q : Ideal (MvPolynomial ι R)) [Q.IsPrime]

/-- The map `R₀[xᵢ]_{Q₀} → R[xᵢ]_Q`, `Q₀ = Q ∩ R₀[xᵢ]`, induced by `R₀ ⊆ R`. -/
private noncomputable abbrev descLoc :
    Localization.AtPrime (Q.comap (MvPolynomial.map (σ := ι) (algebraMap R₀ R))) →+*
      Localization.AtPrime Q :=
  Localization.localRingHom _ Q (MvPolynomial.map (algebraMap R₀ R)) rfl

/-- `descLoc` extends `R₀[x_i] → R[x_i]`. -/
private lemma descLoc_algebraMap (x : MvPolynomial ι R₀) :
    descLoc R₀ Q (algebraMap _ _ x) =
      algebraMap _ (Localization.AtPrime Q) (MvPolynomial.map (algebraMap R₀ R) x) :=
  Localization.localRingHom_to_map _ _ _ _ x

/-- The partial ideals `(f₁, …, fᵢ)` of the descended relations generate the partial ideals of
the relations. -/
private lemma map_descLoc_ofList_take {f : Fin c → MvPolynomial ι R}
    {f₀ : Fin c → MvPolynomial ι R₀} (hf : ∀ j, MvPolynomial.map (algebraMap R₀ R) (f₀ j) = f j)
    (i : ℕ) :
    Ideal.map (descLoc R₀ Q) (Ideal.ofList (((List.ofFn f₀).map (algebraMap _ _)).take i)) =
      Ideal.ofList (((List.ofFn f).map (algebraMap _ (Localization.AtPrime Q))).take i) := by
  rw [Ideal.map_ofList]
  simp [List.map_take, List.map_ofFn, Function.comp_def, hf]

end Descent

/-! ### Clearing denominators in a localized polynomial ring -/

/-- If the image of `a ∈ A` in `A_Q` lies in the ideal generated by `J ⊆ A`, then `t a ∈ J` for some
`t ∉ Q`. -/
theorem Localization.AtPrime.exists_notMem_mul_mem_of_algebraMap_mem {A : Type*} [CommRing A]
    (Q : Ideal A) [Q.IsPrime] {J : Ideal A} {a : A}
    (h : algebraMap A (Localization.AtPrime Q) a ∈ J.map (algebraMap A _)) :
    ∃ t ∉ Q, t * a ∈ J := by
  obtain ⟨⟨⟨z, hz⟩, s⟩, e⟩ := (IsLocalization.mem_map_algebraMap_iff Q.primeCompl _).mp h
  rw [← map_mul, IsLocalization.eq_iff_exists Q.primeCompl] at e
  obtain ⟨u, hu⟩ := e
  refine ⟨u * s, Q.primeCompl.mul_mem u.2 s.2, ?_⟩
  have : (u : A) * s * a = u * z := by rw [← hu]; ring
  rw [this]
  exact J.mul_mem_left _ hz

/-! ### Part (2): the partial quotients are flat -/

section Flat

variable {R : Type*} [CommRing R] {ι : Type*} {c : ℕ}

/-- A relation `∑ rⱼ xⱼ = 0` over `R` in a quotient `A_Q/J A_Q` of a localized polynomial ring,
cleared of denominators: there are `s ∉ Q` and numerators `aⱼ ∈ A = R[xᵢ]` with `aⱼ = s xⱼ`, and a
`t ∉ Q` with `t ∑ rⱼ aⱼ ∈ J`. -/
private lemma exists_relation_of_sum_smul_eq_zero (Q : Ideal (MvPolynomial ι R)) [Q.IsPrime]
    (J : Ideal (MvPolynomial ι R)) {l : ℕ} {r : Fin l → R}
    {x : Fin l → Localization.AtPrime Q ⧸ J.map (algebraMap _ (Localization.AtPrime Q))}
    (hsum : ∑ j, r j • x j = 0) :
    ∃ s ∉ Q, ∃ a : Fin l → MvPolynomial ι R,
      (∀ j, Ideal.Quotient.mk _ (algebraMap _ (Localization.AtPrime Q) (a j)) =
        Ideal.Quotient.mk _ (algebraMap _ (Localization.AtPrime Q) s) * x j) ∧
      ∃ t ∉ Q, t * ∑ j, MvPolynomial.C (r j) * a j ∈ J := by
  classical
  choose y hy using fun j ↦ Ideal.Quotient.mk_surjective (x j)
  obtain ⟨s, hs⟩ := IsLocalization.exist_integer_multiples Q.primeCompl Finset.univ y
  choose a ha using fun j ↦ hs j (Finset.mem_univ j)
  have hC : ∀ z : R, algebraMap R (Localization.AtPrime Q) z =
      algebraMap (MvPolynomial ι R) (Localization.AtPrime Q) (MvPolynomial.C z) := fun z ↦ by
    rw [IsScalarTower.algebraMap_apply R (MvPolynomial ι R), MvPolynomial.algebraMap_eq]
  have ha' : ∀ j, algebraMap _ (Localization.AtPrime Q) (a j) =
      algebraMap _ (Localization.AtPrime Q) (s : MvPolynomial ι R) * y j := fun j ↦ by
    rw [ha j, Algebra.smul_def]
  refine ⟨s, s.2, a, fun j ↦ by rw [ha', map_mul, hy], ?_⟩
  have h0 : ∑ j, r j • y j ∈ J.map (algebraMap _ (Localization.AtPrime Q)) := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_sum, ← hsum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Algebra.smul_def, Algebra.smul_def, map_mul, Ideal.Quotient.mk_algebraMap, hy]
  refine Localization.AtPrime.exists_notMem_mul_mem_of_algebraMap_mem Q ?_
  have h1 := Ideal.mul_mem_left _ (algebraMap _ (Localization.AtPrime Q) (s : MvPolynomial ι R)) h0
  rw [Finset.mul_sum] at h1
  rw [map_sum]
  refine (congrArg (· ∈ J.map (algebraMap _ (Localization.AtPrime Q)))
    (Finset.sum_congr rfl fun j _ ↦ ?_)).mpr h1
  rw [map_mul, ha', ← hC, Algebra.smul_def]
  ring

/-- The map `R₀[xᵢ]_{Q₀}/J₀ → R[xᵢ]_Q/J` induced by `descLoc` is compatible with the scalars
`R₀ ⊆ R`. -/
private lemma quotientMap_descLoc_algebraMap (R₀ : Type*) [CommRing R₀] [Algebra R₀ R]
    (Q : Ideal (MvPolynomial ι R)) [Q.IsPrime]
    {J₀ : Ideal (Localization.AtPrime (Q.comap (MvPolynomial.map (algebraMap R₀ R))))}
    {J : Ideal (Localization.AtPrime Q)} (hle : J₀ ≤ J.comap (descLoc R₀ Q)) (z : R₀) :
    Ideal.quotientMap J (descLoc R₀ Q) hle (algebraMap R₀ _ z) =
      algebraMap R (Localization.AtPrime Q ⧸ J) (algebraMap R₀ R z) := by
  rw [← Ideal.Quotient.mk_algebraMap, Ideal.quotientMap_mk,
    IsScalarTower.algebraMap_apply R₀ (MvPolynomial ι R₀), MvPolynomial.algebraMap_eq,
    descLoc_algebraMap, MvPolynomial.map_C, ← Ideal.Quotient.mk_algebraMap,
    IsScalarTower.algebraMap_apply R (MvPolynomial ι R), MvPolynomial.algebraMap_eq]

/-- Let `B₀` be flat over `R₀` and let `Φ : B₀ → B` be compatible with `R₀ → R`. The image under
`v Φ`, for `v ∈ B`, of a relation `∑ rⱼ xⱼ = 0` in `B₀` over `R₀` is a trivial relation in `B` over
`R`. -/
private lemma isTrivialRelation_mul_map {R₀ R B₀ B : Type*} [CommRing R₀] [CommRing R]
    [CommRing B₀] [CommRing B] [Algebra R₀ R] [Algebra R₀ B₀] [Algebra R B] [Module.Flat R₀ B₀]
    (Φ : B₀ →+* B) (hΦ : ∀ z, Φ (algebraMap R₀ B₀ z) = algebraMap R B (algebraMap R₀ R z)) (v : B)
    {l : ℕ} {r : Fin l → R₀} {x : Fin l → B₀} (h : ∑ j, r j • x j = 0) :
    Module.IsTrivialRelation (fun j ↦ algebraMap R₀ R (r j)) fun j ↦ v * Φ (x j) := by
  obtain ⟨k, α, w, hx, hα⟩ :=
    Module.Flat.isTrivialRelation_of_sum_smul_eq_zero (R := R₀) (M := B₀) h
  refine ⟨k, fun j k' ↦ algebraMap R₀ R (α j k'), fun k' ↦ v * Φ (w k'), fun j ↦ ?_, fun k' ↦ ?_⟩
  · change v * Φ (x j) = _
    rw [hx, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k' _ ↦ ?_
    rw [Algebra.smul_def, map_mul, hΦ, Algebra.smul_def]
    ring
  · simp only [← map_mul, ← map_sum, hα, map_zero]

/-- If `t ∑ rⱼ aⱼ ∈ J` with `t ∉ Q`, then `∑ rⱼ aⱼ = 0` in `R[xᵢ]_Q/J R[xᵢ]_Q`. -/
private lemma sum_smul_mk_algebraMap_eq_zero (Q J : Ideal (MvPolynomial ι R)) [Q.IsPrime] {l : ℕ}
    {r : Fin l → R} {a : Fin l → MvPolynomial ι R} {t : MvPolynomial ι R} (ht : t ∉ Q)
    (h : t * ∑ j, MvPolynomial.C (r j) * a j ∈ J) :
    ∑ j, r j • Ideal.Quotient.mk (J.map (algebraMap _ (Localization.AtPrime Q)))
      (algebraMap _ _ (a j)) = 0 := by
  have hmem := Ideal.mem_map_of_mem (algebraMap _ (Localization.AtPrime Q)) h
  have hu := IsLocalization.map_units (M := Q.primeCompl) (Localization.AtPrime Q) ⟨t, ht⟩
  rw [map_mul, Ideal.unit_mul_mem_iff_mem _ hu,
    ← Ideal.Quotient.eq_zero_iff_mem] at hmem
  rw [← hmem, map_sum, map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Algebra.smul_def, map_mul, map_mul, ← MvPolynomial.algebraMap_eq,
    ← IsScalarTower.algebraMap_apply, Ideal.Quotient.mk_algebraMap,
    Ideal.Quotient.mk_algebraMap]

open Classical in
private theorem flat_localization_quotient_aux {R : Type*} [CommRing R] {ι : Type*} {c : ℕ}
    {f : Fin c → MvPolynomial ι R} {Q : Ideal (MvPolynomial ι R)} [Q.IsPrime] {i l : ℕ}
    {r : Fin l → R} {x : Fin l →
      Localization.AtPrime Q ⧸
        Ideal.map (algebraMap (MvPolynomial ι R) (Localization.AtPrime Q))
          (Ideal.ofList (List.take i (List.ofFn f)))} {s : MvPolynomial ι R} (hs : s ∉ Q)
    {a : Fin l → MvPolynomial ι R} (ha : ∀ (j : Fin l),
      (Ideal.Quotient.mk
              (Ideal.map (algebraMap (MvPolynomial ι R) (Localization.AtPrime Q))
                (Ideal.ofList (List.take i (List.ofFn f)))) :
            Localization.AtPrime Q →
              Localization.AtPrime Q ⧸
                Ideal.map (algebraMap (MvPolynomial ι R) (Localization.AtPrime Q))
                  (Ideal.ofList (List.take i (List.ofFn f))))
          ((algebraMap (MvPolynomial ι R) (Localization.AtPrime Q) :
              MvPolynomial ι R → Localization.AtPrime Q)
            (a j)) =
        (Ideal.Quotient.mk
                (Ideal.map (algebraMap (MvPolynomial ι R) (Localization.AtPrime Q))
                  (Ideal.ofList (List.take i (List.ofFn f)))) :
              Localization.AtPrime Q →
                Localization.AtPrime Q ⧸
                  Ideal.map (algebraMap (MvPolynomial ι R) (Localization.AtPrime Q))
                    (Ideal.ofList (List.take i (List.ofFn f))))
            ((algebraMap (MvPolynomial ι R) (Localization.AtPrime Q) :
                MvPolynomial ι R → Localization.AtPrime Q)
              s) *
          x j) {t : MvPolynomial ι R} (ht : t ∉ Q) {b : Fin c → MvPolynomial ι R} {R₀ : Type*}
    [CommRing R₀] [Algebra R₀ R] (f₀ : Fin c → MvPolynomial ι R₀)
    {g₀ : (Fin (Nat.succ 0) ⊕ Fin l) ⊕ Fin l ⊕ Fin c → MvPolynomial ι R₀}
    (hg : ∀ (j : (Fin (Nat.succ 0) ⊕ Fin l) ⊕ Fin l ⊕ Fin c),
      (MvPolynomial.map (algebraMap R₀ R) : MvPolynomial ι R₀ → MvPolynomial ι R) (g₀ j) =
        Sum.elim (Sum.elim ![t] fun (j : Fin l) ↦ (C : R → MvPolynomial ι R) (r j))
          (Sum.elim a b) j) [Module.Flat R₀
      (Localization.AtPrime (Ideal.comap (MvPolynomial.map (algebraMap R₀ R)) Q) ⧸
        Ideal.map
          (algebraMap (MvPolynomial ι R₀)
            (Localization.AtPrime (Ideal.comap (MvPolynomial.map (algebraMap R₀ R)) Q)))
          (Ideal.ofList (List.take i (List.ofFn f₀))))] :
    let Q₀ : Ideal (MvPolynomial ι R₀) := Ideal.comap (MvPolynomial.map (algebraMap R₀ R)) Q
    let r₀ : Fin l → R₀ := fun (j : Fin l) ↦ ((g₀ (Sum.inl (Sum.inr j))).coeff : (ι →₀ ℕ) → R₀) 0
    (∀ (j : Fin l), (algebraMap R₀ R : R₀ → R) (r₀ j) = r j) →
    let J₀ : Ideal (MvPolynomial ι R₀) := Ideal.ofList (List.take i (List.ofFn f₀))
    (g₀ (Sum.inl (Sum.inl 0)) *
      ∑ j : Fin l, (C : R₀ → MvPolynomial ι R₀) (r₀ j) * g₀ (Sum.inr (Sum.inl j)) ∈
      J₀) →
    Ideal.map (algebraMap (MvPolynomial ι R₀) (Localization.AtPrime Q₀)) J₀ ≤
      Ideal.comap (descLoc R₀ Q)
      (Ideal.map (algebraMap (MvPolynomial ι R) (Localization.AtPrime Q))
      (Ideal.ofList (List.take i (List.ofFn f)))) → Module.IsTrivialRelation r x := by
  intro Q₀ r₀ hr₀ J₀ hrel hle
  classical
  have h := isTrivialRelation_mul_map (Ideal.quotientMap _ (descLoc R₀ Q) hle)
    (quotientMap_descLoc_algebraMap R₀ Q hle)
    (Ideal.Quotient.mk _ (IsLocalization.mk' _ (1 : MvPolynomial ι R) (⟨s, hs⟩ : Q.primeCompl)))
    (sum_smul_mk_algebraMap_eq_zero Q₀ J₀
      (fun h ↦ ht ((congrArg (· ∈ Q) (hg (.inl (.inl 0)))).mp h)) hrel)
  convert h using 2 with j j
  · exact (hr₀ j).symm
  · rw [Ideal.quotientMap_mk, descLoc_algebraMap, hg, Sum.elim_inr, Sum.elim_inl, ha, ← mul_assoc,
      ← map_mul, IsLocalization.mk'_spec, map_one, map_one, one_mul]

/-- If `f₁, …, f_c ∈ R[xᵢ]` lie in a prime `Q` over which the fibre has dimension `n - c`, then
`R[xᵢ]_Q/(f₁, …, fᵢ)` is flat over `R` for every `i`. -/
private lemma flat_localization_quotient [Finite ι] (f : Fin c → MvPolynomial ι R)
    (Q : Ideal (MvPolynomial ι R)) [Q.IsPrime] (hQ : Ideal.span (Set.range f) ≤ Q)
    (hdim :
      ringKrullDim
            (MvPolynomial ι (Q.under R).ResidueField ⧸
              Ideal.span
                (Set.range fun i ↦
                  MvPolynomial.map (algebraMap R (Q.under R).ResidueField) (f i))) +
          (c : WithBot ℕ∞) =
        ((Nat.card ι : ℕ) : WithBot ℕ∞)) (i : ℕ) :
    Module.Flat R (Localization.AtPrime Q ⧸ Ideal.ofList
      (((List.ofFn f).map (algebraMap (MvPolynomial ι R) (Localization.AtPrime Q))).take i)) := by
  classical
  rw [ofList_take_map_eq_map]
  refine Module.Flat.iff_forall_isTrivialRelation.2 fun {l r x} hsum ↦ ?_
  obtain ⟨s, hs, a, ha, t, ht, hta⟩ := exists_relation_of_sum_smul_eq_zero Q _ hsum
  rw [Ideal.ofList_take_ofFn, Submodule.mem_span_image_finset_iff_exists_fun'] at hta
  obtain ⟨b, hb⟩ := hta
  obtain ⟨R₀, _, _, f₀, g₀, hinj, hf, hg, -, hflat₀⟩ := exists_descent f Q hQ hdim
    (Sum.elim (Sum.elim ![t] fun j ↦ MvPolynomial.C (r j)) (Sum.elim a b))
  let Q₀ := Q.comap (MvPolynomial.map (σ := ι) (algebraMap R₀ R))
  have := hflat₀ i
  rw [ofList_take_map_eq_map] at this
  let r₀ (j : Fin l) : R₀ := (g₀ (.inl (.inr j))).coeff 0
  have hr₀ (j) : algebraMap R₀ R (r₀ j) = r j := by
    rw [← MvPolynomial.coeff_map, hg, Sum.elim_inl, Sum.elim_inr, MvPolynomial.coeff_zero_C]
  let J₀ := Ideal.ofList ((List.ofFn f₀).take i)
  have hrel : g₀ (.inl (.inl 0)) * ∑ j, MvPolynomial.C (r₀ j) * g₀ (.inr (.inl j)) ∈ J₀ := by
    change _ ∈ Ideal.ofList ((List.ofFn f₀).take i)
    rw [Ideal.ofList_take_ofFn, Submodule.mem_span_image_finset_iff_exists_fun']
    refine ⟨fun k ↦ g₀ (.inr (.inr k)), MvPolynomial.map_injective _ hinj ?_⟩
    simp only [smul_eq_mul, map_sum, map_mul, MvPolynomial.map_C, hf, hg, hr₀]
    exact hb
  have hle : J₀.map (algebraMap _ (Localization.AtPrime Q₀)) ≤
      ((Ideal.ofList ((List.ofFn f).take i)).map (algebraMap _ (Localization.AtPrime Q))).comap
        (descLoc R₀ Q) := by
    rw [← Ideal.map_le_iff_le_comap, Ideal.map_ofList, List.map_take,
      map_descLoc_ofList_take R₀ Q hf, Ideal.map_ofList, List.map_take]
  exact flat_localization_quotient_aux (R := R) (ι := ι) (c := c) (f := f) (Q := Q) (i := i)
      (l := l) (r := r) (x := x) (s := s) (a := a) (t := t) (b := b) (R₀ := R₀) (g₀ := g₀)
      hs ha ht f₀ hg hr₀ hrel hle

end Flat

/-! ### Part (3): relations modulo the square of the ideal of relations -/

/-- Let `f₁, …, f_c ∈ R[xᵢ]` lie in a prime `Q` over which the fibre has dimension `n - c`. If
`∑ aᵢ fᵢ ∈ (f)²`, then for every `i` there is an `s ∉ Q` with `s aᵢ ∈ (f)`. -/
private lemma exists_notMem_mul_mem {R : Type*} [CommRing R] {ι : Type*} [Finite ι] {c : ℕ}
    (f : Fin c → MvPolynomial ι R) (Q : Ideal (MvPolynomial ι R)) [Q.IsPrime]
    (hQ : Ideal.span (Set.range f) ≤ Q)
    (hdim :
      ringKrullDim
            (MvPolynomial ι (Q.under R).ResidueField ⧸
              Ideal.span
                (Set.range fun i ↦
                  MvPolynomial.map (algebraMap R (Q.under R).ResidueField) (f i))) +
          (c : WithBot ℕ∞) =
        ((Nat.card ι : ℕ) : WithBot ℕ∞))
    {a : Fin c → MvPolynomial ι R} (ha : ∑ i, a i * f i ∈ Ideal.span (Set.range f) ^ 2)
    (i : Fin c) : ∃ s ∉ Q, s * a i ∈ Ideal.span (Set.range f) := by
  obtain ⟨b, hb, hab⟩ := Ideal.exists_sum_sub_mul_eq_zero_of_mem_sq ha
  obtain ⟨R₀, _, _, f₀, g₀, hinj, hf, hg, hreg, -⟩ :=
    exists_descent f Q hQ hdim fun j ↦ a j - b j
  let φ := MvPolynomial.map (σ := ι) (algebraMap R₀ R)
  let l := algebraMap (MvPolynomial ι R₀) (Localization.AtPrime (Q.comap φ))
  have hrel : ∑ j, g₀ j * f₀ j = 0 := MvPolynomial.map_injective _ hinj (by
    simp only [map_sum, map_mul, hf, hg, hab, map_zero])
  have h := RingTheory.Sequence.IsWeaklyRegular.mem_span_range_of_sum_eq_zero (f := l ∘ f₀)
    (a := l ∘ g₀) (by rw [← List.map_ofFn]; exact hreg.toIsWeaklyRegular)
    (by simp only [Function.comp_apply, ← map_mul, ← map_sum, hrel, map_zero]) i
  rw [Set.range_comp, ← Ideal.map_span] at h
  obtain ⟨t, ht, h₀⟩ := Localization.AtPrime.exists_notMem_mul_mem_of_algebraMap_mem _ h
  refine ⟨φ t, ht, ?_⟩
  have h₁ := Ideal.mem_map_of_mem φ h₀
  rw [Ideal.map_span, ← Set.range_comp, show φ ∘ f₀ = f from funext hf, map_mul,
    show φ (g₀ i) = a i - b i from hg i, mul_sub] at h₁
  exact (Submodule.sub_mem_iff_left _ (Ideal.mul_mem_left _ _ (hb i))).mp h₁

/-! ### The fibre of the presentation in polynomial form -/

/-- The fibre `κ(p) ⊗_R S` of a presented algebra has the dimension of `κ(p)[x_i]/(f̄)`. -/
lemma ringKrullDim_fiber_eq_quotient {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]
    {ι : Type*} {c : ℕ} (P : Algebra.Presentation R S ι (Fin c)) (p : Ideal R) [p.IsPrime] :
    ringKrullDim (p.Fiber S) =
      ringKrullDim
        (MvPolynomial ι p.ResidueField ⧸
          Ideal.span
            (Set.range fun i ↦
              MvPolynomial.map (algebraMap R p.ResidueField) (P.relation i))) := by
  have e1 : S ≃ₐ[R] MvPolynomial ι R ⧸ Ideal.span (Set.range P.relation) :=
    (P.quotientEquiv.restrictScalars R).symm.trans
      (Ideal.quotientEquivAlgOfEq R P.span_range_relation_eq_ker.symm)
  have e2 :
    p.ResidueField ⊗[R] S ≃ₐ[p.ResidueField]
      p.ResidueField ⊗[R] (MvPolynomial ι R ⧸ Ideal.span (Set.range P.relation)) :=
    Algebra.TensorProduct.congr AlgEquiv.refl e1
  obtain ⟨e3⟩ := nonempty_algEquiv_tensor_quotient (R := R) p.ResidueField P.relation
  exact
    (ringKrullDim_eq_of_ringEquiv e2.toRingEquiv).trans
      (ringKrullDim_eq_of_ringEquiv e3.toRingEquiv)

/-! ### Two computations in the conormal module -/

/-- A combination of the classes of the generators is the class of the corresponding combination
of lifts. -/
private lemma cotangent_linearCombination_eq_mk {R S : Type*} [CommRing R] [CommRing S]
    [Algebra R S] (E : Algebra.Extension R S) {c : ℕ} (g : Fin c → E.Ring) (hg : ∀ j, g j ∈ E.ker)
    (a : Fin c → S) (u : Fin c → E.Ring) (hu : ∀ j, algebraMap E.Ring S (u j) = a j)
    (hmem : ∑ j, u j * g j ∈ E.ker) :
    Fintype.linearCombination S (fun j ↦ Algebra.Extension.Cotangent.mk (P := E) ⟨g j, hg j⟩) a =
      Algebra.Extension.Cotangent.mk ⟨∑ j, u j * g j, hmem⟩ := by
  rw [Fintype.linearCombination_apply]
  have hsum : (⟨∑ j, u j * g j, hmem⟩ : E.ker) = ∑ j, u j • (⟨g j, hg j⟩ : E.ker) := by
    refine Subtype.ext ?_
    rw [Submodule.coe_sum]
    change ∑ j, u j * g j = ∑ j, ((u j • (⟨g j, hg j⟩ : E.ker) : E.ker) : E.Ring)
    exact Finset.sum_congr rfl fun j _ ↦ rfl
  rw [hsum, map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [map_smul, ← hu j]
  exact (algebraMap_smul S (u j) (Algebra.Extension.Cotangent.mk (P := E) ⟨g j, hg j⟩)).symm

/-- Generators of the kernel of an extension span its conormal module. -/
private lemma cotangent_linearCombination_surjective {R S : Type*} [CommRing R] [CommRing S]
    [Algebra R S] (E : Algebra.Extension R S) {c : ℕ} (g : Fin c → E.Ring) (hg : ∀ j, g j ∈ E.ker)
    (hspan : Ideal.span (Set.range g) = E.ker) :
    Function.Surjective
      (Fintype.linearCombination S fun j ↦
        Algebra.Extension.Cotangent.mk (P := E) ⟨g j, hg j⟩) := by
  intro x
  obtain ⟨y, rfl⟩ := Algebra.Extension.Cotangent.mk_surjective x
  obtain ⟨d, hd⟩ := Ideal.mem_span_range_iff_exists_fun.1 (by rw [hspan]; exact y.2)
  have hmem : ∑ j, d j * g j ∈ E.ker := by rw [hd]; exact y.2
  refine ⟨fun j ↦ algebraMap E.Ring S (d j), ?_⟩
  rw [cotangent_linearCombination_eq_mk E g hg _ d (fun _ ↦ rfl) hmem]
  exact congrArg _ (Subtype.ext hd)

/-! ### The fibre dimension at a prime of a relative global complete intersection -/

section Presentation

variable {R : Type*} [CommRing R] {S : Type*} [CommRing S] [Algebra R S] {ι : Type*}
  {c : ℕ} (P : Algebra.Presentation R S ι (Fin c))

/-- The relations of a presentation lie in the prime of `R[xᵢ]` corresponding to any prime of
`S`. -/
private lemma span_relation_le_comap (q : Ideal S) :
    Ideal.span (Set.range P.relation) ≤ q.comap (algebraMap P.Ring S) := by
  rw [P.span_range_relation_eq_ker]
  intro x hx
  rw [Ideal.mem_comap, show algebraMap P.Ring S x = 0 from hx]
  exact q.zero_mem

/-- For a relative global complete intersection, the fibre `κ(p)[xᵢ]/(f̄)` over a prime `p` of `R`
below a prime of `S` has dimension `n - c`. -/
private lemma ringKrullDim_quotient_add_eq [Finite ι] [P.IsRelativeGlobalCompleteIntersection]
    (q : Ideal S)
    [q.IsPrime] :
    ringKrullDim
          (MvPolynomial ι ((q.comap (algebraMap P.Ring S)).under R).ResidueField ⧸
            Ideal.span
              (Set.range fun j ↦
                MvPolynomial.map
                  (algebraMap R ((q.comap (algebraMap P.Ring S)).under R).ResidueField)
                  (P.relation j))) +
        (c : WithBot ℕ∞) =
      ((Nat.card ι : ℕ) : WithBot ℕ∞) := by
  have hunder : (q.comap (algebraMap P.Ring S)).under R = q.under R := by
    rw [Ideal.under, Ideal.under, Ideal.comap_comap, ← IsScalarTower.algebraMap_eq]
  rw [← ringKrullDim_fiber_eq_quotient P]
  have : q.LiesOver ((q.comap (algebraMap P.Ring S)).under R) := ⟨hunder⟩
  have hnt : Nontrivial (((q.comap (algebraMap P.Ring S)).under R).Fiber S) :=
    PrimeSpectrum.nonempty_iff_nontrivial.1
      ⟨PrimeSpectrum.primesOverOrderIsoFiber R S _ ⟨q, ⟨‹_›, ‹_›⟩⟩⟩
  have h := ‹P.IsRelativeGlobalCompleteIntersection›.ringKrullDim_fiber_add_card_eq_card _ hnt
  rwa [Nat.card_eq_fintype_card, Fintype.card_fin] at h

end Presentation

/-! ### Flatness of the quotients by the first relations -/

/-- **Stacks 00SV (2).** Let `S = R[x_1, …, x_n]/(f_1, …, f_c)`, presented by `P`, be a relative
global complete intersection: its nonempty fibres have dimension `n - c`. For every prime `𝔮` of
`S`, with corresponding prime `𝔮'` of `R[x_1, …, x_n]`, each of the rings
`R[x_1, …, x_n]_{𝔮'}/(f_1, …, f_i)` is flat over `R`. -/
@[stacks 00SV "(2)"]
theorem Algebra.Presentation.flat_localization_quotient_relation {R : Type*} [CommRing R]
    {S : Type*} [CommRing S] [Algebra R S] {ι : Type*} [Finite ι] {c : ℕ}
    (P : Algebra.Presentation R S ι (Fin c)) [P.IsRelativeGlobalCompleteIntersection]
    (q : Ideal S) [q.IsPrime] (i : ℕ) :
    Module.Flat R (Localization.AtPrime (q.comap (algebraMap P.Ring S)) ⧸
      Ideal.ofList (((List.ofFn P.relation).map
        (algebraMap P.Ring (Localization.AtPrime (q.comap (algebraMap P.Ring S))))).take i)) :=
  flat_localization_quotient P.relation _ (span_relation_le_comap P q)
    (ringKrullDim_quotient_add_eq P q) i

/-! ### The conormal module of a relative global complete intersection -/

/-- Let `P` present a relative global complete intersection with relations `f_1, …, f_c`. A linear
relation between the classes of the `f_i` in the conormal module is trivial. -/
private theorem injective_linearCombination_relation {R : Type*} [CommRing R] {S : Type*}
    [CommRing S] [Algebra R S] {ι : Type*} [Finite ι] {c : ℕ}
    (P : Algebra.Presentation R S ι (Fin c)) [P.IsRelativeGlobalCompleteIntersection] :
    Function.Injective (Fintype.linearCombination S fun i ↦ Algebra.Extension.Cotangent.mk
      (P := P.toExtension) ⟨P.relation i, P.relation_mem_ker i⟩) := by
  refine (injective_iff_map_eq_zero _).mpr fun a ha ↦ funext fun i ↦ ?_
  have hmem : ∑ j, P.σ (a j) * P.relation j ∈ P.ker :=
    Ideal.sum_mem _ fun j _ ↦ Ideal.mul_mem_left _ _ (P.relation_mem_ker j)
  have key := cotangent_linearCombination_eq_mk P.toExtension P.relation P.relation_mem_ker a
    (fun j ↦ P.σ (a j)) (fun j ↦ P.toExtension.algebraMap_σ (a j)) hmem
  have hrel : ∑ j, P.σ (a j) * P.relation j ∈ Ideal.span (Set.range P.relation) ^ 2 := by
    rw [P.span_range_relation_eq_ker]
    exact (Algebra.Extension.Cotangent.mk_eq_zero_iff _).1 (key ▸ ha)
  by_contra hne
  obtain ⟨m, hm, hle⟩ := Ideal.exists_le_maximal (LinearMap.ker (LinearMap.mulRight S (a i)))
    fun h ↦ hne (by simpa using LinearMap.mem_ker.mp ((Ideal.eq_top_iff_one _).mp h))
  have := hm.isPrime
  obtain ⟨s, hs, hsi⟩ := exists_notMem_mul_mem P.relation (m.comap (algebraMap P.Ring S))
    (span_relation_le_comap P m) (ringKrullDim_quotient_add_eq P m) hrel i
  refine hs (hle (LinearMap.mem_ker.mpr ?_))
  have h : algebraMap P.Ring S (s * P.σ (a i)) = 0 := P.span_range_relation_eq_ker.le hsi
  rwa [map_mul, show algebraMap P.Ring S (P.σ (a i)) = a i from P.toExtension.algebraMap_σ _] at h

/-- **Stacks 00SV (3).** Let `S = R[x_1, …, x_n]/(f_1, …, f_c)`, presented by `P`, be a relative
global complete intersection. Then the conormal module `I/I²` of `I = (f_1, …, f_c)` is free over
`S` on the classes of `f_1, …, f_c`. -/
@[stacks 00SV "(3)",
  stacks 0FL9 "conormal basis",
  stacks 0FKC "the conormal module (f_1, ..., f_n)/(f_1, ..., f_n)^2 is free on the classes
f-bar_i"]
theorem Algebra.Presentation.exists_basis_cotangent_relation {R : Type*} [CommRing R] {S : Type*}
    [CommRing S] [Algebra R S] {ι : Type*} [Finite ι] {c : ℕ}
    (P : Algebra.Presentation R S ι (Fin c)) [P.IsRelativeGlobalCompleteIntersection] :
    ∃ b : Module.Basis (Fin c) S P.toExtension.Cotangent,
      ∀ i, b i = Algebra.Extension.Cotangent.mk ⟨P.relation i, P.relation_mem_ker i⟩ := by
  refine ⟨.mk (linearIndependent_iff_injective_fintypeLinearCombination.mpr
    (injective_linearCombination_relation P)) ?_, fun i ↦ Module.Basis.mk_apply ..⟩
  rw [← Fintype.range_linearCombination S, LinearMap.range_eq_top.mpr]
  exact cotangent_linearCombination_surjective P.toExtension P.relation P.relation_mem_ker
    P.span_range_relation_eq_ker
