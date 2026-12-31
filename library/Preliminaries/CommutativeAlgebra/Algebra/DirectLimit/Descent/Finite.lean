/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/Algebra/DirectLimit/Descent/Finite.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Basic
public import Preliminaries.CommutativeAlgebra.Algebra.DirectLimit.IsDirectedColimit

/-!
# Descent of finiteness in directed colimits

## Main results

* `DCAG.DirectLimit.FiniteDescent.finite_descend_of_colimit`: a compatible system of maps of finite
  type whose colimit is finite is finite at some stage.

## References

* [Stacks Project, Tag 07RG](https://stacks.math.columbia.edu/tag/07RG)
-/

@[expose] public section

namespace DCAG.DirectLimit.FiniteDescent

variable {R : Type*} [CommRing R]
variable {ι : Type*} [Preorder ι] [IsDirected ι (· ≤ ·)] [Nonempty ι]
variable {B C : Type*} [CommRing B] [CommRing C] [Algebra R B] [Algebra R C]

/-! ### Finiteness descent over a directed colimit -/

omit [Preorder ι] [IsDirected ι (· ≤ ·)] [Nonempty ι] in
/-- A map `b` of rings over `a`, as in a commutative square, commutes with the evaluation of
polynomials. -/ private theorem map_eval₂_eq {A A' B B' : Type*} [CommRing A] [CommRing A']
  [CommRing B] [CommRing B']
    {ψ : A →+* B} {ψ' : A' →+* B'} {a : A →+* A'} {b : B →+* B'} (h : ψ'.comp a = b.comp ψ)
    (z : B) (Q : Polynomial A) : b (Q.eval₂ ψ z) = (Q.map a).eval₂ ψ' (b z) := by
  rw [Polynomial.eval₂_map, h, Polynomial.hom_eval₂]

/-- A monic polynomial over a directed colimit comes from a monic polynomial over a stage. -/
private theorem exists_monic_map_eq
    {S : ι → Type*} [∀ i, CommRing (S i)] [∀ i, Algebra R (S i)]
    {fS : ∀ ⦃i j⦄, i ≤ j → S i →ₐ[R] S j} {SL : Type*} [CommRing SL] [Algebra R SL]
    {gS : ∀ i, S i →ₐ[R] SL} (hS : IsDirectedColimit S fS SL gS) (i₀ : ι)
    {P : Polynomial SL} (hP : P.Monic) :
    ∃ i, i₀ ≤ i ∧ ∃ Q : Polynomial (S i), Q.Monic ∧ Q.map (gS i : S i →+* SL) = P := by
  classical
  choose j a ha using fun n ↦ hS.jointly_surjective (P.coeff n)
  obtain ⟨i, hi⟩ := (insert i₀ (P.support.image j)).exists_le
  have hlift : P ∈ Polynomial.lifts (gS i : S i →+* SL) := by
    refine (Polynomial.lifts_iff_coeff_lifts P).mpr fun n ↦ ?_
    by_cases hn : n ∈ P.support
    · have hj : j n ≤ i := hi _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem j hn))
      exact ⟨fS hj (a n), (hS.comp hj (a n)).trans (ha n)⟩
    · exact ⟨0, by rw [map_zero, Polynomial.notMem_support_iff.mp hn]⟩
  obtain ⟨Q, hQ, -, hQm⟩ := Polynomial.lifts_and_natDegree_eq_and_monic hlift hP
  exact ⟨i, hi i₀ (Finset.mem_insert_self _ _), Q, hQm, hQ⟩

/-- An element of a stage whose image is integral over the colimit is integral at a later stage. -/
theorem descend_isIntegralElem
    {S T : ι → Type*}
    [∀ i, CommRing (S i)] [∀ i, Algebra R (S i)]
    [∀ i, CommRing (T i)] [∀ i, Algebra R (T i)]
    {fS : ∀ ⦃i j⦄, i ≤ j → S i →ₐ[R] S j} {fT : ∀ ⦃i j⦄, i ≤ j → T i →ₐ[R] T j}
    {SL : Type*} [CommRing SL] [Algebra R SL]
    {TL : Type*} [CommRing TL] [Algebra R TL]
    {gS : ∀ i, S i →ₐ[R] SL} {gT : ∀ i, T i →ₐ[R] TL}
    (hS : IsDirectedColimit S fS SL gS) (hT : IsDirectedColimit T fT TL gT)
    (ψ : ∀ i, S i →ₐ[R] T i) (ψL : SL →ₐ[R] TL)
    (hψf : ∀ ⦃i j⦄ (hij : i ≤ j) (x : S i), ψ j (fS hij x) = fT hij (ψ i x))
    (hψcomp : ∀ i (x : S i), ψL (gS i x) = gT i (ψ i x))
    (i₀ : ι) (y : T i₀)
    (hy : ψL.toRingHom.IsIntegralElem (gT i₀ y)) :
    ∃ i, ∃ hi : i₀ ≤ i, (ψ i).toRingHom.IsIntegralElem (fT hi y) := by
  obtain ⟨P, hP, hPy⟩ := hy
  obtain ⟨i₁, h₁, Q, hQ, rfl⟩ := exists_monic_map_eq hS i₀ hP
  have hzero : gT i₁ (Q.eval₂ (ψ i₁).toRingHom (fT h₁ y)) = 0 := by
    have h := map_eval₂_eq (ψ := (ψ i₁).toRingHom) (ψ' := ψL.toRingHom) (a := (gS i₁).toRingHom)
      (b := (gT i₁).toRingHom) (RingHom.ext (hψcomp i₁)) (fT h₁ y) Q
    refine h.trans ?_
    have hy' : (gT i₁).toRingHom (fT h₁ y) = gT i₀ y := hT.comp h₁ y
    rw [hy']
    exact hPy
  obtain ⟨i, hi, hfi⟩ := hT.exists_eq_zero _ hzero
  refine ⟨i, h₁.trans hi, Q.map (fS hi).toRingHom, hQ.map _, ?_⟩
  rw [← hT.map_comp h₁ hi y]
  exact (map_eval₂_eq (b := (fT hi).toRingHom) (RingHom.ext (hψf hi)) (fT h₁ y) Q).symm.trans hfi

omit [IsDirected ι fun x1 x2 ↦ x1 ≤ x2] [Nonempty ι] in
/-- If `z : T i₁` is integral over `S i₁`, then its image in `T i` is integral over `S i` for all
`i ≥ i₁`. -/
theorem map_isIntegralElem
    {S T : ι → Type*}
    [∀ i, CommRing (S i)] [∀ i, Algebra R (S i)]
    [∀ i, CommRing (T i)] [∀ i, Algebra R (T i)]
    {fS : ∀ ⦃i j⦄, i ≤ j → S i →ₐ[R] S j} {fT : ∀ ⦃i j⦄, i ≤ j → T i →ₐ[R] T j}
    (ψ : ∀ i, S i →ₐ[R] T i)
    (hψf : ∀ ⦃i j⦄ (hij : i ≤ j) (x : S i), ψ j (fS hij x) = fT hij (ψ i x))
    {i₁ i : ι} (hi : i₁ ≤ i) (z : T i₁)
    (hz : (ψ i₁).toRingHom.IsIntegralElem z) :
    (ψ i).toRingHom.IsIntegralElem (fT hi z) := by
  obtain ⟨P, hP, hPz⟩ := hz
  refine ⟨P.map (fS hi).toRingHom, hP.map _, ?_⟩
  refine (map_eval₂_eq (b := (fT hi).toRingHom) (RingHom.ext (hψf hi)) z P).symm.trans ?_
  rw [hPz, map_zero]

/-- Let `ψL` be finite and let the images of a finite family in `T i₀` generate `T i` over `S i` for
all `i ≥ i₀`. Then some `ψ i` is integral. -/
theorem exists_stage_isIntegral
    {S T : ι → Type*}
    [∀ i, CommRing (S i)] [∀ i, Algebra R (S i)]
    [∀ i, CommRing (T i)] [∀ i, Algebra R (T i)]
    {fS : ∀ ⦃i j⦄, i ≤ j → S i →ₐ[R] S j} {fT : ∀ ⦃i j⦄, i ≤ j → T i →ₐ[R] T j}
    {SL : Type*} [CommRing SL] [Algebra R SL]
    {TL : Type*} [CommRing TL] [Algebra R TL]
    {gS : ∀ i, S i →ₐ[R] SL} {gT : ∀ i, T i →ₐ[R] TL}
    (hS : IsDirectedColimit S fS SL gS) (hT : IsDirectedColimit T fT TL gT)
    (ψ : ∀ i, S i →ₐ[R] T i) (ψL : SL →ₐ[R] TL)
    (hψf : ∀ ⦃i j⦄ (hij : i ≤ j) (x : S i), ψ j (fS hij x) = fT hij (ψ i x))
    (hψcomp : ∀ i (x : S i), ψL (gS i x) = gT i (ψ i x))
    (hψLfin : ψL.toRingHom.Finite)
    (i₀ : ι) (gen : Finset (T i₀))
    (hgen : ∀ i (hi : i₀ ≤ i),
        letI := (ψ i).toRingHom.toAlgebra
        Algebra.adjoin (S i) (fT hi '' (↑gen : Set (T i₀))) = ⊤) :
    ∃ i : ι, (ψ i).toRingHom.IsIntegral := by
  classical
  choose j hj hint using fun x ↦ descend_isIntegralElem hS hT ψ ψL hψf hψcomp i₀ x
    (hψLfin.to_isIntegral (gT i₀ x))
  obtain ⟨i, hi⟩ := (insert i₀ (gen.image j)).exists_le
  have h₀ : i₀ ≤ i := hi i₀ (Finset.mem_insert_self _ _)
  refine ⟨i, ?_⟩
  let := (ψ i).toRingHom.toAlgebra
  have hle : Algebra.adjoin (S i) (fT h₀ '' (↑gen : Set (T i₀))) ≤ integralClosure (S i) (T i) := by
    refine Algebra.adjoin_le ?_
    rintro _ ⟨x, hx, rfl⟩
    have hx' : j x ≤ i := hi _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem j hx))
    rw [← hT.map_comp (hj x) hx' x]
    exact map_isIntegralElem ψ hψf hx' _ (hint x)
  rw [hgen i h₀] at hle
  exact fun z ↦ hle Algebra.mem_top

/-- Let `ψ i : S i → T i` be a compatible system of maps of finite type with colimit `ψL`. If `ψL`
is finite and the images of a finite family in `T i₀` generate `T i` over `S i` for all `i ≥ i₀`,
then some `ψ i` is finite. -/
theorem finite_descend_of_colimit
    {S T : ι → Type*}
    [∀ i, CommRing (S i)] [∀ i, Algebra R (S i)]
    [∀ i, CommRing (T i)] [∀ i, Algebra R (T i)]
    {fS : ∀ ⦃i j⦄, i ≤ j → S i →ₐ[R] S j} {fT : ∀ ⦃i j⦄, i ≤ j → T i →ₐ[R] T j}
    {SL : Type*} [CommRing SL] [Algebra R SL]
    {TL : Type*} [CommRing TL] [Algebra R TL]
    {gS : ∀ i, S i →ₐ[R] SL} {gT : ∀ i, T i →ₐ[R] TL}
    (hS : IsDirectedColimit S fS SL gS) (hT : IsDirectedColimit T fT TL gT)
    (ψ : ∀ i, S i →ₐ[R] T i) (ψL : SL →ₐ[R] TL)
    (hψf : ∀ ⦃i j⦄ (hij : i ≤ j) (x : S i), ψ j (fS hij x) = fT hij (ψ i x))
    (hψcomp : ∀ i (x : S i), ψL (gS i x) = gT i (ψ i x))
    (hψtype : ∀ i, (ψ i).FiniteType)
    (hψLfin : ψL.toRingHom.Finite)
    (i₀ : ι) (gen : Finset (T i₀))
    (hgen : ∀ i (hi : i₀ ≤ i),
        letI := (ψ i).toRingHom.toAlgebra
        Algebra.adjoin (S i) (fT hi '' (↑gen : Set (T i₀))) = ⊤) :
    ∃ i : ι, (ψ i).toRingHom.Finite := by
  obtain ⟨i, hint⟩ := exists_stage_isIntegral hS hT ψ ψL hψf hψcomp hψLfin i₀ gen hgen
  refine ⟨i, ?_⟩
  rw [RingHom.finite_iff_isIntegral_and_finiteType]
  exact ⟨hint, hψtype i⟩

end DCAG.DirectLimit.FiniteDescent
