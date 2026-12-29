/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/Algebra/DirectLimit/Descent/Finite.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Lie.OfAssociative
public import Mathlib.LinearAlgebra.TensorProduct.DirectLimit
public import Mathlib.RingTheory.FiniteStability
public import Mathlib.RingTheory.FiniteType
public import Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Basic
public import Mathlib.RingTheory.TensorProduct.Maps
public import Preliminaries.Tags.StacksAttribute

/-!
# Descent of finiteness to a finite stage of a directed colimit

Let `A = colim_i Aᵢ` be a directed colimit of commutative rings, `A₀` a base stage and
`φ₀ : B₀ → C₀` a map of `A₀`-algebras. Several properties of the base change
`id_A ⊗ φ₀ : A ⊗_{A₀} B₀ → A ⊗_{A₀} C₀` descend to `id_{Aᵢ} ⊗ φ₀` for some stage `i`. This
file treats finiteness.

## Implementation notes

The colimit is described concretely by the predicate `IsDirectedColimit`, with the base ring `R`
playing the role of the base stage and the index set restricted to the stages above it.

## References

* [Stacks Project, Tag 07RG](https://stacks.math.columbia.edu/tag/07RG)
-/

@[expose] public section

/-- `IsDirectedColimit A f L g` asserts that the ring `L`, together with the
`R`-algebra structure maps `g i : A i →ₐ[R] L`, is the directed colimit of the
directed system of `R`-algebras `(A i)` with transition maps `f`: `f` is functorial, `g` is a
cocone over `f`, the structure maps are jointly surjective, and an element of `A i` vanishes in
`L` if and only if it vanishes at a later stage. -/
structure IsDirectedColimit
    {R : Type*} [CommRing R]
    {ι : Type*} [Preorder ι]
    (A : ι → Type*) [∀ i, CommRing (A i)] [∀ i, Algebra R (A i)]
    (f : ∀ ⦃i j⦄, i ≤ j → A i →ₐ[R] A j)
    (L : Type*) [CommRing L] [Algebra R L]
    (g : ∀ i, A i →ₐ[R] L) : Prop where
  /-- The transition maps respect composition. -/
  map_comp : ∀ ⦃i j k⦄ (hij : i ≤ j) (hjk : j ≤ k) (x : A i),
    f hjk (f hij x) = f (le_trans hij hjk) x
  /-- The transition map along `i ≤ i` is the identity. -/
  map_id : ∀ i (x : A i), f (le_refl i) x = x
  /-- The structure maps form a cocone: `g j ∘ f_{ji} = g i`. -/
  comp : ∀ ⦃i j⦄ (hij : i ≤ j) (x : A i), g j (f hij x) = g i x
  /-- Every element of `L` comes from some stage. -/
  jointly_surjective : ∀ x : L, ∃ i, ∃ a : A i, g i a = x
  /-- If `a : A i` maps to `0` in `L`, then it already maps to `0` at some later
  stage `j ≥ i`. -/
  exists_eq_zero : ∀ ⦃i⦄ (a : A i), g i a = 0 → ∃ j, ∃ hij : i ≤ j, f hij a = 0

namespace DCAG.DirectLimit.FiniteDescent

variable {R : Type*} [CommRing R]
variable {ι : Type*} [Preorder ι] [IsDirected ι (· ≤ ·)] [Nonempty ι]
variable {B C : Type*} [CommRing B] [CommRing C] [Algebra R B] [Algebra R C]

/-! ### Finiteness descent over a directed colimit -/

/-- If the colimit map `ψL` makes `gT i₀ y` integral over `SL`, then at some later stage
`i ≥ i₀` the element `fT y` is integral over `S i` via `ψ i`. -/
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
  classical
  obtain ⟨P, hPmonic, hPeval⟩ := hy
  choose jc ac hac using fun n => hS.jointly_surjective (P.coeff n)
  set stages : Finset ι := insert i₀ (P.support.image jc) with hstages
  obtain ⟨i₁, hi₁⟩ := stages.exists_le
  have hi₀i₁ : i₀ ≤ i₁ := hi₁ i₀ (Finset.mem_insert_self _ _)
  have hjci₁ : ∀ n ∈ P.support, jc n ≤ i₁ := by
    intro n hn
    exact hi₁ (jc n) (Finset.mem_insert_of_mem (Finset.mem_image_of_mem jc hn))
  have hPlift : ∀ n, ∃ s : S i₁, gS i₁ s = P.coeff n := by
    intro n
    by_cases hn : n ∈ P.support
    · refine ⟨fS (hjci₁ n hn) (ac n), ?_⟩
      show gS i₁ (fS (hjci₁ n hn) (ac n)) = P.coeff n
      rw [hS.comp]; exact hac n
    · refine ⟨0, ?_⟩
      show gS i₁ 0 = P.coeff n
      rw [Polynomial.mem_support_iff, not_not] at hn
      rw [hn, map_zero]
  choose b hb using hPlift
  have hb' : ∀ n, (gS i₁ : S i₁ →+* SL) (b n) = P.coeff n := hb
  set d : ℕ := P.natDegree with hd
  set Qlow : Polynomial (S i₁) := ∑ n ∈ Finset.range d, Polynomial.C (b n) * Polynomial.X ^ n
    with hQlow
  set Q : Polynomial (S i₁) := Polynomial.X ^ d + Qlow with hQ
  have hQlowdeg : Qlow.degree < (d : WithBot ℕ) := by
    rw [hQlow]
    apply lt_of_le_of_lt (Polynomial.degree_sum_le _ _)
    apply (Finset.sup_lt_iff (WithBot.bot_lt_coe d)).mpr
    intro n hn
    rw [Finset.mem_range] at hn
    calc (Polynomial.C (b n) * Polynomial.X ^ n).degree
        ≤ (Polynomial.C (b n)).degree + (Polynomial.X ^ n).degree := Polynomial.degree_mul_le _ _
      _ ≤ 0 + n := by
            gcongr
            · exact Polynomial.degree_C_le
            · exact Polynomial.degree_X_pow_le n
      _ < (d : WithBot ℕ) := by
            rw [zero_add]
            exact_mod_cast hn
  have hQmonic : Q.Monic := by
    rw [hQ]
    exact Polynomial.monic_X_pow_add hQlowdeg
  have hQmap : Q.map (gS i₁ : S i₁ →+* SL) = P := by
    rw [hQ, hQlow, Polynomial.map_add, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_sum]
    rw [hPmonic.as_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro n _
    rw [Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_C, hb' n]
  have hcompS : ∀ k : ι, (↑(gT k) : T k →+* TL).comp (↑(ψ k) : S k →+* T k)
      = (↑ψL : SL →+* TL).comp (↑(gS k) : S k →+* SL) := by
    intro k
    apply RingHom.ext
    intro x
    change gT k (ψ k x) = ψL (gS k x)
    rw [hψcomp]
  set e : T i₁ := Polynomial.eval₂ (ψ i₁).toRingHom (fT hi₀i₁ y) Q with he
  have hge : gT i₁ e = 0 := by
    rw [he]
    change (gT i₁ : T i₁ →+* TL) (Polynomial.eval₂ (ψ i₁).toRingHom (fT hi₀i₁ y) Q) = 0
    rw [Polynomial.hom_eval₂]
    simp only [AlgHom.toRingHom_eq_coe]
    rw [hcompS i₁]
    have hpt : (↑(gT i₁) : T i₁ →+* TL) (fT hi₀i₁ y) = gT i₀ y := hT.comp hi₀i₁ y
    rw [hpt, ← Polynomial.eval₂_map, hQmap]
    exact hPeval
  obtain ⟨i, hi₁i, hfe⟩ := hT.exists_eq_zero e hge
  refine ⟨i, le_trans hi₀i₁ hi₁i, Q.map (fS hi₁i), hQmonic.map _, ?_⟩
  have hcompF : (↑(fT hi₁i) : T i₁ →+* T i).comp (↑(ψ i₁) : S i₁ →+* T i₁)
      = (↑(ψ i) : S i →+* T i).comp (↑(fS hi₁i) : S i₁ →+* S i) := by
    apply RingHom.ext
    intro x
    change fT hi₁i (ψ i₁ x) = ψ i (fS hi₁i x)
    rw [hψf hi₁i x]
  have hfTy : (↑(fT hi₁i) : T i₁ →+* T i) (fT hi₀i₁ y) = fT (le_trans hi₀i₁ hi₁i) y :=
    hT.map_comp hi₀i₁ hi₁i y
  have hfinal : Polynomial.eval₂ (ψ i).toRingHom (fT (le_trans hi₀i₁ hi₁i) y) (Q.map (fS
      hi₁i)) = 0 := by
    rw [Polynomial.eval₂_map]
    simp only [AlgHom.toRingHom_eq_coe]
    rw [← hcompF, ← hfTy]
    have h0 : (fT hi₁i : T i₁ →+* T i) (Polynomial.eval₂ (ψ i₁).toRingHom (fT hi₀i₁ y) Q) = 0 := hfe
    rw [Polynomial.hom_eval₂] at h0
    simp only [AlgHom.toRingHom_eq_coe] at h0
    exact h0
  exact hfinal

omit [IsDirected ι fun x1 x2 ↦ x1 ≤ x2] [Nonempty ι] in
/-- If `z : T i₁` is integral over `S i₁` via `ψ i₁`, then for any `i ≥ i₁` the image
`fT z : T i` is integral over `S i` via `ψ i`. -/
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
  obtain ⟨P, hPmonic, hPeval⟩ := hz
  refine ⟨P.map (fS hi : S i₁ →+* S i), hPmonic.map _, ?_⟩
  have hcompF : (↑(fT hi) : T i₁ →+* T i).comp (↑(ψ i₁) : S i₁ →+* T i₁)
      = (↑(ψ i) : S i →+* T i).comp (↑(fS hi) : S i₁ →+* S i) := by
    apply RingHom.ext
    intro x
    change fT hi (ψ i₁ x) = ψ i (fS hi x)
    rw [hψf hi x]
  rw [Polynomial.eval₂_map]
  simp only [AlgHom.toRingHom_eq_coe]
  rw [← hcompF]
  have h0 : (fT hi : T i₁ →+* T i)
      (Polynomial.eval₂ (ψ i₁).toRingHom z P) = 0 := by
    rw [hPeval]; exact map_zero _
  rw [Polynomial.hom_eval₂] at h0
  simp only [AlgHom.toRingHom_eq_coe] at h0
  exact h0

/-- If `ψL` is finite and a finite family `gen` at a base stage `i₀` has `fT`-images
generating `T i` over `S i` at every stage `i ≥ i₀`, then some `ψ i` is integral. -/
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
  have hLint : ∀ x : TL, ψL.toRingHom.IsIntegralElem x := hψLfin.to_isIntegral
  have hdesc : ∀ x : T i₀, ∃ i, ∃ hi : i₀ ≤ i, (ψ i).toRingHom.IsIntegralElem (fT hi x) := by
    intro x
    exact descend_isIntegralElem hS hT ψ ψL hψf hψcomp i₀ x (hLint (gT i₀ x))
  choose ix hix hintx using hdesc
  set stages : Finset ι := insert i₀ (gen.image ix) with hstages
  obtain ⟨i, hi⟩ := stages.exists_le
  have hi₀i : i₀ ≤ i := hi i₀ (Finset.mem_insert_self _ _)
  refine ⟨i, ?_⟩
  have hgenint : ∀ x ∈ gen, (ψ i).toRingHom.IsIntegralElem (fT hi₀i x) := by
    intro x hx
    have hixi : ix x ≤ i := hi (ix x) (Finset.mem_insert_of_mem (Finset.mem_image_of_mem ix hx))
    have hcomp : fT hixi (fT (hix x) x) = fT hi₀i x := hT.map_comp (hix x) hixi x
    have := map_isIntegralElem ψ hψf hixi (fT (hix x) x) (hintx x)
    rwa [hcomp] at this
  let := (ψ i).toRingHom.toAlgebra
  have htop : Algebra.adjoin (S i) (fT hi₀i '' (↑gen : Set (T i₀))) = ⊤ := hgen i hi₀i
  have hsint : ∀ z ∈ (fT hi₀i '' (↑gen : Set (T i₀))), IsIntegral (S i) z := by
    rintro z ⟨x, hx, rfl⟩
    exact hgenint x (by exact_mod_cast hx)
  have hadj := Algebra.IsIntegral.adjoin hsint
  rw [htop] at hadj
  have hAll : Algebra.IsIntegral (S i) (T i) := by
    rw [Algebra.isIntegral_def]
    intro z
    have hz : z ∈ (⊤ : Subalgebra (S i) (T i)) := Algebra.mem_top
    have hh := (Algebra.isIntegral_def.mp hadj) ⟨z, hz⟩
    simpa using hh.map (⊤ : Subalgebra (S i) (T i)).val
  exact hAll.isIntegral

/-- Suppose `SL = colim S_i` and `TL = colim T_i` are directed colimits of `R`-algebras,
related by a family of `R`-algebra maps `ψ i : S_i →ₐ[R] T_i` compatible with the structure
maps (`ψL ∘ gS i = gT i ∘ ψ i` where `ψL : SL →ₐ TL` is the colimit map). If every `ψ i` is of
finite type, `ψL` is finite, and there is a finite family `gen` at a base stage `i₀` whose
`fT`-images generate `T i` over `S i` at every stage `i ≥ i₀`, then some `ψ i` is finite. -/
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

end
