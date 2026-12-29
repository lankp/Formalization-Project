/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/UniversalHomeomorphism/Examples/GenerationCriteria.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.CommutativeAlgebra.UniversalHomeomorphism.Examples.BaseChange
import all Preliminaries.CommutativeAlgebra.UniversalHomeomorphism.Examples.PowerConditions
import all Preliminaries.CommutativeAlgebra.UniversalHomeomorphism.Examples.BaseChange
import Preliminaries.Tags.EgaSgaAttribute

/-!
# Universal homeomorphisms: generation criteria

The three generation criteria for universal homeomorphisms of
`StacksFrontier.RingTheory.UniversalHomeomorphism.Examples`: `S` is generated over `R` by elements
`x` with a liftable power of `T - x`, or with `x ^ p ^ n` and `p ^ n • x` in the image of `φ`
for a prime `p`, or with `x ^ 2` and `x ^ 3` in the image, in each case with `ker φ` locally
nilpotent.

## Main results

* `PrimeSpectrum.isHomeomorph_comap_and_isPurelyInseparable_and_baseChange_of_adjoin_eq_top`,
  `PrimeSpectrum.isHomeomorph_comap_and_isPurelyInseparable_and_baseChange_of_adjoin_pow_eq_top`,
  `PrimeSpectrum.isHomeomorph_comap_and_residueFieldMap_bijective_of_adjoin_sq_cube_eq_top`:
  the three generation criteria.

## References

* [Stacks Project, Tag 09EF](https://stacks.math.columbia.edu/tag/09EF)
* [Stacks Project, Tag 0BRA](https://stacks.math.columbia.edu/tag/0BRA)
* [Stacks Project, Tag 0EUH](https://stacks.math.columbia.edu/tag/0EUH)
-/

@[expose] public section

universe u v u' v' w

/-- If the image of `S` in a pushout `S'` of `S` over `R` lies in a subalgebra `B` over `R'`, then
`B` is everything, as `S'` is generated as an `R'`-module by that image. -/
private theorem eq_top_of_algebraMap_mem_of_isPushout {R S R' S' : Type*} [CommRing R] [CommRing S]
    [CommRing R'] [CommRing S'] [Algebra R S] [Algebra R R'] [Algebra R S'] [Algebra S S']
    [Algebra R' S'] [IsScalarTower R S S'] [IsScalarTower R R' S']
    [hp : Algebra.IsPushout R S R' S'] (B : Subalgebra R' S') (h : ∀ m : S, algebraMap S S' m ∈ B) :
    B = ⊤ :=
  eq_top_iff.mpr fun z _ => hp.symm.out.inductionOn z (motive := fun w => w ∈ B) h
    (fun r' _ hn => B.smul_mem hn r') fun _ _ ha hb => add_mem ha hb

section

variable {R : Type*} {S : Type*} [CommRing R] [CommRing S] [Algebra R S]

/-- The set `T` of the source's proof: the elements `x` of `S` for which there is an `n > 0` with
`x ^ p ^ n` and the `p ^ n`-fold sum `p ^ n • x` in the image of `R → S`. -/
private abbrev powNsmulSet (R : Type*) (S : Type*) [CommRing R] [CommRing S] [Algebra R S] (p : ℕ) :
    Set S :=
  {x : S | ∃ n > 0, x ^ p ^ n ∈ (algebraMap R S).range ∧ p ^ n • x ∈ (algebraMap R S).range}

/-- A witness with an arbitrary, possibly zero, exponent suffices: if `x ^ p ^ a` and `p ^ a • x`
lie in the image of `R → S`, then so do `x ^ p ^ (a + 1)` and `p ^ (a + 1) • x`. -/
private theorem mem_powNsmulSet_of_pow (p : ℕ) {x : S} {a : ℕ}
    (h₁ : x ^ p ^ a ∈ (algebraMap R S).range) (h₂ : p ^ a • x ∈ (algebraMap R S).range) :
    x ∈ powNsmulSet R S p := by
  obtain ⟨r, hr⟩ := h₁
  obtain ⟨s, hs⟩ := h₂
  refine ⟨a + 1, Nat.succ_pos a, ⟨r ^ p, ?_⟩, ⟨p • s, ?_⟩⟩
  · rw [map_pow, hr, ← pow_mul, ← pow_succ]
  · rw [map_nsmul, hs, pow_succ, mul_comm (p ^ a) p, mul_smul]

/-- The image of `R → S` lies in `T`. -/
private theorem algebraMap_mem_powNsmulSet (p : ℕ) (r : R) : algebraMap R S r ∈ powNsmulSet R S p :=
  mem_powNsmulSet_of_pow p (a := 0) (by simp) (by simp)

/-- `T` is closed under multiplication: if `x` has exponent `n` and `y` has exponent `m`, then
`x * y` has exponent `n + m`. -/
private theorem mul_mem_powNsmulSet (p : ℕ) {x y : S} (hx : x ∈ powNsmulSet R S p)
    (hy : y ∈ powNsmulSet R S p) : x * y ∈ powNsmulSet R S p := by
  obtain ⟨n, hn, ⟨a, ha⟩, ⟨b, hb⟩⟩ := hx
  obtain ⟨m, hm, ⟨c, hc⟩, ⟨d, hd⟩⟩ := hy
  refine ⟨n + m, by omega, ⟨a ^ p ^ m * c ^ p ^ n, ?_⟩, ⟨b * d, ?_⟩⟩
  · rw [map_mul, map_pow, map_pow, ha, hc, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add,
      add_comm m n, mul_pow]
  · rw [map_mul, hb, hd, smul_mul_smul_comm, ← pow_add]

/-- A `ℤ`-algebra map `F : ℤ[x, y] → S` carries the subring
`ℤ[x ^ p ^ n, p ^ n x, y ^ p ^ m, p ^ m y]` of tag 0545 into the image of `R → S` as soon as it
carries the four generators there. -/
private theorem mem_range_of_mem_subringR {p n m : ℕ} (F : MvPolynomial (Fin 2) ℤ →ₐ[ℤ] S)
    (hx₁ : F (MvPolynomial.X 0) ^ p ^ n ∈ (algebraMap R S).range)
    (hx₂ : p ^ n • F (MvPolynomial.X 0) ∈ (algebraMap R S).range)
    (hy₁ : F (MvPolynomial.X 1) ^ p ^ m ∈ (algebraMap R S).range)
    (hy₂ : p ^ m • F (MvPolynomial.X 1) ∈ (algebraMap R S).range) :
    ∀ z ∈ DCAG.UniversalHomeomorphism.FrobeniusPowerSubring.subringR p n m, F z ∈ (algebraMap R
      S).range := by
  intro z hz
  rw [DCAG.UniversalHomeomorphism.FrobeniusPowerSubring.subringR] at hz
  induction hz using Algebra.adjoin_induction with
  | mem w hw =>
    rcases hw with rfl | rfl | rfl | rfl
    · rwa [map_pow]
    · rwa [map_zsmul, ← Nat.cast_pow, natCast_zsmul]
    · rwa [map_pow]
    · rwa [map_zsmul, ← Nat.cast_pow, natCast_zsmul]
  | algebraMap i => exact ⟨(i : R), by simp⟩
  | add u v _ _ hu hv => rw [map_add]; exact add_mem hu hv
  | mul u v _ _ hu hv => rw [map_mul]; exact mul_mem hu hv

/-- Tag 0545 for a pair of elements of an arbitrary `R`-algebra: if `p` is prime, `n, m > 0` and
the four elements `x ^ p ^ n`, `p ^ n x`, `y ^ p ^ m`, `p ^ m y` lie in the image of `R → S`, then
there is an `a` with `(x + y) ^ p ^ a` and `p ^ a (x + y)` in the image. It is the universal
computation `DCAG.UniversalHomeomorphism.FrobeniusPowerSubring.exists_pow_mem` in `ℤ[x, y]`
  transported along the `ℤ`-algebra map sending the two
indeterminates to `x` and `y`. -/
private theorem exists_pow_add_mem_range {p : ℕ} (hp : p.Prime) {n m : ℕ} (hn : 0 < n) (hm : 0 < m)
    {x y : S} (hx₁ : x ^ p ^ n ∈ (algebraMap R S).range)
    (hx₂ : p ^ n • x ∈ (algebraMap R S).range) (hy₁ : y ^ p ^ m ∈ (algebraMap R S).range)
    (hy₂ : p ^ m • y ∈ (algebraMap R S).range) :
    ∃ a : ℕ, (x + y) ^ p ^ a ∈ (algebraMap R S).range ∧
      p ^ a • (x + y) ∈ (algebraMap R S).range := by
  obtain ⟨a, ha₁, ha₂⟩ := DCAG.UniversalHomeomorphism.FrobeniusPowerSubring.exists_pow_mem p hp n
    m hn hm
  set F : MvPolynomial (Fin 2) ℤ →ₐ[ℤ] S := MvPolynomial.aeval ![x, y] with hF
  have hFx : F (MvPolynomial.X 0) = x := by simp [hF]
  have hFy : F (MvPolynomial.X 1) = y := by simp [hF]
  have key := mem_range_of_mem_subringR (R := R) F (by rw [hFx]; exact hx₁) (by rw [hFx]; exact hx₂)
    (by rw [hFy]; exact hy₁) (by rw [hFy]; exact hy₂)
  refine ⟨a, ?_, ?_⟩
  · have := key _ ha₁
    rwa [map_pow, map_add, hFx, hFy] at this
  · have := key _ ha₂
    rwa [map_zsmul, map_add, hFx, hFy, ← Nat.cast_pow, natCast_zsmul] at this

/-- `T` is closed under addition, by tag 0545. This is the one step that uses the primality
of `p`. -/
private theorem add_mem_powNsmulSet {p : ℕ} (hp : p.Prime) {x y : S} (hx : x ∈ powNsmulSet R S p)
    (hy : y ∈ powNsmulSet R S p) : x + y ∈ powNsmulSet R S p := by
  obtain ⟨n, hn, hx₁, hx₂⟩ := hx
  obtain ⟨m, hm, hy₁, hy₂⟩ := hy
  obtain ⟨a, ha₁, ha₂⟩ := exists_pow_add_mem_range hp hn hm hx₁ hx₂ hy₁ hy₂
  exact mem_powNsmulSet_of_pow p ha₁ ha₂

/-- The claim of the source's proof: for `p` prime the set `T` is an `R`-subalgebra of `S`. -/
private def powNsmulSubalgebra (p : ℕ) (hp : p.Prime) : Subalgebra R S where
  carrier := powNsmulSet R S p
  mul_mem' := mul_mem_powNsmulSet p
  one_mem' := by simpa using algebraMap_mem_powNsmulSet (R := R) (S := S) p 1
  add_mem' := add_mem_powNsmulSet hp
  zero_mem' := by simpa using algebraMap_mem_powNsmulSet (R := R) (S := S) p 0
  algebraMap_mem' := algebraMap_mem_powNsmulSet p

/-- `T = S`: under hypothesis (a), every element of `S` admits an `n > 0` with `x ^ p ^ n` and
`p ^ n • x` in the image of `R → S`, because an `R`-subalgebra is its own `R`-algebra closure. -/
private theorem mem_powNsmulSet {p : ℕ} (hp : p.Prime)
    (hgen : Algebra.adjoin R (powNsmulSet R S p) = ⊤) (x : S) : x ∈ powNsmulSet R S p :=
  have h : (⊤ : Subalgebra R S) ≤ powNsmulSubalgebra p hp :=
    hgen ▸ Algebra.adjoin_le (S := powNsmulSubalgebra p hp) subset_rfl
  h Algebra.mem_top

/-- A ring map `g : S → S'` carrying the image of `R → S` into a set `T` carries a good element of
`S` to an element with a `p ^ n`-th power and a `p ^ n`-fold sum in `T`. Both the residue field
extension and the base change ask for this. -/
private theorem exists_pow_mem_of_mem_powNsmulSet {S' : Type*} [CommRing S'] {p : ℕ} (g : S →+* S')
    {T : Set S'} (hT : ∀ y ∈ (algebraMap R S).range, g y ∈ T) {x : S} (hx : x ∈ powNsmulSet R S p) :
    ∃ n > 0, g x ^ p ^ n ∈ T ∧ p ^ n • g x ∈ T := by
  obtain ⟨n, hn, h₁, h₂⟩ := hx
  exact ⟨n, hn, map_pow g x _ ▸ hT _ h₁, map_nsmul g _ x ▸ hT _ h₂⟩

/-- The residue field of a prime is generated, as a field, by the image of the ring. -/
private theorem closure_range_algebraMap_residueField {A : Type*} [CommRing A] (q : Ideal A)
    [q.IsPrime] : Subfield.closure (Set.range (algebraMap A q.ResidueField)) = ⊤ :=
  eq_top_iff.mpr fun ξ _ => by
    obtain ⟨y, z, -, rfl⟩ := Ideal.exists_div_algebraMap_residueField_eq q ξ
    exact div_mem (Subfield.subset_closure ⟨y, rfl⟩) (Subfield.subset_closure ⟨z, rfl⟩)

/-- A surjective ring map is purely inseparable: every element of the target is the image of an
element of the source, hence integral over it and in its image. -/
theorem RingHom.isPurelyInseparable_of_surjective {A B : Type*} [CommRing A] [CommRing B]
    (f : A →+* B) (hf : Function.Surjective f) : f.IsPurelyInseparable := by
  let _ := f.toAlgebra
  have h : Function.Surjective (algebraMap A B) := by rwa [RingHom.algebraMap_toAlgebra]
  exact { isIntegral := ⟨fun x => by obtain ⟨y, rfl⟩ := h x; exact isIntegral_algebraMap⟩
          inseparable' := fun x _ => h x }

/-- Pure inseparability of a homomorphism of fields is unchanged by composing with isomorphisms on
either side. -/
theorem RingHom.isPurelyInseparable_congr {K K' L L' : Type*}
    [Field K] [Field K'] [Field L] [Field L']
    (e : K ≃+* K') (g : L ≃+* L') (f : K' →+* L') (hf : f.IsPurelyInseparable) :
    (g.symm.toRingHom.comp (f.comp e.toRingHom)).IsPurelyInseparable :=
  ((RingHom.isPurelyInseparable_of_surjective _ e.surjective).comp hf).comp
    (RingHom.isPurelyInseparable_of_surjective _ g.symm.surjective)

/-- If the image of a map of fields `f : K → L` is purely inseparable in `L`, then `f` is a purely
inseparable ring map: it is the composite of the surjection `K → f.fieldRange` with the inclusion
`f.fieldRange → L`. -/
private theorem isPurelyInseparable_of_fieldRange {K L : Type*} [Field K] [Field L] (f : K →+* L)
    (h : IsPurelyInseparable f.fieldRange L) : f.IsPurelyInseparable := by
  rw [show f = f.fieldRange.subtype.comp f.rangeRestrictField from rfl]
  exact (RingHom.isPurelyInseparable_of_surjective _ f.rangeRestrictField_bijective.surjective).comp
    (RingHom.isPurelyInseparable_algebraMap_iff.mpr h)

/-- The residue field extension at a prime `𝔮` of `S` and its contraction `𝔭`, when every element
of `S` is good: the image `k` of `κ(𝔭)` satisfies the generating condition of tag 0BR9, because
`κ(𝔮)` is generated as a field by the residues of elements of `S` and each of those has a
`p ^ n`-th power and a `p ^ n`-fold sum in `k`. Hence the structural condition: the extension is
onto, or of characteristic `p` and purely inseparable. -/
private theorem surjective_or_isPurelyInseparable_residueFieldMap {p : ℕ} (hp : p.Prime)
    (hgood : ∀ x : S, x ∈ powNsmulSet R S p) (𝔭 : Ideal R) [𝔭.IsPrime] (𝔮 : Ideal S) [𝔮.IsPrime]
    (h : 𝔭 = 𝔮.comap (algebraMap R S)) :
    Function.Surjective (Ideal.ResidueField.map 𝔭 𝔮 (algebraMap R S) h) ∨
      ringChar 𝔮.ResidueField = p ∧
        (Ideal.ResidueField.map 𝔭 𝔮 (algebraMap R S) h).IsPurelyInseparable := by
  set f := Ideal.ResidueField.map 𝔭 𝔮 (algebraMap R S) h
  have hgc : Subfield.closure ((f.fieldRange : Set 𝔮.ResidueField) ∪
      f.fieldRange.powNsmulSet p) = ⊤ := by
    refine eq_top_iff.mpr ?_
    rw [← closure_range_algebraMap_residueField 𝔮]
    refine Subfield.closure_mono ?_
    rintro - ⟨x, rfl⟩
    exact Or.inr (exists_pow_mem_of_mem_powNsmulSet (algebraMap S 𝔮.ResidueField)
      (fun y hy => by
        obtain ⟨r, rfl⟩ := hy
        exact ⟨algebraMap R 𝔭.ResidueField r, Ideal.ResidueField.map_algebraMap 𝔭 𝔮 _ h r⟩)
      (hgood x))
  rcases (satisfiesGeneratingCondition_iff_structuralCondition f.fieldRange p hp).mp hgc with
    htop | ⟨hchar, hpi⟩
  · exact Or.inl (RingHom.fieldRange_eq_top_iff.mp htop)
  · exact Or.inr ⟨hchar, isPurelyInseparable_of_fieldRange f hpi⟩

section BaseChange

variable {R' : Type*} {S' : Type*} [CommRing R'] [CommRing S'] [Algebra R R'] [Algebra S S']
  [Algebra R' S'] [Algebra R S'] [IsScalarTower R R' S'] [IsScalarTower R S S']

/-- The image in `S'` of a good element of `S` is a good element of `S'`, for any commuting square
of algebra maps: the image of `R → S` lands in the image of `R' → S'`. -/
private theorem algebraMap_mem_powNsmulSet_of_mem {p : ℕ} {x : S} (hx : x ∈ powNsmulSet R S p) :
    algebraMap S S' x ∈ powNsmulSet R' S' p :=
  exists_pow_mem_of_mem_powNsmulSet (algebraMap S S')
    (fun y hy => by
      obtain ⟨r, rfl⟩ := hy
      exact ⟨algebraMap R R' r, by
        rw [← IsScalarTower.algebraMap_apply, IsScalarTower.algebraMap_apply R S S']⟩) hx

/-- Hypothesis (a) is inherited by a base change: `S'` is generated as an `R'`-module by the image
of `S`, whose elements are good. -/
private theorem adjoin_powNsmulSet_eq_top_of_isPushout {p : ℕ}
    [Algebra.IsPushout R S R' S'] (hgood : ∀ x : S, x ∈ powNsmulSet R S p) :
    Algebra.adjoin R' (powNsmulSet R' S' p) = ⊤ :=
  eq_top_of_algebraMap_mem_of_isPushout (R := R) _ fun m =>
    Algebra.subset_adjoin (algebraMap_mem_powNsmulSet_of_mem (hgood m))

end BaseChange

namespace PrimeSpectrum

/-- Let `p` be a prime number and let `φ : R → S` be a ring map whose kernel is locally nilpotent
and such that `S` is generated as an `R`-algebra by elements `x` for which there is an `n > 0` with
`x ^ p ^ n` and `p ^ n • x` in the image of `φ`. Then `Spec(S) → Spec(R)` is a homeomorphism, every
induced residue field extension `κ(𝔭) → κ(𝔮)` is either surjective or of characteristic `p` and
purely inseparable — the equivalent conditions of
`satisfiesGeneratingCondition_iff_structuralCondition` — and both hypotheses hold again for every
base change `R' → S'` of `R → S` along an arbitrary ring map `R → R'`, i.e. for every pushout
square of `R`-algebras completing `R`, `S` by `R'`, `S'`. -/
@[stacks 0BRA]
public theorem isHomeomorph_comap_and_isPurelyInseparable_and_baseChange_of_adjoin_pow_eq_top
    {R : Type u} {S : Type v} [CommRing R] [CommRing S] [Algebra R S] (p : ℕ) (hp : p.Prime)
    (hker : RingHom.ker (algebraMap R S) ≤ nilradical R)
    (hgen : Algebra.adjoin R {x : S | ∃ n > 0, x ^ p ^ n ∈ (algebraMap R S).range ∧
      p ^ n • x ∈ (algebraMap R S).range} = ⊤) :
    IsHomeomorph (comap (algebraMap R S)) ∧
      (∀ (𝔭 : Ideal R) [𝔭.IsPrime] (𝔮 : Ideal S) [𝔮.IsPrime]
        (h : 𝔭 = 𝔮.comap (algebraMap R S)),
        Function.Surjective (Ideal.ResidueField.map 𝔭 𝔮 (algebraMap R S) h) ∨
          ringChar 𝔮.ResidueField = p ∧
            (Ideal.ResidueField.map 𝔭 𝔮 (algebraMap R S) h).IsPurelyInseparable) ∧
      ∀ (R' : Type u') (S' : Type v') [CommRing R'] [CommRing S'] [Algebra R R'] [Algebra S S']
        [Algebra R' S'] [Algebra R S'] [IsScalarTower R R' S'] [IsScalarTower R S S']
        [Algebra.IsPushout R S R' S'],
        RingHom.ker (algebraMap R' S') ≤ nilradical R' ∧
          Algebra.adjoin R' {x : S' | ∃ n > 0, x ^ p ^ n ∈ (algebraMap R' S').range ∧
            p ^ n • x ∈ (algebraMap R' S').range} = ⊤ := by
  have hgood : ∀ x : S, x ∈ powNsmulSet R S p := mem_powNsmulSet hp hgen
  have hhom : IsHomeomorph (PrimeSpectrum.comap (algebraMap R S)) := by
    refine PrimeSpectrum.isHomeomorph_comap _ (fun x => ?_) hker
    obtain ⟨n, -, h₁, -⟩ := hgood x
    exact ⟨p ^ n, pow_pos hp.pos n, h₁⟩
  refine ⟨hhom, ?_, ?_⟩
  · intro 𝔭 _ 𝔮 _ h
    exact surjective_or_isPurelyInseparable_residueFieldMap hp hgood 𝔭 𝔮 h
  · intro R' S' _ _ _ _ _ _ _ _ _
    exact ⟨(PrimeSpectrum.denseRange_comap_iff_ker_le_nilRadical _).mp
        (surjective_comap_of_isPushout hhom.bijective.surjective).denseRange,
      adjoin_powNsmulSet_eq_top_of_isPushout hgood⟩

end PrimeSpectrum

end
