/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/FibreProduct/Spectrum.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules, docstrings and
proofs.
-/
module

public import Mathlib.Algebra.Lie.OfAssociative
public import Mathlib.RingTheory.Spectrum.Prime.Topology
public import Mathlib.Topology.Category.TopCat.Limits.Pullbacks
public import Preliminaries.MoreOnAlgebra.FibreProduct

/-!
# The prime spectrum of a fibre product of rings

Let `B → A` be a ring map and let `A' → A` be a surjection.  The prime spectrum of `B ×_A A'` is
the pushout of `Spec B` and `Spec A'` over `Spec A` as a topological space.

## Main results

* `RingFibreProduct.primeSpectrum_isPushout`: this statement in `TopCat`.

## References

* [Stacks Project, Tag 0B7J](https://stacks.math.columbia.edu/tag/0B7J)
-/

open CategoryTheory CategoryTheory.Limits PrimeSpectrum

namespace RingFibreProduct

universe u

/-- A commutative square of topological spaces is a pushout if `X ⊕ Y → P` is a quotient map that
identifies only points that come from `W`. -/
private lemma isPushout_of_isQuotientMap
    {W X Y P : TopCat.{u}} {f : W ⟶ X} {g : W ⟶ Y} {i : X ⟶ P} {j : Y ⟶ P}
    (sq : f ≫ i = g ≫ j) (hi : Function.Injective i)
    (hcross : ∀ x y, i x = j y → ∃ w, f w = x ∧ g w = y)
    (hself : ∀ y y', j y = j y' → y = y' ∨ ∃ w w', g w = y ∧ g w' = y' ∧ f w = f w')
    (hq : Topology.IsQuotientMap (Sum.elim i j)) : IsPushout f g i j := by
  refine .of_isColimit' ⟨sq⟩ (PushoutCocone.isColimitAux' _ fun s ↦ ?_)
  have hs (w) : s.inl (f w) = s.inr (g w) := ConcreteCategory.congr_hom s.condition w
  have hfac : Function.FactorsThrough (Sum.elim s.inl s.inr) (Sum.elim i j) := by
    rintro (x | y) (x' | y') h
    · exact congrArg s.inl (hi h)
    · obtain ⟨w, rfl, rfl⟩ := hcross x y' h
      exact hs w
    · obtain ⟨w, rfl, rfl⟩ := hcross x' y h.symm
      exact (hs w).symm
    · obtain rfl | ⟨w, w', rfl, rfl, hw⟩ := hself y y' h
      · rfl
      · exact (hs w).symm.trans ((congrArg s.inl hw).trans (hs w'))
  let q : C(X ⊕ Y, P) := ⟨_, hq.continuous⟩
  let r : C(X ⊕ Y, s.pt) := ⟨_, s.inl.hom.continuous.sumElim s.inr.hom.continuous⟩
  let d := Topology.IsQuotientMap.lift (f := q) hq r hfac
  have hd (z) : d (Sum.elim i j z) = Sum.elim s.inl s.inr z :=
    ContinuousMap.congr_fun (Topology.IsQuotientMap.lift_comp (f := q) hq r hfac) z
  refine ⟨TopCat.ofHom d, TopCat.ext fun x ↦ hd (.inl x), TopCat.ext fun y ↦ hd (.inr y),
    fun {m} hm hn ↦ TopCat.ext fun z ↦ ?_⟩
  obtain ⟨x | y, rfl⟩ := hq.surjective z
  · exact (ConcreteCategory.congr_hom hm x).trans (hd (.inl x)).symm
  · exact (ConcreteCategory.congr_hom hn y).trans (hd (.inr y)).symm

section

variable {A A' B : Type u} [CommRing A] [CommRing A'] [CommRing B] (f : B →+* A) (g : A' →+* A)

/-- The element `(0, a)` of `B ×_A A'`, for `a` in the kernel of `A' → A`. -/
private def inr (a : A') (ha : g a = 0) : f.pullback g :=
  ⟨(0, a), (map_zero f).trans ha.symm⟩

private lemma mem_range_comap_of_ker_le {S T : Type u} [CommRing S] [CommRing T] {p : S →+* T}
    (hp : Function.Surjective p) {y : PrimeSpectrum S} (h : RingHom.ker p ≤ y.asIdeal) :
    y ∈ Set.range (comap p) := by
  rwa [range_comap_of_surjective T p hp, mem_zeroLocus]

private lemma ker_pullbackFst_le_iff (y : PrimeSpectrum A') :
    RingHom.ker (f.pullbackFst g) ≤ (comap (f.pullbackSnd g) y).asIdeal ↔
      RingHom.ker g ≤ y.asIdeal := by
  refine ⟨fun h a ha ↦ h (show inr f g a ha ∈ RingHom.ker _ from rfl), fun h r hr ↦ h ?_⟩
  exact r.property.symm.trans ((congrArg f hr).trans (map_zero f))

private lemma comap_pullback_comm (w : PrimeSpectrum A) :
    comap (f.pullbackFst g) (comap f w) = comap (f.pullbackSnd g) (comap g w) := by
  rw [← comap_comp_apply, ← comap_comp_apply, RingHom.pullback_comm_sq]

/-- A prime of `B ×_A A'` that does not contain the kernel of the projection to `B` comes from
`A'`. -/
private lemma mem_range_comap_pullbackSnd (q : PrimeSpectrum (f.pullback g))
    (hq : ¬ RingHom.ker (f.pullbackFst g) ≤ q.asIdeal) :
    q ∈ Set.range (comap (f.pullbackSnd g)) := by
  obtain ⟨k, hk0, hk⟩ := Set.not_subset.mp hq
  have hk0' : f.pullbackFst g k = 0 := hk0
  have hgk : g (f.pullbackSnd g k) = 0 :=
    k.property.symm.trans ((congrArg f hk0').trans (map_zero f))
  have hmem (x : A') (hx : x ∈ q.asIdeal.map (f.pullbackSnd g)) :
      inr f g (f.pullbackSnd g k * x) (by rw [map_mul, hgk, zero_mul]) ∈ q.asIdeal := by
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨r, hr, rfl⟩ := hx
      convert q.asIdeal.mul_mem_left k hr using 1
      exact Subtype.ext (Prod.ext (by change 0 = f.pullbackFst g k * _; rw [hk0', zero_mul]) rfl)
    | zero => convert q.asIdeal.zero_mem using 1; exact Subtype.ext (Prod.ext rfl (mul_zero _))
    | add x y _ _ hx hy =>
      convert q.asIdeal.add_mem hx hy using 1
      exact Subtype.ext (Prod.ext (add_zero 0).symm (mul_add _ _ _))
    | smul a x _ hx =>
      refine (q.isPrime.mem_or_mem ?_).resolve_right hk
      convert q.asIdeal.mul_mem_left (inr f g (f.pullbackSnd g k * a)
        (by rw [map_mul, hgk, zero_mul])) hx using 1
      refine Subtype.ext (Prod.ext ?_ ?_)
      · exact (zero_mul _).trans (zero_mul _).symm
      · change f.pullbackSnd g k * (a * x) * f.pullbackSnd g k = _ * a * (_ * x)
        ring
  refine (mem_range_comap_iff _).mpr (le_antisymm (fun r hr ↦ ?_) Ideal.le_comap_map)
  refine (q.isPrime.mem_or_mem (?_ : k * r ∈ q.asIdeal)).resolve_left hk
  convert hmem _ hr using 1
  exact Subtype.ext (Prod.ext (by change f.pullbackFst g k * _ = 0; rw [hk0', zero_mul]) rfl)

variable (hg : Function.Surjective g)

include hg

private lemma comap_pullbackFst_injective : Function.Injective (comap (f.pullbackFst g)) :=
  comap_injective_of_surjective _ (RingHom.surjective_pullbackFst_of_surjective f g hg)

private lemma mem_range_or_mem_range (q : PrimeSpectrum (f.pullback g)) :
    q ∈ Set.range (comap (f.pullbackFst g)) ∨ q ∈ Set.range (comap (f.pullbackSnd g)) :=
  (em _).imp (mem_range_comap_of_ker_le (RingHom.surjective_pullbackFst_of_surjective f g hg))
    (mem_range_comap_pullbackSnd f g q)

private lemma exists_of_comap_eq_comap (x : PrimeSpectrum B) (y : PrimeSpectrum A')
    (h : comap (f.pullbackFst g) x = comap (f.pullbackSnd g) y) :
    ∃ w : PrimeSpectrum A, comap f w = x ∧ comap g w = y := by
  obtain ⟨w, rfl⟩ := mem_range_comap_of_ker_le hg <| (ker_pullbackFst_le_iff f g y).mp <| by
    rw [← h]
    exact Ideal.comap_mono bot_le
  exact ⟨w, comap_pullbackFst_injective f g hg ((comap_pullback_comm f g w).trans h.symm), rfl⟩

/-- Two primes of `A'` with the same image in the spectrum of `B ×_A A'` are equal, or come from
primes of `A` with the same image in the spectrum of `B`. -/
private lemma eq_or_exists_of_comap_eq_comap (y y' : PrimeSpectrum A')
    (h : comap (f.pullbackSnd g) y = comap (f.pullbackSnd g) y') :
    y = y' ∨ ∃ w w' : PrimeSpectrum A, comap g w = y ∧ comap g w' = y' ∧
      comap f w = comap f w' := by
  by_cases hy : RingHom.ker g ≤ y.asIdeal
  · obtain ⟨w, rfl⟩ := mem_range_comap_of_ker_le hg hy
    obtain ⟨w', hw', hy'⟩ := exists_of_comap_eq_comap f g hg (comap f w) y'
      ((comap_pullback_comm f g w).trans h)
    exact .inr ⟨w, w', rfl, hy', hw'.symm⟩
  · left
    obtain ⟨k, hk : g k = 0, hky⟩ := Set.not_subset.mp hy
    have hmem (a : A') : k * a ∈ y.asIdeal ↔ k * a ∈ y'.asIdeal :=
      Iff.of_eq (congrArg (inr f g (k * a) (by rw [map_mul, hk, zero_mul]) ∈
        PrimeSpectrum.asIdeal ·) h)
    have hky' : k ∉ y'.asIdeal := by simpa using mt (hmem 1).mpr (by simpa using hky)
    refine PrimeSpectrum.ext (Ideal.ext fun a ↦ ?_)
    rw [← y.isPrime.mul_mem_left_iff hky, hmem, y'.isPrime.mul_mem_left_iff hky']

/-! ### Closed sets -/

/-- Let `JB` and `JA` be ideals of `B` and `A'` whose closed sets have the same preimage in the
spectrum of `A`.  A prime of `B` whose image contains `JB ×_A JA` contains `JB`. -/
private lemma le_of_inf_comap_le_fst {JB : Ideal B} {JA : Ideal A'}
    (hJ : (JB.map f).radical = (JA.map g).radical) (x : PrimeSpectrum B)
    (hx : JB.comap (f.pullbackFst g) ⊓ JA.comap (f.pullbackSnd g) ≤
      (comap (f.pullbackFst g) x).asIdeal) : JB ≤ x.asIdeal := by
  intro b hb
  obtain ⟨n, hn⟩ : f b ∈ (JA.map g).radical :=
    hJ ▸ Ideal.le_radical (Ideal.mem_map_of_mem f hb)
  obtain ⟨a, ha, hga⟩ := (Ideal.mem_map_iff_of_surjective g hg).mp
    ((JA.map g).mul_mem_right (f b) hn)
  exact x.isPrime.mem_of_pow_mem (n + 1) <| hx (x := ⟨(b ^ (n + 1), a),
    (map_pow f b (n + 1)).trans ((pow_succ _ n).trans hga.symm)⟩)
      ⟨JB.pow_mem_of_mem hb _ n.succ_pos, ha⟩

omit hg in
private lemma le_of_inf_comap_le_snd {JB : Ideal B} {JA : Ideal A'} (y : PrimeSpectrum A')
    (hy : ¬ RingHom.ker g ≤ y.asIdeal)
    (h : JB.comap (f.pullbackFst g) ⊓ JA.comap (f.pullbackSnd g) ≤
      (comap (f.pullbackSnd g) y).asIdeal) : JA ≤ y.asIdeal := by
  obtain ⟨k, hk : g k = 0, hky⟩ := Set.not_subset.mp hy
  exact fun a ha ↦ (y.isPrime.mem_or_mem (h (x := inr f g (k * a) (by
    rw [map_mul, hk, zero_mul])) ⟨JB.zero_mem, JA.mul_mem_left k ha⟩)).resolve_left hky

/-- A set of primes of `B ×_A A'` whose preimages in the spectra of `B` and `A'` are closed is
closed. -/
private lemma isClosed_of_isClosed_preimage (C : Set (PrimeSpectrum (f.pullback g)))
    (hB : IsClosed (comap (f.pullbackFst g) ⁻¹' C))
    (hA : IsClosed (comap (f.pullbackSnd g) ⁻¹' C)) : IsClosed C := by
  obtain ⟨JB, hJB⟩ := (isClosed_iff_zeroLocus_ideal _).mp hB
  obtain ⟨JA, hJA⟩ := (isClosed_iff_zeroLocus_ideal _).mp hA
  have hx (x) : comap (f.pullbackFst g) x ∈ C ↔ JB ≤ x.asIdeal := Set.ext_iff.mp hJB x
  have hy (y) : comap (f.pullbackSnd g) y ∈ C ↔ JA ≤ y.asIdeal := Set.ext_iff.mp hJA y
  have hJ : (JB.map f).radical = (JA.map g).radical := by
    refine zeroLocus_eq_iff.mp (Set.ext fun w ↦ ?_)
    refine Ideal.map_le_iff_le_comap.trans (Iff.trans ?_ Ideal.map_le_iff_le_comap.symm)
    exact (hx (comap f w)).symm.trans ((Iff.of_eq (congrArg (· ∈ C)
      (comap_pullback_comm f g w))).trans (hy (comap g w)))
  refine (isClosed_iff_zeroLocus_ideal _).mpr
    ⟨JB.comap (f.pullbackFst g) ⊓ JA.comap (f.pullbackSnd g), Set.ext fun z ↦
      ⟨fun hz ↦ ?_, fun hz ↦ ?_⟩⟩
  · obtain ⟨x, rfl⟩ | ⟨y, rfl⟩ := mem_range_or_mem_range f g hg z
    · exact inf_le_left.trans (Ideal.comap_mono ((hx x).mp hz))
    · exact inf_le_right.trans (Ideal.comap_mono ((hy y).mp hz))
  · by_cases h : z ∈ Set.range (comap (f.pullbackFst g))
    · obtain ⟨x, rfl⟩ := h
      exact (hx x).mpr (le_of_inf_comap_le_fst f g hg hJ x hz)
    · obtain ⟨y, rfl⟩ := (mem_range_or_mem_range f g hg z).resolve_left h
      refine (hy y).mpr (le_of_inf_comap_le_snd f g y (fun hy ↦ h ?_) hz)
      exact mem_range_comap_of_ker_le (RingHom.surjective_pullbackFst_of_surjective f g hg)
        ((ker_pullbackFst_le_iff f g y).mpr hy)

private lemma isQuotientMap_sumElim_comap :
    Topology.IsQuotientMap
      (Sum.elim (comap (f.pullbackFst g)) (comap (f.pullbackSnd g))) :=
  Topology.isQuotientMap_iff_isClosed.mpr ⟨fun z ↦ (mem_range_or_mem_range f g hg z).elim
    (fun ⟨x, hx⟩ ↦ ⟨.inl x, hx⟩) (fun ⟨y, hy⟩ ↦ ⟨.inr y, hy⟩), fun C ↦
    ⟨fun h ↦ h.preimage ((continuous_comap _).sumElim (continuous_comap _)), fun h ↦
      isClosed_of_isClosed_preimage f g hg C (h.preimage continuous_inl)
        (h.preimage continuous_inr)⟩⟩

end

/-- Let `B → A` be a ring map and `A' → A` a surjection.  The prime spectrum of `B ×_A A'` is the
pushout of the prime spectra of `B` and `A'` over that of `A` as a topological space. -/
@[stacks 0B7J]
public theorem primeSpectrum_isPushout
    {A A' B : Type u} [CommRing A] [CommRing A'] [CommRing B]
    {toBase : B →+* A} {surjection : A' →+* A} {I : Ideal A'}
    (s : Situation toBase surjection I) :
    IsPushout
      (TopCat.ofHom ⟨PrimeSpectrum.comap toBase, PrimeSpectrum.continuous_comap toBase⟩)
      (TopCat.ofHom ⟨PrimeSpectrum.comap surjection, PrimeSpectrum.continuous_comap surjection⟩)
      (TopCat.ofHom ⟨PrimeSpectrum.comap s.pullbackCone.fst.hom,
        PrimeSpectrum.continuous_comap s.pullbackCone.fst.hom⟩)
      (TopCat.ofHom ⟨PrimeSpectrum.comap s.pullbackCone.snd.hom,
        PrimeSpectrum.continuous_comap s.pullbackCone.snd.hom⟩) := by
  have hg := s.surjective_surjection
  exact isPushout_of_isQuotientMap
    (ConcreteCategory.hom_ext _ _ (comap_pullback_comm toBase surjection))
    (comap_pullbackFst_injective toBase surjection hg)
    (exists_of_comap_eq_comap toBase surjection hg)
    (eq_or_exists_of_comap_eq_comap toBase surjection hg)
    (isQuotientMap_sumElim_comap toBase surjection hg)

end RingFibreProduct
