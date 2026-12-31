/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/ProjLargeDegreeSections/Noetherian.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import SchemeTheory.CohomologyOfSchemes.ProjLargeDegreeSections.SaturationBound
public import SchemeTheory.ConstructionsOfSchemes.ProjLargeDegreeSections.SectionFractions

/-!
# Sections of twists in large degrees

Let `S` be a graded ring, generated over the Noetherian ring `S₀` by finitely many elements of
degree one, and `M` a finite graded module.  Then `Mₙ ⟶ Γ(Proj S, M(n)~)` is an isomorphism for all
large `n`.

For the surjectivity let `f₀, …, f_{r-1}` generate `S`.  By induction on `k` the sections killed by
`f_k, …, f_{r-1}` come from `M` in large degrees.

## Main definitions

* `tailAnnihilator`: the submodule of the elements killed by `f_k, …, f_{r-1}`.

## Main results

* `exists_forall_injective_degreeNToGlobalSections`: the injectivity.
* `exists_forall_surjective_of_tailAnnihilated`: the surjectivity on the sections killed by
  `f_k, …, f_{r-1}`.
* `exists_bijective_degreeNToGlobalSections_of_finite`: the isomorphism.

## References

* [Stacks Project](https://stacks.math.columbia.edu), Tags 01MR, 0AG7
-/

@[expose] public noncomputable section

open DirectSum
open AlgebraicGeometry AlgebraicGeometry.ProjectiveSpectrum.Proj
open DCAG.AlgebraicGeometry.ProjShiftedSections
  (shiftedSectionsComponent degreeNToGlobalSections homogeneousScalarGlobalSections
    degreeNToGlobalSections_homogeneousScalar)
open scoped DCAG.GradedLocalization

namespace DCAG.AlgebraicGeometry.ProjLargeDegreeSections

universe u v w t

variable {S : Type u} {M : Type v} {σ : Type w} {τ : Type t}
  [CommRing S] [AddCommGroup M] [Module S M]
  [SetLike σ S] [AddSubgroupClass σ S] (𝒮 : ℕ → σ) [GradedRing 𝒮]
  [SetLike τ M] [AddSubgroupClass τ M] (𝒨 : ℤ → τ) [Decomposition 𝒨]
  [SetLike.GradedSMul 𝒮 𝒨]

/-- The submodule of the elements that the `fam i` with `i ≥ k` kill. -/
def tailAnnihilator {r : ℕ} (fam : Fin r → S) (k : ℕ) : Submodule S M where
  carrier := {m : M | ∀ i : Fin r, k ≤ (i : ℕ) → fam i • m = 0}
  add_mem' {x y} hx hy i hi := by
    change fam i • (x + y) = 0
    rw [smul_add, hx i hi, hy i hi, add_zero]
  zero_mem' i _ := smul_zero _
  smul_mem' c x hx i hi := by
    change fam i • (c • x) = 0
    rw [smul_comm, hx i hi, smul_zero]

/-- An element of degree `p` as an element of degree `q = p`. -/
def ofDegreeEqMem {p q : ℤ} (h : p = q) (m : 𝒨 p) : 𝒨 q :=
  ⟨(m : M), by subst h; exact m.2⟩

omit [AddSubgroupClass σ S] [GradedRing 𝒮] in
/-- The submodule of the elements that the `fam i` with `i ≥ k` kill is graded. -/
theorem isHomogeneousSubmodule_tailAnnihilator {r : ℕ} (fam : Fin r → S)
    (hfam : ∀ i, fam i ∈ 𝒮 1) (k : ℕ) :
    IsHomogeneousSubmodule 𝒨 (tailAnnihilator (M := M) fam k) := by
  intro x hx d i hi
  have h := coe_decompose_smul_add_of_left_mem 𝒮 𝒨 (hfam i) x d
  rw [hx i hi] at h
  change fam i • (decompose 𝒨 x d : M) = 0
  exact h.symm.trans congr(($(decompose_zero 𝒨) (((1 : ℕ) : ℤ) + d) : M))

/-- The homomorphism `Mₙ ⟶ Γ(Proj S, M(n)~)` is injective for all large `n`. -/
theorem exists_forall_injective_degreeNToGlobalSections [IsNoetherianRing S] [Module.Finite S M]
    (hgen : Algebra.adjoin (𝒮 0) (𝒮 1 : Set S) = ⊤)
    {r : ℕ} (fam : Fin r → S) (hfam : ∀ i, fam i ∈ 𝒮 1)
    (hspan : Ideal.span (Set.range fam) = (HomogeneousIdeal.irrelevant 𝒮).toIdeal) :
    ∃ n₀ : ℤ, ∀ n : ℤ, n₀ ≤ n → Function.Injective (degreeNToGlobalSections 𝒮 𝒨 n) := by
  have hbot : IsHomogeneousSubmodule 𝒨 (⊥ : Submodule S M) := by
    intro x hx d
    rw [(Submodule.mem_bot S).mp hx, decompose_zero]
    exact (Submodule.mem_bot S).mpr rfl
  obtain ⟨d₀, hd₀⟩ := exists_forall_mem_of_forall_pow_smul_mem 𝒮 𝒨 hgen fam hspan hbot
  refine ⟨d₀, fun n hn ↦ ?_⟩
  rw [injective_iff_map_eq_zero]
  intro m hm
  refine Subtype.ext ?_
  rw [ZeroMemClass.coe_zero]
  refine (Submodule.mem_bot S).mp (hd₀ n hn (m : M) m.2 fun i ↦ ?_)
  have h := coe_frac_degreeNToGlobalSections 𝒮 𝒨 (hfam i) n m
  rw [hm, coe_fracDeg_zero] at h
  obtain ⟨k, hk⟩ := (mk_eq_zero_iff_exists_pow_smul (f := fam i) (m : M) _).mp h.symm
  exact ⟨k, by rw [hk]; exact Submodule.zero_mem _⟩

/-! ### Products with homogeneous elements -/

omit [AddSubgroupClass σ S] [GradedRing 𝒮] [AddSubgroupClass τ M] [Decomposition 𝒨] in
private theorem coe_smul_mem_add {d : ℕ} (a : 𝒮 d) {b : ℕ} {n : ℤ} {w : M}
    (hw : w ∈ 𝒨 ((b : ℤ) + n)) : (a : S) • w ∈ 𝒨 ((b : ℤ) + ((d : ℤ) + n)) := by
  have h := SetLike.GradedSMul.smul_mem (A := 𝒮) (B := 𝒨) a.2 hw
  have hd : d +ᵥ ((b : ℤ) + n) = (b : ℤ) + ((d : ℤ) + n) := by
    change (d : ℤ) + ((b : ℤ) + n) = (b : ℤ) + ((d : ℤ) + n)
    ring
  rwa [hd] at h

/-- Let `c = b a` for homogeneous elements `a`, `b` and `c`.  Then `c u = b (a u)` for a section `u`
of `M(n)~`, as fractions over the powers of `f`. -/
private theorem coe_frac_smul_smul {f : S} (hf : f ∈ 𝒮 1) (n : ℤ) {d e m : ℕ} (a : 𝒮 d)
    (b : 𝒮 e) (c : 𝒮 m) (hc : (c : S) = b * a) (u : shiftedSectionsComponent 𝒮 𝒨 n) :
    (frac 𝒮 𝒨 hf ((m : ℤ) + n) (homogeneousScalarGlobalSections 𝒮 𝒨 m n c u) :
        LocalizedModule.Away f M) =
      (frac 𝒮 𝒨 hf ((e : ℤ) + ((d : ℤ) + n))
        (homogeneousScalarGlobalSections 𝒮 𝒨 e ((d : ℤ) + n) b
          (homogeneousScalarGlobalSections 𝒮 𝒨 d n a u)) : LocalizedModule.Away f M) := by
  obtain ⟨l, w, hw, hfr⟩ := exists_mk_coe_frac 𝒮 𝒨 hf n u
  rw [coe_frac_homogeneousScalarGlobalSections 𝒮 𝒨 hf n m c u hw hfr,
    coe_frac_homogeneousScalarGlobalSections 𝒮 𝒨 hf _ e b _ (coe_smul_mem_add 𝒮 𝒨 a hw)
      (coe_frac_homogeneousScalarGlobalSections 𝒮 𝒨 hf n d a u hw hfr), hc, mul_smul]

/-- For every section `s` of `M(n)~` and every `g ∈ 𝒮 1` some product `gᶜ s` is the section of an
element of `M`. -/
private theorem exists_powDegOne_smul_eq {r : ℕ} (fam : Fin r → S) (hfam : ∀ i, fam i ∈ 𝒮 1)
    (hspan : Ideal.span (Set.range fam) = (HomogeneousIdeal.irrelevant 𝒮).toIdeal)
    {g : S} (hg : g ∈ 𝒮 1) (n : ℤ) (s : shiftedSectionsComponent 𝒮 𝒨 n) :
    ∃ (c : ℕ) (q : 𝒨 ((c : ℤ) + n)),
      homogeneousScalarGlobalSections 𝒮 𝒨 c n (powDegOne 𝒮 hg c) s =
        degreeNToGlobalSections 𝒮 𝒨 ((c : ℤ) + n) q := by
  obtain ⟨a, p, hp, hfr⟩ := exists_mk_coe_frac 𝒮 𝒨 hg n s
  have hfrac : (frac 𝒮 𝒨 hg ((a : ℤ) + n)
      (homogeneousScalarGlobalSections 𝒮 𝒨 a n (powDegOne 𝒮 hg a) s -
        degreeNToGlobalSections 𝒮 𝒨 ((a : ℤ) + n) ⟨p, hp⟩) : LocalizedModule.Away g M) = 0 := by
    rw [coe_fracDeg_sub,
      coe_frac_homogeneousScalarGlobalSections 𝒮 𝒨 hg n a (powDegOne 𝒮 hg a) s hp hfr,
      coe_frac_degreeNToGlobalSections, sub_eq_zero]
    refine (LocalizedModule.mk_eq).mpr ⟨1, ?_⟩
    simp only [Submonoid.smul_def, one_smul, pow_zero]
    change (powDegOne 𝒮 hg a : S) • p = g ^ a • p
    rfl
  obtain ⟨l, hl⟩ := exists_pow_smul_eq_zero_of_coe_frac_eq_zero 𝒮 𝒨 fam hfam hspan hg _ _ hfrac
  rw [homogeneousScalarGlobalSections_sub, degreeNToGlobalSections_homogeneousScalar,
    sub_eq_zero] at hl
  refine ⟨l + a, ofDegreeEqMem 𝒨 (p := (l : ℤ) + ((a : ℤ) + n)) (by push_cast; ring)
    ⟨(powDegOne 𝒮 hg l : S) • p, SetLike.GradedSMul.smul_mem
      (A := 𝒮) (B := 𝒨) (powDegOne 𝒮 hg l).2 hp⟩,
    eq_of_forall_coe_frac_eq 𝒮 𝒨 fam hfam hspan _ _ _ fun i ↦ ?_⟩
  rw [coe_frac_smul_smul 𝒮 𝒨 (hfam i) n (powDegOne 𝒮 hg a) (powDegOne 𝒮 hg l)
    (powDegOne 𝒮 hg (l + a)) (pow_add g l a) s, hl, coe_frac_degreeNToGlobalSections,
    coe_frac_degreeNToGlobalSections]
  rfl

/-! ### Surjectivity in large degrees -/

/-- Let `u` be a section of `M(n)~` that the `fam i` with `i ≥ k` kill, and let `g u` be the section
of `q ∈ M`.  Then for every `i` some product of `q` with a power of `fam i` is `g p` for an element
`p` that the `fam i` with `i ≥ k` kill. -/
private theorem exists_pow_smul_mem_map_tailAnnihilator {r : ℕ} (fam : Fin r → S)
    (hfam : ∀ i, fam i ∈ 𝒮 1) {k : ℕ} {g : S} (hg : g ∈ 𝒮 1) (n : ℤ)
    (u : shiftedSectionsComponent 𝒮 𝒨 n)
    (hu : ∀ i : Fin r, k ≤ (i : ℕ) →
      homogeneousScalarGlobalSections 𝒮 𝒨 1 n ⟨fam i, hfam i⟩ u = 0)
    (q : 𝒨 (((1 : ℕ) : ℤ) + n))
    (hq : homogeneousScalarGlobalSections 𝒮 𝒨 1 n ⟨g, hg⟩ u =
      degreeNToGlobalSections 𝒮 𝒨 (((1 : ℕ) : ℤ) + n) q) (i : Fin r) :
    ∃ c : ℕ, fam i ^ c • (q : M) ∈
      (tailAnnihilator (M := M) fam k).map (LinearMap.lsmul S M g) := by
  obtain ⟨a, p, hp, hpP, hfr⟩ := exists_mk_coe_frac_smul_eq_zero 𝒮 𝒨 (hfam i) n u
    (fun j : {j : Fin r // k ≤ (j : ℕ)} ↦ fam j.1) (fun j ↦ hfam j.1) (fun j ↦ hu j.1 j.2)
  have hpmem : p ∈ tailAnnihilator (M := M) fam k := fun j hj ↦ hpP ⟨j, hj⟩
  have h1 := coe_frac_homogeneousScalarGlobalSections 𝒮 𝒨 (hfam i) n 1 ⟨g, hg⟩ u hp hfr
  rw [hq, coe_frac_degreeNToGlobalSections] at h1
  obtain ⟨c, hc⟩ := (LocalizedModule.mk_eq).mp h1
  obtain ⟨e, he⟩ := c.2
  refine ⟨e + a, ⟨fam i ^ e • p, Submodule.smul_mem _ _ hpmem, ?_⟩⟩
  change g • (fam i ^ e • p) = fam i ^ (e + a) • (q : M)
  simp only [Submonoid.smul_def, pow_zero, one_smul] at hc
  rw [← he] at hc
  have hce : fam i ^ e • (fam i ^ a • (q : M)) = fam i ^ e • (g • p) := hc
  rw [pow_add, mul_smul, hce]
  exact (smul_comm (fam i ^ e) g p).symm

omit [AddSubgroupClass σ S] [GradedRing 𝒮] in
/-- If `q = g p` for a homogeneous element `q` and an element `p` that the `fam i` with `i ≥ k`
kill, then `p` can be taken homogeneous. -/
private theorem exists_mem_tailAnnihilator_smul_eq {r : ℕ} (fam : Fin r → S)
    (hfam : ∀ i, fam i ∈ 𝒮 1) {k : ℕ} {g : S} (hg : g ∈ 𝒮 1) (n : ℤ)
    (q : 𝒨 (((1 : ℕ) : ℤ) + n))
    (hq : (q : M) ∈ (tailAnnihilator (M := M) fam k).map (LinearMap.lsmul S M g)) :
    ∃ p : 𝒨 n, (p : M) ∈ tailAnnihilator (M := M) fam k ∧ g • (p : M) = q := by
  obtain ⟨p, hpP, hpq⟩ := hq
  refine ⟨decompose 𝒨 p n,
    isHomogeneousSubmodule_tailAnnihilator 𝒮 𝒨 fam hfam k p hpP n, ?_⟩
  refine (coe_decompose_smul_add_of_left_mem 𝒮 𝒨 hg p n).symm.trans ?_
  change (decompose 𝒨 ((LinearMap.lsmul S M g) p) (((1 : ℕ) : ℤ) + n) : M) = (q : M)
  rw [hpq, decompose_of_mem_same 𝒨 q.2]

/-- Let `g = fam k`, and let `u` be a section of `M(n)~` that the `fam i` with `i > k` kill.  If
`g u` comes from `M`, then so does `u`, provided that this holds for the sections killed by the
`fam i` with `i ≥ k`, and that a product `g p` of degree `n + 1` can be recognized after
multiplication with powers of the `fam i`. -/
private theorem exists_eq_of_smul_eq {r : ℕ} (fam : Fin r → S) (hfam : ∀ i, fam i ∈ 𝒮 1)
    {k : ℕ} (hk : k < r) (n : ℤ)
    (hsurj : ∀ v : shiftedSectionsComponent 𝒮 𝒨 n, (∀ i : Fin r, k ≤ (i : ℕ) →
        homogeneousScalarGlobalSections 𝒮 𝒨 1 n ⟨fam i, hfam i⟩ v = 0) →
      ∃ m : 𝒨 n, v = degreeNToGlobalSections 𝒮 𝒨 n m)
    (hsat : ∀ x : M, x ∈ 𝒨 (((1 : ℕ) : ℤ) + n) → (∀ i : Fin r, ∃ c : ℕ, fam i ^ c • x ∈
        (tailAnnihilator (M := M) fam (k + 1)).map (LinearMap.lsmul S M (fam ⟨k, hk⟩))) →
      x ∈ (tailAnnihilator (M := M) fam (k + 1)).map (LinearMap.lsmul S M (fam ⟨k, hk⟩)))
    (u : shiftedSectionsComponent 𝒮 𝒨 n)
    (hu : ∀ i : Fin r, k + 1 ≤ (i : ℕ) →
      homogeneousScalarGlobalSections 𝒮 𝒨 1 n ⟨fam i, hfam i⟩ u = 0)
    (q : 𝒨 (((1 : ℕ) : ℤ) + n))
    (hq : homogeneousScalarGlobalSections 𝒮 𝒨 1 n ⟨fam ⟨k, hk⟩, hfam ⟨k, hk⟩⟩ u =
      degreeNToGlobalSections 𝒮 𝒨 (((1 : ℕ) : ℤ) + n) q) :
    ∃ m : 𝒨 n, u = degreeNToGlobalSections 𝒮 𝒨 n m := by
  obtain ⟨p, hpP, hgp⟩ := exists_mem_tailAnnihilator_smul_eq 𝒮 𝒨 fam hfam (hfam ⟨k, hk⟩) n q
    (hsat q q.2 (exists_pow_smul_mem_map_tailAnnihilator 𝒮 𝒨 fam hfam _ n u hu q hq))
  have hv (i : Fin r) (hi : k ≤ (i : ℕ)) : homogeneousScalarGlobalSections 𝒮 𝒨 1 n
      ⟨fam i, hfam i⟩ (u - degreeNToGlobalSections 𝒮 𝒨 n p) = 0 := by
    rw [homogeneousScalarGlobalSections_sub, degreeNToGlobalSections_homogeneousScalar,
      sub_eq_zero]
    rcases Nat.lt_or_ge (i : ℕ) (k + 1) with hik | hik
    · obtain rfl : i = ⟨k, hk⟩ := Fin.ext (show (i : ℕ) = k by lia)
      exact hq.trans (congrArg _ (Subtype.ext hgp.symm))
    · rw [hu i hik]
      exact ((congrArg (degreeNToGlobalSections 𝒮 𝒨 (((1 : ℕ) : ℤ) + n))
        (Subtype.ext (hpP i hik))).trans (map_zero _)).symm
  obtain ⟨m, hm⟩ := hsurj _ hv
  exact ⟨m + p, by rw [map_add, ← hm, sub_add_cancel]⟩

/-- If, for sections `u` that the `fam i` with `i ≥ k` kill, `u` comes from `M` whenever `g u` does,
then `u` comes from `M` whenever some `gʲ u` does. -/
private theorem exists_eq_of_powDegOne_smul_eq {r : ℕ} (fam : Fin r → S)
    (hfam : ∀ i, fam i ∈ 𝒮 1)
    (hspan : Ideal.span (Set.range fam) = (HomogeneousIdeal.irrelevant 𝒮).toIdeal)
    {k : ℕ} {g : S} (hg : g ∈ 𝒮 1) {N : ℤ}
    (hstep : ∀ n : ℤ, N ≤ n → ∀ u : shiftedSectionsComponent 𝒮 𝒨 n,
      (∀ i : Fin r, k ≤ (i : ℕ) →
        homogeneousScalarGlobalSections 𝒮 𝒨 1 n ⟨fam i, hfam i⟩ u = 0) →
      ∀ q : 𝒨 (((1 : ℕ) : ℤ) + n), homogeneousScalarGlobalSections 𝒮 𝒨 1 n ⟨g, hg⟩ u =
          degreeNToGlobalSections 𝒮 𝒨 (((1 : ℕ) : ℤ) + n) q →
        ∃ m : 𝒨 n, u = degreeNToGlobalSections 𝒮 𝒨 n m)
    (j : ℕ) (n : ℤ) (hn : N ≤ n) (u : shiftedSectionsComponent 𝒮 𝒨 n)
    (hu : ∀ i : Fin r, k ≤ (i : ℕ) →
      homogeneousScalarGlobalSections 𝒮 𝒨 1 n ⟨fam i, hfam i⟩ u = 0)
    (q : 𝒨 ((j : ℤ) + n))
    (hq : homogeneousScalarGlobalSections 𝒮 𝒨 j n (powDegOne 𝒮 hg j) u =
      degreeNToGlobalSections 𝒮 𝒨 ((j : ℤ) + n) q) :
    ∃ m : 𝒨 n, u = degreeNToGlobalSections 𝒮 𝒨 n m := by
  induction j with
  | zero =>
    refine ⟨ofDegreeEqMem 𝒨 (by push_cast; ring) q,
      eq_of_forall_coe_frac_eq 𝒮 𝒨 fam hfam hspan n u _ fun i ↦ ?_⟩
    obtain ⟨a, w, hw, hfr⟩ := exists_mk_coe_frac 𝒮 𝒨 (hfam i) n u
    have h1 := coe_frac_homogeneousScalarGlobalSections 𝒮 𝒨 (hfam i) n 0
      (powDegOne 𝒮 hg 0) u hw hfr
    rw [hq, coe_frac_degreeNToGlobalSections] at h1
    rw [show (powDegOne 𝒮 hg 0 : S) • w = w by simp [powDegOne]] at h1
    rw [hfr, coe_frac_degreeNToGlobalSections]
    exact h1.symm
  | succ j ih =>
    have hq' : homogeneousScalarGlobalSections 𝒮 𝒨 1 ((j : ℤ) + n) ⟨g, hg⟩
        (homogeneousScalarGlobalSections 𝒮 𝒨 j n (powDegOne 𝒮 hg j) u) =
        degreeNToGlobalSections 𝒮 𝒨 (((1 : ℕ) : ℤ) + ((j : ℤ) + n))
          (ofDegreeEqMem 𝒨 (by push_cast; ring) q) := by
      refine eq_of_forall_coe_frac_eq 𝒮 𝒨 fam hfam hspan _ _ _ fun i ↦ ?_
      rw [← coe_frac_smul_smul 𝒮 𝒨 (hfam i) n (powDegOne 𝒮 hg j) ⟨g, hg⟩
        (powDegOne 𝒮 hg (j + 1)) (pow_succ' g j) u, hq, coe_frac_degreeNToGlobalSections,
        coe_frac_degreeNToGlobalSections]
      rfl
    obtain ⟨m, hm⟩ := hstep ((j : ℤ) + n) (by lia) _
      (fun i hi ↦ homogeneousScalarGlobalSections_smul_eq_zero 𝒮 𝒨 fam hfam hspan n u
        (hfam i) (hu i hi) j (powDegOne 𝒮 hg j)) _ hq'
    exact ih m hm

/-- There is an `n₀` such that, for `n ≥ n₀`, every section of `M(n)~` that the `fam i` with `i ≥ k`
kill comes from an element of `M` of degree `n`. -/
theorem exists_forall_surjective_of_tailAnnihilated [IsNoetherianRing S] [Module.Finite S M]
    (hgen : Algebra.adjoin (𝒮 0) (𝒮 1 : Set S) = ⊤)
    {r : ℕ} (fam : Fin r → S) (hfam : ∀ i, fam i ∈ 𝒮 1)
    (hspan : Ideal.span (Set.range fam) = (HomogeneousIdeal.irrelevant 𝒮).toIdeal) (k : ℕ) :
    ∃ n₀ : ℤ, ∀ n : ℤ, n₀ ≤ n → ∀ s : shiftedSectionsComponent 𝒮 𝒨 n,
      (∀ i : Fin r, k ≤ (i : ℕ) →
        homogeneousScalarGlobalSections 𝒮 𝒨 1 n ⟨fam i, hfam i⟩ s = 0) →
      ∃ m : 𝒨 n, s = degreeNToGlobalSections 𝒮 𝒨 n m := by
  induction k with
  | zero =>
      refine ⟨0, fun n _ s hs ↦ ⟨0, ?_⟩⟩
      rw [map_zero]
      exact eq_zero_of_forall_coe_frac_eq_zero 𝒮 𝒨 fam hfam hspan n s fun i ↦
        coe_frac_eq_zero_of_smul_self_eq_zero 𝒮 𝒨 (hfam i) n s (hs i (Nat.zero_le _))
  | succ k ih =>
      obtain ⟨n₁, hn₁⟩ := ih
      by_cases hk : k < r
      swap
      · refine ⟨n₁, fun n hn s hs ↦ hn₁ n hn s fun i hi ↦ ?_⟩
        have := i.2
        lia
      have hN := isHomogeneousSubmodule_map_lsmul 𝒮 𝒨 (hfam ⟨k, hk⟩)
        (isHomogeneousSubmodule_tailAnnihilator 𝒮 𝒨 fam hfam (k + 1))
      obtain ⟨d₂, hd₂⟩ := exists_forall_mem_of_forall_pow_smul_mem 𝒮 𝒨 hgen fam hspan hN
      refine ⟨max n₁ d₂, fun n hn s hs ↦ ?_⟩
      obtain ⟨c, q, hq⟩ := exists_powDegOne_smul_eq 𝒮 𝒨 fam hfam hspan (hfam ⟨k, hk⟩) n s
      exact exists_eq_of_powDegOne_smul_eq 𝒮 𝒨 fam hfam hspan (hfam ⟨k, hk⟩)
        (fun n' hn' ↦ exists_eq_of_smul_eq 𝒮 𝒨 fam hfam hk n'
          (hn₁ n' ((le_max_left n₁ d₂).trans hn'))
          (hd₂ _ (by have := (le_max_right n₁ d₂).trans hn'; lia))) c n hn s hs q hq

/-- Let `S` be a graded ring, generated over the Noetherian ring `S₀` by finitely many elements of
degree one, and `M` a finite graded module.  Then `Mₙ ⟶ Γ(Proj S, M(n)~)` is an isomorphism for all
large `n`. -/
@[stacks 0AG7 "large degrees"]
theorem exists_bijective_degreeNToGlobalSections_of_finite [IsNoetherianRing ↥(𝒮 0)]
    [Module.Finite S M] {r : ℕ} (fam : Fin r → S) (hfam : ∀ i, fam i ∈ 𝒮 1)
    (hgen : Algebra.adjoin ↥(𝒮 0) (Set.range fam) = ⊤) :
    ∃ n₀ : ℤ, ∀ n : ℤ, n₀ ≤ n → Function.Bijective (degreeNToGlobalSections 𝒮 𝒨 n) := by
  classical
  have hft : Algebra.FiniteType ↥(𝒮 0) S := ⟨⟨Finset.image fam Finset.univ, by
    rw [Finset.coe_image, Finset.coe_univ, Set.image_univ]
    exact hgen⟩⟩
  have hnoeth : IsNoetherianRing S := Algebra.FiniteType.isNoetherianRing ↥(𝒮 0) S
  have hsub : Set.range fam ⊆ (𝒮 1 : Set S) := by
    rintro x ⟨i, rfl⟩
    exact hfam i
  have hgen1 : Algebra.adjoin ↥(𝒮 0) ((𝒮 1 : Set S)) = ⊤ :=
    le_antisymm le_top (by rw [← hgen]; exact Algebra.adjoin_mono hsub)
  have hspan : Ideal.span (Set.range fam) = (HomogeneousIdeal.irrelevant 𝒮).toIdeal :=
    (generates_algebra_iff_generates_irrelevant 𝒮 fam (fun _ ↦ 1)
      (fun _ ↦ Nat.one_pos) hfam).mp hgen
  obtain ⟨n₂, hn₂⟩ :=
    exists_forall_injective_degreeNToGlobalSections 𝒮 𝒨 hgen1 fam hfam hspan
  obtain ⟨n₃, hn₃⟩ :=
    exists_forall_surjective_of_tailAnnihilated 𝒮 𝒨 hgen1 fam hfam hspan r
  refine ⟨max n₂ n₃, fun n hn ↦ ⟨hn₂ n (le_trans (le_max_left n₂ n₃) hn), fun s ↦ ?_⟩⟩
  obtain ⟨m, hm⟩ := hn₃ n (le_trans (le_max_right n₂ n₃) hn) s fun i hi ↦ by
    have := i.2
    lia
  exact ⟨m, hm.symm⟩

end DCAG.AlgebraicGeometry.ProjLargeDegreeSections
