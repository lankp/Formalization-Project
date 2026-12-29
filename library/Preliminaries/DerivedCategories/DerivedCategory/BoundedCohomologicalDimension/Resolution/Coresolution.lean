/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Homology/DerivedCategory/BoundedCohomologicalDimension/Resolution/Coresolution.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.DerivedCategories.DerivedCategory.BoundedCohomologicalDimension.Resolution.ElementaryReplacementComplex

@[expose] public section

set_option backward.isDefEq.respectTransparency false

/-!
# Resolutions by objects of bounded cohomological dimension: coresolutions

The elementary replacement theorems, and right coresolutions of objects by objects of
`d`-value `0`.

## References

* [Stacks: Tag 07K6](https://stacks.math.columbia.edu/tag/07K6)
-/

open CategoryTheory CategoryTheory.Limits ZeroObject

namespace DCAG.BoundedCohomologicalDimension

variable {A : Type*} [Category A] [Abelian A]

open ElemReplConstruction in
/-- The elementary replacement of `K` at degree `n` along a mono `ι : K.X n ⟶ M`: the
complex `Kp K n M ι`, the chain map `fmap K n M ι`, and the cokernel short exact sequence
`0 → K^n → M ⊞ K^{n+1} → K'.X (n+1) → 0`. -/
noncomputable def elemReplBuild (d : A → ℕ∞) (K : CochainComplex A ℤ) (n : ℤ) (M : A)
    (ι : K.X n ⟶ M) (hιmono : Mono ι) : ElemReplBuild d K n M ι
    where
  K' := Kp K n M ι
  f := fmap K n M ι
  g := cokernel.π (biprod.lift ι (K.d n (n + 1))) ≫ eqToHom (XX_n1 K n M _).symm
  hg := by rw [← Category.assoc, cokernel.condition, zero_comp]
  hK'n := by simp [Kp, XX]
  hoff := by
    intro m hm1 hm2
    congr 1
    simp only [Kp, XX]
    exact XX_off K n M _ m hm1 hm2
  hses := by
    have hmono : Mono (biprod.lift ι (K.d n (n + 1))) :=
      mono_of_mono_fac (biprod.lift_fst ι (K.d n (n + 1)))
    have hse :
      (ShortComplex.mk (biprod.lift ι (K.d n (n + 1))) (cokernel.π (biprod.lift ι (K.d n (n + 1))))
          (cokernel.condition _)).ShortExact :=
      { exact := ShortComplex.exact_cokernel _, mono_f := hmono, epi_g := coequalizer.π_epi }
    let e :
      (ShortComplex.mk (biprod.lift ι (K.d n (n + 1))) (cokernel.π (biprod.lift ι (K.d n (n + 1))))
          (cokernel.condition _)) ≅
        (ShortComplex.mk (biprod.lift ι (K.d n (n + 1)))
          (cokernel.π (biprod.lift ι (K.d n (n + 1))) ≫ eqToHom (XX_n1 K n M _).symm)
          (by rw [← Category.assoc, cokernel.condition, zero_comp])) :=
      ShortComplex.isoMk (Iso.refl _) (Iso.refl _)
        (eqToIso (XX_n1 K n M (cokernel (biprod.lift ι (K.d n (n + 1))))).symm) (by simp)
        (by simp [eqToIso])
    exact (ShortComplex.shortExact_iff_of_iso e).mp hse

/-- The comparison map of the elementary replacement `elemReplBuild` is a
quasi-isomorphism. -/
theorem elemReplBuild_quasiIso (d : A → ℕ∞) (K : CochainComplex A ℤ) (n : ℤ) (M : A)
    (ι : K.X n ⟶ M) (hιmono : Mono ι) : QuasiIso (elemReplBuild d K n M ι hιmono).f := by
  change QuasiIso (ElemReplConstruction.fmap K n M ι)
  have := hιmono
  have hcomp : ElemReplConstruction.fmap K n M ι ≫ ElemReplConstruction.pmap K n M ι = 0 := by
    ext i
    simp only [HomologicalComplex.comp_f, HomologicalComplex.zero_f]
    exact ElemReplConstruction.ffpff_zero K n M ι i
  set S : ShortComplex (CochainComplex A ℤ) :=
    ShortComplex.mk (ElemReplConstruction.fmap K n M ι) (ElemReplConstruction.pmap K n M ι)
      hcomp with
    hS_def
  have hS : S.ShortExact := by
    apply HomologicalComplex.shortExact_of_degreewise_shortExact
    intro i
    have heq :
      (S.map (HomologicalComplex.eval A (ComplexShape.up ℤ) i)) =
        ShortComplex.mk (ElemReplConstruction.ff K n M ι i) (ElemReplConstruction.pff K n M ι i)
          (ElemReplConstruction.ffpff_zero K n M ι i) :=
      rfl
    rw [heq]
    by_cases hn : i = n
    · subst i; exact ElemReplConstruction.degSE_n K n M ι
    by_cases hn1 : i = n + 1
    · subst hn1; exact ElemReplConstruction.degSE_n1 K n M ι
    · exact ElemReplConstruction.degSE_off K n M ι i hn hn1
  have hQ : ∀ i, IsZero (S.X₃.homology i) := ElemReplConstruction.Q_acyclic K n M ι
  rw [quasiIso_iff]
  intro i
  rw [quasiIsoAt_iff_isIso_homologyMap]
  have hfeq :
    HomologicalComplex.homologyMap (ElemReplConstruction.fmap K n M ι) i =
      HomologicalComplex.homologyMap S.f i :=
    rfl
  rw [hfeq]
  have hmono : Mono (HomologicalComplex.homologyMap S.f i) := by
    have hex :=
      hS.homology_exact₁ (i - 1) i
        (by
          rw [ComplexShape.up_Rel]; omega)
    refine hex.mono_g ?_
    exact (hQ (i - 1)).eq_of_src _ _
  have hepi : Epi (HomologicalComplex.homologyMap S.f i) := by
    have hex := hS.homology_exact₂ i
    refine hex.epi_f ?_
    exact (hQ i).eq_of_tgt _ _
  exact isIso_of_mono_of_epi _

/-- The `d`-bound on the new degree `n + 1` of an elementary replacement along an embedding into
`M` with `d M = 0`. -/
private theorem elem_repl_le (d : A → ℕ∞) (hd : BoundedCohomologicalDimension d)
    {K : CochainComplex A ℤ} {n : ℤ} {M Z : A} {ι : K.X n ⟶ M} {g : (M ⊞ K.X (n + 1)) ⟶ Z}
    {hg : biprod.lift ι (K.d n (n + 1)) ≫ g = 0} (hM : d M = 0)
    (hses : (ShortComplex.mk (biprod.lift ι (K.d n (n + 1))) g hg).ShortExact) :
    d Z ≤ max (d (K.X n) - 1) (d (K.X (n + 1))) := by
  refine le_trans (hd.shortExact_le _ hses) ?_
  have hbip : d (M ⊞ K.X (n + 1)) ≤ max (d M) (d (K.X (n + 1))) := hd.biprod_le _ _
  rw [hM, zero_max] at hbip
  exact max_le_max le_rfl hbip

/-- **Strengthened elementary replacement.** As `elementary_replacement`, and moreover for
`m ∉ {n, n + 1}` one has `K'.X m = K.X m`, with `f.f m` the corresponding `eqToHom`. -/
theorem elementary_replacement' (d : A → ℕ∞) (hd : BoundedCohomologicalDimension d)
    (K : CochainComplex A ℤ) (n : ℤ) :
    ∃ (K' : CochainComplex A ℤ) (f : K ⟶ K'),
      QuasiIso f ∧
        d (K'.X n) = 0 ∧
        d (K'.X (n + 1)) ≤ max (d (K.X n) - 1) (d (K.X (n + 1))) ∧
        (∀ m : ℤ, m ≠ n → m ≠ n + 1 → d (K'.X m) = d (K.X m)) ∧
        (∀ m : ℤ, m ≠ n → m ≠ n + 1 → ∃ h : K'.X m = K.X m, f.f m = eqToHom h.symm) := by
  obtain ⟨M, ι, hιmono, hM⟩ := hd.embed (K.X n)
  refine
    ⟨ElemReplConstruction.Kp K n M ι, ElemReplConstruction.fmap K n M ι,
      elemReplBuild_quasiIso d K n M ι hιmono, ?_, ?_, ?_, ?_⟩
  · change d (ElemReplConstruction.XX K n M _ n) = 0
    rw [ElemReplConstruction.XX_n, hM]
  · exact elem_repl_le d hd hM (elemReplBuild d K n M ι hιmono).hses
  · intro m hm1 hm2
    change d (ElemReplConstruction.XX K n M _ m) = d (K.X m)
    rw [ElemReplConstruction.XX_off K n M _ m hm1 hm2]
  · intro m hm1 hm2
    have hobj : (ElemReplConstruction.Kp K n M ι).X m = K.X m :=
      ElemReplConstruction.XX_off K n M _ m hm1 hm2
    refine ⟨hobj, ?_⟩
    change ElemReplConstruction.ff K n M ι m = eqToHom hobj.symm
    unfold ElemReplConstruction.ff
    rw [dite_eq_right hm1, dite_eq_right hm2]

/-- Under the growth hypothesis `TendsToNegInfty d K`, for each `m` the set of degrees
`q ≤ m` with `d (K.X q)` finite and `m ≤ q + d (K.X q)` is finite. -/
theorem ce_fiber_finite (d : A → ℕ∞) (K : CochainComplex A ℤ) (hK : TendsToNegInfty d K) (m : ℤ) :
    {q : ℤ | q ≤ m ∧ ∃ k : ℕ, d (K.X q) = (k : ℕ∞) ∧ m ≤ q + (k : ℤ)}.Finite := by
  obtain ⟨n₀, h⟩ := hK (m - 1)
  refine (Set.finite_Icc (n₀ + 1) m).subset fun q hq => ?_
  simp only [Set.mem_ofPred_eq] at hq
  obtain ⟨hqm, k, hdk, hmk⟩ := hq
  simp only [Set.mem_Icc]
  refine ⟨?_, hqm⟩
  by_contra hcon
  push Not at hcon
  obtain ⟨k', hdk', hk'⟩ := h q (by omega)
  rw [hdk] at hdk'
  have : k = k' := by exact_mod_cast hdk'
  omega

end DCAG.BoundedCohomologicalDimension
