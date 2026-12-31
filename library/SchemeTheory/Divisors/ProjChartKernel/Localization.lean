/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/ProjChartKernel/Localization.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import SchemeTheory.CohomologyOfSchemes.ProjSaturation.Basic
public import SchemeTheory.Divisors.ProjSaturation.IdealOfClosedSubscheme
public import SchemeTheory.MorphismsOfSchemes.VeryAmpleAffineBase.ChartBasicOpen

/-!
# The ideal of a closed subscheme of `Proj` on a chart

Let `S = ⨁_{n ≥ 0} 𝒮 n` be a graded ring, let `f ∈ 𝒮 d` for some `d > 0`, and let `i : Z ⟶ Proj 𝒮`
be a closed immersion. The standard open `D₊(f)` is affine with ring of sections the fractions `b /
f ^ n` with `b` homogeneous of degree `n · d`. If `Proj 𝒮` is quasi-compact, the kernel of `Γ(Proj
𝒮, D₊(f)) ⟶ Γ(Z, i⁻¹ D₊(f))` consists of the fractions `c / f ^ m` with `c` in the homogeneous ideal
of `Z`.

## Main results

* `AlgebraicGeometry.ProjectiveSpectrum.Proj.chartFraction_eq_of_cross`: two fractions over a
  standard open are equal when the cross-multiplied numerators agree
* `AlgebraicGeometry.ProjectiveSpectrum.Proj.chartFraction_mul`: the chart function of a product of
  homogeneous elements is the product of their chart functions
* `chartFraction_pow`: the chart function of a power of a homogeneous element of degree `d` is the
  corresponding power of its chart function
* `AlgebraicGeometry.ProjectiveSpectrum.Proj.exists_chartFraction_eq`: every section of the
  structure sheaf over `D₊(f)` is a fraction `b / f ^ n`
* `AlgebraicGeometry.ProjectiveSpectrum.Proj.chartFraction_restrict`: the restriction of `b / f ^ n`
  from `D₊(f)` to `D₊(f g)` is `b g ^ n / (f g) ^ n`
* `AlgebraicGeometry.ProjectiveSpectrum.Proj.exists_pow_mul_chartFraction_mem_ker`
* `AlgebraicGeometry.ProjectiveSpectrum.Proj.exists_finite_degreeOne_cover`: finitely many
  degree-one standard opens cover `Proj 𝒮` over a Noetherian graded ring generated in degree one:
  finitely many degree-one elements already span the irrelevant ideal
* `AlgebraicGeometry.ProjectiveSpectrum.Proj.exists_pow_mul_mem_idealOfClosedSubscheme`
* `AlgebraicGeometry.ProjectiveSpectrum.Proj.exists_mem_idealOfClosedSubscheme_chartFraction_eq`:
  every element of `Ker(i.app D₊(f))` is the chart function of a homogeneous element of the ideal of
  `Z`
* `AlgebraicGeometry.ProjectiveSpectrum.Proj.mem_ker_app_basicOpen_iff`

## References

* [Stacks Project, Tag 0801](https://stacks.math.columbia.edu/tag/0801)
* [Stacks Project, Tag 0BXK](https://stacks.math.columbia.edu/tag/0BXK)
* [Stacks Project, Tag 01M4](https://stacks.math.columbia.edu/tag/01M4)
-/

@[expose] public noncomputable section

open CategoryTheory TopologicalSpace Opposite

namespace AlgebraicGeometry.ProjectiveSpectrum.Proj

open AlgebraicGeometry

universe u w

variable {S : Type u} [CommRing S] {σ : Type w} [SetLike σ S] [AddSubgroupClass σ S]
  (𝒮 : ℕ → σ) [GradedRing 𝒮]

variable {f h : S} {d : ℕ}

/-- Two fractions over a standard open are equal when the cross-multiplied numerators agree. -/
theorem chartFraction_eq_of_cross (hf : f ∈ 𝒮 d) (a b : ℕ) (u : 𝒮 (a • d)) (v : 𝒮 (b • d))
    (huv : (u : S) * f ^ b = (v : S) * f ^ a) :
    chartFraction 𝒮 hf a u = chartFraction 𝒮 hf b v := by
  refine congrArg (Proj.awayToSection 𝒮 f).hom
    (HomogeneousLocalization.val_injective (Submonoid.powers f) ?_)
  rw [HomogeneousLocalization.Away.val_mk, HomogeneousLocalization.Away.val_mk]
  refine Localization.mk_eq_mk_iff.mpr (Localization.r_of_eq ?_)
  change f ^ b * (u : S) = f ^ a * (v : S)
  rw [mul_comm (f ^ b), mul_comm (f ^ a)]
  exact huv

/-- The chart function of a product of homogeneous elements is the product of their chart
functions. -/
theorem chartFraction_mul (hf : f ∈ 𝒮 d) (a b : ℕ) (u : 𝒮 (a • d)) (v : 𝒮 (b • d))
    (w : 𝒮 ((a + b) • d)) (hw : (w : S) = (u : S) * (v : S)) :
    chartFraction 𝒮 hf (a + b) w = chartFraction 𝒮 hf a u * chartFraction 𝒮 hf b v := by
  refine Eq.trans (congrArg (Proj.awayToSection 𝒮 f).hom
    (HomogeneousLocalization.val_injective (Submonoid.powers f) ?_)) (map_mul _ _ _)
  rw [HomogeneousLocalization.Away.val_mk, HomogeneousLocalization.val_mul,
    HomogeneousLocalization.Away.val_mk, HomogeneousLocalization.Away.val_mk,
    Localization.mk_mul, hw]
  refine Localization.mk_eq_mk_iff.mpr (Localization.r_of_eq ?_)
  change f ^ a * f ^ b * ((u : S) * (v : S)) = f ^ (a + b) * ((u : S) * (v : S))
  rw [pow_add]

/-- The chart function of a power of a homogeneous element of degree `d` is the corresponding
power of its chart function. -/
theorem chartFraction_pow (hf : f ∈ 𝒮 d) (a k : ℕ) (u : 𝒮 (a • d)) (w : 𝒮 ((k * a) • d))
    (hw : (w : S) = (u : S) ^ k) :
    chartFraction 𝒮 hf (k * a) w = chartFraction 𝒮 hf a u ^ k := by
  refine Eq.trans (congrArg (Proj.awayToSection 𝒮 f).hom
    (HomogeneousLocalization.val_injective (Submonoid.powers f) ?_)) (map_pow _ _ _)
  rw [HomogeneousLocalization.Away.val_mk, HomogeneousLocalization.val_pow,
    HomogeneousLocalization.Away.val_mk, Localization.mk_pow, hw]
  refine Localization.mk_eq_mk_iff.mpr (Localization.r_of_eq ?_)
  change ((f ^ a) ^ k) * (u : S) ^ k = f ^ (k * a) * (u : S) ^ k
  rw [← pow_mul, Nat.mul_comm a k]

/-- Every section of the structure sheaf over `D₊(f)` is a fraction `b / f ^ n`. -/
theorem exists_chartFraction_eq (hf : f ∈ 𝒮 d) (hd : 0 < d)
    (s : Γ(Proj 𝒮, Proj.basicOpen 𝒮 f)) :
    ∃ (n : ℕ) (b : 𝒮 (n • d)), chartFraction 𝒮 hf n b = s := by
  obtain ⟨a, ha⟩ := (ConcreteCategory.bijective_of_isIso
    (_root_.AlgebraicGeometry.Proj.basicOpenIsoAway 𝒮 f hf hd).hom).2 s
  obtain ⟨n, b, hb, rfl⟩ := HomogeneousLocalization.Away.mk_surjective 𝒮 hf a
  exact ⟨n, ⟨b, hb⟩, ha⟩

/-- The canonical map `Away 𝒮 f ⟶ Away 𝒮 (f * g)` carries `b / f ^ n` to `b g ^ n / (f g) ^ n`,
expressed with the numerator given by an equation. -/
theorem awayMk_restrict (hf : f ∈ 𝒮 d) {g : S} {e : ℕ} (hg : g ∈ 𝒮 e)
    {x : S} (hx : x = f * g) (hxm : x ∈ 𝒮 (d + e)) (n : ℕ)
    (b : 𝒮 (n • d)) (c : 𝒮 (n • (d + e))) (hc : (c : S) = (b : S) * g ^ n) :
    HomogeneousLocalization.awayMap 𝒮 hg hx
        (HomogeneousLocalization.Away.mk 𝒮 hf n (b : S) b.2)
      = HomogeneousLocalization.Away.mk 𝒮 hxm n (c : S) c.2 := by
  rw [HomogeneousLocalization.awayMap_mk]
  refine HomogeneousLocalization.val_injective (Submonoid.powers x) ?_
  rw [HomogeneousLocalization.Away.val_mk, HomogeneousLocalization.Away.val_mk, hc]

/-- The restriction of `b / f ^ n` from `D₊(f)` to `D₊(f g)` is `b g ^ n / (f g) ^ n`. -/
theorem chartFraction_restrict (hf : f ∈ 𝒮 d) {g : S} {e : ℕ} (hg : g ∈ 𝒮 e)
    {x : S} (hx : x = f * g) (hxm : x ∈ 𝒮 (d + e)) (n : ℕ)
    (b : 𝒮 (n • d)) (c : 𝒮 (n • (d + e))) (hc : (c : S) = (b : S) * g ^ n) :
    (Proj 𝒮).presheaf.map
        (homOfLE (_root_.AlgebraicGeometry.Proj.basicOpen_mono 𝒮 f x ⟨g, hx⟩)).op
        (chartFraction 𝒮 hf n b)
      = chartFraction 𝒮 hxm n c := by
  have hsq := ConcreteCategory.congr_hom
    (_root_.AlgebraicGeometry.Proj.awayMap_awayToSection 𝒮 (g_deg := hg) (hx := hx))
    (HomogeneousLocalization.Away.mk 𝒮 hf n (b : S) b.2)
  rw [CommRingCat.comp_apply, CommRingCat.comp_apply] at hsq
  exact hsq.symm.trans (congrArg _ (awayMk_restrict 𝒮 hf hg hx hxm n b c hc))

/-- The product of homogeneous elements of degrees `a • d` and `b • d` has degree `(a + b) • d`. -/
private theorem mul_mem_graded_add_smul {x y : S} {a b : ℕ} (hx : x ∈ 𝒮 (a • d))
    (hy : y ∈ 𝒮 (b • d)) : x * y ∈ 𝒮 ((a + b) • d) := by
  rw [add_smul]
  exact SetLike.mul_mem_graded hx hy

/-- The kernel of a morphism on sections is stable under restriction. -/
private theorem map_mem_ker_app {X Z : Scheme.{u}} (i : Z ⟶ X) {U V : X.Opens} (hVU : V ≤ U)
    {s : Γ(X, U)} (hs : s ∈ RingHom.ker (i.app U).hom) :
    (X.presheaf.map (homOfLE hVU).op).hom s ∈ RingHom.ker (i.app V).hom := by
  have h := ConcreteCategory.congr_hom (i.naturality (homOfLE hVU).op) s
  rw [CommRingCat.comp_apply, CommRingCat.comp_apply] at h
  exact h.trans ((congrArg _ hs).trans (map_zero _))

/-- If `b / f ^ n` lies in the kernel of `i` over `D₊(f)`, then the restriction of `b / h ^ n` to
`D₊(h f)` lies in the kernel of `i`. -/
private theorem map_chartFraction_mem_ker (hf : f ∈ 𝒮 d) (hh : h ∈ 𝒮 d)
    {Z : Scheme.{u}} (i : Z ⟶ Proj 𝒮) (n : ℕ) (b : 𝒮 (n • d))
    (hb : chartFraction 𝒮 hf n b ∈ RingHom.ker (i.app (Proj.basicOpen 𝒮 f)).hom) :
    ((Proj 𝒮).presheaf.map (homOfLE (_root_.AlgebraicGeometry.Proj.basicOpen_mono 𝒮 h (h * f)
      ⟨f, rfl⟩)).op).hom (chartFraction 𝒮 hh n b) ∈
        RingHom.ker (i.app (Proj.basicOpen 𝒮 (h * f))).hom := by
  have hx : h * f ∈ 𝒮 (d + d) := SetLike.mul_mem_graded hh hf
  have hm (g : S) (hg : g ∈ 𝒮 d) : (b : S) * g ^ n ∈ 𝒮 (n • (d + d)) := by
    have hp := SetLike.mul_mem_graded b.2 (SetLike.pow_mem_graded (A := 𝒮) n hg)
    rwa [← smul_add] at hp
  have hU : f ^ (n + n) ∈ 𝒮 (n • (d + d)) := by
    have hp := SetLike.pow_mem_graded (A := 𝒮) (n + n) hf
    rwa [(add_smul n n d).trans (smul_add n d d).symm] at hp
  have hW := mul_mem_graded_add_smul 𝒮 (hm h hh) hU
  rw [chartFraction_restrict 𝒮 hh hf rfl hx n b ⟨(b : S) * f ^ n, hm f hf⟩ rfl,
    chartFraction_eq_of_cross 𝒮 hx n (n + n) ⟨(b : S) * f ^ n, hm f hf⟩ ⟨_, hW⟩ (by ring),
    chartFraction_mul 𝒮 hx n n ⟨(b : S) * h ^ n, hm h hh⟩ ⟨f ^ (n + n), hU⟩ ⟨_, hW⟩ rfl,
    ← chartFraction_restrict 𝒮 hf hh (mul_comm h f) hx n b ⟨_, hm h hh⟩ rfl]
  exact Ideal.mul_mem_right _ _ (map_mem_ker_app i _ hb)

/-- A section over `D₊(h)` whose restriction to `D₊(h f)` lies in the kernel of a closed immersion
`i` lies in it after multiplication by a power of `f ^ d / h ^ d`. -/
private theorem exists_pow_mul_mem_ker (hd : 0 < d) (hf : f ∈ 𝒮 d) (hh : h ∈ 𝒮 d)
    {Z : Scheme.{u}} (i : Z ⟶ Proj 𝒮) [IsClosedImmersion i] (s : Γ(Proj 𝒮, Proj.basicOpen 𝒮 h))
    (hs : ((Proj 𝒮).presheaf.map (homOfLE (_root_.AlgebraicGeometry.Proj.basicOpen_mono 𝒮 h (h * f)
      ⟨f, rfl⟩)).op).hom s ∈ RingHom.ker (i.app (Proj.basicOpen 𝒮 (h * f))).hom) :
    ∃ k : ℕ, chartFraction 𝒮 hh d ⟨f ^ d, SetLike.pow_mem_graded (A := 𝒮) d hf⟩ ^ k * s ∈
      RingHom.ker (i.app (Proj.basicOpen 𝒮 h)).hom := by
  have hle := _root_.AlgebraicGeometry.Proj.basicOpen_mono 𝒮 h (h * f) ⟨f, rfl⟩
  let q := chartFraction 𝒮 hh d ⟨f ^ d, SetLike.pow_mem_graded (A := 𝒮) d hf⟩
  have hq : (Proj 𝒮).basicOpen q = Proj.basicOpen 𝒮 (h * f) := by
    refine (DCAG.ProjChartBasicOpen.basicOpen_awayToSection_mk 𝒮 hh hd d (f ^ d) _).trans ?_
    rw [_root_.AlgebraicGeometry.Proj.basicOpen_pow 𝒮 f d hd,
      _root_.AlgebraicGeometry.Proj.basicOpen_mul]
  have hZ : Z.basicOpen ((i.app _).hom q) ≤ i ⁻¹ᵁ Proj.basicOpen 𝒮 (h * f) := by
    rw [← hq]
    exact (Scheme.preimage_basicOpen i q).ge
  have h₀ := ConcreteCategory.congr_hom (i.naturality (homOfLE hle).op) s
  rw [CommRingCat.comp_apply, CommRingCat.comp_apply] at h₀
  obtain ⟨k, hk⟩ := exists_pow_mul_eq_zero_of_res_basicOpen_eq_zero_of_isCompact Z
    (U := i ⁻¹ᵁ Proj.basicOpen 𝒮 h) (i.isClosedEmbedding.isCompact_preimage
      (Proj.isAffineOpen_basicOpen 𝒮 h hh hd).isCompact) ((i.app _).hom s) ((i.app _).hom q) (by
        rw [← TopCat.Presheaf.restrict_restrict hZ (i.preimage_mono hle)]
        exact (congrArg _ (h₀.symm.trans hs)).trans (map_zero _))
  exact ⟨k, by rwa [RingHom.mem_ker, map_mul, map_pow]⟩

/-- If the chart function `b / f ^ n` of a homogeneous element lies in the kernel of `i` over
`D₊(f)`, then for every other degree-one element `h` there is an exponent `N` such that the chart
function `f ^ N b / h ^ (N + n)` lies in the kernel of `i` over `D₊(h)`. -/
theorem exists_pow_mul_chartFraction_mem_ker (hd : 0 < d) (hf : f ∈ 𝒮 d) (hh : h ∈ 𝒮 d)
    {Z : Scheme.{u}} (i : Z ⟶ Proj 𝒮) [IsClosedImmersion i] (n : ℕ) (b : 𝒮 (n • d))
    (hb : chartFraction 𝒮 hf n b ∈ RingHom.ker (i.app (Proj.basicOpen 𝒮 f)).hom) :
    ∃ N : ℕ, ∀ c : 𝒮 ((N + n) • d), (c : S) = f ^ N * (b : S) →
      chartFraction 𝒮 hh (N + n) c ∈ RingHom.ker (i.app (Proj.basicOpen 𝒮 h)).hom := by
  obtain ⟨k, hk⟩ := exists_pow_mul_mem_ker 𝒮 hd hf hh i _
    (map_chartFraction_mem_ker 𝒮 hf hh i n b hb)
  refine ⟨k * d, fun c hc => ?_⟩
  rwa [← chartFraction_pow 𝒮 hh d k _ ⟨f ^ (k * d), SetLike.pow_mem_graded (A := 𝒮) (k * d) hf⟩
      ((congrArg (f ^ ·) (Nat.mul_comm k d)).trans (pow_mul f d k)),
    ← chartFraction_mul 𝒮 hh (k * d) n _ b c hc] at hk

/-- Finitely many degree-one standard opens cover `Proj 𝒮` over a Noetherian graded ring generated
in degree one: finitely many degree-one elements already span the irrelevant ideal. -/
theorem exists_finite_degreeOne_cover [IsNoetherianRing S]
    (hgen : Algebra.adjoin (𝒮 0) ((𝒮 1 : Set S)) = ⊤) :
    ∃ t : Finset S, (∀ g ∈ t, g ∈ 𝒮 1) ∧
      ⨆ j : {x : S // x ∈ t}, Proj.basicOpen 𝒮 (j : S) = ⊤ := by
  obtain ⟨t, ht1, htspan⟩ := exists_finset_degreeOne_span_irrelevant 𝒮 hgen
  have hfam : ∀ j : {x : S // x ∈ t}, (j : S) ∈ 𝒮 1 := fun j => ht1 _ j.2
  have hrange : Set.range (fun j : {x : S // x ∈ t} => (j : S)) = (t : Set S) := by
    ext z
    exact ⟨fun ⟨j, hj⟩ => hj ▸ j.2, fun hz => ⟨⟨z, hz⟩, rfl⟩⟩
  have hadj : Algebra.adjoin (𝒮 0)
      (Set.range (fun j : {x : S // x ∈ t} => (j : S))) = ⊤ :=
    (generates_algebra_iff_generates_irrelevant 𝒮 (fun j : {x : S // x ∈ t} => (j : S))
      (fun _ => 1) (fun _ => Nat.one_pos) hfam).mpr (by rwa [hrange])
  exact ⟨t, ht1, _root_.AlgebraicGeometry.Proj.iSup_basicOpen_eq_top' 𝒮
    (fun j : {x : S // x ∈ t} => (j : S)) (fun j => ⟨1, hfam j⟩) hadj⟩

/-- Let `Proj 𝒮` be covered by the standard opens of a finite family of elements of degree `d`, one
degree with `f`. If the fraction `b / f ^ n` lies in the kernel of `i` over `D₊(f)`, then `f ^ N b`
lies in the ideal of `Z` for some `N`. -/
theorem exists_pow_mul_mem_idealOfClosedSubscheme (hd : 0 < d)
    {ι : Type*} [Finite ι] (fam : ι → S) (hfam : ∀ j, fam j ∈ 𝒮 d)
    (hcov : ⨆ j, Proj.basicOpen 𝒮 (fam j) = ⊤)
    (hf : f ∈ 𝒮 d)
    {Z : Scheme.{u}} (i : Z ⟶ Proj 𝒮) [IsClosedImmersion i] (n : ℕ) (b : 𝒮 (n • d))
    (hb : chartFraction 𝒮 hf n b ∈ RingHom.ker (i.app (Proj.basicOpen 𝒮 f)).hom) :
    ∃ N : ℕ, f ^ N * (b : S) ∈ idealOfClosedSubscheme 𝒮 i := by
  classical
  cases nonempty_fintype ι
  choose NN hNN using fun j : ι =>
    exists_pow_mul_chartFraction_mem_ker 𝒮 hd hf (hfam j) i n b hb
  have hmem := mul_mem_graded_add_smul 𝒮
    (SetLike.pow_mem_graded (A := 𝒮) (Finset.univ.sup NN) hf) b.2
  refine ⟨Finset.univ.sup NN, mem_idealOfClosedSubscheme_of_forall_chartFraction_mem_ker 𝒮 hd
    fam hfam hcov i ⟨f ^ Finset.univ.sup NN * (b : S), hmem⟩ fun j => ?_⟩
  obtain ⟨M, hM⟩ := Nat.exists_eq_add_of_le
    (Finset.le_sup (f := NN) (Finset.mem_univ j))
  have hum : f ^ M ∈ 𝒮 (M • d) := SetLike.pow_mem_graded (A := 𝒮) M hf
  have hvm := mul_mem_graded_add_smul 𝒮 (SetLike.pow_mem_graded (A := 𝒮) (NN j) hf) b.2
  have hwm := mul_mem_graded_add_smul 𝒮 hum hvm
  have hcross : f ^ Finset.univ.sup NN * (b : S) * fam j ^ (M + (NN j + n))
      = f ^ M * (f ^ NN j * (b : S)) * fam j ^ (Finset.univ.sup NN + n) := by
    rw [hM]
    ring
  rw [chartFraction_eq_of_cross 𝒮 (hfam j) (Finset.univ.sup NN + n) (M + (NN j + n))
      ⟨f ^ Finset.univ.sup NN * (b : S), hmem⟩ ⟨_, hwm⟩ hcross,
    chartFraction_mul 𝒮 (hfam j) M (NN j + n) ⟨f ^ M, hum⟩ ⟨_, hvm⟩ ⟨_, hwm⟩ rfl]
  exact Ideal.mul_mem_left _ _ (hNN j ⟨_, hvm⟩ rfl)

/-- Every element of `Ker(i.app D₊(f))` is the chart function of a homogeneous element of the ideal
of `Z`. -/
theorem exists_mem_idealOfClosedSubscheme_chartFraction_eq (hd : 0 < d)
    {ι : Type*} [Finite ι] (fam : ι → S) (hfam : ∀ j, fam j ∈ 𝒮 d)
    (hcov : ⨆ j, Proj.basicOpen 𝒮 (fam j) = ⊤)
    (hf : f ∈ 𝒮 d)
    {Z : Scheme.{u}} (i : Z ⟶ Proj 𝒮) [IsClosedImmersion i]
    (s : Γ(Proj 𝒮, Proj.basicOpen 𝒮 f))
    (hs : s ∈ RingHom.ker (i.app (Proj.basicOpen 𝒮 f)).hom) :
    ∃ (m : ℕ) (c : 𝒮 (m • d)), (c : S) ∈ idealOfClosedSubscheme 𝒮 i ∧
      chartFraction 𝒮 hf m c = s := by
  obtain ⟨n, b, rfl⟩ := exists_chartFraction_eq 𝒮 hf hd s
  obtain ⟨N, hN⟩ :=
    exists_pow_mul_mem_idealOfClosedSubscheme 𝒮 hd fam hfam hcov hf i n b hs
  have hmem := mul_mem_graded_add_smul 𝒮 (SetLike.pow_mem_graded (A := 𝒮) N hf) b.2
  exact ⟨N + n, ⟨f ^ N * (b : S), hmem⟩, hN,
    chartFraction_pow_mul_left 𝒮 hf N n b ⟨_, hmem⟩ rfl⟩

/-- A section of the structure sheaf over `D₊(f)` is carried to zero by a closed immersion `i : Z ⟶
Proj 𝒮` exactly when it is the chart function of a homogeneous element of `idealOfClosedSubscheme 𝒮
i`. -/
theorem mem_ker_app_basicOpen_iff (hd : 0 < d)
    {ι : Type*} [Finite ι] (fam : ι → S) (hfam : ∀ j, fam j ∈ 𝒮 d)
    (hcov : ⨆ j, Proj.basicOpen 𝒮 (fam j) = ⊤)
    (hf : f ∈ 𝒮 d)
    {Z : Scheme.{u}} (i : Z ⟶ Proj 𝒮) [IsClosedImmersion i]
    (s : Γ(Proj 𝒮, Proj.basicOpen 𝒮 f)) :
    s ∈ RingHom.ker (i.app (Proj.basicOpen 𝒮 f)).hom ↔
      ∃ (m : ℕ) (c : 𝒮 (m • d)), (c : S) ∈ idealOfClosedSubscheme 𝒮 i ∧
        chartFraction 𝒮 hf m c = s := by
  refine ⟨exists_mem_idealOfClosedSubscheme_chartFraction_eq 𝒮 hd fam hfam hcov hf i s, ?_⟩
  rintro ⟨m, c, hc, rfl⟩
  have := isInvertible_twistingSheaf_of_cover 𝒮 fam d hfam hcov m
  exact chartFraction_mem_ker_app_of_mem_idealOfClosedSubscheme 𝒮 hf hd i m c hc

end AlgebraicGeometry.ProjectiveSpectrum.Proj

end
