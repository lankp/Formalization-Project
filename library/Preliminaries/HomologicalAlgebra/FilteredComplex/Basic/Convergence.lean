/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Homology/SpectralSequence/FilteredComplex/Basic/Convergence.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.Data.Int.Interval
public import Preliminaries.HomologicalAlgebra.FilteredComplex.Basic.StablePage
import Preliminaries.Tags.EgaSgaAttribute

/-!
# Convergence of the spectral sequence of a filtered complex

Let `K` be a complex with a filtration `F` in an abelian category. The spectral sequence of
`(K, F)` is given by its terms `E_r^{p,q} = Z_r^{p,q}/(D_r^{p,q} ∩ Z_r^{p,q})` with
`Z_r^{p,q} = F^p ∩ d⁻¹(F^{p+r})` and `D_r^{p,q} = Z_{r-1}^{p+1,q-1} + d(Z_{r-1}^{p-r+1,q+r-2})`.

## Main results

* `CochainComplex.exists_cohomologicalSpectralSequence`: the spectral sequence exists, and
  `E_1^{p,q} = H^{p+q}(gr^p K)`.
* `CochainComplex.exists_iso_homology_page_of_mem_cycles`: the isomorphism of the homology of the
  page `r` with the page `r + 1` maps the class of a cycle to its class.
* `CochainComplex.isBounded_and_converges_of_isDegreewiseFinite`: the spectral sequence is bounded
  and converges if the filtration is finite in each degree.
* `CochainComplex.isBounded_and_converges_of_eventually_isZero_of_eventually_isIso`: the same if
  `H^n(F^p K) = 0` for large `p` and `H^n(F^p K) = H^n(K)` for small `p`.

## References

* [Stacks Project, Tag 012M](https://stacks.math.columbia.edu/tag/012M)
* [Stacks Project, Tag 012W](https://stacks.math.columbia.edu/tag/012W)
* [Stacks Project, Tag 0BK5](https://stacks.math.columbia.edu/tag/0BK5)
-/

@[expose] public section

universe v u

open CategoryTheory Limits Preadditive Opposite

namespace CochainComplex

/-- The subobjects `Z` and `D` are the cycles and boundaries of `FilteredComplexSpectralSequence`.
-/
private theorem eq_cycles_and_boundaries
    {A : Type u} [Category.{v} A] [Abelian A]
    (K : FilteredObject (CochainComplex A ℤ) ℤᵒᵖ)
    (F : ∀ (_p n : ℤ), Subobject (K.X.X n))
    (Z : ∀ (_r _p n : ℤ), Subobject (K.X.X n))
    (hZ : ∀ r p n : ℤ, Z r p n =
      F p n ⊓ (Subobject.pullback (K.X.d n (n + 1))).obj (F (p + r) (n + 1)))
    (D : ∀ (_r _p n : ℤ), Subobject (K.X.X n))
    (hD : ∀ r p n : ℤ, D r p n = Z (r - 1) (p + 1) n ⊔
      (Subobject.«exists» (K.X.d (n - 1) n)).obj (Z (r - 1) (p - r + 1) (n - 1))) :
    Z = FilteredComplexSpectralSequence.cycles K.X F ∧
      D = FilteredComplexSpectralSequence.boundaries K.X F := by
  obtain rfl : Z = FilteredComplexSpectralSequence.cycles K.X F := by
    funext r p n; exact hZ r p n
  exact ⟨rfl, by funext r p n; exact hD r p n⟩

section DegreewiseFinite

variable {A : Type u} [Category.{v} A] [Abelian A] (K : FilteredObject (CochainComplex A ℤ) ℤᵒᵖ)
  (hK : K.filtration.IsDegreewiseFinite) (F : ∀ (_p n : ℤ), Subobject (K.X.X n))
  (hF : ∀ p n : ℤ, F p n = Subobject.mk ((K.filtration.ι.app (op p)).f n))

include hK hF

/-- If the filtration of `K` is finite in each degree, then so is the filtration of `H^n(K)`. -/
private lemma exists_image_homologyMap_eq_top_and_eq_bot
    (FH : ∀ (n _p : ℤ), Subobject (K.X.homology n))
    (hFH : ∀ n p : ℤ, FH n p =
      imageSubobject (HomologicalComplex.homologyMap (K.filtration.ι.app (op p)) n)) (n : ℤ) :
    ∃ a b : ℤ, a ≤ b ∧ FH n a = ⊤ ∧ FH n b = ⊥ := by
  obtain ⟨a₁, ha₁⟩ := Filtered.exists_subobject_eq_top K F hF hK (n - 1)
  obtain ⟨a₂, ha₂⟩ := Filtered.exists_subobject_eq_top K F hF hK n
  obtain ⟨a₃, ha₃⟩ := Filtered.exists_subobject_eq_top K F hF hK (n + 1)
  obtain ⟨b₀, hb₀⟩ := Filtered.exists_subobject_eq_bot K F hF hK n
  set a : ℤ := min a₁ (min a₂ a₃) with hadef
  refine ⟨a, max a b₀, le_max_left _ _, ?_, ?_⟩
  · have := CochainComplex.isIso_homologyMap_of_isIso_f (K.filtration.ι.app (op a)) n
      ((Filtered.subobject_eq_top_iff K F hF a (n - 1)).mp (ha₁ a (by lia)))
      ((Filtered.subobject_eq_top_iff K F hF a n).mp (ha₂ a (by lia)))
      ((Filtered.subobject_eq_top_iff K F hF a (n + 1)).mp (ha₃ a (by lia)))
    rw [hFH n a]
    exact Subobject.imageSubobject_eq_top_of_epi _
  · have hzero : IsZero ((K.filtration.diagram.obj (op (max a b₀))).X n) := by
      refine IsZero.of_mono_eq_zero ((K.filtration.ι.app (op (max a b₀))).f n) ?_
      rw [← Subobject.mk_eq_bot_iff_zero, ← hF]
      exact hb₀ _ (le_max_right _ _)
    rw [hFH n (max a b₀), show HomologicalComplex.homologyMap
      (K.filtration.ι.app (op (max a b₀))) n = 0 from
      (ShortComplex.isZero_homology_of_isZero_X₂ _ hzero).eq_of_src _ _, imageSubobject_zero]

/-- If the filtration of `K` is finite in each degree, then the intersection of the
`Z_r^{p,q} + F^{p+1}` is `Ker(d) ∩ F^p + F^{p+1}` and the union of the `D_r^{p,q} + F^{p+1}` is
`Im(d) ∩ F^p + F^{p+1}`. -/
private lemma isGLB_and_isLUB_of_isDegreewiseFinite (p n : ℤ) :
    IsGLB (Set.range fun r : ℕ ↦
        F p n ⊓ (Subobject.pullback (K.X.d n (n + 1))).obj (F (p + r) (n + 1)) ⊔ F (p + 1) n)
      (kernelSubobject (K.X.d n (n + 1)) ⊓ F p n ⊔ F (p + 1) n) ∧
    IsLUB (Set.range fun r : ℕ ↦
        F p n ⊓ (Subobject.«exists» (K.X.d (n - 1) n)).obj (F (p - r) (n - 1)) ⊔ F (p + 1) n)
      (imageSubobject (K.X.d (n - 1) n) ⊓ F p n ⊔ F (p + 1) n) := by
  obtain ⟨b, hb⟩ := Filtered.exists_subobject_eq_bot K F hF hK (n + 1)
  obtain ⟨a, ha⟩ := Filtered.exists_subobject_eq_top K F hF hK (n - 1)
  constructor
  · refine IsLeast.isGLB ⟨Set.mem_range.2 ⟨(b - p).toNat, ?_⟩,
      mem_lowerBounds.2 (Set.forall_mem_range.2 fun r ↦ ?_)⟩
    · rw [hb _ (by lia : b ≤ p + ((b - p).toNat : ℤ)), Subobject.pullback_bot, inf_comm]
    · refine sup_le_sup_right (le_inf inf_le_right (inf_le_left.trans ?_)) _
      rw [← Subobject.pullback_bot]
      exact (Subobject.pullback _).monotone bot_le
  · refine IsGreatest.isLUB ⟨Set.mem_range.2 ⟨(p - a).toNat, ?_⟩,
      mem_upperBounds.2 (Set.forall_mem_range.2 fun r ↦ ?_)⟩
    · rw [ha _ (by lia : p - ((p - a).toNat : ℤ) ≤ a), Subobject.exists_obj_top, inf_comm]
    · refine sup_le_sup_right (le_inf (inf_le_right.trans ?_) inf_le_left) _
      rw [← Subobject.exists_obj_top]
      exact (Subobject.exists _).monotone le_top

variable (Z : ∀ (_r _p n : ℤ), Subobject (K.X.X n))
  (hZ : ∀ r p n : ℤ, Z r p n =
    F p n ⊓ (Subobject.pullback (K.X.d n (n + 1))).obj (F (p + r) (n + 1)))
  (D : ∀ (_r _p n : ℤ), Subobject (K.X.X n))
  (hD : ∀ r p n : ℤ, D r p n = Z (r - 1) (p + 1) n ⊔
    (Subobject.«exists» (K.X.d (n - 1) n)).obj (Z (r - 1) (p - r + 1) (n - 1)))
  (E : CohomologicalSpectralSequence A 0)
  (hE : ∀ (r p q n : ℤ) (hr : 0 ≤ r) (_ : n = p + q), (E.page r hr).X (p, q) ≅
    cokernel (Subobject.ofLE _ _ (inf_le_right : D r p n ⊓ Z r p n ≤ Z r p n)))

include hZ hE in
/-- If the filtration of `K` is finite in each degree, then the differentials from each position are
zero on all large pages. -/
private lemma exists_d_eq_zero_of_isDegreewiseFinite (p q : ℤ) :
    ∃ b : ℤ, ∀ (r : ℤ) (hr : 0 ≤ r), b ≤ r → (E.page r hr).d (p, q) (p + r, q - r + 1) = 0 := by
  obtain ⟨b, hb⟩ := Filtered.exists_subobject_eq_bot K F hF hK (p + q + 1)
  refine ⟨b - p, fun r hr hbr ↦ IsZero.eq_of_tgt (Filtered.isZero_page K Z D E hE r (p + r)
    (q - r + 1) (p + q + 1) hr (by lia) ?_) _ _⟩
  rw [Filtered.cycles_eq_bot K F Z hZ (hb (p + r) (by lia))]
  exact bot_le

include hZ hD

/-- If the filtration of `K` is finite in each degree, then `Z_r^{p,q} = Ker(d) ∩ F^p` and
`D_r^{p,q} ∩ Z_r^{p,q} = Ker(d) ∩ F^{p+1} + Im(d) ∩ F^p` for some large `r`. -/
private lemma exists_cycles_eq_and_boundaries_inf_eq (s p n : ℤ) :
    ∃ r : ℤ, 0 ≤ r ∧ s ≤ r ∧ Z r p n = kernelSubobject (K.X.d n (n + 1)) ⊓ F p n ∧
      D r p n ⊓ Z r p n = kernelSubobject (K.X.d n (n + 1)) ⊓ F (p + 1) n ⊔
        imageSubobject (K.X.d (n - 1) n) ⊓ F p n := by
  obtain ⟨a, ha⟩ := Filtered.exists_subobject_eq_top K F hF hK (n - 1)
  obtain ⟨b, hb⟩ := Filtered.exists_subobject_eq_bot K F hF hK (n + 1)
  let r := max (max s 0) (max (b - p) (p + 1 - a))
  have hZr := Filtered.cycles_eq_kernelSubobject_inf K F Z hZ (hb (p + r) (by lia))
  have hDr := Filtered.boundaries_eq_sup K F Z hZ D hD (hb (p + r) (by lia))
    (ha (p - r + 1) (by lia))
  refine ⟨r, by lia, by lia, hZr, ?_⟩
  rw [hZr, hDr]
  exact inf_eq_left.2 <| sup_le
    (inf_le_inf_left _ (Filtered.subobject_antitone K F hF (by lia : p ≤ p + 1) n))
    (inf_le_inf_right _ (image_le_kernel _ _ (K.X.d_comp_d _ _ _)))

include hE

/-- If the filtration of `K` is finite in each degree, then the spectral sequence is bounded. -/
private lemma finite_not_isZero_page_zero (n : ℤ) :
    {p : ℤ | ¬ IsZero ((E.page 0).X (p, n - p))}.Finite := by
  obtain ⟨a, ha⟩ := Filtered.exists_subobject_eq_top K F hF hK n
  obtain ⟨b, hb⟩ := Filtered.exists_subobject_eq_bot K F hF hK n
  refine Set.Finite.subset (Set.finite_Ico a b) fun p hp ↦ ?_
  by_contra hmem
  simp only [Set.mem_Ico, not_and, not_lt] at hmem
  refine hp (Filtered.isZero_page K Z D E hE 0 p (n - p) n le_rfl (by lia) (le_of_eq ?_))
  rw [Filtered.cycles_eq_subobject K F hF Z hZ le_rfl p n,
    Filtered.boundaries_zero_eq K F hF Z hZ D hD p n]
  rcases lt_or_ge p a with hlt | hge
  · rw [ha (p + 1) (by lia), ha p (by lia)]
  · rw [hb (p + 1) (by lia : b ≤ p + 1), hb p (hmem hge)]

/-- If the filtration of `K` is finite in each degree, then `H^n(K)` lies in every weak Serre
subcategory that contains the terms of one page. -/
private lemma prop_homology_of_prop_page (P : ObjectProperty A) [P.IsWeakSerreClass] (r : ℤ)
    (hr : 0 ≤ r) (hpage : ∀ p q : ℤ, P ((E.page r hr).X (p, q))) (n : ℤ) :
    P (K.X.homology n) := by
  obtain ⟨a₀, ha₀⟩ := Filtered.exists_subobject_eq_top K F hF hK n
  obtain ⟨b₀, hb₀⟩ := Filtered.exists_subobject_eq_bot K F hF hK n
  refine CochainComplex.prop_homology_of_prop_gradedPiece K.X n P
    (fun p ↦ kernelSubobject (K.X.d n (n + 1)) ⊓ F p n)
    (fun p ↦ CochainComplex.arrow_comp_d_eq_zero_of_le inf_le_left (kernelSubobject_arrow_comp _))
    (fun p ↦ inf_le_inf_left _ (Filtered.subobject_antitone K F hF (by lia : p ≤ p + 1) n))
    a₀ (max a₀ b₀) (le_max_left _ _) (le_inf le_rfl (by rw [ha₀ a₀ le_rfl]; exact le_top))
    (by rw [hb₀ _ (le_max_right _ _), inf_bot_eq]) fun p ↦ ?_
  obtain ⟨r', hr'0, hr'r, hZr, hDr⟩ :=
    exists_cycles_eq_and_boundaries_inf_eq K hK F hF Z hZ D hD r p n
  refine CategoryTheory.ObjectProperty.prop_cokernel_ofLE_congr P _ _ ?_ hZr
    (P.prop_of_iso (hE r' p (n - p) n hr'0 (by lia))
      (CategoryTheory.SpectralSequence.prop_page_of_le E P hr (fun pq ↦ hpage pq.1 pq.2)
        r' hr'r hr'0 (p, n - p)))
  rw [hDr, ← inf_assoc, inf_eq_left.mpr (image_le_kernel _ _ (K.X.d_comp_d _ _ _))]

end DegreewiseFinite

/-- Let `(K, F)` be a filtered complex whose filtration is finite in each degree, with its
spectral sequence. Then the spectral sequence is bounded; the filtration of `H^n(K)` is finite;
the differentials from each position are zero on all large pages; the intersection of the
`Z_r^{p,q} + F^{p+1}` is `Ker(d) ∩ F^p + F^{p+1}`, and the union of the `D_r^{p,q} + F^{p+1}` is
`Im(d) ∩ F^p + F^{p+1}`, so that the spectral sequence converges to `H^*(K)`; and `H^n(K)` lies in
every weak Serre subcategory that contains the terms of one page. -/
@[stacks 012W, ega "0 11.2.4" "special case"]
theorem isBounded_and_converges_of_isDegreewiseFinite
    {A : Type u} [Category.{v} A] [Abelian A]
    (K : FilteredObject (CochainComplex A ℤ) ℤᵒᵖ)
    (hK : K.filtration.IsDegreewiseFinite)
    (F : ∀ (_p n : ℤ), Subobject (K.X.X n))
    (hF : ∀ p n : ℤ, F p n = Subobject.mk ((K.filtration.ι.app (op p)).f n))
    (Z : ∀ (_r _p n : ℤ), Subobject (K.X.X n))
    (hZ : ∀ r p n : ℤ, Z r p n =
      F p n ⊓ (Subobject.pullback (K.X.d n (n + 1))).obj (F (p + r) (n + 1)))
    (D : ∀ (_r _p n : ℤ), Subobject (K.X.X n))
    (hD : ∀ r p n : ℤ, D r p n = Z (r - 1) (p + 1) n ⊔
      (Subobject.«exists» (K.X.d (n - 1) n)).obj (Z (r - 1) (p - r + 1) (n - 1)))
    (FH : ∀ (n _p : ℤ), Subobject (K.X.homology n))
    (hFH : ∀ n p : ℤ, FH n p =
      imageSubobject (HomologicalComplex.homologyMap (K.filtration.ι.app (op p)) n))
    (E : CohomologicalSpectralSequence A 0)
    (hE : ∀ (r p q n : ℤ) (hr : 0 ≤ r) (_ : n = p + q), (E.page r hr).X (p, q) ≅
      cokernel (Subobject.ofLE _ _ (inf_le_right : D r p n ⊓ Z r p n ≤ Z r p n))) :
    (∀ n : ℤ, {p : ℤ | ¬ IsZero ((E.page 0).X (p, n - p))}.Finite) ∧
    (∀ n : ℤ, ∃ a b : ℤ, a ≤ b ∧ FH n a = ⊤ ∧ FH n b = ⊥) ∧
    (∀ p q : ℤ, ∃ b : ℤ, ∀ (r : ℤ) (hr : 0 ≤ r), b ≤ r →
      (E.page r hr).d (p, q) (p + r, q - r + 1) = 0) ∧
    (∀ p n : ℤ,
      IsGLB (Set.range fun r : ℕ ↦
          F p n ⊓ (Subobject.pullback (K.X.d n (n + 1))).obj (F (p + r) (n + 1)) ⊔ F (p + 1) n)
        (kernelSubobject (K.X.d n (n + 1)) ⊓ F p n ⊔ F (p + 1) n) ∧
      IsLUB (Set.range fun r : ℕ ↦
          F p n ⊓ (Subobject.«exists» (K.X.d (n - 1) n)).obj (F (p - r) (n - 1)) ⊔ F (p + 1) n)
        (imageSubobject (K.X.d (n - 1) n) ⊓ F p n ⊔ F (p + 1) n)) ∧
    (∀ (P : ObjectProperty A) [P.IsWeakSerreClass] (r : ℤ) (hr : 0 ≤ r),
      (∀ p q : ℤ, P ((E.page r hr).X (p, q))) → ∀ n : ℤ, P (K.X.homology n)) := by
  exact ⟨finite_not_isZero_page_zero K hK F hF Z hZ D hD E hE,
    exists_image_homologyMap_eq_top_and_eq_bot K hK F hF FH hFH,
    exists_d_eq_zero_of_isDegreewiseFinite K hK F hF Z hZ D E hE,
    isGLB_and_isLUB_of_isDegreewiseFinite K hK F hF,
    fun P _ ↦ prop_homology_of_prop_page K hK F hF Z hZ D hD E hE P⟩

/-- If `H^n(K) = 0`, then the image of `H^n(K) ⟶ H^n(L)` is zero. -/
private lemma image_homologyMap_eq_bot_of_isZero
    {A : Type u} [Category.{v} A] [Abelian A]
    {K L : CochainComplex A ℤ} (f : K ⟶ L) (n : ℤ)
    (h : IsZero (K.homology n)) :
    imageSubobject (HomologicalComplex.homologyMap f n) = ⊥ := by
  rw [show HomologicalComplex.homologyMap f n = 0 from h.eq_of_src _ _]
  exact imageSubobject_zero

/-- If `H^n(F^p K) = 0` for large `p` and `H^n(F^p K) = H^n(K)` for small `p`, then the filtration
of `H^n(K)` is finite. -/
private lemma inducedFiltration_isFinite
    {A : Type u} [Category.{v} A] [Abelian A]
    (K : FilteredObject (CochainComplex A ℤ) ℤᵒᵖ)
    (FH : ∀ (n _p : ℤ), Subobject (K.X.homology n))
    (hFH : ∀ n p : ℤ, FH n p =
      imageSubobject (HomologicalComplex.homologyMap (K.filtration.ι.app (op p)) n))
    (n : ℤ)
    (hzero : ∃ b : ℤ, ∀ p : ℤ, b ≤ p →
      IsZero ((K.filtration.obj (op p)).homology n))
    (hiso : ∃ a : ℤ, ∀ p : ℤ, p ≤ a →
      IsIso (HomologicalComplex.homologyMap (K.filtration.ι.app (op p)) n)) :
    ∃ a b : ℤ, a ≤ b ∧ FH n a = ⊤ ∧ FH n b = ⊥ := by
  obtain ⟨a, ha⟩ := hiso
  obtain ⟨b, hb⟩ := hzero
  refine ⟨a, max a b, le_max_left _ _, ?_, ?_⟩
  · have := ha a le_rfl
    rw [hFH]
    exact Subobject.imageSubobject_eq_top_of_epi _
  · rw [hFH]
    exact image_homologyMap_eq_bot_of_isZero _ _ (hb _ (le_max_right _ _))

/-- If `H^n(F^p K) = H^n(K)` and `H^n(F^{p'} K) = H^n(K)`, then `H^n(F^{p'} K) = H^n(F^p K)`. -/
private lemma isIso_homologyMap_filtration_map
    {A : Type u} [Category.{v} A] [Abelian A]
    (K : FilteredObject (CochainComplex A ℤ) ℤᵒᵖ) (n : ℤ)
    {p p' : ℤ} (h : p ≤ p')
    [IsIso (HomologicalComplex.homologyMap (K.filtration.ι.app (op p)) n)]
    [IsIso (HomologicalComplex.homologyMap (K.filtration.ι.app (op p')) n)] :
    IsIso (HomologicalComplex.homologyMap
      (K.filtration.diagram.map (homOfLE h).op) n) := by
  have hcomp : HomologicalComplex.homologyMap
      (K.filtration.diagram.map (homOfLE h).op) n ≫
        HomologicalComplex.homologyMap (K.filtration.ι.app (op p)) n =
      HomologicalComplex.homologyMap (K.filtration.ι.app (op p')) n := by
    rw [← HomologicalComplex.homologyMap_comp]
    congr 1
    exact K.filtration.diagram_map_comp_ι_app _
  exact IsIso.of_isIso_fac_right hcomp

/-- If `H^n(F^p K) = 0` for large `p` and `H^n(F^p K) = H^n(K)` for small `p`, for all `n`, then
`H^n(F^{p+1} K) = H^n(F^p K)` for all `p` outside a finite interval. -/
private lemma isIso_homologyMap_filtration_map_outside_interval
    {A : Type u} [Category.{v} A] [Abelian A]
    (K : FilteredObject (CochainComplex A ℤ) ℤᵒᵖ)
    (hzero : ∀ n : ℤ, ∃ b : ℤ, ∀ p : ℤ, b ≤ p →
      IsZero ((K.filtration.obj (op p)).homology n))
    (hiso : ∀ n : ℤ, ∃ a : ℤ, ∀ p : ℤ, p ≤ a →
      IsIso (HomologicalComplex.homologyMap (K.filtration.ι.app (op p)) n))
    (n : ℤ) :
    ∃ a b : ℤ, ∀ p : ℤ, p < a ∨ b ≤ p →
      IsIso (HomologicalComplex.homologyMap (K.filtration.diagram.map
        (homOfLE (Int.le_add_one le_rfl) : (p : ℤ) ⟶ p + 1).op) n) ∧
      IsIso (HomologicalComplex.homologyMap (K.filtration.diagram.map
        (homOfLE (Int.le_add_one le_rfl) : (p : ℤ) ⟶ p + 1).op) (n + 1)) := by
  obtain ⟨a₀, ha₀⟩ := hiso n
  obtain ⟨a₁, ha₁⟩ := hiso (n + 1)
  obtain ⟨b₀, hb₀⟩ := hzero n
  obtain ⟨b₁, hb₁⟩ := hzero (n + 1)
  refine ⟨min a₀ a₁, max b₀ b₁, fun p hp ↦ ?_⟩
  rcases hp with hp | hp
  · have := ha₀ p (by lia)
    have := ha₀ (p + 1) (by lia)
    have := ha₁ p (by lia)
    have := ha₁ (p + 1) (by lia)
    exact ⟨isIso_homologyMap_filtration_map K n _,
      isIso_homologyMap_filtration_map K (n + 1) _⟩
  · exact ⟨(hb₀ (p + 1) (by lia)).isIso (hb₀ p (by lia)) _,
      (hb₁ (p + 1) (by lia)).isIso (hb₁ p (by lia)) _⟩

/-- If each diagonal of one page has only finitely many nonzero terms, then the differentials from
each position are zero on all large pages. -/
private lemma differential_eq_zero_of_finite_diagonal
    {A : Type u} [Category.{v} A] [Abelian A]
    {r₀ : ℤ} (E : CohomologicalSpectralSequence A r₀)
    (s : ℤ) (hs : r₀ ≤ s)
    (hfinite : ∀ n : ℤ, {p : ℤ | ¬ IsZero ((E.page s hs).X (p, n - p))}.Finite)
    (p q : ℤ) :
    ∃ b : ℤ, ∀ (r : ℤ) (hr : r₀ ≤ r), b ≤ r →
      (E.page r hr).d (p, q) (p + r, q - r + 1) = 0 := by
  obtain ⟨b, hb⟩ := (hfinite (p + q + 1)).bddAbove
  refine ⟨max s (b - p + 1), fun r hr hbr ↦ ?_⟩
  have hz : IsZero ((E.page s hs).X (p + r, q - r + 1)) := by
    by_contra h
    have hmem : p + r ∈ {i : ℤ | ¬ IsZero
        ((E.page s hs).X (i, p + q + 1 - i))} := by
      simpa only [Set.mem_ofPred_eq, show p + q + 1 - (p + r) = q - r + 1 by lia] using h
    have := hb hmem
    lia
  exact (SpectralSequence.isZero_page_of_le E hs _ hz r (by lia) hr).eq_of_tgt _ _

/-- If the intersection of the `Z_r^{p,q} + F^{p+1}` is `Ker(d) ∩ F^p + F^{p+1}` and the union of
the `D_r^{p,q} + F^{p+1}` is `Im(d) ∩ F^p + F^{p+1}`, then their quotient is isomorphic to
`gr^p H^n(K)`, compatibly with the morphisms from `Ker(d) ∩ F^p`. -/
private lemma exists_iso_of_stable_cycles_boundaries
    {A : Type u} [Category.{v} A] [Abelian A]
    (K : FilteredObject (CochainComplex A ℤ) ℤᵒᵖ)
    (F : ∀ (_p n : ℤ), Subobject (K.X.X n))
    (hF : ∀ p n : ℤ, F p n = Subobject.mk ((K.filtration.ι.app (op p)).f n))
    (p n : ℤ)
    (hstable : IsGLB (Set.range fun r : ℕ ↦
          F p n ⊓ (Subobject.pullback (K.X.d n (n + 1))).obj (F (p + r) (n + 1)) ⊔
            F (p + 1) n)
        (kernelSubobject (K.X.d n (n + 1)) ⊓ F p n ⊔ F (p + 1) n) ∧
      IsLUB (Set.range fun r : ℕ ↦
          F p n ⊓ (Subobject.«exists» (K.X.d (n - 1) n)).obj (F (p - r) (n - 1)) ⊔
            F (p + 1) n)
        (imageSubobject (K.X.d (n - 1) n) ⊓ F p n ⊔ F (p + 1) n)) :
    let C := (Subobject.pullback (K.X.iCycles n)).obj (F p n)
    let N := kernelSubobject (K.X.d n (n + 1)) ⊓ F p n ⊔ F (p + 1) n
    let B := imageSubobject (K.X.d (n - 1) n) ⊓ F p n ⊔ F (p + 1) n
    ∃ (a : (C : A) ⟶ (N : A))
      (b : (C : A) ⟶ image (HomologicalComplex.homologyMap
        (K.filtration.ι.app (op p)) n))
      (e : cokernel (Subobject.ofLE (B ⊓ N) N inf_le_right) ≅
        cokernel (image.preComp
          (HomologicalComplex.homologyMap (K.filtration.diagram.map
            (homOfLE (Int.le_add_one le_rfl) : (p : ℤ) ⟶ p + 1).op) n)
          (HomologicalComplex.homologyMap (K.filtration.ι.app (op p)) n))),
      C.arrow ≫ K.X.iCycles n = a ≫ N.arrow ∧
      C.arrow ≫ K.X.homologyπ n =
        b ≫ image.ι (HomologicalComplex.homologyMap
          (K.filtration.ι.app (op p)) n) ∧
      a ≫ cokernel.π (Subobject.ofLE (B ⊓ N) N inf_le_right) ≫ e.hom =
        b ≫ cokernel.π (image.preComp
          (HomologicalComplex.homologyMap (K.filtration.diagram.map
            (homOfLE (Int.le_add_one le_rfl) : (p : ℤ) ⟶ p + 1).op) n)
          (HomologicalComplex.homologyMap
            (K.filtration.ι.app (op p)) n)) := by
  dsimp only
  let C := (Subobject.pullback (K.X.iCycles n)).obj (F p n)
  let N := kernelSubobject (K.X.d n (n + 1)) ⊓ F p n ⊔ F (p + 1) n
  let B := imageSubobject (K.X.d (n - 1) n) ⊓ F p n ⊔ F (p + 1) n
  have hCF : (F p n).Factors (C.arrow ≫ K.X.iCycles n) :=
    (pullback_factors_iff _ _ _).mp (Subobject.factors_self C)
  have hCN : N.Factors (C.arrow ≫ K.X.iCycles n) :=
    Subobject.sup_factors_of_factors_left ((Subobject.inf_factors _).mpr
      ⟨kernelSubobject_factors _ _ (by simp), hCF⟩)
  let a : (C : A) ⟶ (N : A) := N.factorThru _ hCN
  have ha : a ≫ N.arrow = C.arrow ≫ K.X.iCycles n := N.factorThru_arrow _ hCN
  obtain ⟨b, _, hb⟩ := CochainComplex.exists_epi_comp_image_ι_homologyMap (X := K.X)
    (K.filtration.ι.app (op p)) n C (by dsimp only [C]; rw [hF])
  obtain ⟨e, he⟩ :=
    ((CochainComplex.exists_iso_stablePage_iff_and_isGLB_isLUB_inducedFiltration_iff
      K p n F hF C rfl N B rfl rfl
      (fun p' ↦ imageSubobject (HomologicalComplex.homologyMap
        (K.filtration.ι.app (op p')) n)) (fun _ ↦ rfl)).1
      N B hstable.1 hstable.2 a ha b hb).mpr ⟨rfl, rfl⟩
  exact ⟨a, b, e, ha.symm, hb.symm, he⟩

/-- Let `(K, F)` be a filtered complex such that for each `n`, `H^n(F^p K) = 0` for large `p` and
`H^n(F^p K) = H^n(K)` for small `p`. Then its spectral sequence is bounded and converges to
`H^*(K)`: the filtration of `H^n(K)` is finite, the differentials from each position are zero on
all large pages, and the terms of the limit are isomorphic to `gr^p H^n(K)`, compatibly with the
morphisms from `Ker(d) ∩ F^p`. -/
@[stacks 0BK5, ega "0 13.6.4" "partial"]
theorem isBounded_and_converges_of_eventually_isZero_of_eventually_isIso
    {A : Type u} [Category.{v} A] [Abelian A]
    (K : FilteredObject (CochainComplex A ℤ) ℤᵒᵖ)
    (F : ∀ (_p n : ℤ), Subobject (K.X.X n))
    (hF : ∀ p n : ℤ, F p n = Subobject.mk ((K.filtration.ι.app (op p)).f n))
    (Z : ∀ (_r _p n : ℤ), Subobject (K.X.X n))
    (hZ : ∀ r p n : ℤ, Z r p n =
      F p n ⊓ (Subobject.pullback (K.X.d n (n + 1))).obj (F (p + r) (n + 1)))
    (D : ∀ (_r _p n : ℤ), Subobject (K.X.X n))
    (hD : ∀ r p n : ℤ, D r p n = Z (r - 1) (p + 1) n ⊔
      (Subobject.«exists» (K.X.d (n - 1) n)).obj (Z (r - 1) (p - r + 1) (n - 1)))
    (FH : ∀ (n _p : ℤ), Subobject (K.X.homology n))
    (hFH : ∀ n p : ℤ, FH n p =
      imageSubobject (HomologicalComplex.homologyMap (K.filtration.ι.app (op p)) n))
    (E : CohomologicalSpectralSequence A 0)
    (hE : ∀ (r p q n : ℤ) (hr : 0 ≤ r) (_ : n = p + q), (E.page r hr).X (p, q) ≅
      cokernel (Subobject.ofLE _ _ (inf_le_right : D r p n ⊓ Z r p n ≤ Z r p n)))
    (hzero : ∀ n : ℤ, ∃ p₀ : ℤ, ∀ p : ℤ, p₀ ≤ p →
      IsZero ((K.filtration.obj (op p)).homology n))
    (hiso : ∀ n : ℤ, ∃ p₁ : ℤ, ∀ p : ℤ, p ≤ p₁ →
      IsIso (HomologicalComplex.homologyMap (K.filtration.ι.app (op p)) n)) :
    (∀ n : ℤ, {p : ℤ | ¬ IsZero ((E.page 1 (by lia)).X (p, n - p))}.Finite) ∧
    (∀ n : ℤ, ∃ a b : ℤ, a ≤ b ∧ FH n a = ⊤ ∧ FH n b = ⊥) ∧
    (∀ p q : ℤ, ∃ b : ℤ, ∀ (r : ℤ) (hr : 0 ≤ r), b ≤ r →
      (E.page r hr).d (p, q) (p + r, q - r + 1) = 0) ∧
    (∀ p n : ℤ,
      IsGLB (Set.range fun r : ℕ ↦
          F p n ⊓ (Subobject.pullback (K.X.d n (n + 1))).obj (F (p + r) (n + 1)) ⊔
            F (p + 1) n)
        (kernelSubobject (K.X.d n (n + 1)) ⊓ F p n ⊔ F (p + 1) n) ∧
      IsLUB (Set.range fun r : ℕ ↦
          F p n ⊓ (Subobject.«exists» (K.X.d (n - 1) n)).obj (F (p - r) (n - 1)) ⊔
            F (p + 1) n)
        (imageSubobject (K.X.d (n - 1) n) ⊓ F p n ⊔ F (p + 1) n)) ∧
    (∀ p n : ℤ,
      let C := (Subobject.pullback (K.X.iCycles n)).obj (F p n)
      let N := kernelSubobject (K.X.d n (n + 1)) ⊓ F p n ⊔ F (p + 1) n
      let B := imageSubobject (K.X.d (n - 1) n) ⊓ F p n ⊔ F (p + 1) n
      ∃ (a : (C : A) ⟶ (N : A))
        (b : (C : A) ⟶ image (HomologicalComplex.homologyMap
          (K.filtration.ι.app (op p)) n))
        (e : cokernel (Subobject.ofLE (B ⊓ N) N inf_le_right) ≅
          cokernel (image.preComp
            (HomologicalComplex.homologyMap (K.filtration.diagram.map
              (homOfLE (Int.le_add_one le_rfl) : (p : ℤ) ⟶ p + 1).op) n)
            (HomologicalComplex.homologyMap (K.filtration.ι.app (op p)) n))),
        C.arrow ≫ K.X.iCycles n = a ≫ N.arrow ∧
        C.arrow ≫ K.X.homologyπ n =
          b ≫ image.ι (HomologicalComplex.homologyMap
            (K.filtration.ι.app (op p)) n) ∧
        a ≫ cokernel.π (Subobject.ofLE (B ⊓ N) N inf_le_right) ≫ e.hom =
          b ≫ cokernel.π (image.preComp
            (HomologicalComplex.homologyMap (K.filtration.diagram.map
              (homOfLE (Int.le_add_one le_rfl) : (p : ℤ) ⟶ p + 1).op) n)
            (HomologicalComplex.homologyMap
              (K.filtration.ι.app (op p)) n))) := by
  have hbounded : ∀ n : ℤ,
      {p : ℤ | ¬ IsZero ((E.page 1 (by lia)).X (p, n - p))}.Finite := by
    intro n
    obtain ⟨a, b, hab⟩ := isIso_homologyMap_filtration_map_outside_interval K hzero hiso n
    refine Set.Finite.subset (Set.finite_Ico a b) fun p hp ↦ ?_
    by_contra hmem
    have hout : p < a ∨ b ≤ p := by
      simpa only [Set.mem_Ico, not_and_or, not_le, not_lt] using hmem
    obtain ⟨h₀, h₁⟩ := hab p hout
    apply hp
    apply Filtered.isZero_page K Z D E hE 1 p (n - p) n (by lia) (by lia)
    rw [hZ 1 p n, hD 1 p n, show (1 : ℤ) - 1 = 0 by lia,
      show p - (1 : ℤ) + 1 = p by lia,
      Filtered.cycles_eq_subobject K F hF Z hZ (le_refl 0) (p + 1) n,
      Filtered.cycles_eq_subobject K F hF Z hZ (le_refl 0) p (n - 1)]
    exact CochainComplex.firstPage_cycles_le_boundaries K F hF p n inferInstance inferInstance
  have hstable := fun p n ↦
    And.intro (isGLB_stableCycles_of_eventually_isZero K F hF p n (hzero (n + 1)))
      (isLUB_stableBoundaries_of_eventually_isIso K F hF p n (hiso n))
  exact ⟨hbounded, fun n ↦ inducedFiltration_isFinite K FH hFH n (hzero n) (hiso n),
    differential_eq_zero_of_finite_diagonal E 1 (by lia) hbounded,
    hstable, fun p n ↦ exists_iso_of_stable_cycles_boundaries K F hF p n (hstable p n)⟩

open FilteredComplexSpectralSequence Subobject in
/-- A filtered complex `(K, F)` has a spectral sequence with
`E_r^{p,q} = Z_r^{p,q}/(D_r^{p,q} ∩ Z_r^{p,q})` and the differentials induced by that of `K`. Its
page `0` is the complex `gr^p K`, and `E_1^{p,q} = H^{p+q}(gr^p K)`. -/
@[stacks 012M]
theorem exists_cohomologicalSpectralSequence
    {A : Type u} [Category.{v} A] [Abelian A]
    (K : FilteredObject (CochainComplex A ℤ) ℤᵒᵖ)
    (F : ∀ (_p n : ℤ), Subobject (K.X.X n))
    (hF : ∀ p n : ℤ, F p n = Subobject.mk ((K.filtration.ι.app (op p)).f n))
    (Z : ∀ (_r _p n : ℤ), Subobject (K.X.X n))
    (hZ : ∀ r p n : ℤ, Z r p n =
      F p n ⊓ (Subobject.pullback (K.X.d n (n + 1))).obj (F (p + r) (n + 1)))
    (D : ∀ (_r _p n : ℤ), Subobject (K.X.X n))
    (hD : ∀ r p n : ℤ, D r p n = Z (r - 1) (p + 1) n ⊔
      (Subobject.«exists» (K.X.d (n - 1) n)).obj (Z (r - 1) (p - r + 1) (n - 1))) :
    ∃ (E : CohomologicalSpectralSequence A 0)
      (e : ∀ (r p q n : ℤ) (hr : 0 ≤ r) (_ : n = p + q), (E.page r hr).X (p, q) ≅
        cokernel (Subobject.ofLE _ _ (inf_le_right : D r p n ⊓ Z r p n ≤ Z r p n)))
      (α : ∀ (p q n : ℤ), n = p + q → ((E.page 0 le_rfl).X (p, q) ≅
        ((FilteredObject.gr p).obj K).X n)),
      (∀ (r p q n : ℤ) (hr : 0 ≤ r) (hn : n = p + q),
        ∃ δ : (Z r p n : A) ⟶ (Z r (p + r) (n + 1) : A),
          δ ≫ (Z r (p + r) (n + 1)).arrow = (Z r p n).arrow ≫ K.X.d n (n + 1) ∧
          cokernel.π (Subobject.ofLE _ _ (inf_le_right : D r p n ⊓ Z r p n ≤ Z r p n)) ≫
              (e r p q n hr hn).inv ≫ (E.page r hr).d (p, q) (p + r, q - r + 1) =
            δ ≫ cokernel.π (Subobject.ofLE _ _ (inf_le_right :
                D r (p + r) (n + 1) ⊓ Z r (p + r) (n + 1) ≤ Z r (p + r) (n + 1))) ≫
              (e r (p + r) (q - r + 1) (n + 1) hr (by lia)).inv) ∧
      (∀ (p q n : ℤ) (hn : n = p + q) (u : (Z 0 p n : A) ⟶ (K.filtration.obj (op p)).X n),
        u ≫ (K.filtration.ι.app (op p)).f n = (Z 0 p n).arrow →
        cokernel.π (Subobject.ofLE _ _ (inf_le_right : D 0 p n ⊓ Z 0 p n ≤ Z 0 p n)) ≫
            (e 0 p q n le_rfl hn).inv ≫ (α p q n hn).hom =
          u ≫ (FilteredObject.grMapπ (FilteredObject.succHom p) K).f n) ∧
      (∀ (p q n : ℤ) (hn : n = p + q),
        (E.page 0 le_rfl).d (p, q) (p, q + 1) ≫ (α p (q + 1) (n + 1) (by lia)).hom =
          (α p q n hn).hom ≫
            ((FilteredObject.gr p).obj K).d n (n + 1)) ∧
      (∀ p q n : ℤ, n = p + q → Nonempty ((E.page 1).X (p, q) ≅
        ((FilteredObject.gr p).obj K).homology n)) := by
  obtain ⟨rfl, rfl⟩ := eq_cycles_and_boundaries K F Z hZ D hD
  have hanti : ∀ p p' n : ℤ, p ≤ p' → F p' n ≤ F p n :=
    fun _ _ n hp ↦ Filtered.subobject_antitone K F hF hp n
  obtain ⟨α, h2, h3, h4⟩ := exists_iso_gradedPiece_zeroPage K F hF hanti
  refine ⟨spectralSequence K.X F hanti, pageXIso K.X F hanti, α, ?_, h2, h3, h4⟩
  intro r p q n hr hn
  refine ⟨deltaCycles K.X F r p n, deltaCycles_arrow K.X F r p n, ?_⟩
  subst hn
  rw [spectralSequence_d, pageXIso_inv, Category.id_comp, ← Category.assoc, π_comp_pageMap,
    Category.assoc]

open FilteredComplexSpectralSequence in
/-- A morphism `d : X ⟶ Y` that is induced by the differential of a complex on `Z_r^{p,q}` is the
differential of the page `r`, for all identifications of `X` and `Y` with the terms of the page. -/
private lemma hom_comp_pageMap'_eq {A : Type u} [Category.{v} A] [Abelian A]
    (K : CochainComplex A ℤ) (F : ∀ (_p n : ℤ), Subobject (K.X n)) {r a n m : ℤ} (hm : m = n + 1)
    {X Y : A} (e₁ : X ≅ pageObj K F r a n) (e₂ : ∀ m, m = n + 1 → (Y ≅ pageObj K F r (a + r) m))
    {d : X ⟶ Y} {δ : (cycles K F r a n : A) ⟶ (cycles K F r (a + r) (n + 1) : A)}
    (hδ : δ ≫ (cycles K F r (a + r) (n + 1)).arrow = (cycles K F r a n).arrow ≫ K.d n (n + 1))
    (hd : cokernel.π (den K F r a n) ≫ e₁.inv ≫ d =
      δ ≫ cokernel.π (den K F r (a + r) (n + 1)) ≫ (e₂ (n + 1) rfl).inv) :
    e₁.hom ≫ pageMap' K F r a n (a + r) m rfl hm = d ≫ (e₂ m hm).hom := by
  subst hm
  have hδ' : δ = deltaCycles' K F r a n (a + r) (n + 1) rfl rfl := by
    rw [← cancel_mono (cycles K F r (a + r) (n + 1)).arrow, hδ, deltaCycles'_arrow]
  rw [← cancel_epi e₁.inv, ← cancel_epi (cokernel.π (den K F r a n)), Iso.inv_hom_id_assoc,
    π_comp_pageMap', reassoc_of% hd, hδ', Iso.inv_hom_id, Category.comp_id]

open FilteredComplexSpectralSequence Subobject in
/-- In the spectral sequence of a filtered complex, the homology of the page `r` is isomorphic to
the page `r + 1` such that the class of an element of `Z_{r+1}^{p,q}` is mapped to its class. -/
theorem exists_iso_homology_page_of_mem_cycles
    {A : Type u} [Category.{v} A] [Abelian A]
    (K : FilteredObject (CochainComplex A ℤ) ℤᵒᵖ)
    (F : ∀ (_p n : ℤ), Subobject (K.X.X n))
    (hF : ∀ p n : ℤ, F p n = Subobject.mk ((K.filtration.ι.app (op p)).f n))
    (Z : ∀ (_r _p n : ℤ), Subobject (K.X.X n))
    (hZ : ∀ r p n : ℤ, Z r p n =
      F p n ⊓ (Subobject.pullback (K.X.d n (n + 1))).obj (F (p + r) (n + 1)))
    (D : ∀ (_r _p n : ℤ), Subobject (K.X.X n))
    (hD : ∀ r p n : ℤ, D r p n = Z (r - 1) (p + 1) n ⊔
      (Subobject.«exists» (K.X.d (n - 1) n)).obj (Z (r - 1) (p - r + 1) (n - 1)))
    (E : CohomologicalSpectralSequence A 0)
    (e : ∀ (r p q n : ℤ) (hr : 0 ≤ r) (_ : n = p + q), (E.page r hr).X (p, q) ≅
      cokernel (Subobject.ofLE _ _ (inf_le_right : D r p n ⊓ Z r p n ≤ Z r p n)))
    (hδ : ∀ (r p q n : ℤ) (hr : 0 ≤ r) (hn : n = p + q),
      ∃ δ : (Z r p n : A) ⟶ (Z r (p + r) (n + 1) : A),
        δ ≫ (Z r (p + r) (n + 1)).arrow = (Z r p n).arrow ≫ K.X.d n (n + 1) ∧
        cokernel.π (Subobject.ofLE _ _ (inf_le_right : D r p n ⊓ Z r p n ≤ Z r p n)) ≫
            (e r p q n hr hn).inv ≫ (E.page r hr).d (p, q) (p + r, q - r + 1) =
          δ ≫ cokernel.π (Subobject.ofLE _ _ (inf_le_right :
              D r (p + r) (n + 1) ⊓ Z r (p + r) (n + 1) ≤ Z r (p + r) (n + 1))) ≫
            (e r (p + r) (q - r + 1) (n + 1) hr (by lia)).inv)
    (r r' p q n : ℤ) (hr : 0 ≤ r) (hr' : r' = r + 1) (hn : n = p + q) :
    ∃ ψ : (E.page r hr).homology (p, q) ≅ (E.page r' (by lia)).X (p, q),
      ∀ {T : A} (y : T ⟶ (E.page r hr).cycles (p, q)) (x : T ⟶ (Z r' p n : A))
        (x' : T ⟶ (Z r p n : A)), x' ≫ (Z r p n).arrow = x ≫ (Z r' p n).arrow →
        y ≫ (E.page r hr).iCycles (p, q) = x' ≫
          cokernel.π (Subobject.ofLE _ _ (inf_le_right : D r p n ⊓ Z r p n ≤ Z r p n)) ≫
            (e r p q n hr hn).inv →
        y ≫ (E.page r hr).homologyπ (p, q) ≫ ψ.hom = x ≫
          cokernel.π (Subobject.ofLE _ _
            (inf_le_right : D r' p n ⊓ Z r' p n ≤ Z r' p n)) ≫
            (e r' p q n (by lia) hn).inv := by
  obtain ⟨rfl, rfl⟩ := eq_cycles_and_boundaries K F Z hZ D hD
  subst hn hr'
  have hanti : ∀ p p' n : ℤ, p ≤ p' → F p' n ≤ F p n :=
    fun _ _ n hp ↦ Filtered.subobject_antitone K F hF hp n
  have hcomm : ∀ (i j : ℤ × ℤ), (ComplexShape.up' ((r, 1 - r) : ℤ × ℤ)).Rel i j →
      (e r i.1 i.2 (i.1 + i.2) hr rfl).hom ≫ (pageComplex K.X F r).d i j =
        (E.page r hr).d i j ≫ (e r j.1 j.2 (j.1 + j.2) hr rfl).hom := by
    rintro ⟨a, b⟩ j hij
    rw [ComplexShape.up'_Rel] at hij
    obtain rfl : j = (a + r, b - r + 1) := by
      rw [← hij]
      exact Prod.ext (Prod.fst_add _ _) (by rw [Prod.snd_add]; lia)
    obtain ⟨δ, hδ₁, hδ₂⟩ := hδ r a b (a + b) hr rfl
    rw [pageComplex_d K.X F r hij]
    exact hom_comp_pageMap'_eq K.X F (by lia) (e r a b (a + b) hr rfl)
      (fun m hm ↦ e r (a + r) (b - r + 1) m hr (by lia)) hδ₁ hδ₂
  let Φ : E.page r hr ≅ pageComplex K.X F r := HomologicalComplex.Hom.isoOfComponents
    (fun i : ℤ × ℤ ↦ e r i.1 i.2 (i.1 + i.2) hr rfl) hcomm
  refine ⟨HomologicalComplex.homologyMapIso Φ (p, q) ≪≫ pageHomologyIso K.X F hanti r (p, q) ≪≫
    (e (r + 1) p q (p + q) (by lia) rfl).symm, fun {T} y x x' hx hy ↦ ?_⟩
  have hy' : (y ≫ HomologicalComplex.cyclesMap Φ.hom (p, q)) ≫
      (pageComplex K.X F r).iCycles (p, q) = x' ≫ cokernel.π (den K.X F r p (p + q)) := by
    rw [Category.assoc, HomologicalComplex.cyclesMap_i, reassoc_of% hy]
    simp [Φ]
  have h := homologyπ_comp_pageHomologyIso_hom K.X F hanti r (p, q) _ x x' hx hy'
  rw [Iso.trans_hom, Iso.trans_hom, Iso.symm_hom, HomologicalComplex.homologyMapIso_hom,
    HomologicalComplex.homologyπ_naturality_assoc, reassoc_of% h]

end CochainComplex
