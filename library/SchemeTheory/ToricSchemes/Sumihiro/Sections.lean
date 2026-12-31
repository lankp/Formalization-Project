/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import SchemeTheory.ToricSchemes.Sumihiro.Linearization
import SchemeTheory.Divisors.GenericFunctions.Sections

/-!
# Sections of the linearized sheaf with affine non-vanishing loci

## Main results

* `DCAG.Toric.exists_unit_complementCycle_translate`: the translate of `D` is the divisor on the
  complement of the translate of `B`.
* `DCAG.Toric.exists_forall_isDivisorSection_mul_pow`: a function on the translate of `B`, times a
  high power of the section defining that translate, is a section of `n D`.

## References

* [KKMS73] G. Kempf, F. Knudsen, D. Mumford and B. Saint-Donat, *Toroidal embeddings I*, Lecture
  Notes in Mathematics 339 (1973), Chapter I, section 2.

## Tags

Sumihiro, ample sheaf
-/

public section

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
  Order

universe u

namespace DCAG.Toric

variable {k : Type u} [Field k] {M : Type u} [AddCommGroup M] [Module.Free ℤ M] [Module.Finite ℤ M]
  {X : Over (Spec (.of k))} [ModObj (splitTorus k M) X] [LocallyOfFiniteType X.hom]
  [IsIntegral X.left] [IsNormal X.left] [IsLocallyNoetherian X.left]

/-- The only generic point of an integral scheme is its generic point. -/
theorem val_genericPoints_eq {Y : Scheme.{u}} [IsIntegral Y] (ζ : genericPoints Y) :
    ζ.1 = genericPoint Y := by
  simpa only [genericPoints_eq_singleton, Set.mem_singleton_iff] using ζ.2

/-- A nonzero rational function on an integral normal scheme is a unit. -/
theorem isUnit_genericFunctions_of_ne_zero {Y : Scheme.{u}} [IsIntegral Y] [IsNormal Y]
    {f : Y.GenericFunctions} (hf : f ≠ 0) : IsUnit f := by
  refine Scheme.isUnit_iff_forall_ne_zero.2 fun ζ hζ ↦ hf (funext fun ζ' ↦ ?_)
  obtain rfl : ζ' = ζ :=
    Subtype.ext ((val_genericPoints_eq ζ').trans (val_genericPoints_eq ζ).symm)
  exact hζ

/-- The translate of the divisor on the complement of `B` is the divisor on the complement of the
translate of `B`, and it differs from the divisor by a principal divisor. -/
theorem exists_unit_complementCycle_translate (B : X.left.Opens) [Nonempty B]
    (t : 𝟙_ (Over (Spec (.of k))) ⟶ splitTorus k M)
    [Nonempty ((ModObj.translate X t).left ⁻¹ᵁ B : X.left.Opens)] :
    ∃ g : X.left.GenericFunctionsˣ, ∀ z,
      complementCycle ((ModObj.translate X t).left ⁻¹ᵁ B) z =
        complementCycle B z + X.left.orderAt (g : X.left.GenericFunctions) z := by
  classical
  obtain ⟨g, hg⟩ := exists_apply_translate_eq_add_orderAt t (isWeilDivisor_complementCycle B)
  refine ⟨g, fun z ↦ (Eq.trans ?_ (hg z))⟩
  have : IsIso (ModObj.translate X t).left :=
    ((Over.forget _).mapIso (ModObj.translateIso X t)).isIso_hom
  have : IsIso ((ModObj.translate X t).left.stalkMap z) := inferInstance
  have hco := Scheme.coheight_apply_of_isIso_stalkMap (ModObj.translate X t).left z
  by_cases h : coheight z = 1 ∧ (ModObj.translate X t).left z ∉ B
  · rw [complementCycle_apply_of_notMem (U := B) (hco.trans h.1) h.2,
      complementCycle_apply_of_notMem (U := (ModObj.translate X t).left ⁻¹ᵁ B) h.1 h.2]
  · have h' (U : X.left.Opens) [Nonempty U] (w : X.left) (hw : ¬(coheight w = 1 ∧ w ∉ U)) :
        complementCycle U w = 0 := by
      by_cases hwU : w ∈ U
      · exact complementCycle_apply_of_mem hwU
      · by_contra h0
        exact hw ⟨isWeilDivisor_complementCycle U h0, hwU⟩
    rw [h' B _ (fun h1 ↦ h ⟨hco.symm.trans h1.1, h1.2⟩), h' _ z h]

/-- The indicator of the prime divisors outside `V` is the divisor on the complement of `V`. -/
private theorem indicator_eq_complementCycle {Y : Scheme.{u}} [IsLocallyNoetherian Y]
    [IsIntegral Y] (V : Y.Opens) [Nonempty V] (z : Y) :
    Set.indicator {w | coheight w = 1 ∧ w ∉ V} (1 : Y → ℤ) z = complementCycle V z := by
  by_cases h : coheight z = 1 ∧ z ∉ V
  · rw [Set.indicator_of_mem (show z ∈ {w | coheight w = 1 ∧ w ∉ V} from h),
      complementCycle_apply_of_notMem h.1 h.2, Pi.one_apply]
  · rw [Set.indicator_of_notMem (show z ∉ {w | coheight w = 1 ∧ w ∉ V} from h)]
    by_cases hz : z ∈ V
    · rw [complementCycle_apply_of_mem hz]
    · by_contra h0
      exact h ⟨isWeilDivisor_complementCycle V (Ne.symm h0), hz⟩

omit [LocallyOfFiniteType X.hom] in
/-- A function regular on `V`, times a high power of a function whose divisor added to `D` is the
divisor on the complement of `V`, is a section of `n D`. -/
theorem exists_forall_isDivisorSection_mul_pow [CompactSpace X.left] (V : X.left.Opens)
    [Nonempty V] {D : AlgebraicCycle X.left ℤ} (g : X.left.GenericFunctionsˣ)
    (hg : ∀ z, complementCycle V z = D z + X.left.orderAt (g : X.left.GenericFunctions) z)
    (b : X.left.GenericFunctionsˣ)
    (hb : ∀ z ∈ V, coheight z = 1 → 0 ≤ X.left.orderAt (b : X.left.GenericFunctions) z) :
    ∃ N : ℕ, ∀ n, N ≤ n → IsDivisorSection (n • D) ⊤
      ((b : X.left.GenericFunctions) * (g : X.left.GenericFunctions) ^ n) := by
  have : IsNoetherian X.left := {}
  have hfin : (principalCycle (b : X.left.GenericFunctions)).support.Finite :=
    Function.locallyFinsupp.finite_support _
  refine ⟨hfin.toFinset.sup fun z ↦
    (-X.left.orderAt (b : X.left.GenericFunctions) z).toNat, fun n hn z _ hz _ ↦ ?_⟩
  have h1 := Scheme.orderAt_units_zpow g n z
  rw [zpow_natCast] at h1
  have h2 := Scheme.orderAt_units_mul b (g ^ n) z
  rw [Units.val_mul, Units.val_pow_eq_pow_val] at h2
  rw [Units.val_pow_eq_pow_val] at h1
  have h3 : (n • D) z = n * D z := by simp
  rw [h2, h1, h3]
  have h4 : (n : ℤ) * X.left.orderAt (g : X.left.GenericFunctions) z + n * D z =
      n * complementCycle V z := by
    rw [hg z]
    ring
  suffices 0 ≤ X.left.orderAt (b : X.left.GenericFunctions) z + n * complementCycle V z by lia
  by_cases hzV : z ∈ V
  · rw [complementCycle_apply_of_mem hzV, mul_zero, add_zero]
    exact hb z hzV hz
  · rw [complementCycle_apply_of_notMem hz hzV, _root_.mul_one]
    by_cases h0 : X.left.orderAt (b : X.left.GenericFunctions) z = 0
    · lia
    · have h5 := (Finset.le_sup (f := fun z ↦
        (-X.left.orderAt (b : X.left.GenericFunctions) z).toNat)
        (hfin.mem_toFinset.2 h0)).trans hn
      lia

omit [IsIntegral X.left] [IsNormal X.left] [IsLocallyNoetherian X.left] [Module.Free ℤ M]
  [Module.Finite ℤ M] in
/-- The functions on an affine open are a finitely generated algebra over the base field. -/
theorem exists_finset_closure_eq_top {V : X.left.Opens} (hV : IsAffineOpen V) :
    ∃ s : Finset Γ(X.left, V), Subring.closure
      (Set.range (fun c ↦ X.hom.appLE ⊤ V le_top ((Scheme.ΓSpecIso (.of k)).inv c)) ∪ s) = ⊤ := by
  have h : (X.hom.appLE ⊤ V le_top).hom.FiniteType :=
    HasRingHomProperty.appLE @LocallyOfFiniteType X.hom inferInstance ⟨⊤, isAffineOpen_top _⟩
      ⟨V, hV⟩ le_top
  algebraize [(X.hom.appLE ⊤ V le_top).hom]
  obtain ⟨s, hs⟩ := h.out
  refine ⟨s, (Subring.eq_top_iff' _).2 fun x ↦ ?_⟩
  have hx : x ∈ Algebra.adjoin Γ(Spec (.of k), ⊤) (s : Set Γ(X.left, V)) := hs ▸ Algebra.mem_top
  induction hx using Algebra.adjoin_induction with
  | mem y hy => exact Subring.subset_closure (Or.inr hy)
  | algebraMap r =>
    refine Subring.subset_closure (Or.inl ⟨(Scheme.ΓSpecIso (.of k)).hom r, ?_⟩)
    change (X.hom.appLE ⊤ V le_top) ((Scheme.ΓSpecIso (.of k)).inv
      ((Scheme.ΓSpecIso (.of k)).hom r)) = _
    exact congrArg (X.hom.appLE ⊤ V le_top) (Iso.hom_inv_id_apply (Scheme.ΓSpecIso (.of k)) r)
  | add y z _ _ hy hz => exact add_mem hy hz
  | mul y z _ _ hy hz => exact mul_mem hy hz

omit [Module.Free ℤ M] [Module.Finite ℤ M] [LocallyOfFiniteType X.hom] [IsNormal X.left]
  [IsLocallyNoetherian X.left] in
/-- The generic point lies in every translate of a nonempty open subscheme. -/
private theorem genericPoint_mem_translate_preimage (B : X.left.Opens) [Nonempty B]
    (t : 𝟙_ (Over (Spec (.of k))) ⟶ splitTorus k M) :
    genericPoint X.left ∈ (ModObj.translate X t).left ⁻¹ᵁ B := by
  have : IsIso (ModObj.translate X t).left :=
    ((Over.forget _).mapIso (ModObj.translateIso X t)).isIso_hom
  have : Surjective (ModObj.translate X t).left := inferInstance
  obtain ⟨⟨y, hy⟩⟩ := ‹Nonempty B›
  obtain ⟨x, hx⟩ := this.surj y
  refine (genericPoint_specializes x).mem_open ((ModObj.translate X t).left ⁻¹ᵁ B).isOpen ?_
  change (ModObj.translate X t).left x ∈ B
  rw [hx]
  exact hy

omit [LocallyOfFiniteType X.hom] [IsNormal X.left] [IsIntegral X.left]
  [IsLocallyNoetherian X.left] [Module.Free ℤ M] [Module.Finite ℤ M] in
/-- Finitely many translates of `B` cover `X`. -/
private theorem exists_iSup_translate_preimage_eq_top [CompactSpace X.left] (B : X.left.Opens)
    (hB : ∀ x : X.left, ∃ t : 𝟙_ (Over (Spec (.of k))) ⟶ splitTorus k M,
      (ModObj.translate X t).left x ∈ B) :
    ∃ (m : ℕ) (t : Fin m → (𝟙_ (Over (Spec (.of k))) ⟶ splitTorus k M)),
      ⨆ i, (ModObj.translate X (t i)).left ⁻¹ᵁ B = ⊤ := by
  obtain ⟨T, hT⟩ := isCompact_univ.elim_finite_subcover
    (fun t : 𝟙_ (Over (Spec (.of k))) ⟶ splitTorus k M ↦
      (((ModObj.translate X t).left ⁻¹ᵁ B : X.left.Opens) : Set X.left))
    (fun t ↦ ((ModObj.translate X t).left ⁻¹ᵁ B).isOpen)
    (fun x _ ↦ Set.mem_iUnion.2 (hB x))
  refine ⟨T.card, fun i ↦ (T.equivFin.symm i).1, eq_top_iff.2 fun x _ ↦
    TopologicalSpace.Opens.mem_iSup.2 ?_⟩
  obtain ⟨t', ht', hx⟩ := Set.mem_iUnion₂.1 (hT (Set.mem_univ x))
  refine ⟨T.equivFin ⟨t', ht'⟩, ?_⟩
  change (ModObj.translate X (T.equivFin.symm (T.equivFin ⟨t', ht'⟩)).1).left x ∈ B
  rw [T.equivFin.symm_apply_apply]
  exact hx

omit [LocallyOfFiniteType X.hom] in
/-- A function regular on `V`, times a high power of the section defining `V`, is a section of
`n D`, for any rational function with the germs of the given function. -/
private theorem exists_forall_isDivisorSection_germ_mul_pow [CompactSpace X.left]
    (V : X.left.Opens) [Nonempty V] {D : AlgebraicCycle X.left ℤ}
    (g : X.left.GenericFunctionsˣ)
    (hg : ∀ z, complementCycle V z = D z + X.left.orderAt (g : X.left.GenericFunctions) z)
    (b : Γ(X.left, V)) (v : X.left.GenericFunctions)
    (hv : ∀ (ζ : genericPoints X.left) (h : ζ.1 ∈ V), X.left.presheaf.germ V ζ.1 h b = v ζ) :
    ∃ N : ℕ, ∀ n, N ≤ n →
      IsDivisorSection (n • D) ⊤ (v * (g : X.left.GenericFunctions) ^ n) := by
  by_cases h0 : v = 0
  · exact ⟨0, fun n _ z _ _ h ↦ absurd (by rw [h0, zero_mul]; rfl) h⟩
  obtain ⟨w, hw⟩ := isUnit_genericFunctions_of_ne_zero h0
  have h := exists_forall_isDivisorSection_mul_pow (X := X) V g hg w fun z hz hz1 ↦ by
    rw [hw]
    exact (Scheme.exists_section_iff_forall_orderAt_nonneg V v).1 ⟨b, hv⟩ z hz hz1
  rwa [hw] at h

/-- A common positive bound for finitely many finite families of natural numbers. -/
private theorem exists_pos_forall_le {I : Type*} [Finite I] {α : I → Type*}
    (N : ∀ i, α i → ℕ) (s : ∀ i, Finset (α i)) : ∃ n, 0 < n ∧ ∀ i, ∀ a ∈ s i, N i a ≤ n := by
  have := Fintype.ofFinite I
  exact ⟨(Finset.univ.sup fun i ↦ (s i).sup (N i)) + 1, Nat.succ_pos _, fun i _ ha ↦
    ((Finset.le_sup ha).trans (Finset.le_sup (f := fun i ↦ (s i).sup (N i))
      (Finset.mem_univ i))).trans (Nat.le_succ _)⟩

omit [LocallyOfFiniteType X.hom] in
/-- The order of the `n`-th power of the section defining `V`. -/
private theorem orderAt_pow_add_mul_complementCycle (B V : X.left.Opens) [Nonempty B]
    [Nonempty V] (g : X.left.GenericFunctionsˣ)
    (hg : ∀ z, complementCycle V z =
      complementCycle B z + X.left.orderAt (g : X.left.GenericFunctions) z) (n : ℕ) (z : X.left) :
    X.left.orderAt ((g ^ n : X.left.GenericFunctionsˣ) : X.left.GenericFunctions) z +
        n * complementCycle B z =
      n * Set.indicator {w | coheight w = 1 ∧ w ∉ V} 1 z := by
  have h1 := Scheme.orderAt_units_zpow g n z
  rw [zpow_natCast] at h1
  rw [indicator_eq_complementCycle, hg z, h1]
  ring

/-- **Lemma 1, the ample sheaf**: there are `n`, finitely many affine opens `V i` covering `X`, and
sections `G i` of `n D` with non-vanishing locus `V i` such that the generators of `Γ(V i)` become
sections of `n D` after multiplication by `G i`. -/
theorem exists_sections_of_forall_translate_mem [CompactSpace X.left] (B : X.left.Opens)
    [Nonempty B] (hBaff : IsAffineOpen B)
    (hB : ∀ x : X.left, ∃ t : 𝟙_ (Over (Spec (.of k))) ⟶ splitTorus k M,
      (ModObj.translate X t).left x ∈ B) :
    ∃ (n m : ℕ) (V : Fin m → X.left.Opens) (G : Fin m → X.left.GenericFunctionsˣ)
      (s : (i : Fin m) → Finset Γ(X.left, V i)),
      0 < n ∧ (⨆ i, V i = ⊤) ∧ (∀ i, IsAffineOpen (V i)) ∧ (∀ i, genericPoint X.left ∈ V i) ∧
      (∀ i z, X.left.orderAt (G i : X.left.GenericFunctions) z + n * complementCycle B z =
        n * Set.indicator {w | coheight w = 1 ∧ w ∉ V i} 1 z) ∧
      (∀ i, IsDivisorSection (n • complementCycle B) ⊤ (G i : X.left.GenericFunctions)) ∧
      (∀ i, Subring.closure (Set.range (fun c ↦
        X.hom.appLE ⊤ (V i) le_top ((Scheme.ΓSpecIso (.of k)).inv c)) ∪ s i) = ⊤) ∧
      ∀ i, ∀ b ∈ s i, ∀ (u : X.left.GenericFunctions)
        (_ : ∀ (ζ : genericPoints X.left) (h : ζ.1 ∈ V i), X.left.presheaf.germ (V i) ζ.1 h b =
            u ζ),
        IsDivisorSection (n • complementCycle B) ⊤ (u * (G i : X.left.GenericFunctions)) := by
  classical
  have htr (t : 𝟙_ (Over (Spec (.of k))) ⟶ splitTorus k M) : IsIso (ModObj.translate X t).left :=
    ((Over.forget _).mapIso (ModObj.translateIso X t)).isIso_hom
  obtain ⟨m, t, hcov⟩ := exists_iSup_translate_preimage_eq_top (M := M) B hB
  set V : Fin m → X.left.Opens := fun i ↦ (ModObj.translate X (t i)).left ⁻¹ᵁ B
  have hne (i) : genericPoint X.left ∈ V i := genericPoint_mem_translate_preimage B (t i)
  have hVne (i) : Nonempty (V i) := ⟨⟨_, hne i⟩⟩
  have hVaff (i) : IsAffineOpen (V i) := hBaff.preimage_of_isIso _
  choose g hg using fun i ↦ exists_unit_complementCycle_translate B (t i)
  choose s hs using fun i ↦ exists_finset_closure_eq_top (X := X) (hVaff i)
  -- the generators as rational functions
  have hgen (i) (ζ : genericPoints X.left) : ζ.1 ∈ V i :=
    Eq.mpr (congrArg (· ∈ V i) (val_genericPoints_eq ζ)) (hne i)
  let ρ (i) (b : Γ(X.left, V i)) : X.left.GenericFunctions := fun ζ ↦
    X.left.presheaf.germ (V i) ζ.1 (hgen i ζ) b
  choose N hN using fun i (b : Γ(X.left, V i)) ↦
    exists_forall_isDivisorSection_germ_mul_pow (V i) (g i) (hg i) b (ρ i b) fun _ _ ↦ rfl
  have hone (i) : ρ i 1 = 1 := funext fun ζ ↦ map_one _
  -- a common exponent
  obtain ⟨n, hn0, hn⟩ := exists_pos_forall_le N fun i ↦ insert 1 (s i)
  refine ⟨n, m, V, fun i ↦ g i ^ n, s, hn0, hcov, hVaff, hne,
    fun i z ↦ orderAt_pow_add_mul_complementCycle B (V i) (g i) (hg i) n z, fun i ↦ ?_, hs,
    fun i b hb u hu ↦ ?_⟩
  · have h := hN i 1 n (hn i 1 (Finset.mem_insert_self _ _))
    rwa [hone, _root_.one_mul, ← Units.val_pow_eq_pow_val] at h
  · have h := hN i b n (hn i b (Finset.mem_insert_of_mem hb))
    have hu' : u = ρ i b := funext fun ζ ↦ (hu ζ (hgen i ζ)).symm
    rwa [hu', Units.val_pow_eq_pow_val]

end DCAG.Toric
