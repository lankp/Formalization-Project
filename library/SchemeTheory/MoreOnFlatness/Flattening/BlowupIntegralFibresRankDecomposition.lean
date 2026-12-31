/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Flatness/Flattening/BlowupIntegralFibresRankDecomposition.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library.
-/
module

public import SchemeTheory.MoreOnFlatness.Flattening.BlowupIntegralFibresConstantRank
public import SchemeTheory.MoreOnFlatness.Flattening.BlowupIntegralFibresFlattening

/-!
# Flattening for families with geometrically integral fibres: finitely many ranks

## Main definitions

* `AlgebraicGeometry.FlatteningSituation.rankBase`: the open of the points of `S` over which `F` is
  finite locally free of rank `a` near some point.
* `AlgebraicGeometry.FlatteningSituation.HasRankIn`: the ranks of `F` near the generic points of the
  fibres over `U` lie in a given finite set.

## Main results

* `AlgebraicGeometry.FlatteningSituation.isSolvable_of_hasRankIn`: the flattening problem is
  solvable if these ranks lie in a finite set.

## References

* [Stacks Project, Tag 080P](https://stacks.math.columbia.edu/tag/080P)
* [Stacks Project, Tag 0811](https://stacks.math.columbia.edu/tag/0811)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace

universe u

namespace AlgebraicGeometry

/-- If `F` is finite locally free of rank `a` near a point of the fibre through `x`, and the closure
of `x` contains this fibre, then `F` is finite locally free of rank `a` near `x`. -/
theorem freeAtPointOfRank_of_fibre {X S : Scheme.{u}} (f : X ⟶ S) (F : X.Modules)
    (x x' : X) (hx' : f.base x' = f.base x) (hgen : f.base ⁻¹' {f.base x} ⊆ closure {x})
    (a : ℕ) (h : FreeAtPointOfRank F x' a) : FreeAtPointOfRank F x a := by
  obtain ⟨W, hx'W, hdata⟩ := h
  refine ⟨W, ?_, hdata⟩
  obtain ⟨y, hyW, hy⟩ := mem_closure_iff.mp (hgen hx') (W : Set X) W.2 hx'W
  rw [Set.mem_singleton_iff] at hy
  exact hy ▸ hyW

namespace FlatteningSituation

variable (D : FlatteningSituation.{u})

/-! ### The rank loci -/

/-- The open of the points of `X` near which `F` is finite locally free of rank `a`. -/
def rankLocus (a : ℕ) : D.X.Opens :=
  ⟨{x : D.X | FreeAtPointOfRank D.F x a}, isOpen_setOf_freeAtPointOfRank D.F a⟩

/-- The image in `S` of the open where `F` is finite locally free of rank `a`, as an open of `S`. -/
def rankBase (a : ℕ) : D.S.Opens :=
  have := D.finitePresentation.locallyOfFinitePresentation
  have : UniversallyOpen D.f := UniversallyOpen.of_flat D.f
  ⟨D.f.base '' (D.rankLocus a : Set D.X), D.f.isOpenMap _ (D.rankLocus a).2⟩

/-- Let the closure of `x` contain its fibre.  The image of `x` lies in `rankBase a` if and only if
`F` is finite locally free of rank `a` near `x`. -/
theorem mem_rankBase_iff (a : ℕ) (x : D.X)
    (hgen : D.f.base ⁻¹' {D.f.base x} ⊆ closure {x}) :
    D.f.base x ∈ D.rankBase a ↔ FreeAtPointOfRank D.F x a := by
  refine ⟨fun h ↦ ?_, fun h ↦ ⟨x, h, rfl⟩⟩
  obtain ⟨x', hx', hfx'⟩ := h
  exact freeAtPointOfRank_of_fibre D.f D.F x x' hfx' hgen a hx'

/-! ### The occurring ranks -/

/-- The ranks of `F` near the points over `U` whose closure contains their fibre lie in `A`. -/
def HasRankIn (A : Finset ℕ) : Prop :=
  ∀ x : D.X, D.f.base x ∈ D.U → D.f.base ⁻¹' {D.f.base x} ⊆ closure {x} →
    ∀ r : ℕ, FreeAtPointOfRank D.F x r → r ∈ A

/-- If at most one rank occurs near the generic points of the fibres over `U`, then the situation is
solvable. -/
theorem isSolvable_of_card_le_one (A : Finset ℕ) (hcard : A.card ≤ 1) (hA : D.HasRankIn A) :
    D.IsSolvable := by
  by_cases hex : ∃ x : D.X, D.f.base x ∈ D.U ∧ D.f.base ⁻¹' {D.f.base x} ⊆ closure {x}
  · obtain ⟨x₀, h1, h2⟩ := hex
    obtain ⟨r, hr⟩ := D.free_at_generic x₀ h1 h2
    refine D.isSolvable_of_constantRank r fun x hx hgen ↦ ?_
    obtain ⟨r', hr'⟩ := D.free_at_generic x hx hgen
    have hrr : r' = r :=
      Finset.card_le_one.mp hcard r' (hA x hx hgen r' hr') r (hA x₀ h1 h2 r hr)
    exact hrr ▸ hr'
  · exact D.isSolvable_of_constantRank 0 fun x hx hgen ↦ absurd ⟨x, hx, hgen⟩ hex

/-! ### Generic points of the fibres over an open of a blowup -/

/-- Let `z` be a point of the strict transform over an open `Z` of a `U`-admissible blowup that lies
over `U` and whose closure contains its fibre.  Then `z` lies over a point of `X` over `U` whose
closure contains its fibre, and if `F` is finite locally free of rank `r` near this point, then so
is the strict transform near `z`. -/
theorem exists_point_of_restrict_transform (K : D.S.IdealSheafData)
    (hK : FinitePresentation K.subschemeι)
    (hKU : Disjoint (D.U : Set D.S) (K.support : Set D.S))
    (Z : (blowUp K).Opens) (hZ : IsCompact (Z : Set (blowUp K)))
    (z : ((D.transform K hK hKU).restrict Z hZ).X)
    (hz : ((D.transform K hK hKU).restrict Z hZ).f.base z ∈
      ((D.transform K hK hKU).restrict Z hZ).U)
    (hgen : ((D.transform K hK hKU).restrict Z hZ).f.base ⁻¹'
      {((D.transform K hK hKU).restrict Z hZ).f.base z} ⊆ closure {z}) :
    ∃ (x : D.X) (w : blowUp K), D.f.base x ∈ D.U ∧ w ∈ Z ∧
      D.f.base x = (blowUpToBase K).base w ∧
      D.f.base ⁻¹' {D.f.base x} ⊆ closure {x} ∧
      ∀ r : ℕ, FreeAtPointOfRank D.F x r →
        FreeAtPointOfRank ((D.transform K hK hKU).restrict Z hZ).F z r := by
  set D₂ := D.transform K hK hKU with hD₂
  obtain ⟨h1, h2, heq⟩ := D₂.mem_and_fibre_subset_closure_pullback Z z hz hgen
  obtain ⟨x, k1, k2, keq, k3⟩ := D.exists_point_of_strictTransform K
    ((pullback.fst D₂.f Z.ι).base z) h1 h2
  refine ⟨x, Z.ι.base ((pullback.snd D₂.f Z.ι).base z), k1,
    ((pullback.snd D₂.f Z.ι).base z).2, ?_, k2, fun r hr ↦ ?_⟩
  · rw [keq]
    exact congrArg (fun t ↦ (blowUpToBase K).base t) heq
  · exact freeAtPointOfRank_pullback (pullback.fst D₂.f Z.ι) D₂.F z r (k3 r hr)

/-! ### Separation of the ranks -/

/-- A quasi-compact open that is the union of two disjoint opens has quasi-compact parts. -/
private theorem isCompact_of_disjoint_of_sup_eq {T : Type*} [TopologicalSpace T] {U P Q : Opens T}
    (hU : IsCompact (U : Set T)) (hPQ : Disjoint P Q) (h : P ⊔ Q = U) : IsCompact (P : Set T) := by
  have hd := Set.disjoint_left.mp (Opens.coe_disjoint.mpr hPQ)
  rw [show (P : Set T) = (U : Set T) \ Q from Set.ext fun x ↦ ⟨fun hx ↦ ⟨h.le (Or.inl hx), hd hx⟩,
    fun hx ↦ (h.ge hx.1).resolve_right hx.2⟩]
  exact hU.diff Q.2

/-- Let `S` be quasi-compact and quasi-separated and `U` a quasi-compact open that is the union of
two disjoint opens `P` and `Q`.  Some `U`-admissible blowup is the union of two disjoint
quasi-compact opens whose points over `U` lie over `P` and over `Q`. -/
private theorem exists_centre_disjoint_open_cover {S : Scheme.{u}} [CompactSpace S]
    [QuasiSeparatedSpace S] {U P Q : S.Opens} (hU : IsCompact (U : Set S)) (hPQ : Disjoint P Q)
    (h : P ⊔ Q = U) :
    ∃ K : S.IdealSheafData, FinitePresentation K.subschemeι ∧
      Disjoint (U : Set S) (K.support : Set S) ∧ ∃ Z₁ Z₂ : (blowUp K).Opens,
        IsCompact (Z₁ : Set (blowUp K)) ∧ IsCompact (Z₂ : Set (blowUp K)) ∧ Z₁ ⊔ Z₂ = ⊤ ∧
          (∀ w ∈ Z₁, blowUpToBase K w ∈ U → blowUpToBase K w ∈ P) ∧
            ∀ w ∈ Z₂, blowUpToBase K w ∈ U → blowUpToBase K w ∈ Q := by
  obtain ⟨S', b, Z₁, Z₂, hb, hd, hZ, hP, hQ⟩ :=
    DCAG.Blowup.exists_admissibleBlowup_disjoint_open_cover S P Q
      (isCompact_of_disjoint_of_sup_eq hU hPQ h)
      (isCompact_of_disjoint_of_sup_eq hU hPQ.symm (sup_comm P Q ▸ h)) hPQ
  rw [h] at hb
  obtain ⟨K, hK, hKU, e, he⟩ := (DCAG.Blowup.isAdmissibleBlowup_iff U b).mp hb
  have := isProper_blowUpToBase_of_fg K ((finitePresentation_subschemeι_iff_isFiniteType K).mp hK)
  have : CompactSpace (blowUp K) := QuasiCompact.compactSpace_of_compactSpace (blowUpToBase K)
  have hd' : Disjoint (e.inv ⁻¹ᵁ Z₁) (e.inv ⁻¹ᵁ Z₂) :=
    Opens.coe_disjoint.mp ((Opens.coe_disjoint.mpr hd).preimage e.inv)
  have hZ' : e.inv ⁻¹ᵁ Z₁ ⊔ e.inv ⁻¹ᵁ Z₂ = ⊤ :=
    eq_top_iff.mpr fun w _ ↦ hZ.ge (Opens.mem_top (e.inv w))
  have hbw (w) : b (e.inv w) = blowUpToBase K w := by
    rw [← Scheme.Hom.comp_apply, ← he, e.inv_hom_id_assoc]
  have hd₀ := Set.disjoint_left.mp (Opens.coe_disjoint.mpr hd)
  refine ⟨K, hK, hKU, _, _, isCompact_of_disjoint_of_sup_eq (U := ⊤) isCompact_univ hd' hZ',
    isCompact_of_disjoint_of_sup_eq (U := ⊤) isCompact_univ hd'.symm ((sup_comm _ _).trans hZ'),
    hZ',
    fun w hw hwU ↦ (h.ge hwU).resolve_right fun hwQ ↦ hd₀ hw (hQ ?_),
    fun w hw hwU ↦ (h.ge hwU).resolve_left fun hwP ↦ hd₀ (hP ?_) hw⟩
  · exact (congrArg (· ∈ Q) (hbw w)).mpr hwQ
  · exact (congrArg (· ∈ P) (hbw w)).mpr hwP

/-- Let the ranks of `F` near the generic points of the fibres over `U` lie in `A`.  Then `U` is the
union of two disjoint opens, over which these ranks are `a` and lie in `A ∖ {a}`. -/
private theorem exists_opens_rank (A : Finset ℕ) (hA : D.HasRankIn A) (a : ℕ) :
    ∃ P Q : D.S.Opens, Disjoint P Q ∧ P ⊔ Q = D.U ∧
      (∀ x, D.f x ∈ P → D.f ⁻¹' {D.f x} ⊆ closure {x} → FreeAtPointOfRank D.F x a) ∧
        ∀ x, D.f x ∈ Q → D.f ⁻¹' {D.f x} ⊆ closure {x} →
          ∃ b ∈ A.erase a, FreeAtPointOfRank D.F x b := by
  have hQ (x) (hx : D.f x ∈ ⨆ b : (A.erase a : Finset ℕ), D.rankBase b)
      (hgen : D.f ⁻¹' {D.f x} ⊆ closure {x}) : ∃ b ∈ A.erase a, FreeAtPointOfRank D.F x b := by
    obtain ⟨b, hb⟩ := Opens.mem_iSup.mp hx
    exact ⟨b, b.2, (D.mem_rankBase_iff b x hgen).mp hb⟩
  refine ⟨D.U ⊓ D.rankBase a, D.U ⊓ ⨆ b : (A.erase a : Finset ℕ), D.rankBase b, ?_, ?_,
    fun x hx hgen ↦ (D.mem_rankBase_iff a x hgen).mp hx.2, fun x hx ↦ hQ x hx.2⟩
  · refine Opens.coe_disjoint.mp (Set.disjoint_left.mpr fun u hP hu ↦ ?_)
    obtain ⟨x, rfl, hx⟩ := exists_fibre_dense_preimage D.f u
    obtain ⟨b, hb, h⟩ := hQ x hu.2 hx
    exact (Finset.mem_erase.mp hb).1
      (freeAtPointOfRank_unique D.F h ((D.mem_rankBase_iff a x hx).mp hP.2))
  · refine le_antisymm (sup_le inf_le_left inf_le_left) fun u hu ↦ ?_
    obtain ⟨x, rfl, hx⟩ := exists_fibre_dense_preimage D.f u
    obtain ⟨r, hr⟩ := D.free_at_generic x hu hx
    have hb := (D.mem_rankBase_iff r x hx).mpr hr
    by_cases hra : r = a
    · exact Or.inl ⟨hu, hra ▸ hb⟩
    · exact Or.inr ⟨hu, Opens.mem_iSup.mpr ⟨⟨r, Finset.mem_erase.mpr ⟨hra, hA x hu hx r hr⟩⟩, hb⟩⟩

/-- If the ranks of `F` near the generic points of the fibres over `U` lie in a finite set, then the
situation is solvable. -/
theorem isSolvable_of_hasRankIn : ∀ (n : ℕ) (E : FlatteningSituation.{u}) (A : Finset ℕ),
    A.card ≤ n → E.HasRankIn A → E.IsSolvable := by
  intro n
  induction n with
  | zero => exact fun E A hcard hA ↦ E.isSolvable_of_card_le_one A (hcard.trans (by norm_num)) hA
  | succ n ih =>
    intro E A hcard hA
    by_cases hle : A.card ≤ 1
    · exact E.isSolvable_of_card_le_one A hle hA
    obtain ⟨a, haA⟩ : A.Nonempty := Finset.card_pos.mp (by lia)
    obtain ⟨P, Q, hPQ, hU, hP, hQ⟩ := E.exists_opens_rank A hA a
    obtain ⟨K, hK, hKU, Z₁, Z₂, hZ₁, hZ₂, hZ, hZP, hZQ⟩ :=
      exists_centre_disjoint_open_cover E.compact_U hPQ hU
    refine E.problem.isSolvable_of_transform K hK hKU (E.isSolvable_transform K hK hKU ?_)
    let E₂ := E.transform K hK hKU
    refine StrictTransformProblem.isSolvable_of_local E₂.problem
      (fun F hF ↦ E₂.freeOnSurjectiveOpen_local F (by rw [hF])) fun y ↦ ?_
    rcases hZ.ge (Opens.mem_top y) with hy | hy
    · refine ⟨Z₁, hZ₁, hy, E₂.isSolvable_restrict Z₁ hZ₁
        ((E₂.restrict Z₁ hZ₁).isSolvable_of_constantRank a fun z hz hgen ↦ ?_)⟩
      obtain ⟨x, w, hxU, hw, hxw, hx, h⟩ :=
        E.exists_point_of_restrict_transform K hK hKU Z₁ hZ₁ z hz hgen
      exact h a (hP x (hxw ▸ hZP w hw (hxw ▸ hxU)) hx)
    · refine ⟨Z₂, hZ₂, hy, E₂.isSolvable_restrict Z₂ hZ₂ (ih (E₂.restrict Z₂ hZ₂) (A.erase a)
        (by rw [Finset.card_erase_of_mem haA]; lia) fun z hz hgen r hr ↦ ?_)⟩
      obtain ⟨x, w, hxU, hw, hxw, hx, h⟩ :=
        E.exists_point_of_restrict_transform K hK hKU Z₂ hZ₂ z hz hgen
      obtain ⟨b, hb, hxb⟩ := hQ x (hxw ▸ hZQ w hw (hxw ▸ hxU)) hx
      exact freeAtPointOfRank_unique _ hr (h b hxb) ▸ hb

/-- Only finitely many ranks occur near the generic points of the fibres over `U`. -/
theorem exists_hasRankIn : ∃ A : Finset ℕ, D.HasRankIn A := by
  have h : (D.U : Set D.S) ⊆ ⋃ a : ℕ, (D.rankBase a : Set D.S) := fun u hu ↦ by
    obtain ⟨x, rfl, hx⟩ := exists_fibre_dense_preimage D.f u
    obtain ⟨r, hr⟩ := D.free_at_generic x hu hx
    exact Set.mem_iUnion.mpr ⟨r, (D.mem_rankBase_iff r x hx).mpr hr⟩
  obtain ⟨A, hA⟩ := D.compact_U.elim_finite_subcover _ (fun a ↦ (D.rankBase a).2) h
  refine ⟨A, fun x hx hgen r hr ↦ ?_⟩
  obtain ⟨a, ha, hxa⟩ := Set.mem_iUnion₂.mp (hA hx)
  exact freeAtPointOfRank_unique D.F hr ((D.mem_rankBase_iff a x hgen).mp hxa) ▸ ha

end FlatteningSituation

end AlgebraicGeometry
