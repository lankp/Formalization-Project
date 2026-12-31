/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Size/OpenCover.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Mathlib.AlgebraicGeometry.Limits
public import Preliminaries.SetTheory.Basic
import Mathlib.RingTheory.Localization.Cardinality

/-!
# The size of a scheme and open coverings

## Main results

* `AlgebraicGeometry.Scheme.size_le_of_affineCover`: a cardinal that bounds the number of members of
  an affine open covering and their rings of sections bounds the size.
* `AlgebraicGeometry.Scheme.size_le_of_iSup_eq_top`: the bound by the sizes of the members of an
  open covering.
* `AlgebraicGeometry.Scheme.size_coe_opens_le`: an open subscheme is not larger than the scheme.
* `AlgebraicGeometry.Scheme.size_congr`: isomorphic schemes have the same size.
* `AlgebraicGeometry.schemeSize_coproduct_le`: a coproduct of at most `κ` schemes of size at most
  `κ` has size at most `κ`.

## References

* [Stacks Project, Tag 000Q](https://stacks.math.columbia.edu/tag/000Q)
-/

@[expose] public section

open Cardinal CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace

universe u

namespace Cardinal

/-- A set `α` has at most `max ℵ₀ #α` finite subsets. -/
lemma mk_finset_le_max (α : Type u) : #(Finset α) ≤ max ℵ₀ #α := by
  rcases finite_or_infinite α with h | h
  · exact (lt_aleph0_of_finite _).le.trans (le_max_left _ _)
  · exact (mk_finset_of_infinite α).trans_le (le_max_right _ _)

/-- A sum of at most `κ` cardinals that are at most an infinite cardinal `κ` is at most `κ`. -/
lemma sum_le_of_mk_le_of_forall_le {J : Type u} {c : J → Cardinal.{u}} {κ : Cardinal.{u}}
    (hκ0 : ℵ₀ ≤ κ) (hJ : #J ≤ κ) (hc : ∀ j, c j ≤ κ) : Cardinal.sum c ≤ κ :=
  ((sum_le_sum _ _ hc).trans_eq (sum_const' J κ)).trans
    ((mul_le_mul' hJ le_rfl).trans_eq (mul_eq_self hκ0))

/-- A finite product of cardinals that are at most an infinite cardinal `κ` is at most `κ`. -/
lemma prod_le_of_le_of_aleph0_le
    {ι : Type u} (s : Finset ι) (c : ι → Cardinal.{u}) (κ : Cardinal.{u})
    (hκ : ℵ₀ ≤ κ) (h : ∀ i ∈ s, c i ≤ κ) :
    ∏ i ∈ s, c i ≤ κ :=
  Finset.prod_induction c (· ≤ κ)
    (fun _ _ ha hb ↦ (mul_le_mul' ha hb).trans_eq (mul_eq_self hκ)) (one_le_aleph0.trans hκ) h

end Cardinal

namespace AlgebraicGeometry

/-! ### Sections -/

/-- Let the opens `U i ⊆ V` cover `V`. A section over `V` is determined by its restrictions to the
`U i`. -/
theorem Scheme.sections_restrict_injective_of_cover (X : Scheme.{u}) {ι : Type u}
    (U : ι → X.Opens) (V : X.Opens) (hle : ∀ i, U i ≤ V) (hcov : ∀ x ∈ V, ∃ i, x ∈ U i) :
    Function.Injective
      (fun (s : Γ(X, V)) (i : ι) ↦ X.presheaf.map (op (homOfLE (hle i))) s) :=
  fun _ _ h ↦ X.IsSheaf.section_ext fun p hp ↦
    (hcov p hp).elim fun i hpi ↦ ⟨U i, hle i, hpi, congrFun h i⟩

/-- Let `W` be the union of finitely many opens `D i`, and `κ` an infinite cardinal. If
`#Γ(P, D i) ≤ κ` for all `i`, then `#Γ(P, W) ≤ κ`. -/
lemma Scheme.mk_sections_le_of_eq_iSup {P : Scheme.{u}} {W : P.Opens} {ι : Type u}
    [Finite ι] {D : ι → P.Opens} (hDcov : W = ⨆ i, D i) {κ : Cardinal.{u}} (hκ0 : ℵ₀ ≤ κ)
    (hDcard : ∀ i, #Γ(P, D i) ≤ κ) : #Γ(P, W) ≤ κ := by
  have := Fintype.ofFinite ι
  refine (mk_le_of_injective (P.sections_restrict_injective_of_cover D W
    (fun i ↦ hDcov ▸ le_iSup D i) fun x hx ↦ Opens.mem_iSup.mp (hDcov ▸ hx))).trans ?_
  rw [mk_pi, prod_eq_of_fintype, lift_id]
  exact prod_le_of_le_of_aleph0_le _ _ κ hκ0 fun i _ ↦ hDcard i

/-- The global sections of the open subscheme `U` of `X` have the cardinality of the sections of
`X` over `U`. -/
theorem Scheme.mk_sections_coe_opens (X : Scheme.{u}) (U : X.Opens) :
    #Γ((↑U : Scheme.{u}), ⊤) = #Γ(X, U) :=
  mk_congr U.topIso.commRingCatIsoToRingEquiv.toEquiv

/-! ### Affine opens -/

/-- Let `W` be an affine open covering of a scheme `P`. The basic opens of its members form a basis
of the topology of `P`. -/
lemma Scheme.isBasis_basicOpen_of_iSup_eq_top {P : Scheme.{u}} {I : Type u}
    (W : I → P.affineOpens) (hW : (⨆ i, (W i).1) = ⊤) :
    Opens.IsBasis (Set.range fun c : Σ i, Γ(P, (W i).1) ↦ P.basicOpen c.2) := by
  rw [Opens.isBasis_iff_nbhd]
  intro U x hxU
  obtain ⟨i, hxi⟩ := Opens.mem_iSup.mp (hW.ge (Opens.mem_top x))
  obtain ⟨a, hale, hxa⟩ := (W i).2.exists_basicOpen_le (V := U ⊓ (W i).1) ⟨x, hxU, hxi⟩ hxi
  exact ⟨P.basicOpen a, ⟨⟨i, a⟩, rfl⟩, hxa, hale.trans inf_le_left⟩

/-- Let `κ` be an infinite cardinal. A scheme whose topology has a basis with at most `κ` members
has at most `κ` affine opens. -/
lemma Scheme.mk_affineOpens_le_of_isBasis {P : Scheme.{u}} {ℬ : Set P.Opens}
    (hℬbasis : Opens.IsBasis ℬ) {κ : Cardinal.{u}} (hκ0 : ℵ₀ ≤ κ) (hℬcard : #ℬ ≤ κ) :
    #P.affineOpens ≤ κ := by
  choose Us hsub hfin hU using fun U : P.affineOpens ↦
    hℬbasis.exists_finite_of_isCompact U.2.isCompact
  have hpre (U : P.affineOpens) : (Subtype.val ⁻¹' Us U : Set ℬ).Finite :=
    (hfin U).preimage Subtype.val_injective.injOn
  refine (mk_le_of_injective (f := fun U ↦ (hpre U).toFinset) fun U₁ U₂ h ↦ ?_).trans
    ((mk_finset_le_max ℬ).trans (max_le hκ0 hℬcard))
  have h' : (Subtype.val ⁻¹' Us U₁ : Set ℬ) = Subtype.val ⁻¹' Us U₂ := by simpa using h
  have himg (U : P.affineOpens) : Subtype.val '' (Subtype.val ⁻¹' Us U : Set ℬ) = Us U := by
    simpa using hsub U
  exact Subtype.ext (by rw [hU U₁, hU U₂, ← himg U₁, ← himg U₂, h'])

/-! ### Bounds for the size -/

/-- An infinite cardinal that bounds the number of affine opens of `X` and the cardinality of
their rings of sections bounds the size of `X`. -/
theorem Scheme.size_le_of_bounds {X : Scheme.{u}} {c : Cardinal.{u}} (h0 : ℵ₀ ≤ c)
    (h1 : #X.affineOpens ≤ c) (h2 : ∀ U : X.affineOpens, #Γ(X, U.1) ≤ c) :
    X.size ≤ c :=
  max_le h0 (max_le h1 (ciSup_le' h2))

/-- Let `κ` be an infinite cardinal. If `X` has a covering by at most `κ` affine opens whose rings
of sections have cardinality at most `κ`, then the size of `X` is at most `κ`. -/
theorem Scheme.size_le_of_affineCover {X : Scheme.{u}} {I : Type u} (W : I → X.affineOpens)
    (hW : ⨆ i, (W i).1 = ⊤) {κ : Cardinal.{u}} (hκ : ℵ₀ ≤ κ) (hI : #I ≤ κ)
    (hΓ : ∀ i, #Γ(X, (W i).1) ≤ κ) : X.size ≤ κ := by
  have hB := Scheme.isBasis_basicOpen_of_iSup_eq_top W hW
  refine Scheme.size_le_of_bounds hκ (Scheme.mk_affineOpens_le_of_isBasis hB hκ ?_) fun U ↦ ?_
  · refine mk_range_le.trans ?_
    rw [mk_sigma]
    exact sum_le_of_mk_le_of_forall_le hκ hI hΓ
  · obtain ⟨Us, hUs, hfin, hU⟩ := hB.exists_finite_of_isCompact U.2.isCompact
    have := hfin.to_subtype
    refine Scheme.mk_sections_le_of_eq_iSup (D := (Subtype.val : Us → X.Opens))
      (by rw [hU, sSup_eq_iSup']) hκ fun B ↦ ?_
    obtain ⟨⟨i, a⟩, ha⟩ := hUs B.2
    have := (W i).2.isLocalization_basicOpen a
    rw [← ha]
    exact (IsLocalization.cardinalMk_le (Submonoid.powers a)).trans (hΓ i)

/-- Let `X` be covered by open subschemes `S i`, for `i` in a nonempty set `I`. Then
`size X ≤ max #I (⨆ i, size (S i))`. -/
@[stacks 000Q]
theorem Scheme.size_le_of_iSup_eq_top {X : Scheme.{u}} {I : Type u} [Nonempty I]
    (S : I → X.Opens) (hcov : ⨆ i, S i = ⊤) :
    Scheme.size X ≤ max #I (⨆ i, Scheme.size (S i : Scheme)) := by
  have hle (i : I) : (S i : Scheme).size ≤ max #I (⨆ i, Scheme.size (S i : Scheme)) :=
    (le_ciSup (f := fun i ↦ (S i : Scheme).size) bddAbove_of_small i).trans (le_max_right _ _)
  have h0 := (Scheme.aleph0_le_size _).trans (hle (Classical.arbitrary I))
  let W (p : Σ i, (S i : Scheme).affineOpens) : X.affineOpens :=
    ⟨(S p.1).ι ''ᵁ p.2.1, p.2.2.image_of_isOpenImmersion _⟩
  refine Scheme.size_le_of_affineCover W (eq_top_iff.2 fun x _ ↦ ?_) h0 ?_ fun p ↦
    (Scheme.mk_sections_le_size (S p.1 : Scheme) p.2).trans (hle p.1)
  · obtain ⟨i, hi⟩ := Opens.mem_iSup.mp (hcov.ge (Opens.mem_top x))
    obtain ⟨V, hV, hxV, -⟩ := exists_isAffineOpen_mem_and_subset (X := (S i : Scheme))
      (x := ⟨x, hi⟩) (U := ⊤) trivial
    exact Opens.mem_iSup.2 ⟨⟨i, V, hV⟩, ⟨x, hi⟩, hxV, rfl⟩
  · rw [mk_sigma]
    exact sum_le_of_mk_le_of_forall_le h0 (le_max_left _ _) fun i ↦
      (Scheme.mk_affineOpens_le_size _).trans (hle i)

/-! ### Open immersions and coproducts -/

/-- The source of an open immersion is not larger than the target. -/
theorem Scheme.size_le_of_isOpenImmersion {X Y : Scheme.{u}} (f : X ⟶ Y) [IsOpenImmersion f] :
    X.size ≤ Y.size := by
  refine Scheme.size_le_of_bounds (Scheme.aleph0_le_size Y) ?_ fun U ↦ ?_
  · exact (mk_le_of_injective (f := fun U : X.affineOpens ↦
      (⟨f ''ᵁ U.1, U.2.image_of_isOpenImmersion f⟩ : Y.affineOpens))
      fun _ _ h ↦ Subtype.ext (Scheme.Hom.image_injective f
        (congrArg Subtype.val h))).trans (Scheme.mk_affineOpens_le_size Y)
  · rw [← mk_congr (f.appIso U.1).commRingCatIsoToRingEquiv.toEquiv]
    exact Scheme.mk_sections_le_size Y ⟨f ''ᵁ U.1, U.2.image_of_isOpenImmersion f⟩

/-- An open subscheme is not larger than the scheme. -/
theorem Scheme.size_coe_opens_le (X : Scheme.{u}) (U : X.Opens) :
    (↑U : Scheme.{u}).size ≤ X.size :=
  Scheme.size_le_of_isOpenImmersion U.ι

/-- Isomorphic schemes have the same size. -/
theorem Scheme.size_congr {X Y : Scheme.{u}} (e : X ≅ Y) : X.size = Y.size :=
  le_antisymm (Scheme.size_le_of_isOpenImmersion e.hom) (Scheme.size_le_of_isOpenImmersion e.inv)

/-- The empty scheme has size at most `ℵ₀`. -/
theorem size_le_aleph0_of_isEmpty (X : Scheme.{u}) (hX : IsEmpty X) :
    X.size ≤ ℵ₀ := by
  refine Scheme.size_le_of_bounds le_rfl ?_ fun U ↦ ?_
  · have : Subsingleton X.affineOpens :=
      ⟨fun _ _ ↦ Subtype.ext (Opens.ext (by ext x; exact (hX.false x).elim))⟩
    exact (le_one_iff_subsingleton.mpr this).trans one_le_aleph0
  · have : Subsingleton Γ(X, U.1) := inferInstance
    exact (le_one_iff_subsingleton.mpr this).trans one_le_aleph0

/-- Let `κ` be an infinite cardinal. A coproduct of at most `κ` schemes of size at most `κ` has
size at most `κ`. -/
theorem schemeSize_coproduct_le {ι : Type u} (Y : ι → Scheme.{u})
    (κ : Cardinal.{u}) (hℵ : ℵ₀ ≤ κ) (hι : #ι ≤ κ) (h : ∀ j, Scheme.size (Y j) ≤ κ) :
    Scheme.size (∐ Y) ≤ κ := by
  have hS : ⨆ i, (Sigma.ι Y i).opensRange = ⊤ := (sigmaOpenCover Y).iSup_opensRange
  rcases isEmpty_or_nonempty ι with hemp | hne
  · have hbot : (⊥ : (∐ Y).Opens) = ⊤ := by rw [← hS, iSup_of_empty]
    exact (size_le_aleph0_of_isEmpty _
      ⟨fun x ↦ (hbot.symm ▸ trivial : x ∈ (⊥ : (∐ Y).Opens))⟩).trans hℵ
  · exact (Scheme.size_le_of_iSup_eq_top _ hS).trans (max_le hι (ciSup_le' fun i ↦
      (Scheme.size_congr (Sigma.ι Y i).isoOpensRange).symm.trans_le (h i)))

end AlgebraicGeometry
