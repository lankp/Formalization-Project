/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Limits/FiniteTypeApproximation/Induction.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import SchemeTheory.LimitsOfSchemes.ChowLemma
public import SchemeTheory.LimitsOfSchemes.EventualLimitProperties.Basic
public import SchemeTheory.LimitsOfSchemes.FiniteAffineCover
public import SchemeTheory.LimitsOfSchemes.NoetherianApproximation.Comp
public import SchemeTheory.LimitsOfSchemes.StepFull

/-!
# Noetherian approximation relative to a quasi-compact open

Let `U ⊆ S` be a quasi-compact open of a quasi-compact quasi-separated scheme. An inverse system of
schemes of finite type over the integers with affine transition morphisms and limit `U` extends to
one with limit `S`. The complement of `U` is covered by finitely many affine opens, which are added
one at a time.

## Main definitions

* `AlgebraicGeometry.Scheme.FiniteTypeApproximation.ofEqTop`: the approximation of a scheme relative
  to the whole scheme, given by the original inverse system itself.
* `AlgebraicGeometry.finiteTypeApproximationOfIsLimit`: the extended system.
* `AlgebraicGeometry.absoluteFiniteTypeApproximation`: the case of the empty open.

## Main results

* `AlgebraicGeometry.exists_finiteTypeApproximation_card_le`: the extended system exists, with an
  index no larger than the given one and the scheme.

## References

* [Stacks Project, Tag 07RN](https://stacks.math.columbia.edu/tag/07RN)
-/

@[expose] public section

universe u

section

open CategoryTheory CategoryTheory.Limits

namespace AlgebraicGeometry

namespace Scheme.Opens

variable {S : Scheme.{u}} (T : S.Opens)

variable {U : S.Opens} (hU : U ≤ T)

include hU in
/-- The two inclusions of an open of a larger open have the same image. -/
lemma range_ι_comp_ι :
    Set.range (U.ι).base =
      Set.range ((T.ι ⁻¹ᵁ U : (T : Scheme.{u}).Opens).ι ≫ T.ι).base :=
  congrArg (fun W : S.Opens ↦ (W : Set S))
    ((opensRange_ι U).trans (((Scheme.Hom.opensRange_comp _ _).trans
      (congrArg (fun W : (T : Scheme.{u}).Opens ↦ T.ι ''ᵁ W) (opensRange_ι _))).trans
        (image_preimage_ι hU)).symm)

/-- An open of a larger open is isomorphic to the open it cuts out of that larger one. -/
noncomputable def isoPreimage :
    (U : Scheme.{u}) ≅ ((T.ι ⁻¹ᵁ U : (T : Scheme.{u}).Opens) : Scheme.{u}) :=
  IsOpenImmersion.isoOfRangeEq U.ι ((T.ι ⁻¹ᵁ U : (T : Scheme.{u}).Opens).ι ≫ T.ι)
    (range_ι_comp_ι T hU)

/-- `isoPreimage` followed by the inclusion into the larger open is the inclusion of the smaller
open into it. -/
@[reassoc]
lemma isoPreimage_hom_ι :
    (isoPreimage T hU).hom ≫ (T.ι ⁻¹ᵁ U : (T : Scheme.{u}).Opens).ι = S.homOfLE hU := by
  rw [← cancel_mono T.ι, Category.assoc, Scheme.homOfLE_ι]
  exact IsOpenImmersion.isoOfRangeEq_hom_fac _ _ (range_ι_comp_ι T hU)

include hU in
/-- Quasi-compactness transported to the open cut out of a larger open. -/
lemma compactSpace_preimage_ι (hUc : IsCompact ((U : S.Opens) : Set S)) :
    CompactSpace ((T.ι ⁻¹ᵁ U : (T : Scheme.{u}).Opens) : Scheme.{u}) := by
  refine isCompact_iff_compactSpace.mp ?_
  rw [T.ι.isOpenEmbedding.isEmbedding.isCompact_iff]
  exact congrArg (fun W : S.Opens ↦ IsCompact (W : Set S)) (image_preimage_ι hU) ▸ hUc

include hU in
/-- Affineness transported to the open cut out of a larger open. -/
lemma isAffineOpen_preimage_ι (hUa : IsAffineOpen U) :
    IsAffineOpen (T.ι ⁻¹ᵁ U : (T : Scheme.{u}).Opens) := by
  rw [← Scheme.Hom.isAffineOpen_iff_of_isOpenImmersion T.ι, image_preimage_ι hU]
  exact hUa

end Scheme.Opens

/-- Quasi-compactness of the union of two quasi-compact opens. -/
lemma compactSpace_sup {S : Scheme.{u}} (U V : S.Opens)
    (hU : IsCompact ((U : S.Opens) : Set S)) (hV : IsCompact ((V : S.Opens) : Set S)) :
    CompactSpace ((U ⊔ V : S.Opens) : Scheme.{u}) :=
  isCompact_iff_compactSpace.mp (by simpa using hU.union hV)

/-- Splitting a finite supremum off its first term. -/
lemma iSup_fin_succ_split {α : Type u} [CompleteLattice α] {m : ℕ} (f : Fin (m + 1) → α) :
    (⨆ a, f a) = f 0 ⊔ ⨆ a : Fin m, f a.succ := by
  refine le_antisymm (iSup_le fun a ↦ ?_)
    (sup_le (le_iSup f 0) (iSup_le fun a ↦ le_iSup f a.succ))
  induction a using Fin.cases with
  | zero => exact le_sup_left
  | succ i => exact le_sup_of_le_right (le_iSup (fun a : Fin m ↦ f a.succ) i)

end AlgebraicGeometry

namespace AlgebraicGeometry.Scheme.FiniteTypeApproximation

attribute [local instance] indexPreorder indexNonempty indexDirected

variable {I : Type u} [Preorder I] [Nonempty I] [IsDirected I (· ≤ ·)]
  (D : Iᵒᵈ ⥤ Scheme.{u})
  [∀ {i j : Iᵒᵈ} (f : i ⟶ j), IsAffineHom (D.map f)]
  [∀ i, LocallyOfFiniteType (terminal.from (D.obj i))]
  [∀ i, QuasiCompact (terminal.from (D.obj i))]

/-- The approximation of a scheme that is itself the limit of the given system by that system. -/
noncomputable def ofEqTop (S : Scheme.{u}) {U : S.Opens} (hU : U = ⊤)
    (p : (Functor.const Iᵒᵈ).obj (U : Scheme.{u}) ⟶ D)
    (hp : IsLimit (Cone.mk (U : Scheme.{u}) p)) :
    FiniteTypeApproximation D S U p :=
  let e : (U : Scheme.{u}) ≅ S := S.isoOfEq hU ≪≫ S.topIso
  have he : e.hom = U.ι := by simp [e, Scheme.isoOfEq_hom_ι]
  { indexType := I
    index := OrderHom.id
    ambient := D
    openPart := D
    inclusion := 𝟙 D
    comparison := NatIso.ofComponents (fun j ↦ Iso.refl _) (by
      intro j j' f
      have h : (OrderHom.id (α := I)).monotone.dual.functor.map f = f := Subsingleton.elim _ _
      change D.map f ≫ 𝟙 (D.obj j') =
        𝟙 (D.obj j) ≫ D.map ((OrderHom.id (α := I)).monotone.dual.functor.map f)
      rw [h, Category.comp_id, Category.id_comp]
      rfl)
    ambientCone := ((Cone.mk (U : Scheme.{u}) p).extend e.inv).π
    openCone := p
    transition_affine := fun f ↦ inferInstance
    locallyOfFiniteType := fun j ↦ inferInstance
    quasiCompact := fun j ↦ inferInstance
    inclusion_isOpenImmersion := fun j ↦ inferInstanceAs (IsOpenImmersion (𝟙 (D.obj j)))
    transition_isPullback := fun f ↦ by
      refine IsPullback.of_vert_isIso ⟨?_⟩
      change D.map f ≫ 𝟙 _ = 𝟙 _ ≫ D.map f
      simp
    ambientCone_isLimit := hp.ofIsoLimit (Cone.ext e fun j ↦ by simp)
    openCone_isLimit := hp
    inclusion_compatibility := fun j ↦ by
      have : U.ι ≫ e.inv = 𝟙 _ := by rw [← he]; simp
      simp [reassoc_of% this]
    comparison_compatibility := fun j ↦ Category.comp_id (p.app j) }

/-- The approximation of a scheme by a system of which it is the limit is cofinal. -/
theorem isCofinal_ofEqTop (S : Scheme.{u}) {U : S.Opens} (hU : U = ⊤)
    (p : (Functor.const Iᵒᵈ).obj (U : Scheme.{u}) ⟶ D)
    (hp : IsLimit (Cone.mk (U : Scheme.{u}) p)) :
    IsCofinal (ofEqTop D S hU p hp) :=
  fun i ↦ ⟨i, le_rfl⟩

omit [Nonempty I] [IsDirected I (· ≤ ·)] [∀ {i j : Iᵒᵈ} (f : i ⟶ j), IsAffineHom (D.map f)]
  [∀ i, LocallyOfFiniteType (terminal.from (D.obj i))]
  [∀ i, QuasiCompact (terminal.from (D.obj i))] in
/-- An approximation of `V` relative to `V.ι ⁻¹ᵁ U`, for opens `U ≤ V`, and one of `S` relative to
`V` over its ambient system give an approximation of `S` relative to `U`. -/
private lemma exists_comp {S : Scheme.{u}} {U V : S.Opens} (hUV : U ≤ V)
    (p : (Functor.const Iᵒᵈ).obj (U : Scheme.{u}) ⟶ D)
    (Q₁ : FiniteTypeApproximation D (V : Scheme.{u}) (V.ι ⁻¹ᵁ U)
      ((Cone.mk (U : Scheme.{u}) p).extend (Scheme.Opens.isoPreimage V hUV).inv).π)
    (hQ₁ : Q₁.IsCofinal) (Q₂ : FiniteTypeApproximation Q₁.ambient S V Q₁.ambientCone)
    (hQ₂ : Q₂.IsCofinal) :
    ∃ Q : FiniteTypeApproximation D S U p, Q.IsCofinal ∧ Q.indexType = Q₂.indexType := by
  refine ⟨Q₁.comp Q₂ (𝟙 _) (fun j ↦ Category.id_comp _) hUV (Scheme.Opens.isoPreimage V hUV) ?_
    hQ₂ fun i ↦ by simp, fun i ↦ ?_, rfl⟩
  · rw [Category.comp_id]
    exact Scheme.Opens.isoPreimage_hom_ι V hUV
  · obtain ⟨j₁, hj₁⟩ := hQ₁ i
    obtain ⟨j, hj⟩ := hQ₂ j₁
    exact ⟨j, hj₁.trans (Q₁.index.monotone hj)⟩

/-- Approximation relative to an open `U` for the union `V` of `U` and an affine open. -/
private lemma exists_of_eq_sup {S : Scheme.{u}} [QuasiSeparatedSpace S] {U V A : S.Opens}
    [CompactSpace (U : Scheme.{u})] (hA : IsAffineOpen A) (hUV : U ≤ V) (hV : V = U ⊔ A)
    (p : (Functor.const Iᵒᵈ).obj (U : Scheme.{u}) ⟶ D)
    (hp : IsLimit (Cone.mk (U : Scheme.{u}) p)) :
    ∃ Q : FiniteTypeApproximation D (V : Scheme.{u}) (V.ι ⁻¹ᵁ U)
      ((Cone.mk (U : Scheme.{u}) p).extend (Scheme.Opens.isoPreimage V hUV).inv).π,
      Q.IsCofinal ∧ Cardinal.mk Q.indexType ≤ max (Cardinal.mk I) S.size := by
  have hAV : A ≤ V := hV ▸ le_sup_right
  have : QuasiSeparatedSpace (V : Scheme.{u}) :=
    QuasiSeparatedSpace.of_isOpenEmbedding V.ι.isOpenEmbedding
  have : CompactSpace ((V.ι ⁻¹ᵁ U : (V : Scheme.{u}).Opens) : Scheme.{u}) :=
    Scheme.Opens.compactSpace_preimage_ι V hUV (isCompact_iff_compactSpace.mpr ‹_›)
  have hcov : (V.ι ⁻¹ᵁ U : (V : Scheme.{u}).Opens) ⊔ V.ι ⁻¹ᵁ A = ⊤ :=
    top_unique fun x _ ↦ (hV.le x.2 : x.1 ∈ U ⊔ A)
  have hp' : IsLimit ((Cone.mk (U : Scheme.{u}) p).extend
      (Scheme.Opens.isoPreimage V hUV).inv) :=
    hp.ofIsoLimit (Cone.ext (Scheme.Opens.isoPreimage V hUV) fun j ↦ by simp)
  obtain ⟨Q, hQ, hc⟩ := exists_finiteTypeApproximation_of_sup_affine_card_le D _ _
    (Scheme.Opens.isAffineOpen_preimage_ι V hAV hA) hcov _ hp'
  exact ⟨Q, hQ, hc.trans (max_le_max le_rfl (S.size_coe_opens_le V))⟩

omit [Nonempty I] [IsDirected I (· ≤ ·)] [∀ {i j : Iᵒᵈ} (f : i ⟶ j), IsAffineHom (D.map f)]
  [∀ i, LocallyOfFiniteType (terminal.from (D.obj i))]
  [∀ i, QuasiCompact (terminal.from (D.obj i))] D in
/-- Approximation relative to an open whose complement is covered by `n` affine opens, by induction
on `n`. -/
private theorem exists_of_iSup_affine (S : Scheme.{u}) [QuasiSeparatedSpace S] (n : ℕ) :
    ∀ {I : Type u} [Preorder I] [Nonempty I] [IsDirected I (· ≤ ·)] (D : Iᵒᵈ ⥤ Scheme.{u})
      [∀ {i j : Iᵒᵈ} (f : i ⟶ j), IsAffineHom (D.map f)]
      [∀ i, LocallyOfFiniteType (terminal.from (D.obj i))]
      [∀ i, QuasiCompact (terminal.from (D.obj i))]
      (U : S.Opens) [CompactSpace (U : Scheme.{u})]
      (A : Fin n → S.Opens), (∀ l, IsAffineOpen (A l)) → U ⊔ ⨆ l, A l = ⊤ →
      ∀ (p : (Functor.const Iᵒᵈ).obj (U : Scheme.{u}) ⟶ D),
        IsLimit (Cone.mk (U : Scheme.{u}) p) →
        ∃ Q : FiniteTypeApproximation D S U p,
          Q.IsCofinal ∧ Cardinal.mk Q.indexType ≤ max (Cardinal.mk I) S.size := by
  induction n with
  | zero =>
    intro I _ _ _ D _ _ _ U _ A _ hcov p hp
    have hU : U = ⊤ := by simpa using hcov
    exact ⟨ofEqTop D S hU p hp, isCofinal_ofEqTop D S hU p hp, le_max_left _ _⟩
  | succ n ih =>
    intro I _ _ _ D _ _ _ U _ A hA hcov p hp
    obtain ⟨Q₁, hQ₁, hc₁⟩ := exists_of_eq_sup D (hA 0) le_sup_left rfl p hp
    have := Q₁.locallyOfFiniteType
    have := Q₁.quasiCompact
    have : ∀ {i j : (Q₁.indexType)ᵒᵈ} (f : i ⟶ j), IsAffineHom (Q₁.ambient.map f) :=
      Q₁.transition_affine
    have : CompactSpace ((U ⊔ A 0 : S.Opens) : Scheme.{u}) :=
      compactSpace_sup U (A 0) (isCompact_iff_compactSpace.mpr ‹_›) (hA 0).isCompact
    obtain ⟨Q₂, hQ₂, hc₂⟩ := ih Q₁.ambient (U ⊔ A 0) (fun l ↦ A l.succ) (fun l ↦ hA l.succ)
      (by rw [← hcov, iSup_fin_succ_split, sup_assoc]) Q₁.ambientCone Q₁.ambientCone_isLimit
    obtain ⟨Q, hQ, hQ'⟩ := exists_comp D le_sup_left p Q₁ hQ₁ Q₂ hQ₂
    exact ⟨Q, hQ, hQ' ▸ hc₂.trans (max_le hc₁ (le_max_right _ _))⟩

end AlgebraicGeometry.Scheme.FiniteTypeApproximation

namespace AlgebraicGeometry

attribute [local instance] Scheme.FiniteTypeApproximation.indexPreorder
  Scheme.FiniteTypeApproximation.indexNonempty Scheme.FiniteTypeApproximation.indexDirected

variable {I : Type u} [Preorder I] [Nonempty I] [IsDirected I (· ≤ ·)] (D : Iᵒᵈ ⥤ Scheme.{u})
  [∀ {i j : Iᵒᵈ} (v : i ⟶ j), IsAffineHom (D.map v)]
  [∀ i, LocallyOfFiniteType (terminal.from (D.obj i))]
  [∀ i, QuasiCompact (terminal.from (D.obj i))]

/-- Let `U` be a quasi-compact open of a quasi-compact and quasi-separated scheme `S`, and the
inverse limit of a directed system `D`, indexed by `I`, of schemes of finite type over the integers
with affine transition morphisms. Then `D` extends to such a system approximating `S` with an index
set of size at most `max #I (size S)`. -/
theorem exists_finiteTypeApproximation_card_le
    (S : Scheme.{u}) [CompactSpace S] [QuasiSeparatedSpace S] (U : S.Opens)
    [CompactSpace (U : Scheme.{u})]
    (p : (Functor.const Iᵒᵈ).obj (U : Scheme.{u}) ⟶ D)
    (hp : IsLimit (Cone.mk (U : Scheme.{u}) p)) :
    ∃ Q : Scheme.FiniteTypeApproximation D S U p, Q.IsCofinal ∧
      Cardinal.mk Q.indexType ≤ max (Cardinal.mk I) S.size := by
  obtain ⟨n, A, hA⟩ := Scheme.exists_finite_affineOpens_sup_eq_top S U
  exact Scheme.FiniteTypeApproximation.exists_of_iSup_affine S n D U
    (fun l ↦ ((A l : S.affineOpens) : S.Opens)) (fun l ↦ (A l).2) hA p hp

/-- An approximation of `S` as in `AlgebraicGeometry.exists_finiteTypeApproximation_card_le`. -/
@[stacks 07RN]
noncomputable def finiteTypeApproximationOfIsLimit
    (S : Scheme.{u}) [CompactSpace S] [QuasiSeparatedSpace S] (U : S.Opens)
    [CompactSpace (U : Scheme.{u})]
    (p : (Functor.const Iᵒᵈ).obj (U : Scheme.{u}) ⟶ D)
    (hp : IsLimit (Cone.mk (U : Scheme.{u}) p)) :
    Scheme.FiniteTypeApproximation D S U p :=
  (exists_finiteTypeApproximation_card_le D S U p hp).nonempty.some

/-- An approximation of `S` by schemes of finite type over the integers, relative to the empty
open. -/
noncomputable def absoluteFiniteTypeApproximation (S : Scheme.{u}) [CompactSpace S]
    [QuasiSeparatedSpace S] : Scheme.FiniteTypeApproximation (Scheme.botDiagram S) S ⊥ (𝟙 _) :=
  have : IsEmpty ((⊥ : S.Opens) : Scheme.{u}) := inferInstanceAs (IsEmpty (∅ : Set S))
  have : ∀ {i j : (PUnit.{u + 1})ᵒᵈ} (f : i ⟶ j),
      IsAffineHom ((Scheme.botDiagram S).map f) := fun _ ↦
    inferInstanceAs (IsAffineHom (𝟙 ((⊥ : S.Opens) : Scheme.{u})))
  have : ∀ i, LocallyOfFiniteType (terminal.from ((Scheme.botDiagram S).obj i)) := fun _ ↦
    locallyOfFiniteType_terminal_from_of_isEmpty ((⊥ : S.Opens) : Scheme.{u})
  have : ∀ i, QuasiCompact (terminal.from ((Scheme.botDiagram S).obj i)) := fun _ ↦
    quasiCompact_terminal_from_of_isEmpty ((⊥ : S.Opens) : Scheme.{u})
  finiteTypeApproximationOfIsLimit _ S ⊥ _ (Scheme.isLimitConstConePUnit _)

end AlgebraicGeometry

end
