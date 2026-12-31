/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Cohomology/UniformVanishing/Basic.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Mathlib.Algebra.Homology.DerivedCategory.Ext.EnoughProjectives
public import Mathlib.CategoryTheory.Sites.SheafCohomology.MayerVietoris
public import Mathlib.Topology.Sheaves.MayerVietoris
public import Preliminaries.CohomologyOfSheaves.Cohomology.UniformVanishing.CoverInduction
public import Preliminaries.CohomologyOfSheaves.Cohomology.UniformVanishing.SheafComparison
public import Preliminaries.CohomologyOfSheaves.HigherDirectImage.SheafifiedCohomologyPresheaf
public import Preliminaries.CohomologyOnSites.HigherDirectImage.CompositeRightDerivedFunctors
public import SchemeTheory.CohomologyOfSchemes.AffineCohomologyVanishing.Basic
public import SchemeTheory.CohomologyOfSchemes.AffineCoverVanishing.CoveringNumber
public import Preliminaries.ModulesOnSites.Sheaf.EvaluationConservative
public import SchemeTheory.CohomologyOfSchemes.Coherent.AffineDiagonal
public import SchemeTheory.CohomologyOfSchemes.SheafOfModulesEnoughInjectives

/-!
# A bound for the degrees of the cohomology of quasi-coherent modules

Let `X` be a quasi-compact scheme.  There is a degree, given by the coverings of `X` by affine open
subschemes, from which on the cohomology of every quasi-coherent module vanishes.  If the diagonal
of `X` is affine, it is the least number `t(X)` of affine opens that cover `X`.  If `X` is
quasi-separated and covered by quasi-compact opens `U 1, …, U n` with affine diagonal, it is
`max { |I| + t(⋂_{i ∈ I} U i) - 1 : ∅ ≠ I ⊆ {1, …, n} }`.

## Main definitions

* `AlgebraicGeometry.Scheme.coverDegreeBound`: this maximum.

## Main results

* `AlgebraicGeometry.isZero_cohomology_of_affineCoverNum_le`: the bound `t(X)`.
* `AlgebraicGeometry.isZero_cohomology_of_coverDegreeBound_le`,
  `AlgebraicGeometry.isZero_cohomology_of_coverDegreeBound_le_of_isSeparated`: the bound of a
  covering.

## Implementation notes

That an open `U` has affine diagonal is expressed by its affine opens: the intersection of two of
them is affine.

## References

* [Stacks Project](https://stacks.math.columbia.edu), Tags 01XB, 01XI, 071L, 0BDX

## Tags

cohomology, quasi-coherent module, affine covering, Mayer–Vietoris
-/

@[expose] public section

open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits Opposite TopologicalSpace
open DCAG.Cohomology.UniformVanishing

universe u

namespace AlgebraicGeometry

variable {X : Scheme.{u}}

/-! ### Cohomology over the empty open -/

/-- The cohomology over the empty open vanishes in every degree. -/
theorem isZero_Hgroup_bot (F : X.Modules) (p : ℕ) :
    IsZero (Hgroup X.ringCatSheaf (⊥ : X.Opens) p F) := by
  have hbot : (⊥ : Sieve (⊥ : X.Opens)) ∈ Opens.grothendieckTopology X (⊥ : X.Opens) :=
    (Opens.mem_grothendieckTopology (T := X) (U := ⊥) (S := ⊥)).2 (by simp)
  cases p with
  | zero =>
      have hpl : PreservesFiniteLimits (secF X.ringCatSheaf (⊥ : X.Opens)) :=
        inferInstanceAs (PreservesFiniteLimits (SheafOfModules.toSheaf X.ringCatSheaf ⋙
          sheafToPresheaf _ _ ⋙ (evaluation _ _).obj (op (⊥ : X.Opens))))
      have hterm : IsZero ((secF X.ringCatSheaf (⊥ : X.Opens)).obj F) :=
        (Sheaf.isTerminalOfBotCover ((SheafOfModules.toSheaf X.ringCatSheaf).obj F)
          (⊥ : X.Opens) hbot).isZero
      exact hterm.of_iso ((secF X.ringCatSheaf (⊥ : X.Opens)).rightDerivedZeroIsoSelf.app F)
  | succ n =>
      have : HasExt.{u} (Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}) :=
        hasExt_of_enoughInjectives _
      exact (isZero_sheafCohomology_bot F.toAbelianSheaf (n + 1)).of_iso
        (AlgebraicGeometry.Scheme.Modules.hgroupIsoSheafCohomology F ⊥ n)

/-! ### Finite intersections of affine opens -/

/-- A nonempty finite intersection of affine opens contained in `W` is affine, if this holds for
any two. -/
theorem isAffineOpen_finsetInf {W : X.Opens}
    (hinf : ∀ A B : X.Opens, A ≤ W → B ≤ W → IsAffineOpen A → IsAffineOpen B →
      IsAffineOpen (A ⊓ B))
    {ι : Type*} (V : ι → X.Opens) (hV : ∀ i, IsAffineOpen (V i)) (hVW : ∀ i, V i ≤ W)
    {s : Finset ι} (hs : s.Nonempty) : IsAffineOpen (s.inf V) := by
  classical
  have hle : ∀ {t : Finset ι}, t.Nonempty → t.inf V ≤ W := by
    intro t ht
    obtain ⟨j, hj⟩ := ht
    exact (Finset.inf_le hj).trans (hVW j)
  induction hs using Finset.Nonempty.cons_induction with
  | singleton i => simpa using hV i
  | cons i s hi hs ih =>
      rw [Finset.inf_cons]
      exact hinf _ _ (hVW i) (hle hs) (hV i) ih

/-- The intersection of two affine opens contained in an open with affine diagonal is affine. -/
theorem isAffineOpen_inf_of_le (W : X.Opens)
    [IsAffineHom (pullback.diagonal (terminal.from W.toScheme))]
    {A B : X.Opens} (hA : IsAffineOpen A) (hB : IsAffineOpen B) (hAW : A ≤ W) (hBW : B ≤ W) :
    IsAffineOpen (A ⊓ B) := by
  have hA' : IsAffineOpen (W.ι ⁻¹ᵁ A) := hA.preimage_of_isOpenImmersion W.ι (by simpa using hAW)
  have hB' : IsAffineOpen (W.ι ⁻¹ᵁ B) := hB.preimage_of_isOpenImmersion W.ι (by simpa using hBW)
  have himg : W.ι ''ᵁ (W.ι ⁻¹ᵁ A ⊓ W.ι ⁻¹ᵁ B) = A ⊓ B := by
    rw [show W.ι ⁻¹ᵁ A ⊓ W.ι ⁻¹ᵁ B = W.ι ⁻¹ᵁ (A ⊓ B) from rfl,
      Scheme.Hom.image_preimage_eq_opensRange_inf, inf_eq_right]
    simpa using inf_le_left.trans hAW
  rw [← himg]
  exact (hA'.inf hB').image_of_isOpenImmersion W.ι

/-! ### The bound of a single quasi-compact open with affine diagonal -/

section Comparison

variable [HasExt.{u} (Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u})]

/-- Vanishing of the cohomology of the underlying abelian sheaf gives vanishing of the derived
functors of the sections. -/
private theorem isZero_Hgroup_of_isZero_sheafCohomology (F : X.Modules) (W : X.Opens) (p : ℕ)
    (hbot : p = 0 → W = ⊥) (h : IsZero (Sheaf.H' F.toAbelianSheaf p W)) :
    IsZero (Hgroup X.ringCatSheaf W p F) := by
  cases p with
  | zero =>
      rw [hbot rfl]
      exact isZero_Hgroup_bot F 0
  | succ n => exact h.of_iso (AlgebraicGeometry.Scheme.Modules.hgroupIsoSheafCohomology F W n)

/-- Vanishing on a union of opens, from vanishing on their intersections. -/
private theorem isZero_sheafCohomology_of_iSup_eq (F : X.Modules) {ι : Type*} [Finite ι]
    (V : ι → X.Opens) (W : X.Opens) (hW : ⨆ i, V i = W) (τ : Finset ι → ℕ) (d : ℕ)
    (h₁ : ∀ s : Finset ι, s.Nonempty → ∀ p : ℕ, τ s ≤ p →
      IsZero (Sheaf.H' F.toAbelianSheaf p (s.inf V)))
    (h₂ : ∀ s : Finset ι, s.Nonempty → s.card + τ s - 1 ≤ d) (p : ℕ) (hp : d ≤ p) :
    IsZero (Sheaf.H' F.toAbelianSheaf p W) := by
  have := Fintype.ofFinite ι
  rw [← hW, ← Finset.sup_univ_eq_iSup]
  exact isZero_sheafCohomology_finsetSup F.toAbelianSheaf Finset.univ V τ d h₁
    (fun s _ ↦ h₂ s) p hp

/-- The bound `t(W)` for the cohomology of the underlying abelian sheaf. -/
private theorem isZero_sheafCohomology_of_affineCoverNum_le (F : X.Modules) [F.IsQuasicoherent]
    (W : X.Opens) (hW : IsCompact (W : Set X))
    (hinf : ∀ A B : X.Opens, A ≤ W → B ≤ W → IsAffineOpen A → IsAffineOpen B →
      IsAffineOpen (A ⊓ B))
    (p : ℕ) (hp : minimalAffineCoverCardinality W ≤ p) :
    IsZero (Sheaf.H' F.toAbelianSheaf p W) := by
  classical
  obtain ⟨V, hVaff, hVcov⟩ := exists_affine_cover_card_eq W hW
  have hVW : ∀ i, V i ≤ W := fun i ↦ hVcov ▸ le_iSup V i
  refine isZero_sheafCohomology_of_iSup_eq F V W hVcov (fun _ ↦ 1) (minimalAffineCoverCardinality W)
    ?_ ?_ p hp
  · intro s hs pp hpp
    obtain ⟨m, rfl⟩ : ∃ m, pp = m + 1 := ⟨pp - 1, by lia⟩
    exact (DCAG.Cohomology.Cech.isZero_hgroup_of_isAffineOpen X F (s.inf V)
        (isAffineOpen_finsetInf hinf V hVaff hVW hs) (m + 1) (by lia)).of_iso
      (AlgebraicGeometry.Scheme.Modules.hgroupIsoSheafCohomology F (s.inf V) m).symm
  · intro t _
    simpa using Finset.card_le_univ t

end Comparison

/-- Let `W` be a quasi-compact open such that the intersection of two affine opens contained in `W`
is affine.  The cohomology over `W` of a quasi-coherent module vanishes in the degrees at least
`t(W)`. -/
theorem isZero_cohomology_of_affineCoverNum_le_of_isCompact (F : X.Modules) [F.IsQuasicoherent]
    (W : X.Opens) (hW : IsCompact (W : Set X))
    (hinf : ∀ A B : X.Opens, A ≤ W → B ≤ W → IsAffineOpen A → IsAffineOpen B →
      IsAffineOpen (A ⊓ B))
    (p : ℕ) (hp : minimalAffineCoverCardinality W ≤ p) :
    IsZero (Hgroup X.ringCatSheaf W p F) := by
  have : HasExt.{u} (Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}) :=
    hasExt_of_enoughInjectives _
  refine isZero_Hgroup_of_isZero_sheafCohomology F W p (fun hp0 ↦ ?_)
    (isZero_sheafCohomology_of_affineCoverNum_le F W hW hinf p hp)
  exact eq_bot_of_minimalAffineCoverCardinality_eq_zero W hW (by lia)

/-- **The number of affine opens bounds the cohomological dimension.**  Let `X` be a quasi-compact
scheme with affine diagonal and `t` the least number of affine opens that cover `X`.  Then
`H^p(X, F) = 0` for all `p ≥ t` and all quasi-coherent `F`. -/
@[stacks 01XI]
theorem isZero_cohomology_of_affineCoverNum_le (X : Scheme.{u}) [CompactSpace X]
    [IsAffineHom (pullback.diagonal (terminal.from X))] (F : X.Modules) [F.IsQuasicoherent]
    (p : ℕ) (hp : minimalAffineCoverCardinality (⊤ : X.Opens) ≤ p) :
    IsZero (Hgroup X.ringCatSheaf ⊤ p F) :=
  isZero_cohomology_of_affineCoverNum_le_of_isCompact F ⊤
    (by simpa using isCompact_univ (X := (X : Type u)))
    (fun _ _ _ _ hA hB ↦ hA.inf hB) p hp

/-! ### The bound of a cover by quasi-compact opens with affine diagonal -/

/-- The maximum of `|I| + t(⋂_{i ∈ I} U i) - 1` over the nonempty subsets `I` of the index set of a
finite family of opens, where `t` is the least number of affine opens in a covering. -/
noncomputable def Scheme.coverDegreeBound (X : Scheme.{u}) {n : ℕ} (U : Fin n → X.Opens) : ℕ :=
  ((Finset.univ : Finset (Finset (Fin n))).erase ∅).sup
    fun s ↦ s.card + minimalAffineCoverCardinality (s.inf U) - 1

/-- Each number `|I| + t(⋂_{i ∈ I} U i) - 1` is at most the bound. -/
theorem Scheme.le_coverDegreeBound (X : Scheme.{u}) {n : ℕ} (U : Fin n → X.Opens)
    {s : Finset (Fin n)} (hs : s.Nonempty) :
    s.card + minimalAffineCoverCardinality (s.inf U) - 1 ≤ X.coverDegreeBound U :=
  Finset.le_sup (f := fun s ↦ s.card + minimalAffineCoverCardinality (s.inf U) - 1)
    (Finset.mem_erase.2 ⟨hs.ne_empty, Finset.mem_univ s⟩)

/-- The cohomology of a quasi-coherent module vanishes in the degrees at least `d`, for every `d`
which is at least all the numbers `|I| + t(⋂_{i ∈ I} U i) - 1`. -/
theorem isZero_cohomology_of_cover_bound [CompactSpace X] [QuasiSeparatedSpace X]
    (F : X.Modules) [F.IsQuasicoherent] {n : ℕ} (U : Fin n → X.Opens) (hcov : ⨆ i, U i = ⊤)
    (hUc : ∀ i, IsCompact (U i : Set X))
    (hUinf : ∀ (i : Fin n) (A B : X.Opens), A ≤ U i → B ≤ U i → IsAffineOpen A →
      IsAffineOpen B → IsAffineOpen (A ⊓ B))
    (d : ℕ) (hd : ∀ s : Finset (Fin n), s.Nonempty →
      s.card + minimalAffineCoverCardinality (s.inf U) - 1 ≤ d)
    (p : ℕ) (hp : d ≤ p) :
    IsZero (Hgroup X.ringCatSheaf ⊤ p F) := by
  classical
  have : HasExt.{u} (Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}) :=
    hasExt_of_enoughInjectives _
  have hinf : ∀ s : Finset (Fin n), s.Nonempty → ∀ A B : X.Opens, A ≤ s.inf U → B ≤ s.inf U →
      IsAffineOpen A → IsAffineOpen B → IsAffineOpen (A ⊓ B) := by
    intro s hs A B hA hB hAaff hBaff
    obtain ⟨i, hi⟩ := hs
    exact hUinf i A B (hA.trans (Finset.inf_le hi)) (hB.trans (Finset.inf_le hi)) hAaff hBaff
  have hH : IsZero (Sheaf.H' F.toAbelianSheaf p (⊤ : X.Opens)) :=
    isZero_sheafCohomology_of_iSup_eq F U ⊤ hcov (fun s ↦ minimalAffineCoverCardinality (s.inf U)) d
      (fun s hs pp hpp ↦ isZero_sheafCohomology_of_affineCoverNum_le F (s.inf U)
        (isCompact_finset_inf (isQuasiSeparated_univ_iff.mpr ‹_›) U (Z := ⊤) (fun _ ↦ le_top) hUc
          hs) (hinf s hs) pp hpp) hd p hp
  refine isZero_Hgroup_of_isZero_sheafCohomology F ⊤ p (fun hp0 ↦ ?_) hH
  have hd0 : d = 0 := by lia
  have hUbot : ∀ i, U i = ⊥ := by
    intro i
    refine eq_bot_of_minimalAffineCoverCardinality_eq_zero (U i) (hUc i) ?_
    have h := hd {i} ⟨i, by simp⟩
    simp only [Finset.card_singleton, Finset.inf_singleton] at h
    lia
  rw [← hcov]
  simp [hUbot]

/-- **The bound of a covering.**  Let `X` be quasi-compact and quasi-separated, and
`X = U 1 ∪ … ∪ U n` with `U i` quasi-compact opens with affine diagonal.  Then `H^p(X, F) = 0` for
all quasi-coherent `F` and all `p ≥ max { |I| + t(⋂_{i ∈ I} U i) - 1 : ∅ ≠ I ⊆ {1, …, n} }`. -/
@[stacks 071L]
theorem isZero_cohomology_of_coverDegreeBound_le [CompactSpace X] [QuasiSeparatedSpace X]
    (F : X.Modules) [F.IsQuasicoherent] {n : ℕ} (U : Fin n → X.Opens) (hcov : ⨆ i, U i = ⊤)
    (hUc : ∀ i, IsCompact (U i : Set X))
    (hUinf : ∀ (i : Fin n) (A B : X.Opens), A ≤ U i → B ≤ U i → IsAffineOpen A →
      IsAffineOpen B → IsAffineOpen (A ⊓ B))
    (p : ℕ) (hp : X.coverDegreeBound U ≤ p) :
    IsZero (Hgroup X.ringCatSheaf ⊤ p F) :=
  isZero_cohomology_of_cover_bound F U hcov hUc hUinf (X.coverDegreeBound U)
    (fun _ hs ↦ X.le_coverDegreeBound U hs) p hp

/-- **The bound of a covering**, for separated quasi-compact opens `U i`. -/
@[stacks 071L]
theorem isZero_cohomology_of_coverDegreeBound_le_of_isSeparated [CompactSpace X]
    [QuasiSeparatedSpace X] (F : X.Modules) [F.IsQuasicoherent] {n : ℕ} (U : Fin n → X.Opens)
    (hcov : ⨆ i, U i = ⊤) (hUc : ∀ i, IsCompact (U i : Set X))
    (hUsep : ∀ i, (U i).toScheme.IsSeparated)
    (p : ℕ) (hp : X.coverDegreeBound U ≤ p) :
    IsZero (Hgroup X.ringCatSheaf ⊤ p F) := by
  refine isZero_cohomology_of_coverDegreeBound_le F U hcov hUc
    (fun i A B hAW hBW hA hB ↦ ?_) p hp
  have _ := hUsep i
  exact isAffineOpen_inf_of_le (U i) hA hB hAW hBW

end AlgebraicGeometry
