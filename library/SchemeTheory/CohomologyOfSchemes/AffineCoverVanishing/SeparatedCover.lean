/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Cohomology/AffineCoverVanishing/SeparatedCover.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.Separated
public import SchemeTheory.CohomologyOfSchemes.AffineCoverVanishing.Basic
public import SchemeTheory.CohomologyOfSchemes.AffineCoverVanishing.CoveringNumber

/-!
# Vanishing of cohomology for a finite covering by separated opens

Let `X` be a quasi-compact and quasi-separated scheme covered by quasi-compact separated opens `U₁,
…, Uₙ`.  Put `d = max_I (|I| + t(⋂_{i ∈ I} Uᵢ) - 1)` over the subsets `I` of `{1, …, n}`, where `t`
is the affine covering number.  The cohomology of a quasi-coherent module vanishes in the degrees at
least `d`.

## Main results

* `DCAG.Cohomology.AffineCover.isZero_hgroup_of_isSeparated_of_isCompact`: vanishing
  over a quasi-compact separated open in the degrees at least its affine covering number.
* `DCAG.Cohomology.AffineCover.isZero_hgroup_of_finset_separated_cover`: vanishing over
  the intersection of an open `T` with a finite union of separated opens, if the finite
  intersections are quasi-compact.
* `DCAG.Cohomology.AffineCover.isZero_hgroup_of_finset_cover`,
  `DCAG.Cohomology.AffineCover.isZero_hgroup_of_finset_cover_of_inter_isCompact`: two
  cases in which these intersections are quasi-compact.

## References

* [Stacks Project, Tag 071L](https://stacks.math.columbia.edu/tag/071L)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits Opposite TopologicalSpace
open AlgebraicGeometry RingedSpaceModuleAdjunction

namespace DCAG.Cohomology.AffineCover

universe u

variable {X : Scheme.{u}}

/-- An open subscheme of a separated open subscheme is separated. -/
theorem isSeparated_inf_right (U V : X.Opens) (hU : Scheme.IsSeparated (U : Scheme)) :
    Scheme.IsSeparated ((U ⊓ V : X.Opens) : Scheme) := by
  let _ : Scheme.IsSeparated (U : Scheme) := hU
  have hcomp : IsSeparated
      (X.homOfLE (inf_le_left : U ⊓ V ≤ U) ≫ terminal.from (U : Scheme)) :=
    IsSeparated.comp_iff.mpr inferInstance
  have heq : X.homOfLE (inf_le_left : U ⊓ V ≤ U) ≫ terminal.from (U : Scheme) =
      terminal.from ((U ⊓ V : X.Opens) : Scheme) := terminal.hom_ext _ _
  exact ⟨heq ▸ hcomp⟩

/-- Two affine opens contained in a separated open subscheme meet in an affine open. -/
theorem isAffineOpen_inf_of_le_isSeparated {U V W : X.Opens}
    (hU : Scheme.IsSeparated (U : Scheme)) (hV : IsAffineOpen V) (hW : IsAffineOpen W)
    (hVU : V ≤ U) (hWU : W ≤ U) : IsAffineOpen (V ⊓ W) := by
  let _ : Scheme.IsSeparated (U : Scheme) := hU
  let _ : IsSeparated (terminal.from (U : Scheme)) :=
    Scheme.IsSeparated.isSeparated_terminal_from
  let _ : IsClosedImmersion (pullback.diagonal (terminal.from (U : Scheme))) :=
    IsSeparated.isClosedImmersion_diagonal
  let _ : IsAffineHom (pullback.diagonal (terminal.from (U : Scheme))) :=
    IsClosedImmersion.instIsAffineHom _
  have hrange : U.ι.opensRange = U := Scheme.Opens.opensRange_ι U
  have himg := ((hV.preimage_of_isOpenImmersion _ (hVU.trans hrange.ge)).inf
    (hW.preimage_of_isOpenImmersion _ (hWU.trans hrange.ge))).image_of_isOpenImmersion U.ι
  have heq : U.ι ''ᵁ (U.ι ⁻¹ᵁ V ⊓ U.ι ⁻¹ᵁ W) = V ⊓ W := by
    rw [show U.ι ⁻¹ᵁ V ⊓ U.ι ⁻¹ᵁ W = U.ι ⁻¹ᵁ (V ⊓ W) from rfl,
      Scheme.Hom.image_preimage_eq_opensRange_inf, hrange]
    exact inf_eq_right.mpr (inf_le_left.trans hVU)
  rwa [heq] at himg

/-- The cohomology groups of a quasi-coherent `𝒪_X`-module over a quasi-compact separated open
`U` vanish in every degree at least the affine covering number of `U`. -/
theorem isZero_hgroup_of_isSeparated_of_isCompact (U : X.Opens)
    (hUcompact : IsCompact (U : Set X)) (hUsep : Scheme.IsSeparated (U : Scheme))
    (F : X.Modules) [F.IsQuasicoherent] (p : ℕ)
    (hp : minimalAffineCoverCardinality U ≤ p) :
    IsZero (Hgroup X.ringCatSheaf U p F) := by
  obtain ⟨V, hV, hVcover⟩ := exists_affine_cover_card_eq U hUcompact
  exact isZero_hgroup_of_infClosed_cover (fun W ↦ IsAffineOpen W ∧ W ≤ U)
    (fun W W' hW hW' ↦ ⟨isAffineOpen_inf_of_le_isSeparated hUsep hW.1 hW'.1 hW.2 hW'.2,
      inf_le_left.trans hW.2⟩) (fun _ h ↦ h.1) V
    (fun i ↦ ⟨hV i, hVcover ▸ le_iSup V i⟩) U hVcover F p hp

/-- If `T` is quasi-compact and every quasi-compact open below `T` meets each `V i` in a
quasi-compact open, then every `T ⊓ ⋂_{i ∈ J} Vᵢ` is quasi-compact. -/
private lemma isCompact_inf_finsetInf_of_inter (T : X.Opens) (hT : IsCompact (T : Set X))
    {ι : Type*} (V : ι → X.Opens)
    (hinter : ∀ (i : ι) (T' : X.Opens), T' ≤ T → IsCompact (T' : Set X) →
      IsCompact ((T' ⊓ V i : X.Opens) : Set X)) (J : Finset ι) :
    IsCompact ((T ⊓ J.inf V : X.Opens) : Set X) := by
  classical
  induction J using Finset.induction_on with
  | empty => simpa using hT
  | @insert a J _ ih =>
    rw [Finset.inf_insert, ← inf_assoc, inf_right_comm]
    exact hinter a (T ⊓ J.inf V) inf_le_left ih

/-- In a quasi-separated space, a quasi-compact open meets every finite intersection of
quasi-compact opens in a quasi-compact open. -/
private lemma isCompact_inf_finsetInf_of_quasiSeparatedSpace [QuasiSeparatedSpace X]
    (T : X.Opens) (hT : IsCompact (T : Set X)) {ι : Type*} (V : ι → X.Opens)
    (hV : ∀ i, IsCompact (V i : Set X)) (J : Finset ι) :
    IsCompact ((T ⊓ J.inf V : X.Opens) : Set X) :=
  isCompact_inf_finsetInf_of_inter T hT V (fun i T' _ hT' ↦ by
    simpa using QuasiSeparatedSpace.inter_isCompact (T' : Set X) (V i : Set X) T'.2 hT'
      (V i).2 (hV i)) J

/-- Let `V : ι → X.Opens` be separated opens and let `T` be an open meeting every finite
intersection of the `V i` in a quasi-compact open. If `|J| + t(T ⊓ ⋂_{i ∈ J} Vᵢ) - 1 ≤ d` for
every `J ⊆ I`, where `t` is the affine covering number, then the cohomology of every
quasi-coherent `𝒪_X`-module over `T ⊓ ⋃_{i ∈ I} Vᵢ` vanishes in every degree at least `d`. -/
theorem isZero_hgroup_of_finset_separated_cover {ι : Type*} (V : ι → X.Opens)
    (hVsep : ∀ i, Scheme.IsSeparated (V i : Scheme))
    (F : X.Modules) [F.IsQuasicoherent] (T : X.Opens) (I : Finset ι) (d : ℕ)
    (hc : ∀ J : Finset ι, IsCompact ((T ⊓ J.inf V : X.Opens) : Set X))
    (hd : ∀ J : Finset ι, J ⊆ I →
      J.card + minimalAffineCoverCardinality (T ⊓ J.inf V) - 1 ≤ d)
    (q : ℕ) (hq : d ≤ q) :
    IsZero (Hgroup X.ringCatSheaf (T ⊓ I.sup V) q F) := by
  classical
  induction I using Finset.induction_on generalizing T d q with
  | empty =>
    rw [Finset.sup_empty, inf_bot_eq]
    exact isZero_hgroup_bot F q
  | @insert a I ha ih =>
    have hB : IsZero (Hgroup X.ringCatSheaf (T ⊓ V a) q F) :=
      isZero_hgroup_of_isSeparated_of_isCompact (T ⊓ V a) (by simpa using hc {a})
        (by simpa [inf_comm] using isSeparated_inf_right (V a) T (hVsep a)) F q
        (le_trans (by simpa using hd {a} (by simp)) hq)
    rcases I.eq_empty_or_nonempty with rfl | ⟨b, hb⟩
    · simpa using hB
    have hd1 : 1 ≤ d := by
      have h := hd (insert a {b}) (Finset.insert_subset_insert a (by simpa using hb))
      rw [Finset.card_pair (ne_of_mem_of_not_mem hb ha).symm] at h
      lia
    obtain ⟨q, rfl⟩ : ∃ k, q = k + 1 := ⟨q - 1, by lia⟩
    have hinf (J : Finset ι) : T ⊓ (insert a J).inf V = (T ⊓ V a) ⊓ J.inf V := by
      rw [Finset.inf_insert, inf_assoc]
    have hI := ih (T ⊓ V a) (d - 1) (fun J ↦ hinf J ▸ hc (insert a J)) (fun J hJ ↦ by
      have h := hd (insert a J) (Finset.insert_subset_insert a hJ)
      rw [Finset.card_insert_of_notMem (fun h ↦ ha (hJ h)), hinf] at h
      lia) q (by lia)
    rw [Finset.sup_insert, sup_comm, inf_sup_left]
    refine isZero_hgroup_sup F _ _ q (ih T d hc
      (fun J hJ ↦ hd J (hJ.trans (Finset.subset_insert a I))) _ hq) hB ?_
    rwa [← inf_inf_distrib_left, inf_comm (I.sup V), ← inf_assoc]

/-- `isZero_hgroup_of_finset_separated_cover` on a quasi-separated space, for a
quasi-compact open `T` and quasi-compact separated opens `V i`. -/
theorem isZero_hgroup_of_finset_cover [QuasiSeparatedSpace X] {ι : Type*}
    (T : X.Opens) (hTcompact : IsCompact (T : Set X)) (V : ι → X.Opens)
    (hVcompact : ∀ i, IsCompact (V i : Set X))
    (hVsep : ∀ i, Scheme.IsSeparated (V i : Scheme))
    (F : X.Modules) [F.IsQuasicoherent] (I : Finset ι) (d : ℕ)
    (hd : ∀ J : Finset ι, J ⊆ I →
      J.card + minimalAffineCoverCardinality (T ⊓ J.inf V) - 1 ≤ d)
    (q : ℕ) (hq : d ≤ q) :
    IsZero (Hgroup X.ringCatSheaf (T ⊓ I.sup V) q F) :=
  isZero_hgroup_of_finset_separated_cover V hVsep F T I d
    (isCompact_inf_finsetInf_of_quasiSeparatedSpace T hTcompact V hVcompact) hd q hq

/-- `isZero_hgroup_of_finset_separated_cover` for a quasi-compact open `T` such that
every quasi-compact open below `T` meets each `V i` in a quasi-compact open. -/
theorem isZero_hgroup_of_finset_cover_of_inter_isCompact {ι : Type*}
    (T : X.Opens) (hTcompact : IsCompact (T : Set X)) (V : ι → X.Opens)
    (hVsep : ∀ i, Scheme.IsSeparated (V i : Scheme))
    (hinter : ∀ (i : ι) (T' : X.Opens), T' ≤ T → IsCompact (T' : Set X) →
      IsCompact ((T' ⊓ V i : X.Opens) : Set X))
    (F : X.Modules) [F.IsQuasicoherent] (I : Finset ι) (d : ℕ)
    (hd : ∀ J : Finset ι, J ⊆ I →
      J.card + minimalAffineCoverCardinality (T ⊓ J.inf V) - 1 ≤ d)
    (q : ℕ) (hq : d ≤ q) :
    IsZero (Hgroup X.ringCatSheaf (T ⊓ I.sup V) q F) :=
  isZero_hgroup_of_finset_separated_cover V hVsep F T I d
    (isCompact_inf_finsetInf_of_inter T hTcompact V hinter) hd q hq

end DCAG.Cohomology.AffineCover

end
