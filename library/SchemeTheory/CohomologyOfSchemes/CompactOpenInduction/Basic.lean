/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/CompactOpenInduction/Basic.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.QuasiSeparated

/-!
# Induction over the quasi-compact opens of a scheme

Let `P` be a property of the opens of a quasi-separated scheme `X`.  Suppose that affine opens have
it, and that `U ∪ V` has it if `U`, `V` and `U ∩ V` have it, for `U` quasi-compact and `V` affine.
Then all quasi-compact opens have it.

There is a version for opens that are locally contained in opens with a further property `T`.

## Main results

* `DCAG.AlgebraicGeometry.CompactOpenInduction.of_isAffineOpen_of_locally`: the version with `T`,
  for affine opens.
* `DCAG.AlgebraicGeometry.CompactOpenInduction.of_isCompact`: the induction principle.
* `DCAG.AlgebraicGeometry.CompactOpenInduction.top`,
  `DCAG.AlgebraicGeometry.CompactOpenInduction.top_of_qcqs_over_affine`: the statement for `X`.

## References

* [Stacks Project](https://stacks.math.columbia.edu), Tag 08DR
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory TopologicalSpace

universe u

namespace DCAG.AlgebraicGeometry.CompactOpenInduction

/-! ### Opens on which a condition holds locally -/

section Local

variable {X : Scheme.{u}} {P T : X.Opens → Prop}
  (hT : ∀ U V : X.Opens, U ≤ V → T V → T U)
  (hbot : P ⊥)
  (h₁ : ∀ U : X.Opens, IsAffineOpen U → T U → P U)
  (h₂ : ∀ U V : X.Opens, IsCompact (U : Set X) → IsAffineOpen V →
    P U → P V → P (U ⊓ V) → P (U ⊔ V))

include hT hbot h₁ h₂ in
/-- Let `T` pass to smaller opens, and let `P` hold for the affine opens with `T`.  Then `P` holds
for the unions of finitely many basic opens with `T` of an affine open. -/
theorem of_iSup_basicOpen_of_forall {W : X.Opens} (hW : IsAffineOpen W) {ι : Type*} :
    ∀ (n : ℕ) (s : Finset ι) (g : ι → Γ(X, W)), s.card ≤ n →
      (∀ i ∈ s, T (X.basicOpen (g i))) → P (⨆ i ∈ s, X.basicOpen (g i)) := by
  classical
  intro n
  induction n with
  | zero =>
    intro s g hs _
    obtain rfl : s = ∅ := Finset.card_eq_zero.mp (Nat.le_zero.mp hs)
    simpa using hbot
  | succ n ih =>
    intro s g hs hTg
    rcases s.eq_empty_or_nonempty with rfl | ⟨a, ha⟩
    · simpa using hbot
    · have hcard : (s.erase a).card ≤ n := by
        have := Finset.card_erase_of_mem ha
        have := Finset.card_pos.mpr ⟨a, ha⟩
        lia
      have hTe : ∀ i ∈ s.erase a, T (X.basicOpen (g i)) :=
        fun i hi ↦ hTg i (Finset.mem_of_mem_erase hi)
      rw [← Finset.insert_erase ha, Finset.iSup_insert, sup_comm]
      refine h₂ _ _ ?_ (hW.basicOpen _) (ih _ _ hcard hTe)
        (h₁ _ (hW.basicOpen _) (hTg a ha)) ?_
      · simp only [Opens.coe_iSup]
        exact Set.Finite.isCompact_biUnion (s.erase a).finite_toSet
          fun i _ ↦ (hW.basicOpen (g i)).isCompact
      · have e : (⨆ i ∈ s.erase a, X.basicOpen (g i)) ⊓ X.basicOpen (g a)
            = ⨆ i ∈ s.erase a, X.basicOpen (g i * g a) := by
          simp only [iSup_inf_eq, ← Scheme.basicOpen_mul]
        rw [e]
        exact ih _ _ hcard fun i hi ↦
          hT _ _ ((Scheme.basicOpen_mul ..).trans_le inf_le_left) (hTe i hi)

include hT hbot h₁ h₂ in
/-- Let `T` pass to smaller opens, and let `P` hold for the affine opens with `T`.  Then `P` holds
for every affine open `W` that is covered by basic opens with `T`. -/
theorem of_isAffineOpen_of_locally (W : X.Opens) (hW : IsAffineOpen W)
    (hcover : ∀ x ∈ W, ∃ g : Γ(X, W), x ∈ X.basicOpen g ∧ T (X.basicOpen g)) : P W := by
  classical
  choose G hG₁ hG₂ using fun x : W ↦ hcover x.1 x.2
  obtain ⟨σ, hσ⟩ := hW.isCompact.elim_finite_subcover
    (fun x : W ↦ (X.basicOpen (G x) : Set X))
    (fun x ↦ (X.basicOpen (G x)).isOpen)
    (fun x hx ↦ Set.mem_iUnion.2 ⟨⟨x, hx⟩, hG₁ ⟨x, hx⟩⟩)
  have hWeq : W = ⨆ i ∈ σ, X.basicOpen (G i) := by
    refine le_antisymm (fun x hx ↦ ?_)
      (iSup_le fun i ↦ iSup_le fun _ ↦ X.basicOpen_le (G i))
    obtain ⟨i, hi, hxi⟩ := Set.mem_iUnion₂.mp (hσ hx)
    exact Opens.mem_iSup.2 ⟨i, Opens.mem_iSup.2 ⟨hi, hxi⟩⟩
  rw [hWeq]
  exact of_iSup_basicOpen_of_forall hT hbot h₁ h₂ hW σ.card σ G le_rfl fun i _ ↦ hG₂ i

end Local

/-! ### Quasi-compact opens -/

variable {X : Scheme.{u}} {P : X.Opens → Prop}
  (h₁ : ∀ U : X.Opens, IsAffineOpen U → P U)
  (h₂ : ∀ U V : X.Opens, IsCompact (U : Set X) → IsAffineOpen V →
    P U → P V → P (U ⊓ V) → P (U ⊔ V))

include h₁ h₂ in
/-- The property `P` holds for the quasi-compact opens in an affine open. -/
theorem of_le_isAffineOpen {W : X.Opens} (hW : IsAffineOpen W) (S : X.Opens)
    (hS : IsCompact (S : Set X)) (hSW : S ≤ W) : P S := by
  classical
  choose F hF₁ hF₂ using fun x : S ↦ hW.exists_basicOpen_le (V := S) x (hSW x.2)
  obtain ⟨s, hs⟩ := hS.elim_finite_subcover (fun x : S ↦ (X.basicOpen (F x) : Set X))
    (fun x ↦ (X.basicOpen (F x)).isOpen) (fun x hx ↦ Set.mem_iUnion.2 ⟨⟨x, hx⟩, hF₂ ⟨x, hx⟩⟩)
  have hSeq : S = ⨆ i ∈ s, X.basicOpen (F i) := by
    refine le_antisymm (fun x hx ↦ ?_) (iSup_le fun i ↦ iSup_le fun _ ↦ hF₁ i)
    obtain ⟨i, hi, hxi⟩ := Set.mem_iUnion₂.mp (hs hx)
    exact Opens.mem_iSup.2 ⟨i, Opens.mem_iSup.2 ⟨hi, hxi⟩⟩
  rw [hSeq]
  exact of_iSup_basicOpen_of_forall (T := fun _ ↦ True) (fun _ _ _ h ↦ h)
    (h₁ ⊥ (isAffineOpen_bot X))
    (fun U hU _ ↦ h₁ U hU) h₂ hW s.card s F le_rfl fun _ _ ↦ trivial

include h₁ h₂ in
/-- **Induction principle.**  Let `X` be quasi-separated, and let `P` hold for the affine opens, and
for `U ∪ V` if it holds for `U`, `V` and `U ∩ V`, with `U` quasi-compact and `V` affine.  Then `P`
holds for all quasi-compact opens. -/
@[stacks 08DR "induction on quasi-compact opens"]
theorem of_isCompact [QuasiSeparatedSpace X] (S : X.Opens) (hS : IsCompact (S : Set X)) : P S := by
  refine compact_open_induction_on S hS (h₁ ⊥ (isAffineOpen_bot X)) ?_
  intro T hT U hTP
  have hcpt : IsCompact ((T ⊓ (U : X.Opens) : X.Opens) : Set X) :=
    QuasiSeparatedSpace.inter_isCompact (T : Set X) (U : X.Opens) T.isOpen hT
      (U : X.Opens).isOpen U.2.isCompact
  exact h₂ T U hT U.2 hTP (h₁ _ U.2)
    (of_le_isAffineOpen h₁ h₂ U.2 (T ⊓ (U : X.Opens)) hcpt inf_le_right)

include h₁ h₂ in
/-- Under the same hypotheses `P` holds for `X`, if `X` is quasi-compact and quasi-separated. -/
@[stacks 08DR "induction on quasi-compact opens"]
theorem top [QuasiSeparatedSpace X] [CompactSpace X] : P ⊤ :=
  of_isCompact h₁ h₂ ⊤ (by rw [Opens.coe_top]; exact isCompact_univ)

include h₁ h₂ in
/-- Under the same hypotheses `P` holds for `X`, if `X` is quasi-compact and quasi-separated over an
affine scheme. -/
theorem top_of_qcqs_over_affine {S : Scheme.{u}} [IsAffine S] (f : X ⟶ S) [QuasiCompact f]
    [QuasiSeparated f] : P ⊤ :=
  have : QuasiSeparatedSpace X := quasiSeparatedSpace_of_quasiSeparated f
  have : CompactSpace X := (quasiCompact_iff_compactSpace f).1 inferInstance
  top h₁ h₂

end DCAG.AlgebraicGeometry.CompactOpenInduction
