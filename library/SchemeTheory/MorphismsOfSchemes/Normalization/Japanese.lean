/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Morphisms/Normalization/Japanese.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Preliminaries.Topology.Sober.Defs
public import SchemeTheory.LimitsOfSchemes.DescendingMorphisms.Relative
public import Preliminaries.CommutativeAlgebra.Algebra.DirectLimit.IsDirectedColimit
public import Mathlib.AlgebraicGeometry.Morphisms.Finite
public import SchemeTheory.ConstructionsOfSchemes.Nagata
public import SchemeTheory.LimitsOfSchemes.DescendingMorphisms.Finite
public import SchemeTheory.MorphismsOfSchemes.Normalization.Affine

/-!
# Normalization of a Japanese scheme

* `AlgebraicGeometry.normalization_isFinite`: the normalization of an integral Japanese scheme is
  finite over it.

## References

* [Stacks Project, Tag 035R](https://stacks.math.columbia.edu/tag/035R)
-/

@[expose] public noncomputable section

open CategoryTheory TopologicalSpace

universe u

namespace AlgebraicGeometry

/-- Over an affine open whose ring is Japanese, the normalization of an integral scheme is finite.
-/
private theorem normalization_restrict_isFinite_of_isJapanese
    (X : Scheme.{u}) [IsIntegral X]
    (hfinite : ∀ U : X.Opens, IsCompact (U : Set X) → (irreducibleComponents U).Finite)
    (U : X.affineOpens) [Nonempty U.val]
    (hU : IsJapaneseRing Γ(X, U.val)) :
    IsFinite (Scheme.normalization X hfinite ∣_ U.val) := by
  let A := Γ(X, U.val)
  let B := integralClosure A (FractionRing A)
  let e : Spec (.of A) ≅ U.val.toScheme := U.2.isoSpec.symm
  have : IsAffine U.val.toScheme := U.2
  let νU := preimageNormalizationIsoSpecIntegralClosure hfinite U.val e
  have hB : Module.Finite A B := hU.finite (FractionRing A)
  have hSpec : IsFinite (Spec.map (CommRingCat.ofHom (algebraMap A B))) :=
    (IsFinite.SpecMap_iff _).mpr (RingHom.finite_algebraMap.mpr hB)
  have hcomm :=
    preimageNormalizationIsoSpecIntegralClosure_hom_comp
      (X := X) (hX := hfinite) (U := U.val) (e := e)
  have hfactor : Scheme.normalization X hfinite ∣_ U.val =
      νU.hom ≫ Spec.map (CommRingCat.ofHom (algebraMap A B)) ≫ e.hom := by
    rw [← Category.assoc, ← Iso.comp_inv_eq]
    simpa [νU, A, B] using hcomm.symm
  rw [hfactor]
  infer_instance

/-- **Stacks 035R.** The normalization of an integral Japanese scheme is finite over it. -/
@[stacks 035R]
theorem normalization_isFinite (X : Scheme.{u}) [IsIntegral X]
    (hX : IsJapaneseScheme X) :
    let hfinite : ∀ U : X.Opens,
        IsCompact (U : Set X) → (irreducibleComponents U).Finite := by
      intro U _
      cases isEmpty_or_nonempty U with
      | inl hU =>
          rw [Set.finite_def]
          let : IsEmpty U := hU
          exact ⟨⟨∅, fun C ↦ isEmptyElim (C.2.1.nonempty.some)⟩⟩
      | inr hU =>
          let : Nonempty U := hU
          rw [irreducibleComponents_eq_singleton]
          exact Set.finite_singleton _
    IsFinite (Scheme.normalization X hfinite) := by
  intro hfinite
  let U : X → X.affineOpens := fun x => (hX x).choose
  have hcontains (x : X) : x ∈ (U x : X.Opens) := (hX x).choose_spec.choose
  have hJapanese (x : X) :
      let : Nonempty (U x).val := ⟨⟨x, hcontains x⟩⟩
      IsJapaneseRing Γ(X, (U x).val) :=
    (hX x).choose_spec.choose_spec
  have hcover : (⨆ x : X, (U x : X.Opens)) = ⊤ :=
    top_unique fun x _ => Opens.mem_iSup.mpr ⟨x, hcontains x⟩
  have := isZariskiLocalAtTarget_isFinite
  refine (IsZariskiLocalAtTarget.iff_of_iSup_eq_top (P := @IsFinite)
    (fun x : X => (U x : X.Opens)) hcover).mpr fun x => ?_
  have : Nonempty (U x).val := ⟨⟨x, hcontains x⟩⟩
  exact normalization_restrict_isFinite_of_isJapanese X hfinite (U x) (hJapanese x)

end AlgebraicGeometry
