/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.ImmersionBaseChange
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.OpenImmersionSurjectiveOnPointsIso
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.Spaces.FibreDegreeStratification
public import AlgebraicSpaceTheory.MoreOnMorphismsOfSpaces.EtaleSplitting
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.PointsMono
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.ProperPermanence
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.SeparatedCriteria
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.OpenSubspaceCorrespondence
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.OpenSubspaceGeneralizations
public import AlgebraicSpaceTheory.PushoutsOfAlgebraicSpaces.FibreProductClosure
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.CohomologyAndBaseChangeVanishing
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.ExtensionZeroCoherent.BoundedCoherentTriangulated
public import TopicsForDerivedCategoriesInGeometry.Duality.Independence
public import TopicsForDerivedCategoriesInGeometry.Reflexivity.Basic

/-!
# Two compactifications are dominated by a third

[Nee23, Lemma 8.5], for algebraic spaces: any two Nagata compactifications `f = p₁ ∘ j₁ = p₂ ∘ j₂`
of `f : Y ⟶ X`, with `jᵢ : Y ⟶ Xᵢ`, are dominated by a third, through morphisms of compactifications
(`CompactificationHom`).  The proof of [Nee23, Lemma 8.5] takes for the third a Nagata
compactification of `Y ⟶ X₁ ×_X X₂`; here it is the scheme-theoretic closure `Z` of `Y` in
`X₁ ×_X X₂` (Stacks 082X), as in the proof of Stacks 0F4B: `Y ⟶ X₁ ×_X X₂` is a quasi-compact
immersion (the diagonal `Y ⟶ Y ×_X Y` is a closed immersion, `f` being separated, and
`j₁ × j₂ : Y ×_X Y ⟶ X₁ ×_X X₂` is an open immersion, Stacks 03KN), so `Y ⟶ Z` is an open immersion
with dense image (Stacks 088G); the projections `qᵢ : Z ⟶ Xᵢ` are proper, and `qᵢ⁻¹(jᵢ(Y)) = Y`: the
canonical map `Y ⟶ Z ×_{Xᵢ} Y` is an open immersion, and it is surjective, since `Y` is dense in
`qᵢ⁻¹(jᵢ(Y))` and, being proper over `jᵢ(Y)`, has closed image there (Stacks 04NX); hence it is an
isomorphism.  The space `Z`, the space `X₁₂` of the proof of Stacks 0F4B, is AxiomMath's
`exists_isOpenImmersion_denseRange_closure_pullback`.

Consequently `f^!` does not depend on the compactification (`nonempty_upperShriek_iso`,
GL26 `sec:duality_functors`).

## Main results

* `isPullback_of_isOpenImmersion_of_denseRange`: `q⁻¹(j(T)) = k(T)`.
* `exists_closure_fibreProduct`: The closure of `Y` in `X₁ ×_X X₂` (the space `X₁₂` of the proof of
  Stacks 0F4B).
* `exists_dominating_compactification`: Two compactifications are dominated by a third ([Nee23,
  Lemma 8.5]).
* `nonempty_upperShriek_iso`: `f^!` does not depend on the compactification (GL26
  `sec:duality_functors`; [Nee23, Lemma 8.5, Construction 9.4]).

## References

* [Nee23] Lemma 8.5, Construction 9.4.
* [Stacks Project](https://stacks.math.columbia.edu), Tags 03KN, 04NX, 082X, 088G, 0F4B.
-/

public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space

namespace DCAG.Duality

universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian
attribute [local instance] pointTopology

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

section Presheaf

variable {T Z W : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}

/-- **`q⁻¹(j(T)) = k(T)`**: let `k : T ⟶ Z` be an open immersion with dense image, `q : Z ⟶ W`
separated and `j = k ≫ q` an open immersion.  Then the square `(k, 𝟙_T, q, j)` is cartesian: the
canonical map `T ⟶ T ×_W Z` is an open immersion (it is followed by the mono open immersion
`T ×_W Z ⟶ Z`), and it is surjective, since every point of `Z` over `j(T)` lies in `k(T)`
(AxiomMath's `preimage_range_subset_range_of_denseRange`), so it is an isomorphism. -/
theorem isPullback_of_isOpenImmersion_of_denseRange (hT : IsAlgebraicSpace B S hS T)
    (hZ : IsAlgebraicSpace B S hS Z) (hW : IsAlgebraicSpace B S hS W) (k : T ⟶ Z) (q : Z ⟶ W)
    (j : T ⟶ W) (hkq : k ≫ q = j) (hk : IsOpenImmersion B S hS k)
    (hdense : DenseRange (pointsMap B S hS T k)) (hq : IsSeparated B S hS q)
    (hj : IsOpenImmersion B S hS j) : IsPullback k (𝟙 T) q j := by
  have hP : IsAlgebraicSpace B S hS (pullback j q) :=
    AlgebraicGeometry.isAlgebraicSpace_pullback B S hS j q hT hZ hW
  let φ : T ⟶ pullback j q := pullback.lift (𝟙 T) k (by rw [Category.id_comp, hkq])
  have hφ₁ : φ ≫ pullback.fst j q = 𝟙 T := pullback.lift_fst _ _ _
  have hφ₂ : φ ≫ pullback.snd j q = k := pullback.lift_snd _ _ _
  have hsnd : IsOpenImmersion B S hS (pullback.snd j q) :=
    (MorphismProperty.relative_isStableUnderBaseChange
      (MorphismProperty.inverseImage
        (@AlgebraicGeometry.IsOpenImmersion.{u} : MorphismProperty Scheme.{u})
        (BigFppfOver.toScheme B S hS))).of_isPullback (IsPullback.of_hasPullback j q) hj
  have : Mono (pullback.snd j q) := mono_of_isOpenImmersion B S hS _ hsnd
  have hφo : IsOpenImmersion B S hS φ := isOpenImmersion_of_comp_mono B S hS φ (pullback.snd j q)
    (by rw [hφ₂]; exact hk)
  -- every point of `Z` over `j(T)` lies in `k(T)`
  have hsub := preimage_range_subset_range_of_denseRange hW hZ hT hT hq hj
    (isProper_of_isIso B S hS (𝟙 T)) (hkq.trans (Category.id_comp j).symm) hdense
  have hsurj : Function.Surjective (pointsMap B S hS T φ) := by
    intro x
    obtain ⟨t, ht⟩ := hsub (show pointsMap B S hS _ (pullback.snd j q) x ∈ _ from
      ⟨pointsMap B S hS _ (pullback.fst j q) x, by
        rw [← pointsMap_comp_apply, ← pointsMap_comp_apply, pullback.condition]⟩)
    refine ⟨t, pointsMap_injective_of_mono B S hS (pullback.snd j q) ?_⟩
    rw [← pointsMap_comp_apply, hφ₂, ht]
  have : IsIso φ := isIso_of_isOpenImmersion_of_surjective_pointsMap B S hS φ hφo hsurj
  refine IsPullback.of_iso (IsPullback.of_hasPullback j q).flip (asIso φ).symm (Iso.refl _)
    (Iso.refl _) (Iso.refl _) ?_ ?_ (by simp) (by simp)
  · simp [← hφ₂]
  · simp only [Iso.refl_hom, Category.comp_id, Iso.symm_hom, asIso_inv]
    exact (IsIso.inv_eq_of_hom_inv_id hφ₁).symm

variable {X X₁ X₂ : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}

/-- **The closure of `Y` in `X₁ ×_X X₂`** (the space `X₁₂` of the proof of Stacks 0F4B): for two
compactifications `f = p₁ ∘ j₁ = p₂ ∘ j₂` of a quasi-compact `f : T ⟶ X`, there are an algebraic
space `Z`, an open immersion `k : T ⟶ Z` and proper `qᵢ : Z ⟶ Xᵢ` with `p₁ ∘ q₁ = p₂ ∘ q₂` and both
squares `(k, 𝟙_T, qᵢ, jᵢ)` cartesian.  The space is AxiomMath's
`exists_isOpenImmersion_denseRange_closure_pullback` for `T ×_T T ≅ T`. -/
theorem exists_closure_fibreProduct (hT : IsAlgebraicSpace B S hS T)
    (hX : IsAlgebraicSpace B S hS X)
    (hX₁ : IsAlgebraicSpace B S hS X₁) (hX₂ : IsAlgebraicSpace B S hS X₂) {f : T ⟶ X}
    {j₁ : T ⟶ X₁} {j₂ : T ⟶ X₂} {p₁ : X₁ ⟶ X} {p₂ : X₂ ⟶ X} (hj₁ : IsOpenImmersion B S hS j₁)
    (hj₂ : IsOpenImmersion B S hS j₂) (hp₁ : IsProper B S hS p₁) (hp₂ : IsProper B S hS p₂)
    (h₁ : j₁ ≫ p₁ = f) (h₂ : j₂ ≫ p₂ = f) (hfqc : IsQuasiCompact B S hS f) :
    ∃ (Z : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u) (_ : IsAlgebraicSpace B S hS Z) (k : T ⟶ Z)
      (q₁ : Z ⟶ X₁) (q₂ : Z ⟶ X₂), IsOpenImmersion B S hS k ∧ IsProper B S hS q₁ ∧
        IsProper B S hS q₂ ∧ q₁ ≫ p₁ = q₂ ≫ p₂ ∧ IsPullback k (𝟙 T) q₁ j₁ ∧
          IsPullback k (𝟙 T) q₂ j₂ := by
  have hfs : IsSeparated B S hS f := by
    rw [← h₁]
    exact isSeparated_comp B S hS _ _
      (isSeparated_of_isImmersion B S hS (isImmersion_of_isOpenImmersion B S hS hj₁)) hp₁.1
  have hid := isProper_of_isIso B S hS (𝟙 T)
  obtain ⟨Z, k, q₁, q₂, hZ, hk, hd, hk₁, hk₂, hq, hq₂, -⟩ :=
    exists_isOpenImmersion_denseRange_closure_pullback hX hT hT hT hX₁ hX₂ hid hid hfs hfqc hp₁
      hp₂.1 hj₁ hj₂ ((Category.id_comp f).trans h₁.symm) ((Category.id_comp f).trans h₂.symm)
  have hq₁ : IsProper B S hS q₁ := isProper_of_comp_of_isSeparated B S hS hZ hX₁ hX q₁ p₁
    (by rw [hq]; exact isProper_comp' B S hS _ _ hX₂ hX hq₂ hp₂) hp₁.1
  -- the diagonal `T ≅ T ×_T T`
  let δ : T ⟶ pullback (𝟙 T) (𝟙 T) := pullback.lift (𝟙 T) (𝟙 T) rfl
  have hδ : IsIso δ := inferInstanceAs (IsIso (pullback.diagonal (𝟙 T)))
  have hδk : IsOpenImmersion B S hS (δ ≫ k) :=
    isOpenImmersion_comp B S hS _ _ (isOpenImmersion_of_isIso B S hS δ) hk
  have hδs : Function.Surjective (pointsMap B S hS T δ) := by
    refine .of_comp (g := pointsMap B S hS _ (inv δ)) ?_
    rw [← pointsMap_comp, IsIso.inv_hom_id, pointsMap_id]
    exact Function.surjective_id
  have hδd : DenseRange (pointsMap B S hS T (δ ≫ k)) := by
    rw [DenseRange, pointsMap_comp, hδs.range_comp]
    exact hd
  have hδ₁ : (δ ≫ k) ≫ q₁ = j₁ := by
    rw [Category.assoc, hk₁, pullback.lift_fst_assoc, Category.id_comp]
  have hδ₂ : (δ ≫ k) ≫ q₂ = j₂ := by
    rw [Category.assoc, hk₂, pullback.lift_snd_assoc, Category.id_comp]
  exact ⟨Z, hZ, δ ≫ k, q₁, q₂, hδk, hq₁, hq₂, hq,
    isPullback_of_isOpenImmersion_of_denseRange hT hZ hX₁ _ _ j₁ hδ₁ hδk hδd hq₁.1 hj₁,
    isPullback_of_isOpenImmersion_of_denseRange hT hZ hX₂ _ _ j₂ hδ₂ hδk hδd hq₂.1 hj₂⟩

end Presheaf

section Compactifications

/-- **Two compactifications are dominated by a third** ([Nee23, Lemma 8.5]): for
compactifications `c₁`, `c₂` of a quasi-compact `f : Y ⟶ X` of algebraic spaces there is a
compactification `c₃` with morphisms of compactifications `c₃ ⟶ c₁` and `c₃ ⟶ c₂`. -/
theorem exists_dominating_compactification {Y X : AlgebraicSpaces B S hS} {f : Y ⟶ X}
    (c₁ c₂ : Compactification f) (hfqc : IsQuasiCompact B S hS f.hom) :
    ∃ c₃ : Compactification f,
      Nonempty (CompactificationHom c₃ c₁) ∧ Nonempty (CompactificationHom c₃ c₂) := by
  obtain ⟨Z, hZa, k, q₁, q₂, hk, hq₁, hq₂, hcomm, hpb₁, hpb₂⟩ :=
    exists_closure_fibreProduct Y.2 X.2 c₁.space.2 c₂.space.2 c₁.isOpenImmersion_j
      c₂.isOpenImmersion_j c₁.isProper_p c₂.isProper_p (congrArg (fun g ↦ g.hom) c₁.fac)
      (congrArg (fun g ↦ g.hom) c₂.fac) hfqc
  let Zs : AlgebraicSpaces B S hS := ⟨Z, hZa⟩
  have hkq : k ≫ q₁ = c₁.j.hom := hpb₁.w.trans (Category.id_comp _)
  let c₃ : Compactification f :=
    { space := Zs
      j := ObjectProperty.homMk k
      p := ObjectProperty.homMk (q₁ ≫ c₁.p.hom)
      isOpenImmersion_j := hk
      isProper_p := isProper_comp' B S hS _ _ c₁.space.2 X.2 hq₁ c₁.isProper_p
      fac := by
        refine ObjectProperty.hom_ext _ ?_
        rw [ObjectProperty.FullSubcategory.comp_hom, ObjectProperty.homMk_hom,
          ObjectProperty.homMk_hom, ← Category.assoc, hkq]
        exact congrArg (fun g ↦ g.hom) c₁.fac }
  have hφ₁ : IsPullback c₃.j (𝟙 Y) (ObjectProperty.homMk q₁ : Zs ⟶ c₁.space) c₁.j :=
    IsPullback.of_map_of_faithful (F := ObjectProperty.ι _) hpb₁
  have hφ₂ : IsPullback c₃.j (𝟙 Y) (ObjectProperty.homMk q₂ : Zs ⟶ c₂.space) c₂.j :=
    IsPullback.of_map_of_faithful (F := ObjectProperty.ι _) hpb₂
  exact ⟨c₃, ⟨⟨ObjectProperty.homMk q₁, hq₁, rfl, hφ₁⟩⟩,
    ⟨⟨ObjectProperty.homMk q₂, hq₂, ObjectProperty.hom_ext _ hcomm.symm, hφ₂⟩⟩⟩

/-- **`f^!` does not depend on the compactification** (GL26 `sec:duality_functors`; [Nee23, Lemma
8.5, Construction 9.4]): for two Nagata compactifications `c₁`, `c₂` of `f : Y ⟶ X`, `X` Noetherian
and `Y` quasi-compact and quasi-separated, `Lj₁^* ∘ p₁^× ≅ Lj₂^* ∘ p₂^×` on all of `D_qc(X)`,
through a compactification dominating both (`exists_dominating_compactification`,
`upperShriekIsoOfHom`). -/
theorem nonempty_upperShriek_iso {Y X : AlgebraicSpaces B S hS} {f : Y ⟶ X}
    (c₁ c₂ : Compactification f) (hXN : IsNoetherian B S hS X.1)
    (hYqc : IsQuasiCompactSpace B S hS Y.1) (hYqs : AlgebraicSpace.IsQuasiSeparatedSpace Y) :
    Nonempty (upperShriek c₁ hXN.1 hXN.2.1 ≅ upperShriek c₂ hXN.1 hXN.2.1) := by
  obtain ⟨c₃, ⟨φ₁⟩, ⟨φ₂⟩⟩ := exists_dominating_compactification c₁ c₂
    (isQuasiCompact_of_isQuasiCompactSpace B S hS X.2 hXN.2.1 hYqc f.hom)
  exact ⟨(upperShriekIsoOfHom φ₁ hXN hYqc hYqs).symm ≪≫ upperShriekIsoOfHom φ₂ hXN hYqc hYqs⟩

end Compactifications

end DCAG.Duality

#print axioms DCAG.Duality.isPullback_of_isOpenImmersion_of_denseRange
#print axioms DCAG.Duality.exists_closure_fibreProduct
#print axioms DCAG.Duality.exists_dominating_compactification
#print axioms DCAG.Duality.nonempty_upperShriek_iso
