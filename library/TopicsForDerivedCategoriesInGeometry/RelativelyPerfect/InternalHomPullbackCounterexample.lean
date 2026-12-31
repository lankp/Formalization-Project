/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.InternalHom.Pullback
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Perfect.SquareZeroQuotient
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Spaces.AffineDerivedPushforwardPullbackTensor
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Supported.Basic
public import SchemeTheory.TopologiesOnSchemes.Fppf.ContainingSet
public import TopicsForDerivedCategoriesInGeometry.RelativelyPerfect.FiniteTorDimension

/-!
# The pullback of the internal Hom along a map of infinite tor-dimension

The canonical morphism `Lf^*𝐑𝓗om(E, G) ⟶ 𝐑𝓗om(Lf^*E, Lf^*G)` is invertible for `E` pseudo-coherent
and `G ∈ D^+_qc` when `f` has finite tor-dimension (`isIso_qcHomPullbackMap_of_isPseudoCoherent`,
[GL26, Lemma 2.16]).  This file shows that the tor-dimension hypothesis cannot be dropped: for the
closed point `i : Spec k ⟶ Spec k[ε]` of the dual numbers, `E = k` and `G = 𝒪`, the canonical
morphism is not invertible ([GL26, Example 2.17]).

The argument works for any ring `R` with an element `x` such that `x² = 0` and the annihilator of
`x` is `x R`, and any map `g : Spec R' ⟶ Spec R` whose map on rings kills `x`, with `R' ≠ 0`.  For
`E = (R ⧸ x)^~` and `G = 𝒪`: `R𝓗om(E, 𝒪) ≅ E`, so the source `Lg^*R𝓗om(E, 𝒪)` has cohomology
`𝒪_{Spec R'}` in every degree `-j ≤ 0`, while the target `R𝓗om(Lg^*E, 𝒪)` is represented by the
complex `0 ⟶ 𝒪 ⟶ 𝒪 ⟶ ⋯` with zero differentials; the two differ in degree `-1`.

## Main results

* `DCAG.AlgebraicSpace.not_isIso_sheafHomPullbackMap_of_sq_eq_zero`: the canonical map
  `ρ_g : Lg^*R𝓗om(E, G) ⟶ R𝓗om(Lg^*E, Lg^*G)` for the derived sheaf Hom is not invertible at
  `((R ⧸ x)^~, 𝒪)`.
* `DCAG.AlgebraicSpace.not_isIso_qcHomPullbackMap_of_sq_eq_zero`: the canonical morphism for the
  internal Hom `𝐑𝓗om` of `D_qc` is not invertible there, for every choice of coherators.
* `DCAG.AlgebraicSpace.nonempty_sheafHom_dualNumberResidue_iso`,
  `DCAG.AlgebraicSpace.nonempty_pull_dualNumberResidue_iso`,
  `DCAG.AlgebraicSpace.nonempty_pull_structureDerived_dualNumber_iso`,
  `DCAG.AlgebraicSpace.nonempty_homology_pull_sheafHom_dualNumberResidue_iso`,
  `DCAG.AlgebraicSpace.nonempty_sheafHom_pull_dualNumberResidue_iso`,
  `DCAG.AlgebraicSpace.isZero_homology_sheafHom_pull_dualNumberResidue`: for the closed point of
  `Spec k[ε]` and `E = k`, the complexes `R𝓗om(E, 𝒪)`, `Li^*E`, `Li^*𝒪` and `R𝓗om(Li^*E, Li^*𝒪)` and
  their cohomology.
* `DCAG.AlgebraicSpace.not_isIso_qcHomPullbackMap_dualNumber`: the example of the dual numbers.

## References

* [GL26] Example 2.17.
* [Stacks Project, Tag 08I3](https://stacks.math.columbia.edu/tag/08I3)
* [Stacks Project, Tag 0A8A](https://stacks.math.columbia.edu/tag/0A8A)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space Opposite
open AlgebraicGeometry.Space.SheafHomBaseChangeCounterexample (space quotientDerived)

namespace DCAG.AlgebraicSpace

open DCAG.RelativelyPerfect

universe u

attribute [local instance 10000] HasDerivedCategory.standard

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

/-! ### A ring with a square-zero element -/

section General

variable {U U' : BigFppfOver B S hS} [IsAffine ((BigFppfOver.toScheme B S hS).obj U)]
  [IsAffine ((BigFppfOver.toScheme B S hS).obj U')] (g₀ : U' ⟶ U)
  {x : Γ((BigFppfOver.toScheme B S hS).obj U, ⊤)}

/-- `(R ⧸ x)^~` has quasi-coherent cohomology. -/
theorem dqc_quotientDerived (x : Γ((BigFppfOver.toScheme B S hS).obj U, ⊤)) :
    Dqc (space U) (quotientDerived U x) :=
  qcohDerived_representedAffineDerivedAssociated_obj B S hS U _

/-- **The map `ρ_g` of Stacks 08I3 is not invertible along a map that kills a square-zero
element.**  Let `R` be the ring of global functions of an affine `U`, and `x ∈ R` with `x² = 0`
and annihilator `x R`.  For a map `g : U' ⟶ U` of affine objects whose map on global functions
kills `x`, with `R' ≠ 0`, the map
`Lg^*R𝓗om((R ⧸ x)^~, 𝒪) ⟶ R𝓗om(Lg^*(R ⧸ x)^~, Lg^*𝒪)` is not an isomorphism: the cohomology of
its source in degree `-1` is `𝒪_{U'}`
(`SheafHomBaseChangeCounterexample.nonempty_homology_pullback_sheafHomQuotientDerived_iso`), and
its target is represented by the complex `0 ⟶ 𝒪 ⟶ 𝒪 ⟶ ⋯` with zero differentials
(`SheafHomBaseChangeCounterexample.nonempty_sheafHom_pullback_quotientDerived_iso`, with
`Lg^*𝒪 ≅ 𝒪` by `smallEtaleDerivedPullbackUnitIso`), whose cohomology in degree `-1` vanishes. -/
theorem not_isIso_sheafHomPullbackMap_of_sq_eq_zero (hx : x * x = 0)
    (hker : ∀ r : Γ((BigFppfOver.toScheme B S hS).obj U, ⊤), x * r = 0 → ∃ s, x * s = r)
    (hψ : (representedAffineCommRingCatHom B S hS g₀).hom x = 0)
    [Nontrivial Γ((BigFppfOver.toScheme B S hS).obj U', ⊤)] :
    ¬ IsIso (sheafHomPullbackMap (representedSpaceMap B S hS g₀) (quotientDerived U x)
      (structureDerived (space U))) := by
  intro hiso
  let g := representedSpaceMap B S hS g₀
  obtain ⟨e⟩ :=
    SheafHomBaseChangeCounterexample.nonempty_homology_pullback_sheafHomQuotientDerived_iso
      hx hker hψ 1
  obtain ⟨d⟩ :=
    SheafHomBaseChangeCounterexample.nonempty_sheafHom_pullback_quotientDerived_iso hx hker hψ
  have htgt := (CochainComplex.isZero_homology_nonnegConst (SheafOfModules.unit
    (ringedToposStructureRingSheaf B S hS (space U'))) (n := -1) (by lia)).of_iso
      ((DerivedCategory.homologyFunctor _ (-1)).mapIso d)
  refine SheafHomBaseChangeCounterexample.not_isZero_unit (U' := U') (htgt.of_iso ?_)
  exact e.symm ≪≫ (DerivedCategory.homologyFunctor _ (-1)).mapIso (@asIso _ _ _ _ _ hiso ≪≫
    ((sheafHom (space U')).obj (op ((pull g).obj (quotientDerived U x)))).mapIso
      (smallEtaleDerivedPullbackUnitIso B S hS g))

/-- **The canonical morphism of [GL26, Lemma 2.16] is not invertible along a map that kills a
square-zero element**, for every choice of coherators: under the hypotheses of
`not_isIso_sheafHomPullbackMap_of_sq_eq_zero`, the morphism
`Lg^*𝐑𝓗om((R ⧸ x)^~, 𝒪) ⟶ 𝐑𝓗om(Lg^*(R ⧸ x)^~, Lg^*𝒪)` of `D_qc(U')` is not an isomorphism.  The
counits of the coherators are invertible at both internal Homs (Stacks 0A8A), so this morphism
is invertible exactly when `ρ_g` is. -/
theorem not_isIso_qcHomPullbackMap_of_sq_eq_zero (hx : x * x = 0)
    (hker : ∀ r : Γ((BigFppfOver.toScheme B S hS).obj U, ⊤), x * r = 0 → ∃ s, x * s = r)
    (hψ : (representedAffineCommRingCatHom B S hS g₀).hom x = 0)
    [Nontrivial Γ((BigFppfOver.toScheme B S hS).obj U', ⊤)]
    {QX : D B S hS (space U) ⥤ (Dqc (space U)).FullSubcategory} (adjX : (Dqc (space U)).ι ⊣ QX)
    {QY : D B S hS (space U') ⥤ (Dqc (space U')).FullSubcategory}
    (adjY : (Dqc (space U')).ι ⊣ QY) :
    ¬ IsIso (qcHomPullbackMap (representedSpaceMap B S hS g₀) adjX adjY
      ⟨quotientDerived U x, dqc_quotientDerived x⟩
      ⟨structureDerived (space U), qcohDerived_singleFunctor_structureModule⟩) := by
  intro hiso
  let g := representedSpaceMap B S hS g₀
  have hE := SheafHomBaseChangeCounterexample.isPseudoCoherent_quotientDerived U hx hker
  have hO : DplusQc (space U) (structureDerived (space U)) :=
    SheafHomBaseChangeCounterexample.derivedCategoryBPlus_structureDerived U
  have : (Dqc (space U')).IsClosedUnderIsomorphisms :=
    instIsClosedUnderIsomorphismsDqc (space U')
  have hY : Dqc (space U') (sheafHomObj ((pull g).obj (quotientDerived U x))
      ((pull g).obj (structureDerived (space U)))) :=
    (Dqc (space U')).prop_of_iso
      (((sheafHom (space U')).obj (op ((pull g).obj (quotientDerived U x)))).mapIso
        (smallEtaleDerivedPullbackUnitIso B S hS g).symm)
      (sheafHomObj_mem_Dqc_of_isPseudoCoherent
        (isPseudoCoherent_smallEtaleDerivedModulePullback g _ hE)
        (SheafHomBaseChangeCounterexample.derivedCategoryBPlus_structureDerived U'))
  let E : (Dqc (space U)).FullSubcategory := ⟨quotientDerived U x, dqc_quotientDerived x⟩
  let G : (Dqc (space U)).FullSubcategory :=
    ⟨structureDerived (space U), qcohDerived_singleFunctor_structureModule⟩
  have h1 : IsIso (adjX.counit.app (sheafHomObj E.obj G.obj)) :=
    isIso_counit_app_of_mem adjX (sheafHomObj_mem_Dqc_of_isPseudoCoherent hE hO)
  have h2 : IsIso (adjY.counit.app (sheafHomObj ((pull g).obj E.obj) ((pull g).obj G.obj))) :=
    isIso_counit_app_of_mem adjY hY
  have h3 : IsIso ((Dqc (space U')).ι.map (qcHomPullbackMap g adjX adjY E G) ≫
      adjY.counit.app (sheafHomObj ((pull g).obj E.obj) ((pull g).obj G.obj))) :=
    @IsIso.comp_isIso _ _ _ _ _ _ _ (Functor.map_isIso _ _) h2
  rw [qcHomPullbackMap_comp_counit g adjX adjY E G] at h3
  exact not_isIso_sheafHomPullbackMap_of_sq_eq_zero g₀ hx hker hψ
    (@IsIso.of_isIso_comp_left _ _ _ _ _ _ _ (Functor.map_isIso (pull g) _) h3)

end General

/-! ### The dual numbers -/

section DualNumber

variable (k : Type u) [Field k]

/-- The ring of dual numbers `A = k[ε]/(ε²)`.  An abbreviation, so that the elements of
`DualNumber k` are elements of it. -/
abbrev dualNumberRing : CommRingCat.{u} := CommRingCat.of (DualNumber k)

/-- The reduction `A → k`, `a + bε ↦ a`. -/
def dualNumberReduction : dualNumberRing k ⟶ CommRingCat.of k :=
  CommRingCat.ofHom (TrivSqZeroExt.fstHom k k k).toRingHom

/-- The reduction `A → k` of the dual numbers sends `a + bε` to `a`. -/
theorem dualNumberReduction_apply (a : DualNumber k) :
    ConcreteCategory.hom (dualNumberReduction k) a = a.fst :=
  rfl

/-- There is a site containing `Spec k[ε]/(ε²)` and `Spec k`, the site of the example below. -/
theorem exists_contains_spec_dualNumberRing_and_spec_field : ∃ B : BigFppfSite.{u},
    B.Contains (Spec (dualNumberRing k)) ∧ B.Contains (Spec (.of k)) := by
  obtain ⟨B, hB⟩ := BigFppfSite.exists_containing
    ({Spec (dualNumberRing k), Spec (.of k)} : Set Scheme.{u})
  exact ⟨B, hB _ (by simp), hB _ (by simp)⟩

variable (hA : B.Contains (Spec (dualNumberRing k)))
  (hk : B.Contains (Spec (.of k)))

/-- `Spec k` over `Spec A`, as an object of the big fppf site.  An abbreviation, so that results on
`fieldObject` apply. -/
abbrev residueFieldObj : BigFppfOver B (Spec (dualNumberRing k)) hA :=
  fieldObject hA hk (Spec.map (dualNumberReduction k))

/-- The scheme underlying `residueFieldObj k hA hk` is affine. -/
instance : IsAffine ((BigFppfOver.toScheme _ _ hA).obj (residueFieldObj k hA hk)) :=
  inferInstanceAs (IsAffine (Spec (.of k)))

/-- The closed immersion `Spec k ⟶ Spec A`, over `Spec A`.  An abbreviation, so that its underlying
morphism of schemes is seen to be the spectrum of the reduction. -/
abbrev dualNumberClosedPointObj : residueFieldObj k hA hk ⟶ baseObject B _ hA :=
  Over.homMk ⟨Spec.map (dualNumberReduction k)⟩ (Category.comp_id _)

/-- The closed point `i : Spec k ⟶ Spec A` of the dual numbers, as a morphism of algebraic
spaces.  An abbreviation, so that AxiomMath's results on `representedSpaceMap` apply. -/
abbrev dualNumberClosedPoint : space (residueFieldObj k hA hk) ⟶ space (baseObject B _ hA) :=
  representedSpaceMap _ _ _ (dualNumberClosedPointObj k hA hk)

/-- The ring of global functions of `Spec A` is `A`. -/
def dualNumberRingEquiv : DualNumber k ≃+*
    Γ((BigFppfOver.toScheme _ _ hA).obj (baseObject B _ hA), ⊤) :=
  (Scheme.ΓSpecIso (dualNumberRing k)).symm.commRingCatIsoToRingEquiv

/-- The ring of global functions of `Spec k` is `k`. -/
def residueFieldRingEquiv : k ≃+*
    Γ((BigFppfOver.toScheme _ _ hA).obj (residueFieldObj k hA hk), ⊤) :=
  (Scheme.ΓSpecIso (.of k)).symm.commRingCatIsoToRingEquiv

/-- The element `ε` of the ring of global functions of `Spec A`. -/
def dualNumberEps :
    Γ((BigFppfOver.toScheme _ _ hA).obj (baseObject B _ hA), ⊤) :=
  dualNumberRingEquiv k hA DualNumber.eps

/-- The element `dualNumberEps` of the ring of global functions of `Spec A` corresponds to `ε` under
the isomorphism of this ring with `A`. -/
theorem dualNumberEps_eq : dualNumberEps k hA = dualNumberRingEquiv k hA DualNumber.eps :=
  rfl

/-- The object `E = k = (A ⧸ ε)^~` of `D(𝒪_{Spec A})`.  An abbreviation, so that the results on
`quotientDerived` apply. -/
abbrev dualNumberResidue : D _ _ _ (space (baseObject B _ hA)) :=
  quotientDerived (baseObject B _ hA) (dualNumberEps k hA)

/-- `ε² = 0`. -/
theorem dualNumberEps_mul_self : dualNumberEps k hA * dualNumberEps k hA = 0 := by
  rw [dualNumberEps_eq, ← map_mul, DualNumber.eps_mul_eps, map_zero]

/-- The annihilator of `ε` in `A` is `ε A`. -/
theorem exists_dualNumberEps_mul_eq
    (r : Γ((BigFppfOver.toScheme _ _ hA).obj (baseObject B _ hA), ⊤))
    (hr : dualNumberEps k hA * r = 0) :
    ∃ s, dualNumberEps k hA * s = r := by
  obtain ⟨a, rfl⟩ := (dualNumberRingEquiv k hA).surjective r
  have ha : DualNumber.eps * a = 0 := (dualNumberRingEquiv k hA).injective (by
    simpa [dualNumberEps_eq] using hr)
  have hfst : a.fst = 0 := by simpa using congrArg TrivSqZeroExt.snd ha
  refine ⟨dualNumberRingEquiv k hA (TrivSqZeroExt.inl a.snd), ?_⟩
  rw [dualNumberEps_eq, ← map_mul]
  congr 1
  ext <;> simp [hfst]

/-- The closed point kills `ε`. -/
theorem representedAffineCommRingCatHom_dualNumberClosedPointObj_eps :
    (representedAffineCommRingCatHom _ _ _ (dualNumberClosedPointObj k hA hk)).hom
      (dualNumberEps k hA) = 0 := by
  change (Spec.map (dualNumberReduction k)).appTop.hom
    ((Scheme.ΓSpecIso (dualNumberRing k)).inv.hom DualNumber.eps) = 0
  rw [← CommRingCat.comp_apply, ← Scheme.ΓSpecIso_inv_naturality, CommRingCat.comp_apply]
  exact (congrArg _ ((dualNumberReduction_apply k _).trans DualNumber.fst_eps)).trans (map_zero _)

/-- The ring of global functions of `Spec k` is nontrivial. -/
instance : Nontrivial Γ((BigFppfOver.toScheme _ _ hA).obj (residueFieldObj k hA hk), ⊤) :=
  (residueFieldRingEquiv k hA hk).symm.toEquiv.nontrivial

/-- `E = k` is pseudo-coherent on `Spec A`: it has the periodic free resolution
`⋯ ⟶ A ⟶ A ⟶ A` with differentials multiplication by `ε`. -/
theorem isPseudoCoherent_dualNumberResidue :
    IsPseudoCoherent (space (baseObject B _ hA)) (dualNumberResidue k hA) :=
  SheafHomBaseChangeCounterexample.isPseudoCoherent_quotientDerived _
    (dualNumberEps_mul_self k hA) (exists_dualNumberEps_mul_eq k hA)

/-- `G = 𝒪` is perfect relative to the identity of `Spec A`: the identity has finite
tor-dimension. -/
theorem isRelativelyPerfect_id_structureDerived (X : AlgebraicSpaces B S hS) :
    RelativelyPerfect.IsRelativelyPerfect (𝟙 X) (structureDerived X) :=
  (isRelativelyPerfect_structureDerived_iff (𝟙 X)).2 (hasGlobalFiniteTorDimension_id X)

/-- **Example 2.17** (`2.17`), the computation of `𝐑Hom_A(k, A)`: it is `k`.  On `X = Spec A` this
is `R𝓗om(E, 𝒪) ≅ E` for `E = k`. -/
@[paper GL26 "2.17" "(𝐑Hom_A(k, A))"]
theorem nonempty_sheafHom_dualNumberResidue_iso :
    Nonempty (sheafHomObj (dualNumberResidue k hA) (structureDerived (space (baseObject B _ hA))) ≅
      dualNumberResidue k hA) :=
  SheafHomBaseChangeCounterexample.nonempty_sheafHom_quotientDerived_iso
    (dualNumberEps_mul_self k hA) (exists_dualNumberEps_mul_eq k hA)

/-- **Example 2.17** (`2.17`), the computation of `k ⊗_A^𝐋 k`, that is, of `Li^*k`: it is
represented by the complex `⋯ ⟶ k ⟶ k ⟶ 0` with zero differentials and a copy of `k` in every
degree `≤ 0`, by the periodic free resolution of `k`. -/
@[paper GL26 "2.17" "(k ⊗_A^𝐋 k)"]
theorem nonempty_pull_dualNumberResidue_iso :
    Nonempty ((pull (dualNumberClosedPoint k hA hk)).obj (dualNumberResidue k hA) ≅
      DerivedCategory.Q.obj (CochainComplex.nonposConst (SheafOfModules.unit
        (ringedToposStructureRingSheaf _ _ _ (space (residueFieldObj k hA hk)))))) :=
  SheafHomBaseChangeCounterexample.nonempty_pullback_quotientDerived_iso
    (dualNumberEps_mul_self k hA) (exists_dualNumberEps_mul_eq k hA)
    (representedAffineCommRingCatHom_dualNumberClosedPointObj_eps k hA hk)

/-- **Example 2.17** (`2.17`): `Li^*A ≅ k`, that is, `Li^*𝒪_{Spec A} ≅ 𝒪_{Spec k}`; AxiomMath's
`AlgebraicGeometry.Space.smallEtaleDerivedPullbackUnitIso`. -/
@[paper GL26 "2.17" "(Li^*A)"]
theorem nonempty_pull_structureDerived_dualNumber_iso :
    Nonempty ((pull (dualNumberClosedPoint k hA hk)).obj
        (structureDerived (space (baseObject B _ hA))) ≅
      structureDerived (space (residueFieldObj k hA hk))) :=
  ⟨smallEtaleDerivedPullbackUnitIso _ _ _ (dualNumberClosedPoint k hA hk)⟩

/-- **Example 2.17** (`2.17`), the cohomology of the source: `H^{-j}(Li^*𝐑Hom_A(k, A)) ≅ k` for
every `j ≥ 0`. -/
@[paper GL26 "2.17" "(cohomology of Li^*𝐑Hom_A(k, A))"]
theorem nonempty_homology_pull_sheafHom_dualNumberResidue_iso (j : ℕ) :
    Nonempty ((DerivedCategory.homologyFunctor _ (-(j : ℤ))).obj
        ((pull (dualNumberClosedPoint k hA hk)).obj (sheafHomObj (dualNumberResidue k hA)
          (structureDerived (space (baseObject B _ hA))))) ≅
      SheafOfModules.unit
        (ringedToposStructureRingSheaf _ _ _ (space (residueFieldObj k hA hk)))) :=
  SheafHomBaseChangeCounterexample.nonempty_homology_pullback_sheafHomQuotientDerived_iso
    (dualNumberEps_mul_self k hA) (exists_dualNumberEps_mul_eq k hA)
    (representedAffineCommRingCatHom_dualNumberClosedPointObj_eps k hA hk) j

/-- **Example 2.17** (`2.17`), the target: `𝐑Hom_k(Li^*k, Li^*A)` is represented by the complex
`0 ⟶ k ⟶ k ⟶ ⋯` with zero differentials and a copy of `k` in every degree `≥ 0`. -/
@[paper GL26 "2.17" "(𝐑Hom_k(Li^*k, Li^*A))"]
theorem nonempty_sheafHom_pull_dualNumberResidue_iso :
    Nonempty (sheafHomObj ((pull (dualNumberClosedPoint k hA hk)).obj (dualNumberResidue k hA))
        ((pull (dualNumberClosedPoint k hA hk)).obj
          (structureDerived (space (baseObject B _ hA)))) ≅
      DerivedCategory.Q.obj (CochainComplex.nonnegConst (SheafOfModules.unit
        (ringedToposStructureRingSheaf _ _ _ (space (residueFieldObj k hA hk)))))) := by
  obtain ⟨e⟩ := SheafHomBaseChangeCounterexample.nonempty_sheafHom_pullback_quotientDerived_iso
    (dualNumberEps_mul_self k hA) (exists_dualNumberEps_mul_eq k hA)
    (representedAffineCommRingCatHom_dualNumberClosedPointObj_eps k hA hk)
  exact ⟨((sheafHom _).obj _).mapIso (smallEtaleDerivedPullbackUnitIso _ _ _ _) ≪≫ e⟩

/-- **Example 2.17** (`2.17`), the cohomology of the target: `H^n(𝐑Hom_k(Li^*k, Li^*A)) = 0` for
`n < 0`; in [GL26] for `n = -1`. -/
@[paper GL26 "2.17" "(vanishing for 𝐑Hom_k(Li^*k, Li^*A))"]
theorem isZero_homology_sheafHom_pull_dualNumberResidue {n : ℤ} (hn : n < 0) :
    IsZero ((DerivedCategory.homologyFunctor _ n).obj
      (sheafHomObj ((pull (dualNumberClosedPoint k hA hk)).obj (dualNumberResidue k hA))
        ((pull (dualNumberClosedPoint k hA hk)).obj
          (structureDerived (space (baseObject B _ hA)))))) := by
  obtain ⟨e⟩ := nonempty_sheafHom_pull_dualNumberResidue_iso k hA hk
  exact (CochainComplex.isZero_homology_nonnegConst _ hn).of_iso
    ((DerivedCategory.homologyFunctor _ n).mapIso e)

/-- **Example 2.17** (`2.17`).  For a field `k`, the dual numbers `A = k[ε]/(ε²)`, the closed
point `i : Spec k ⟶ Spec A`, `E = k` and `F = 𝒪_{Spec A}`, the canonical morphism
`Li^*𝐑𝓗om(E, F) ⟶ 𝐑𝓗om(Li^*E, Li^*F)` of Lemma 2.16 (`lem:gortz_wedhorn_internal_hom`) is not
an isomorphism, for every choice of coherators.  The big fppf site is any one that contains
`Spec A` and `Spec k`; there is one by AxiomMath's
`AlgebraicGeometry.BigFppfSite.exists_containing`.

Source statement: "Let $k$ be a field. Set $A:=k[\varepsilon]/(\varepsilon^2)$,
$f:=1_{\operatorname{Spec}(A)}\colon \operatorname{Spec}(A)\to\operatorname{Spec}(A)$,
$E:=k=A/(\varepsilon)$, and $F:=A$. Then $f$ is flat and finitely presented, $E$ is
pseudocoherent, and $F$ is perfect relative to $\operatorname{Spec}(A)$. Consider the closed
immersion $i\colon \operatorname{Spec}(k)\to\operatorname{Spec}(A)$. […] Thus, the canonical
base change morphism $\mathbf{L}i^\ast \mathbf{R}\operatorname{Hom}_A(k,A) \to
\mathbf{R}\operatorname{Hom}_k (\mathbf{L}i^\ast k, \mathbf{L}i^\ast A)$ is not an isomorphism."

The side conditions of the example are, in the order printed: `𝟙 (Spec A)` is flat and locally
of finite presentation (AxiomMath's `AlgebraicGeometry.Space.isFlat_id` and
`AlgebraicGeometry.Space.isLocallyOfFinitePresentation_id`); `E` is pseudo-coherent
(`isPseudoCoherent_dualNumberResidue`); `F` is perfect relative to `𝟙 (Spec A)`
(`isRelativelyPerfect_id_structureDerived`).  The periodic resolution is AxiomMath's
`SheafHomBaseChangeCounterexample.resolution`; `𝐑Hom_A(k, A) ≅ k` is
`SheafHomBaseChangeCounterexample.nonempty_sheafHom_quotientDerived_iso`; the complex
`⋯ ⟶ k ⟶ k ⟶ 0` with zero differentials that represents `k ⊗_A^𝐋 k` is
`SheafHomBaseChangeCounterexample.nonempty_pullback_quotientDerived_iso`; the cohomology of
`Li^*𝐑Hom_A(k, A)` in the degrees `-j ≤ 0` is
`SheafHomBaseChangeCounterexample.nonempty_homology_pullback_sheafHomQuotientDerived_iso`; the
complex `0 ⟶ k ⟶ k ⟶ ⋯` with zero differentials that represents `𝐑Hom_k(Li^*k, Li^*A)` is
`SheafHomBaseChangeCounterexample.nonempty_sheafHom_pullback_quotientDerived_iso`; and the
comparison in degree `-1` is `not_isIso_sheafHomPullbackMap_of_sq_eq_zero`. -/
@[paper GL26 "2.17"]
theorem not_isIso_qcHomPullbackMap_dualNumber
    {QX : D _ _ _ (space (baseObject B _ hA)) ⥤ (Dqc (space (baseObject B _ hA))).FullSubcategory}
    (adjX : (Dqc (space (baseObject B _ hA))).ι ⊣ QX)
    {QY : D _ _ _ (space (residueFieldObj k hA hk)) ⥤
      (Dqc (space (residueFieldObj k hA hk))).FullSubcategory}
    (adjY : (Dqc (space (residueFieldObj k hA hk))).ι ⊣ QY) :
    ¬ IsIso (qcHomPullbackMap (dualNumberClosedPoint k hA hk) adjX adjY
      ⟨dualNumberResidue k hA, dqc_quotientDerived _⟩
      ⟨structureDerived (space (baseObject B _ hA)), qcohDerived_singleFunctor_structureModule⟩) :=
  not_isIso_qcHomPullbackMap_of_sq_eq_zero (dualNumberClosedPointObj k hA hk)
    (dualNumberEps_mul_self k hA) (exists_dualNumberEps_mul_eq k hA)
    (representedAffineCommRingCatHom_dualNumberClosedPointObj_eps k hA hk) adjX adjY

end DualNumber

end DCAG.AlgebraicSpace
