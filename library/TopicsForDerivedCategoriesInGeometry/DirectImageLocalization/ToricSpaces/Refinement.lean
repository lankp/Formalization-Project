/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import SchemeTheory.Divisors.MeromorphicGenericPointDecomposition.Basic
public import SchemeTheory.ConstructionsOfSchemes.TwistPullbackChart.Chart
public import SchemeTheory.CohomologyOfSchemes.CohomologyFinitenessResolution.Basic
public import Preliminaries.CommutativeAlgebra.MvPolynomial.AwayMonomialBasis
public import Preliminaries.CohomologyOfSheaves.Leray.BaseVanishingCollapse
public import Preliminaries.SitesAndSheaves.QuasiCompact.CoveringSetOfObjects
public import AlgebraicSpaceTheory.ToricSpaces.Basic
public import TopicsForDerivedCategoriesInGeometry.DirectImageLocalization.Defs
public import TopicsForDerivedCategoriesInGeometry.DirectImageLocalization.ProperDirectImage
import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.DescendCoverings
import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.SchemeSpaceMapComp
import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.QuasiCompactYoneda
import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.ProperYoneda
import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Noetherian
import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.PointsRepresentable
import SchemeTheory.ToricSchemes.Fans.CutFan
import TopicsForDerivedCategoriesInGeometry.DirectImageLocalization.CompositionEquivalence
import TopicsForDerivedCategoriesInGeometry.DirectImageLocalization.Equivalence
import TopicsForDerivedCategoriesInGeometry.DirectImageLocalization.StructureUnit
import TopicsForDerivedCategoriesInGeometry.DirectImageLocalization.StructureUnitPermanence
import TopicsForDerivedCategoriesInGeometry.DirectImageLocalization.ToricSpaces.CutFan
import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.BaseChange.BoundedCoherent.TrivialFibre

/-!
# The localization theorem for refinements of fans

Let `Δ'` be a refinement of a fan `Δ`, with morphism $f : X_{Δ'} → X_Δ$ of toric schemes, and let
`X` be a Noetherian algebraic space.  The morphism $f × \mathrm{id}_X$ is proper, the derived direct
image of its structure sheaf is the structure sheaf, and the induced functor from the Verdier
quotient of $D^b_{\mathrm{coh}}$ by its kernel is an equivalence, with supports in every closed
subset.

## Main results

* `DCAG.Toric.isProperHom_toricProductMap`, `DCAG.Toric.isStructureUnitIso_toricProductMap` and
  `DCAG.Toric.isEquivalence_quotientPush_toricProductMap`: the morphism of a refinement of a fan is
  proper, the direct image of the structure sheaf is the structure sheaf, and the functor on the
  quotients is an equivalence (Theorem B.8).

## References

* [Lan26m] P. Lank, Theorem B.8.

## Tags

toric scheme, refinement of a fan, derived category, Verdier quotient, localization
-/

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space
open DCAG.AlgebraicSpace DCAG.DirectImageLocalization
open scoped TensorProduct

universe u v

namespace DCAG.Toric

attribute [local instance] pointTopology
attribute [local instance 10000] HasDerivedCategory.standard

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}
  {K : Type v} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  {R : Type u} [CommRing R] (b : S ⟶ Spec (.of R))
  {M : Type u} [AddCommGroup M] [Module.Free ℤ M] [Module.Finite ℤ M]
  {Δ Δ' : Set (PointedCone K (K ⊗[ℤ] Module.Dual ℤ M))} [IsFan Δ] [IsFan Δ']
  {X : AlgebraicSpaces B S hS}

/-! ### Sequences of cuts -/

/-- The functor `Φ^T` of a cut is an equivalence: the morphism is proper with structure sheaf as
derived direct image, and its fibres have dimension at most `1`, so `isEquivalence_quotientPush`
applies. -/
private theorem isEquivalence_quotientPush_cutFan (hX : IsNoetherianSpace X) (u : M)
    {T : Set (Pts (toricProduct b Δ X))} (hT : IsClosed T) :
    (quotientPush (toricProductMap b (isRefinement_cutFan Δ u) X)
      (isNoetherianSpace_toricProduct b hX) (isProperHom_toricProductMap_cutFan b u)
        hT).IsEquivalence :=
  isEquivalence_quotientPush _ _ _ (isStructureUnitIso_toricProductMap_cutFan b u hX.1)
    (fun x ↦ (fibreDimensionLE_toricProductMap_cutFan b u hX x).trans (by norm_num)) hT

/-- Let `Δ''` be obtained from `Δ` by a sequence of cuts.  Then `Δ''` is a refinement of `Δ`, the
morphism $c × \mathrm{id}_X$ is proper and satisfies the condition on the unit, and `Φ^T` is an
equivalence for every closed subset `T`. -/
private theorem foldl_cutFan (hX : IsNoetherianSpace X) (l : List M) (hl : l ≠ []) :
    ∀ (Δ Δ'' : Set (PointedCone K (K ⊗[ℤ] Module.Dual ℤ M))) [IsFan Δ] [IsFan Δ''],
      l.foldl cutFan Δ = Δ'' → ∃ (h : IsRefinement Δ'' Δ)
        (hp : IsProperHom (toricProductMap b h X)), IsStructureUnitIso (toricProductMap b h X) ∧
          ∀ {T : Set (Pts (toricProduct b Δ X))} (hT : IsClosed T),
            (quotientPush (toricProductMap b h X) (isNoetherianSpace_toricProduct b hX) hp
              hT).IsEquivalence := by
  induction l with
  | nil => exact absurd rfl hl
  | cons u l ih =>
    intro Δ Δ'' _ _ e
    rcases eq_or_ne l [] with rfl | hl'
    · obtain rfl : cutFan Δ u = Δ'' := e
      exact ⟨isRefinement_cutFan Δ u, isProperHom_toricProductMap_cutFan b u,
        isStructureUnitIso_toricProductMap_cutFan b u hX.1,
        fun hT ↦ isEquivalence_quotientPush_cutFan b hX u hT⟩
    · obtain ⟨h, hp, hs, hq⟩ := ih hl' (cutFan Δ u) Δ'' e
      have hc := toricProductMap_comp (X := X) b h (isRefinement_cutFan Δ u)
      refine ⟨h.trans (isRefinement_cutFan Δ u), ?_⟩
      rw [← hc]
      refine ⟨isProperHom_comp hp (isProperHom_toricProductMap_cutFan b u),
        (hs.comp_iff _).2 (isStructureUnitIso_toricProductMap_cutFan b u hX.1), fun hT ↦ ?_⟩
      exact (isEquivalence_quotientPush_comp_iff (isNoetherianSpace_toricProduct b hX) _ hp _ hT
        (hT.preimage (continuous_pointsMap _ _ _ _)) (hq _)).2
          (isEquivalence_quotientPush_cutFan b hX u hT)

omit [IsFan Δ] in
/-- A sequence of cuts of a fan is a fan. -/
private theorem isFan_foldl_cutFan (l : List M) :
    ∀ (Δ : Set (PointedCone K (K ⊗[ℤ] Module.Dual ℤ M))) [IsFan Δ], IsFan (l.foldl cutFan Δ) := by
  induction l with
  | nil => exact fun _ h ↦ h
  | cons u l ih => exact fun Δ _ ↦ ih (cutFan Δ u)

/-! ### Properness -/

section Terminal

variable (hR : B.Contains (Spec (.of R)))

/-- Over the final algebraic space `Spec R` over `Spec R`, the morphism $f × \mathrm{id}$ is `f`. -/
private theorem isIso_fst_toricProduct :
    IsIso (prod.fst : toricProduct (𝟙 _) Δ (schemeSpace (Over.mk (𝟙 (B.obj hR)))) ⟶
      toricSpace hR (𝟙 _) Δ) := by
  obtain ⟨x, sq⟩ := isPullback_toricProduct_snd (hS := hR) (𝟙 (Spec (.of R))) Δ
    (schemeSpace (Over.mk (𝟙 (B.obj hR))))
  have hx : x = 𝟙 _ :=
    ObjectProperty.hom_ext _ ((IsTerminal.isTerminalObj yoneda _ Over.mkIdTerminal).hom_ext _ _)
  have : IsIso x := hx ▸ inferInstance
  exact sq.isIso_fst_of_isIso

/-- The square of two morphisms with isomorphisms between them, read in the other direction. -/
private theorem isPullback_inv {C : Type*} [Category* C] {P Y Z W : C} {a : P ⟶ Y} {f : P ⟶ Z}
    {g : Y ⟶ W} {c : Z ⟶ W} (sq : IsPullback a f g c) (ha : IsIso a)
    (hc : IsIso c) :
    IsPullback (inv a) g f (inv c) :=
  .of_horiz_isIso ⟨by rw [IsIso.inv_comp_eq, ← Category.assoc, IsIso.eq_comp_inv, sq.w]⟩

/-- If $f × \mathrm{id}$ is proper over the final algebraic space `Spec R`, then `f` is proper. -/
private theorem isProper_map_of_isProperHom (h : IsRefinement Δ' Δ)
    (hp : IsProperHom (toricProductMap (𝟙 _) h (schemeSpace (Over.mk (𝟙 (B.obj hR)))))) :
    IsProper (toricScheme.map R h) := by
  have h₁ : IsProperHom (toricSpaceMap hR (𝟙 _) h) :=
    (isProper_isStableUnderBaseChange B _ hR).of_isPullback
      (isPullback_inv (isPullback_toricProductMap (𝟙 _) _ h) (isIso_fst_toricProduct hR)
        (isIso_fst_toricProduct hR)) hp
  exact MorphismProperty.of_isPullback (P := @IsProper)
    (isPullback_inv (isPullback_map_toricObjectMap hR (𝟙 _) h)
      (pullback_fst_iso_of_right_iso _ _) (pullback_fst_iso_of_right_iso _ _))
    ((isProper_yoneda_map_iff B _ hR _).1 h₁)

/-- If $f × \mathrm{id}$ is surjective on points over the final algebraic space `Spec R`, then `f`
is surjective. -/
private theorem surjective_map_of_surjective_ptsMap (h : IsRefinement Δ' Δ)
    (hs : Function.Surjective
      (ptsMap (toricProductMap (𝟙 _) h (schemeSpace (Over.mk (𝟙 (B.obj hR))))))) :
    Surjective (toricScheme.map R h) := by
  have := isIso_fst_toricProduct (Δ := Δ) hR
  have h₁ : Function.Surjective (ptsMap (toricSpaceMap hR (𝟙 _) h)) := fun y ↦ by
    let q : toricProduct (𝟙 _) Δ (schemeSpace (Over.mk (𝟙 (B.obj hR)))) ⟶
      toricSpace hR (𝟙 _) Δ := prod.fst
    obtain ⟨z, hz⟩ := hs (ptsMap (inv q) y)
    refine ⟨ptsMap prod.fst z, ?_⟩
    rw [← DCAG.BaseChange.ptsMap_comp_apply, ← toricProductMap_fst,
      DCAG.BaseChange.ptsMap_comp_apply, hz, ← DCAG.BaseChange.ptsMap_comp_apply]
    exact (congrArg (fun a ↦ ptsMap a y) (IsIso.inv_hom_id q)).trans (pointsMap_id_apply _ _ _ _ y)
  exact MorphismProperty.of_isPullback (P := @Surjective)
    (isPullback_inv (isPullback_map_toricObjectMap hR (𝟙 _) h)
      (pullback_fst_iso_of_right_iso _ _) (pullback_fst_iso_of_right_iso _ _))
    ⟨(surjective_pointsMap_yoneda_iff B _ hR _).1 h₁⟩

end Terminal

/-- The morphism of toric schemes over `ℤ` given by a refinement is proper: after a surjective
morphism from the toric scheme of a common sequence of cuts it is proper. -/
private theorem isProper_map_int (B : BigFppfSite.{u}) (h : IsRefinement Δ' Δ) :
    IsProper (toricScheme.map (ULift.{u} ℤ) h) := by
  obtain ⟨l, hl, e⟩ := h.exists_foldl_cutFan_eq
  have := isFan_foldl_cutFan l Δ'
  have hZ : B.Contains (Spec (.of (ULift.{u} ℤ))) :=
    (Scheme.size_Spec _).trans_lt (by simpa using B.aleph0_lt_cutoff)
  have hX : IsNoetherianSpace (schemeSpace (Over.mk (𝟙 (B.obj hZ)))) := by
    have : IsNoetherianRing (ULift.{u} ℤ) := isNoetherianRing_of_ringEquiv ℤ ULift.ringEquiv.symm
    have : AlgebraicGeometry.IsNoetherian ((BigFppfOver.toScheme B _ hZ).obj
        (Over.mk (𝟙 (B.obj hZ)))) :=
      inferInstanceAs (AlgebraicGeometry.IsNoetherian (Spec (.of (ULift.{u} ℤ))))
    exact isNoetherian_yoneda_of_isNoetherian _
  obtain ⟨hc, pc, -, -⟩ := foldl_cutFan (𝟙 (Spec (.of (ULift.{u} ℤ)))) hX l hl Δ _ e
  obtain ⟨ha, pa, sa, -⟩ := foldl_cutFan (𝟙 (Spec (.of (ULift.{u} ℤ)))) hX l hl Δ' _ rfl
  have hc' := isProper_map_of_isProperHom hZ hc pc
  have ha' := surjective_map_of_surjective_ptsMap hZ
    ha (sa.surjective_ptsMap pa)
  have hu : UniversallyClosed (toricScheme.map (ULift.{u} ℤ) ha ≫ toricScheme.map _ h) := by
    rw [toricScheme.map_comp_map]
    exact hc'.toUniversallyClosed
  have hs : IsSeparated (toricScheme.map (ULift.{u} ℤ) h ≫ toricScheme.toSpec _ Δ) := by
    rw [toricScheme.map_toSpec]
    infer_instance
  have hf : LocallyOfFiniteType (toricScheme.map (ULift.{u} ℤ) h ≫ toricScheme.toSpec _ Δ) := by
    rw [toricScheme.map_toSpec]
    infer_instance
  have := IsSeparated.of_comp (toricScheme.map (ULift.{u} ℤ) h) (toricScheme.toSpec _ Δ)
  have := locallyOfFiniteType_of_comp (toricScheme.map (ULift.{u} ℤ) h) (toricScheme.toSpec _ Δ)
  have := UniversallyClosed.of_comp_surjective (toricScheme.map (ULift.{u} ℤ) ha)
    (toricScheme.map _ h)
  constructor

variable (R) in
/-- The morphism of toric schemes over any ring given by a refinement is proper. -/
private theorem isProper_map (B : BigFppfSite.{u}) (h : IsRefinement Δ' Δ) :
    IsProper (toricScheme.map R h) :=
  letI := ULift.algebra' (R := ℤ) (A := R)
  MorphismProperty.of_isPullback (P := @IsProper)
    (toricScheme.isPullback_baseChange_map (ULift.{u} ℤ) R h) (isProper_map_int B h)

/-! ### The morphism of a refinement -/

/-- **Theorem B.8** (`thm:cd2-toric`), properness: let `Δ'` be a refinement of a fan `Δ` and let
$f : X_{Δ'} → X_Δ$ be its morphism.  Then $f × \mathrm{id}_X$ is proper.

Source statement: "Let $B$ be a Noetherian algebraic space, $\Delta$ be a fan, and $\Delta^\prime$
be a refinement of $\Delta$. Denote by $f\colon X_{\Delta^\prime} \to X_\Delta$ the morphism [...].
Then [$f \times \operatorname{id}_B$] is a proper morphism of Noetherian algebraic spaces [...]."

It is not needed that `X` is Noetherian; that source and target are is
`isNoetherianSpace_toricProduct`. -/
@[paper Lan26m "thm:cd2-toric" "(proper)"]
theorem isProperHom_toricProductMap (h : IsRefinement Δ' Δ) :
    IsProperHom (toricProductMap b h X) :=
  have := isProper_map R B h
  isProperHom_toricProductMap_of_isProper b h

/-- **Theorem B.8** (`thm:cd2-toric`), the direct image of the structure sheaf: the derived direct
image of the structure sheaf under $f × \mathrm{id}_X$ is the structure sheaf.

Source statement: "[$f \times \operatorname{id}_B$] is a proper morphism of Noetherian algebraic
spaces which satisfies the condition of [Definition 2.7]." -/
@[paper Lan26m "thm:cd2-toric" "(structure sheaf)"]
theorem isStructureUnitIso_toricProductMap (h : IsRefinement Δ' Δ) (hX : IsNoetherianSpace X) :
    IsStructureUnitIso (toricProductMap b h X) := by
  obtain ⟨l, hl, e⟩ := h.exists_foldl_cutFan_eq
  have := isFan_foldl_cutFan l Δ'
  obtain ⟨hc, -, sc, -⟩ := foldl_cutFan b hX l hl Δ _ e
  obtain ⟨ha, -, sa, -⟩ := foldl_cutFan b hX l hl Δ' _ rfl
  exact (sa.comp_iff _).1 (toricProductMap_comp (X := X) b ha h ▸ sc)

/-- **Theorem B.8** (`thm:cd2-toric`), the equivalence: let `Δ'` be a refinement of a fan `Δ` with
morphism $f : X_{Δ'} → X_Δ$, let `X` be a Noetherian algebraic space, and let `Z` be a closed subset
of $|X_Δ ×_{\mathrm{Spec}\,R} X|$.  Then $Φ^Z_{f × \mathrm{id}_X}$ is an equivalence.

Source statement: "Moreover, $\Phi^Z_{f \times \operatorname{id}_B}$ is an equivalence for every
closed subset $Z \subseteq |X_\Delta \times_{\operatorname{Spec}(\mathbb{Z})} B|$." -/
@[paper Lan26m "thm:cd2-toric"]
theorem isEquivalence_quotientPush_toricProductMap (h : IsRefinement Δ' Δ)
    (hX : IsNoetherianSpace X) {Z : Set (Pts (toricProduct b Δ X))} (hZ : IsClosed Z) :
    (quotientPush (toricProductMap b h X) (isNoetherianSpace_toricProduct b hX)
      (isProperHom_toricProductMap b h) hZ).IsEquivalence := by
  obtain ⟨l, hl, e⟩ := h.exists_foldl_cutFan_eq
  have := isFan_foldl_cutFan l Δ'
  obtain ⟨hc, pc, -, qc⟩ := foldl_cutFan b hX l hl Δ _ e
  obtain ⟨ha, pa, -, qa⟩ := foldl_cutFan b hX l hl Δ' _ rfl
  refine (isEquivalence_quotientPush_comp_iff (isNoetherianSpace_toricProduct b hX) _ pa _ hZ
    (hZ.preimage (continuous_pointsMap _ _ _ _)) (qa _)).1 ?_
  have key : ∀ (g) (hg : IsProperHom g), g = toricProductMap b hc X →
      (quotientPush g (isNoetherianSpace_toricProduct b hX) hg hZ).IsEquivalence := by
    rintro _ _ rfl
    exact qc hZ
  exact key _ _ (toricProductMap_comp b ha h)

end DCAG.Toric
