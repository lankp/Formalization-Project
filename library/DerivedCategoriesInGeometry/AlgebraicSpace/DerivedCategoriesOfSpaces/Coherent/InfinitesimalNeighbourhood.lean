/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.FiniteModulePushforward
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.ClosedImmersionCoherentEquivalence
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.ClosedImmersionRange
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.MorphismKernelIdeal
public import AlgebraicSpaceTheory.PushoutsOfAlgebraicSpaces.Spaces.BlowupPropernessAndStrictTransformImage
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Coherent.DbCoh
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Coherent.Supported
public import Preliminaries.DerivedCategories.DerivedCategory.DerivedUnitComposition
public import Preliminaries.DerivedCategories.DerivedCategory.RightResolvingSubcategoryPlus

/-!
# Complexes supported on a closed subspace come from a thickening

Let `Z` be a closed subspace of a Noetherian algebraic space `X`, with ideal sheaf `I`.  Every
object of `Dᵇ_coh(X)` supported on `Z` is the direct image of an object of `Dᵇ_coh(Zₙ)`, for some
infinitesimal neighbourhood `Zₙ` of `Z`, the closed subspace cut out by `Iⁿ⁺¹`.

## Main results

* `DCAG.AlgebraicSpace.exists_complex_cohSupported`: an object of `Dᵇ_coh(X)` supported on
  `Z` is represented by a bounded complex of coherent modules supported on `Z`.
* `exists_isCoherent_modulePushforward_nthOrderNeighbourhoodInclusion_iso`:
  a coherent module `M` with `Iⁿ⁺¹ M = 0` is the direct image of a coherent module on `Zₙ`.
* `DCAG.AlgebraicSpace.exists_iso_push_nthOrderNeighbourhood`: an object of `D^b_coh(X)` with
  support in a closed subspace is a direct image from an infinitesimal neighbourhood of it ([Lan26k,
  Lemma 4.2]).

## References

* [Lan26k] P. Lank, *Krull dimension is a Fourier–Mukai invariant*, Lemma 4.2.
* [Lan26g] Lemma 4.7.
* [Stacks Project](https://stacks.math.columbia.edu), Tags 07UK, 08AM, 0A4K.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space Opposite

namespace DCAG.AlgebraicSpace

open DCAG.BaseChange

universe u

attribute [local instance 10000] HasDerivedCategory.standard

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}
  {X : AlgebraicSpaces B S hS}

/-- If the direct image `f_*` of modules is exact, `Rf_*` of the object of `D(𝒪_Y)` given by a
complex is given by the termwise direct image. -/
def pushQIso {Y X : AlgebraicSpaces B S hS} (f : Y ⟶ X)
    [PreservesFiniteColimits (modulePushforward B S hS f)]
    (M : CochainComplex (Space.Modules.{u, u} B S hS Y.1 Y.2) ℤ) :
    (push f).obj (DerivedCategory.Q.obj M) ≅
      DerivedCategory.Q.obj (((modulePushforward B S hS f).mapHomologicalComplex _).obj M) :=
  (derivedModulePushforwardIsoTotalRightDerived B S hS f).app _ ≪≫
    (have := DCAG.Homology.DerivedSquare.isIso_totalRightDerivedUnit_app_of_exact
      (modulePushforward B S hS f) M
    (DCAG.DerivedFunctor.totalRightDerived (modulePushforward B S hS f)).mapIso
        ((DerivedCategory.quotientCompQhIso _).app M).symm ≪≫
      (asIso ((DCAG.Homology.DerivedSquare.totalRightDerivedUnit (modulePushforward B S hS f)).app
        ((HomotopyCategory.quotient _ (ComplexShape.up ℤ)).obj M))).symm ≪≫
      (DerivedCategory.quotientCompQhIso _).app
        (((modulePushforward B S hS f).mapHomologicalComplex (ComplexShape.up ℤ)).obj M))

/-- If `Iⁿ⁺¹ M = 0`, where `I` is the ideal sheaf of `Z`, then the ideal sheaf of the `n`-th
infinitesimal neighbourhood of `Z` annihilates `M`. -/
theorem annihilatedByKerIdeal_nthOrderNeighbourhoodInclusion (Z : ClosedSubspaces B S hS X.1)
    (n : ℕ) (M : Space.Modules.{u, u} B S hS X.1 X.2)
    (hM : idealPowSubmodule (definingIdeals B S hS X Z) (n + 1) M = ⊥) :
    AnnihilatedByKerIdeal B S hS (nthOrderNeighbourhoodInclusion B S hS X Z n) M := by
  intro U a ha m
  have ha' : a ∈ (definingIdeals B S hS X (nthOrderNeighbourhood B S hS X Z n)).obj U := ha
  rw [definingIdeals_nthOrderNeighbourhood_eq_idealPow] at ha'
  have h := smul_mem_idealPowSubmodule _ ha' m
  rw [hM] at h
  exact mem_bot_obj_iff.1 h

/-- Every submodule of a zero module is zero. -/
theorem submodule_eq_bot_of_isZero {M : Space.Modules.{u, u} B S hS X.1 X.2} (hM : IsZero M)
    (N : M.Submodule) : N = ⊥ :=
  le_bot_iff.1 fun U s _ ↦ mem_bot_obj_iff.2 congr($(hM.eq_of_src (𝟙 M) 0).val.app U s)

/-- A power of the ideal sheaf of `Z` annihilates all terms of a bounded complex of coherent modules
supported on `Z`. -/
theorem exists_forall_idealPowSubmodule_eq_bot (hX : IsNoetherianSpace X)
    (Z : ClosedSubspaces B S hS X.1) (L : CochainComplex (CoherentModules.{u, u} B S hS X.1 X.2) ℤ)
    (a b : ℤ) [L.IsStrictlyGE a] [L.IsStrictlyLE b]
    (hL : ∀ j, cohSupported X (Set.range (pointsMap B S hS Z.1.toFunctor Z.1.ι)) (L.X j)) :
    ∃ n, ∀ j, idealPowSubmodule (definingIdeals B S hS X Z) (n + 1) (L.X j).obj = ⊥ := by
  choose m hm using fun j ↦
    (cohSupported_iff_exists_idealPowSubmodule_eq_bot hX Z (L.X j)).1 (hL j)
  refine ⟨(Finset.Icc a b).sup m, fun j ↦ ?_⟩
  by_cases hj : j ∈ Finset.Icc a b
  · exact le_bot_iff.1 ((idealPowSubmodule_antitone _ _
      ((Finset.le_sup hj).trans (Nat.le_succ _))).trans (hm j).le)
  · refine submodule_eq_bot_of_isZero ((isCoherent.{u, u} B S hS X.1 X.2).ι.map_isZero ?_) _
    rw [Finset.mem_Icc, not_and_or, not_le, not_le] at hj
    exact hj.elim (fun h ↦ L.isZero_of_isStrictlyGE a j h) fun h ↦ L.isZero_of_isStrictlyLE b j h

/-- On a Noetherian algebraic space, an object of `Dᵇ_coh(X)` supported on the closed subspace `Z`
is represented by a bounded complex of coherent modules supported on `Z`.  The bounded derived
category of the coherent modules is equivalent to `Dᵇ_coh(X)` (`isEquivalence_cohDerivedBounded`,
[Lan26g, Lemma 4.7]), so the object is represented by a bounded complex of coherent modules, which
`CochainComplex.exists_quasiIso_forall_prop_X` replaces by one with terms supported on `Z`. -/
theorem exists_complex_cohSupported (hX : IsNoetherianSpace X) (Z : ClosedSubspaces B S hS X.1)
    {C : D B S hS X}
    (hC : DbCohSupported X (Set.range (pointsMap B S hS Z.1.toFunctor Z.1.ι)) C) :
    ∃ (L : CochainComplex (CoherentModules.{u, u} B S hS X.1 X.2) ℤ) (a b : ℤ),
      L.IsStrictlyGE a ∧ L.IsStrictlyLE b ∧
      (∀ j, cohSupported X (Set.range (pointsMap B S hS Z.1.toFunctor Z.1.ι)) (L.X j)) ∧
      Nonempty (C ≅ (isCoherent.{u, u} B S hS X.1 X.2).ι.mapDerivedCategory.obj
        (DerivedCategory.Q.obj L)) := by
  have : Fact (HasEtaleLocalProperty B S hS X.1 fun V : Scheme.{u} ↦ IsLocallyNoetherian V) :=
    ⟨hX.2.2⟩
  let ι := (isCoherent.{u, u} B S hS X.1 X.2).ι
  have := isEquivalence_cohDerivedBoundedToDbCoh hX
  obtain ⟨Y, ⟨e⟩⟩ := Functor.EssSurj.mem_essImage (F := cohDerivedBoundedToDbCoh hX) ⟨C, hC.1⟩
  have e' : ι.mapDerivedCategory.obj Y.obj ≅ C := (ObjectProperty.ι _).mapIso e
  obtain ⟨⟨a, _⟩, ⟨b, _⟩⟩ := Y.property
  obtain ⟨K, _, _, ⟨eK⟩⟩ := DerivedCategory.exists_iso_Q_obj_of_isGE_of_isLE Y.obj a b
  have hK (i : ℤ) : cohSupported X (Set.range (pointsMap B S hS Z.1.toFunctor Z.1.ι))
      (K.homology i) := by
    have := supportedModules_isSerreClass B S hS X
      (Set.range (pointsMap B S hS Z.1.toFunctor Z.1.ι))
    refine (supportedModules B S hS X _).prop_of_iso
      ((DerivedCategory.homologyFunctor _ i).mapIso e'.symm ≪≫
        (ι.mapDerivedCategoryHomologyIso i).app _ ≪≫ ι.mapIso
          ((DerivedCategory.homologyFunctor _ i).mapIso eK ≪≫
            (DerivedCategory.homologyFunctorFactors _ i).app K)) ?_
    exact (Set.subset_iUnion _ i).trans hC.2
  obtain ⟨L, π, _, hL₁, hL₂, hL⟩ := CochainComplex.exists_quasiIso_forall_prop_X
    (exists_mono_cokernel_cohSupported hX Z) K a b hK
  exact ⟨L, a, b, hL₁, hL₂, hL, ⟨e'.symm ≪≫ ι.mapDerivedCategory.mapIso
    (eK ≪≫ asIso (DerivedCategory.Q.map π))⟩⟩

/-- On a Noetherian algebraic space, a coherent module `M` with `Iⁿ⁺¹ M = 0`, where `I` is the ideal
sheaf of `Z`, is the direct image of a coherent module on the `n`-th infinitesimal neighbourhood of
`Z`.  This is AxiomMath's `exists_isCoherent_modulePushforward_iso_of_annihilatedByKerIdeal` (Stacks
08AM) for that neighbourhood. -/
theorem exists_isCoherent_modulePushforward_nthOrderNeighbourhoodInclusion_iso
    (hX : IsNoetherianSpace X) (Z : ClosedSubspaces B S hS X.1) (n : ℕ)
    {M : Space.Modules.{u, u} B S hS X.1 X.2} (hM : IsCoherent B S hS X.1 X.2 M)
    (hn : idealPowSubmodule (definingIdeals B S hS X Z) (n + 1) M = ⊥) :
    ∃ N, IsCoherent B S hS _
        (closedSubspaceSpace B S hS X (nthOrderNeighbourhood B S hS X Z n)).2 N ∧
      Nonempty ((modulePushforward B S hS (nthOrderNeighbourhoodInclusion B S hS X Z n)).obj N ≅
        M) :=
  exists_isCoherent_modulePushforward_iso_of_annihilatedByKerIdeal B S hS
    (isNoetherian_closedSubfunctor B S hS X hX
      (nthOrderNeighbourhood B S hS X Z n).2).2.2 _
    (nthOrderNeighbourhood B S hS X Z n).2.2 M hM
    (annihilatedByKerIdeal_nthOrderNeighbourhoodInclusion Z n M hn)

/-- For a closed immersion `i : W ⟶ X`, the direct image from coherent modules on `W` to modules on
`X` is additive and fully faithful. -/
private lemma additive_full_faithful_ι_comp_modulePushforward {W : AlgebraicSpaces B S hS}
    (i : W ⟶ X) (hi : IsClosedImmersion B S hS i.hom) :
    ((isCoherent.{u, u} B S hS W.1 W.2).ι ⋙ modulePushforward B S hS i).Additive ∧
      ((isCoherent.{u, u} B S hS W.1 W.2).ι ⋙ modulePushforward B S hS i).Full ∧
        ((isCoherent.{u, u} B S hS W.1 W.2).ι ⋙ modulePushforward B S hS i).Faithful := by
  have := (fullyFaithfulModulePushforward B S hS i hi).full
  have := (fullyFaithfulModulePushforward B S hS i hi).faithful
  have := modulePushforward_additive B S hS i
  exact ⟨inferInstance, inferInstance, inferInstance⟩

/-- If a term of the complex `M` is zero whenever the term of `L` in the same degree is, then `M`
lies in every interval of degrees in which `L` lies. -/
private lemma isStrictlyGE_and_isStrictlyLE_of_forall_isZero {𝒞 𝒟 : Type*} [Category* 𝒞]
    [Category* 𝒟] [Preadditive 𝒞] [Preadditive 𝒟] {L : CochainComplex 𝒞 ℤ}
    {M : CochainComplex 𝒟 ℤ} (a b : ℤ) [L.IsStrictlyGE a] [L.IsStrictlyLE b]
    (h : ∀ j, IsZero (L.X j) → IsZero (M.X j)) : M.IsStrictlyGE a ∧ M.IsStrictlyLE b :=
  ⟨(M.isStrictlyGE_iff a).2 fun j hj ↦ h j (L.isZero_of_isStrictlyGE a j hj),
    (M.isStrictlyLE_iff b).2 fun j hj ↦ h j (L.isZero_of_isStrictlyLE b j hj)⟩

/-- [Lan26k, Lemma 4.2] for a closed subspace `Z` of `X`: an object of `Dᵇ_coh(X)` supported on `Z`
is the direct image of an object of `Dᵇ_coh(Zₙ)` for some infinitesimal neighbourhood `Zₙ` of `Z`.
-/
theorem exists_iso_push_nthOrderNeighbourhood_of_closedSubspaces (hX : IsNoetherianSpace X)
    (Z : ClosedSubspaces B S hS X.1) {C : D B S hS X}
    (hC : DbCohSupported X (Set.range (pointsMap B S hS Z.1.toFunctor Z.1.ι)) C) :
    ∃ (n : ℕ) (Cn : D B S hS (closedSubspaceSpace B S hS X (nthOrderNeighbourhood B S hS X Z n))),
      DbCoh _ Cn ∧ Nonempty (C ≅ (push (nthOrderNeighbourhoodInclusion B S hS X Z n)).obj Cn) := by
  obtain ⟨L, a, b, _, _, hL, ⟨eC⟩⟩ := exists_complex_cohSupported hX Z hC
  obtain ⟨n, hn⟩ := exists_forall_idealPowSubmodule_eq_bot hX Z L a b hL
  let Zn := nthOrderNeighbourhood B S hS X Z n
  let W := closedSubspaceSpace B S hS X Zn
  let i : W ⟶ X := nthOrderNeighbourhoodInclusion B S hS X Z n
  have hW : IsNoetherianSpace W := isNoetherian_closedSubfunctor B S hS X hX Zn.2
  let ι := (isCoherent.{u, u} B S hS X.1 X.2).ι
  let ιW := (isCoherent.{u, u} B S hS W.1 W.2).ι
  let F := ιW ⋙ modulePushforward B S hS i
  have := preservesFiniteColimits_modulePushforward_of_isFinite B S hS i
    (isFinite_of_isClosedImmersion B S hS i.hom Zn.2.2)
  have := modulePushforward_additive B S hS i
  obtain ⟨_, _, _⟩ : F.Additive ∧ F.Full ∧ F.Faithful :=
    additive_full_faithful_ι_comp_modulePushforward i Zn.2.2
  obtain ⟨M, ⟨e⟩⟩ := CochainComplex.exists_iso_mapHomologicalComplex_of_forall_essImage F
    ((ι.mapHomologicalComplex _).obj L) fun j ↦ by
      obtain ⟨G, hG, ⟨e⟩⟩ :=
        exists_isCoherent_modulePushforward_nthOrderNeighbourhoodInclusion_iso hX Z n
          (L.X j).property (hn j)
      exact ⟨⟨G, hG⟩, ⟨e⟩⟩
  obtain ⟨_, _⟩ : M.IsStrictlyGE a ∧ M.IsStrictlyLE b :=
    isStrictlyGE_and_isStrictlyLE_of_forall_isZero (L := L) a b fun j h ↦
      IsZero.of_full_of_faithful_of_isZero F _ ((ι.map_isZero h).of_iso
        ((HomologicalComplex.eval _ _ j).mapIso e))
  let Y : DerivedCategory.Bounded (CoherentModules.{u, u} B S hS W.1 W.2) :=
    ⟨DerivedCategory.Q.obj M, ⟨a, inferInstance⟩, ⟨b, inferInstance⟩⟩
  refine ⟨n, ιW.mapDerivedCategory.obj Y.obj, ((cohDerivedBoundedToDbCoh hW).obj Y).property, ⟨?_⟩⟩
  exact eC ≪≫ ι.mapDerivedCategoryFactors.app L ≪≫ DerivedCategory.Q.mapIso e.symm ≪≫
    (pushQIso i ((ιW.mapHomologicalComplex _).obj M)).symm ≪≫
    (push i).mapIso (ιW.mapDerivedCategoryFactors.app M).symm

/-- A closed immersion has the point set of its image, as a closed subspace. -/
theorem range_ptsMap_eq_range_closedSubspaceOfIsClosedImmersion {Z : AlgebraicSpaces B S hS}
    (i : Z ⟶ X) (hi : IsClosedImmersion B S hS i.hom) :
    Set.range (ptsMap i) = Set.range (pointsMap B S hS
      (closedSubspaceOfIsClosedImmersion B S hS i hi).1.toFunctor
      (closedSubspaceOfIsClosedImmersion B S hS i hi).1.ι) := by
  have := mono_of_isClosedImmersion B S hS i.hom hi
  have h : ptsMap i = pointsMap B S hS _ (Subfunctor.range i.hom).ι ∘
      pointsMap B S hS _ (Subfunctor.toRange i.hom) := by
    rw [← pointsMap_comp]
    exact congrArg (pointsMap B S hS Z.1) (Subfunctor.toRange_ι i.hom).symm
  rw [h]
  refine Function.Surjective.range_comp (fun x ↦ ⟨pointsMap B S hS _
    (inv (Subfunctor.toRange i.hom)) x, ?_⟩) _
  rw [← Function.comp_apply (f := pointsMap B S hS _ _), ← pointsMap_comp, IsIso.inv_hom_id,
    pointsMap_id, id]

/-- **Lemma 4.2** (`lem:rouquier_thickening_spaces`).  Let `i : Z ⟶ X` be a closed immersion into a
Noetherian algebraic space, with ideal sheaf `I`, and let `C` be an object of `Dᵇ_coh(X)` supported
on `|Z|`.  Then there are `n` and an object `Cₙ` of `Dᵇ_coh(Zₙ)` with `C ≅ R(iₙ)_* Cₙ`, where
`iₙ : Zₙ ⟶ X` is the closed immersion of the `n`-th infinitesimal neighbourhood of `Z`.

Source statement: Let $X$ be a Noetherian algebraic space.  Suppose $i\colon Z\to X$ is a closed
immersion defined by an ideal sheaf $\mathcal{I}\subseteq\mathcal{O}_X$.  For every integer
$n\geq1$, let $i_n\colon Z_n=V(\mathcal{I}^n)\to X$ denote the corresponding closed immersion.  Then
for every $C\in D^b_{\operatorname{coh},|i|(|Z|)}(X)$ there exist an integer $n\geq1$ and an object
$C_n\in D^b_{\operatorname{coh}}(Z_n)$ such that $C\cong\mathbf{R}(i_n)_{\ast}C_n$ in
$D^b_{\operatorname{coh}}(X)$.

AxiomMath's `Space.nthOrderNeighbourhood` of order `n` is cut out by `Iⁿ⁺¹`, so `n ≥ 0` here is the
printed `n ≥ 1`.  The idea: `C` is quasi-isomorphic to a bounded complex of coherent modules
supported on `|Z|`, since by the Artin–Rees lemma a coherent submodule of `M` supported on `|Z|`
still embeds in a quotient `M / N` that is supported on `|Z|`
(`DCAG.AlgebraicSpace.exists_mono_cokernel_cohSupported`).  One power of `I` annihilates all terms
of this complex, so they are direct images from `Zₙ` ([Stacks, Tag 08AM]), and the direct image
along a finite morphism is exact ([Stacks, Tag 0A4K]). -/
@[paper Lan26k "lem:rouquier_thickening_spaces"]
theorem exists_iso_push_nthOrderNeighbourhood (hX : IsNoetherianSpace X)
    {Z : AlgebraicSpaces B S hS} (i : Z ⟶ X) (hi : IsClosedImmersion B S hS i.hom)
    {C : D B S hS X} (hC : DbCohSupported X (Set.range (ptsMap i)) C) :
    ∃ (n : ℕ) (Cn : D B S hS (closedSubspaceSpace B S hS X
        (nthOrderNeighbourhood B S hS X (closedSubspaceOfIsClosedImmersion B S hS i hi) n))),
      DbCoh _ Cn ∧ Nonempty (C ≅ (push (nthOrderNeighbourhoodInclusion B S hS X
        (closedSubspaceOfIsClosedImmersion B S hS i hi) n)).obj Cn) :=
  exists_iso_push_nthOrderNeighbourhood_of_closedSubspaces hX _
    (range_ptsMap_eq_range_closedSubspaceOfIsClosedImmersion i hi ▸ hC)

end DCAG.AlgebraicSpace
