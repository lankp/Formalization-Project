/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/Cohomology/DerivedLimit/
BoundedCohomologicalDimensionPushforward.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names, docstrings and proofs.
-/
module

public import Preliminaries.Injectives.KInjective.RightAdjointOfExact
public import Preliminaries.CohomologyOnSites.DerivedSections.DerivedGlobalSectionsOfModules
public import Preliminaries.CohomologyOnSites.DerivedLimit.OlssonLaszloSituation
public import Preliminaries.CohomologyOnSites.DerivedPushforward.CohomologySheavesOfTheDerivedDirectImage
public import Preliminaries.DerivedCategories.DerivedCategory.SerreSubcategory
public import Preliminaries.DerivedCategories.DerivedCategory.TruncationTower
import Preliminaries.Categories.Limits.InverseSystemDifference
import Preliminaries.Categories.Limits.InverseSystemProjection
import Preliminaries.CohomologyOnSites.DerivedLimit.DerivedSectionsAndInverseLimits
public import Preliminaries.CohomologyOnSites.DerivedLimit.LocallyBijectiveHomology
public import Preliminaries.CohomologyOnSites.DerivedLimit.PushforwardBoundedCohomologicalDimension
import Preliminaries.CohomologyOnSites.DerivedLimit.TruncationTowerConvergence
public import Preliminaries.CohomologyOnSites.HypercohomologyEdge.AcyclicObject
import Preliminaries.CohomologyOnSites.UnboundedDerivedFunctor.BoundedAmplitude
import Preliminaries.MoreOnAlgebra.DerivedCategory.InverseSystem.MilnorTriangleOfTower

/-!
# The cohomology sheaves of a derived direct image and truncations

Let `f : (C, O) ⟶ (C', O')` be a morphism of ringed sites and `A` a weak Serre subcategory of the
`O`-modules such that

* every object of `C` has a covering by members of a class `B`, and every `V ∈ B` has a cofinal
  system of coverings and a bound above which the cohomology of the modules in `A` vanishes on the
  members of these coverings;
* the same holds for a class `B'` of objects of `C'`, with the cohomology over the images in `C` of
  the members of the coverings;
* `R^p f_* F = 0` for `p > N` and `F` in `A`.

Then `H^j(Rf_* K) ⟶ H^j(Rf_* τ_{≥ -n} K)` is an isomorphism for `K` in `D_A(O)` and `j ≥ N - n`.

## Main results

* `DCAG.Cohomology.OlssonLaszlo.isIso_homologyMap_derivedSectionsOverObject_truncGEπ`: the map
  `H^j(U, K) ⟶ H^j(U, τ_{≥ -m} K)` is an isomorphism for large `m`.
* `DCAG.Cohomology.OlssonLaszlo.isIso_homology_derivedPushforward_map_iff_w`: `H^j(Rf_* g)` is an
  isomorphism if and only if the map of the presheaves `V ↦ H^j(V, Rf_* -)` is locally bijective.
* `isIso_homology_derivedPushforward_truncGEπ_of_relativeSituation_of_flat`, in the namespace
  `DCAG.Cohomology.OlssonLaszlo`: the assertion above, for a flat morphism.

## Implementation notes

`R^p f_* F` is the cohomology sheaf `H^p(Rf_* F)` of the unbounded derived direct image.

## References

* [Stacks Project, Tag 0D6W](https://stacks.math.columbia.edu/tag/0D6W)
* [Stacks Project, Tag 0D6V](https://stacks.math.columbia.edu/tag/0D6V)
* [Stacks Project, Tag 0D6K](https://stacks.math.columbia.edu/tag/0D6K)
* [Stacks Project, Tag 0D6I](https://stacks.math.columbia.edu/tag/0D6I)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open AlgebraicGeometry

namespace DCAG.Cohomology.OlssonLaszlo

universe u

attribute [local instance 2000] HasDerivedCategory.standard
attribute [local instance] AlgebraicGeometry.RingedSite.hasSheafCompose_forget₂_ringCat

open DCAG.Cohomology.Localization (sectionsOverObject derivedSectionsOverObject)

section Local

variable (X : RingedSite.{u, u, u})
  [HasSheafify X.J AddCommGrpCat.{u}]
  [X.J.WEqualsLocallyBijective AddCommGrpCat.{u}]
  [EnoughInjectives (SheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf X.O))]

/-- If the cohomology module `H^p(U, M)` vanishes, then so does the value at `M` of the `p`-th right
derived functor of the sections over `U` with values in abelian groups. -/
lemma isZero_rightDerived_sectionsOverObject (U : X.C)
    (M : SheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf X.O)) (p : ℕ)
    (h : IsZero (moduleCohomology (DCAG.SheafOfModules.Tensor.ringSheaf X.O) U p M)) :
    IsZero (((sectionsOverObject X U).rightDerived p).obj M) := by
  let E := SheafOfModules.evaluation (DCAG.SheafOfModules.Tensor.ringSheaf X.O) (.op U)
  let G := forget₂ (ModuleCat.{u} ((DCAG.SheafOfModules.Tensor.ringSheaf X.O).obj.obj (.op U)))
    AddCommGrpCat.{u}
  have : E.Additive := ⟨rfl⟩
  exact (G.map_isZero h).of_iso ((Functor.rightDerivedCompIso E G p).app M)

/-- Let the cohomology of the sheaves `H^q(K)` over `U` vanish above `d`, and let `K` be the derived
limit of its truncations.  Then `H^j(U, K) ⟶ H^j(U, τ_{≥ -m} K)` is an isomorphism for
`m > d - j`. -/
theorem isIso_homologyMap_derivedSectionsOverObject_truncGEπ (U : X.C)
    (K : DerivedCategory (SheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf X.O)))
    [HasProduct fun n : ℕ ↦ (DCAG.DerivedLimit.truncGETower _ K).obj ⟨n⟩] (d : ℤ)
    (hvan : ∀ (q : ℤ) (p : ℕ), d < (p : ℤ) →
      IsZero (moduleCohomology (DCAG.SheafOfModules.Tensor.ringSheaf X.O) U p
        ((DerivedCategory.homologyFunctor _ q).obj K)))
    (hK : ∃ δ, Triangle.mk
      (Pi.lift (f := fun n : ℕ ↦ (DCAG.DerivedLimit.truncGETower _ K).obj ⟨n⟩)
        fun n : ℕ ↦ (DerivedCategory.TStructure.t.truncGEπ (-(n : ℤ))).app K)
      (Pi.lift fun n : ℕ ↦
        Pi.π (fun n : ℕ ↦ (DCAG.DerivedLimit.truncGETower _ K).obj ⟨n⟩) n -
          Pi.π (fun n : ℕ ↦ (DCAG.DerivedLimit.truncGETower _ K).obj ⟨n⟩) (n + 1) ≫
            (DCAG.DerivedLimit.truncGETower _ K).map (homOfLE (Nat.le_succ n)).op) δ ∈
      distTriang (DerivedCategory (SheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf X.O))))
    (j : ℤ) (m : ℕ) (hm : d - j < m) :
    IsIso ((DerivedCategory.homologyFunctor AddCommGrpCat.{u} j).map
      ((derivedSectionsOverObject X U).map
        ((DerivedCategory.TStructure.t.truncGEπ (-(m : ℤ))).app K))) := by
  have := SheafOfModules.isGrothendieckAbelianU (DCAG.SheafOfModules.Tensor.ringSheaf X.O)
  have hs (i : ℤ) (n : ℕ) (hn : d - n ≤ i) :=
    DCAG.DerivedFunctor.isIso_homologyMap_totalRightDerived_truncGETower_succ
      (sectionsOverObject X U) d K
      (fun q p hp ↦ isZero_rightDerived_sectionsOverObject X U _ p (hvan q p hp)) i n hn
  obtain ⟨_, _, _, _, _, _, _, r, _, _, _, hr, hπ⟩ :=
    DCAG.Cohomology.DerivedSectionsMilnor.exists_shortExact_limOne_cohomology_derivedSections
      X U _ K _ hK j
  have h₁ : IsIso r := hr.isIso_g_iff.mpr
    (isZero_cokernel_inverseSystemDifference _ m fun n hn ↦ hs (j - 1) n (by lia))
  have h₂ := (Functor.isEventuallyConstantTo_of_isIso_succ
    ((DCAG.DerivedLimit.truncGETower _ K ⋙ derivedSectionsOverObject X U) ⋙
      DerivedCategory.homologyFunctor AddCommGrpCat.{u} j) m
    fun n hn ↦ hs j n (by lia)).isIso_π_of_isLimit (limit.isLimit _)
  have h := (hπ m).trans (congrArg (fun f ↦ (DerivedCategory.homologyFunctor
    AddCommGrpCat.{u} j).map ((derivedSectionsOverObject X U).map f)) (Pi.lift_comp_π _ m))
  exact h ▸ IsIso.comp_isIso' h₁ h₂

end Local

section Relative

open DCAG.Cohomology.DerivedPullbackPushforwardAdjunction (derivedPushforward)
open DCAG.Cohomology.SiteCohomologyPresheaf (derivedSectionsPresheaf)
open DCAG.Cohomology.UnboundedHigherDirectImageOnSites

variable {X Y : RingedSite.{u, u, u}} (f : RingedSite.Hom X Y)
  [HasSheafify X.J AddCommGrpCat.{u}]
  [X.J.WEqualsLocallyBijective AddCommGrpCat.{u}]
  [HasSheafify Y.J AddCommGrpCat.{u}]
  [Y.J.WEqualsLocallyBijective AddCommGrpCat.{u}]

/-- The presheaf of abelian groups `V ↦ H^j(V, Rf_* K)` on the target site. -/
abbrev derivedPushforwardCohomologyAbPresheafFunctor (j : ℤ) :
    DerivedCategory (SheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf X.O)) ⥤
      (Y.Cᵒᵖ ⥤ AddCommGrpCat.{u}) :=
  derivedPushforward.{u} f.toRingedToposSiteHom ⋙ derivedSectionsPresheaf Y ⋙
    DerivedCategory.homologyFunctor
      (PresheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf Y.O).obj) j ⋙
    PresheafOfModules.toPresheaf (DCAG.SheafOfModules.Tensor.ringSheaf Y.O).obj

/-- A map `g` in `D(O)` induces an isomorphism on `H^j(Rf_* -)` if and only if the map of presheaves
`V ↦ H^j(V, Rf_* -)` that it induces is locally bijective. -/
theorem isIso_homology_derivedPushforward_map_iff_w
    {K L : DerivedCategory (SheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf X.O))}
    (g : K ⟶ L) (j : ℤ) :
    IsIso ((DerivedCategory.homologyFunctor
        (SheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf Y.O)) j).map
        ((derivedPushforward.{u} f.toRingedToposSiteHom).map g)) ↔
      Y.J.W ((derivedPushforwardCohomologyAbPresheafFunctor f j).map g) := by
  refine (NatIso.isIso_map_iff (higherDirectImageIsoSheafifyCohomologyPresheaf f j) g).trans ?_
  exact (iff_of_eq (congrFun (congrFun (congrFun
    (PresheafOfModules.inverseImage_W_toPresheaf_eq_inverseImage_isomorphisms
      (𝟙 (DCAG.SheafOfModules.Tensor.ringSheaf Y.O).obj)) _) _) _)).symm

variable [EnoughInjectives (SheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf X.O))]

variable (A : ObjectProperty (SheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf X.O)))
  (B : Set X.C)
  (basisCover : ∀ U : X.C, ∃ 𝒰 : PreZeroHypercover.{u} U,
    𝒰.sieve₀ ∈ X.J U ∧ ∀ i, B (𝒰.X i))
  (degreeBound : ∀ V : X.C, B V → ℤ)
  (coverings : ∀ V : X.C, B V → DCAG.Cohomology.CofinalCoveringSystem X.J V)
  (vanishing : ∀ (V : X.C) (hV : B V) (𝒰 : PreZeroHypercover.{u} V),
    (coverings V hV).cov 𝒰 → ∀ (i : 𝒰.I₀) (p : ℕ), degreeBound V hV < (p : ℤ) →
      ∀ F : SheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf X.O), A F →
        IsZero (moduleCohomology (DCAG.SheafOfModules.Tensor.ringSheaf X.O) (𝒰.X i) p F))
  (B' : Set Y.C)
  (basisCover' : ∀ U : Y.C, ∃ 𝒰 : PreZeroHypercover.{u} U,
    𝒰.sieve₀ ∈ Y.J U ∧ ∀ i, B' (𝒰.X i))
  (degreeBound' : ∀ V : Y.C, B' V → ℤ)
  (coverings' : ∀ V : Y.C, B' V → DCAG.Cohomology.CofinalCoveringSystem Y.J V)
  (vanishing' : ∀ (V : Y.C) (hV : B' V) (𝒰 : PreZeroHypercover.{u} V),
    (coverings' V hV).cov 𝒰 → ∀ (i : 𝒰.I₀) (p : ℕ), degreeBound' V hV < (p : ℤ) →
      ∀ F : SheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf X.O), A F →
        IsZero
          (moduleCohomology (DCAG.SheafOfModules.Tensor.ringSheaf X.O) (f.u.obj (𝒰.X i)) p F))
  (N : ℤ)
  (hvanishImage : ∀ p : ℕ, N < (p : ℤ) →
    ∀ F : SheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf X.O), A F →
    IsZero ((DerivedCategory.homologyFunctor
        (SheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf Y.O)) (p : ℤ)).obj
      ((derivedPushforward.{u} f.toRingedToposSiteHom).obj
        ((DerivedCategory.singleFunctor
          (SheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf X.O)) 0).obj F))))

include basisCover vanishing in
omit [HasSheafify Y.J AddCommGrpCat.{u}] [Y.J.WEqualsLocallyBijective AddCommGrpCat.{u}] in
/-- An object of `D_A(O)` is the derived limit of its truncations. -/
private lemma exists_distTriang_truncGETower
    (K : DerivedCategory (SheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf X.O)))
    [HasProduct fun n : ℕ ↦ (DCAG.DerivedLimit.truncGETower _ K).obj ⟨n⟩]
    (hK : DerivedCategoryB.derivedCategoryB A K) :
    ∃ δ, Triangle.mk
      (Pi.lift (f := fun n : ℕ ↦ (DCAG.DerivedLimit.truncGETower _ K).obj ⟨n⟩)
        fun n : ℕ ↦ (DerivedCategory.TStructure.t.truncGEπ (-(n : ℤ))).app K)
      (Pi.lift fun n : ℕ ↦
        Pi.π (fun n : ℕ ↦ (DCAG.DerivedLimit.truncGETower _ K).obj ⟨n⟩) n -
          Pi.π (fun n : ℕ ↦ (DCAG.DerivedLimit.truncGETower _ K).obj ⟨n⟩) (n + 1) ≫
            (DCAG.DerivedLimit.truncGETower _ K).map (homOfLE (Nat.le_succ n)).op) δ ∈
      distTriang
        (DerivedCategory (SheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf X.O))) :=
  DCAG.InverseSystem.exists_distTriang_milnor_of_isIso (DCAG.DerivedLimit.truncGETower _ K) _
    (fun n ↦ HypercohomologyEdge.truncGEπ_comp_truncGETower_map K (homOfLE (Nat.le_succ n)).op)
    (isIso_to_isDerivedLimit_truncationGETower _ K B basisCover
      (fun V hV _ ↦ degreeBound V hV) (fun V hV ↦ (coverings V hV).cov)
      (fun V hV ↦ (coverings V hV).isCover) (fun V hV ↦ (coverings V hV).cofinal)
      fun V hV 𝒰 h𝒰 i p m hp ↦ vanishing V hV 𝒰 h𝒰 i p hp _ (hK (m - (p : ℤ))))

include basisCover vanishing basisCover' vanishing' hvanishImage in
/-- Let `f` be a flat morphism of ringed sites and `A` a class of `O`-modules with `R^p f_* F = 0`
for `p > N` and `F` in `A`.  Suppose that every object of the source has a covering by members of a
class `B`, every object of the target one by members of a class `B'`, and that the members of these
classes have cofinal systems of coverings on which, for `B'` on their images in the source, the
cohomology of the modules in `A` vanishes above a bound.  Then
`H^j(Rf_* K) ⟶ H^j(Rf_* τ_{≥ -n} K)` is an isomorphism for `K` in `D_A(O)` and `j ≥ N - n`.

This is [Stacks, Tag 0D6W] for a flat morphism. -/
@[stacks 0D6W "for a flat morphism"]
theorem isIso_homology_derivedPushforward_truncGEπ_of_relativeSituation_of_flat
    [PreservesFiniteLimits f.toRingedToposSiteHom.pullbackTopos]
    (K : DerivedCategory (SheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf X.O)))
    (hK : DerivedCategoryB.derivedCategoryB A K)
    (n : ℕ) (j : ℤ) (hj : N - (n : ℤ) ≤ j) :
    IsIso ((DerivedCategory.homologyFunctor
        (SheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf Y.O)) j).map
      ((derivedPushforward.{u} f.toRingedToposSiteHom).map
        ((DerivedCategory.TStructure.t.truncGEπ (-(n : ℤ))).app K))) := by
  have := HypercohomologyEdge.hasProduct_truncGETower
    (DCAG.SheafOfModules.Tensor.ringSheaf X.O) K
  have hs := Functor.isEventuallyConstantTo_of_isIso_succ (DCAG.DerivedLimit.truncGETower _ K ⋙
    derivedPushforward.{u} f.toRingedToposSiteHom ⋙ DerivedCategory.homologyFunctor _ j) n
    fun k hk ↦ isIso_homology_derivedPushforward_truncGETower_succ f.toRingedToposSiteHom A N
      hvanishImage K hK k j (by lia)
  refine (isIso_homology_derivedPushforward_map_iff_w f _ j).2
    (w_of_cofinal_local_isomorphisms Y.J B' basisCover' coverings' _ fun V hV ↦ ?_)
  obtain ⟨m, hnm, hm⟩ : ∃ m : ℕ, n ≤ m ∧ degreeBound' V hV - j < m :=
    ⟨max n (degreeBound' V hV - j + 1).toNat, by lia, by lia⟩
  refine ⟨_, (derivedPushforwardCohomologyAbPresheafFunctor f j).map
      ((DerivedCategory.TStructure.t.truncGEπ (-(m : ℤ))).app K),
    (derivedPushforwardCohomologyAbPresheafFunctor f j).map
      ((DCAG.DerivedLimit.truncGETower _ K).map (homOfLE hnm).op), ?_,
    (isIso_homology_derivedPushforward_map_iff_w f _ j).1 (hs.isIso_map (homOfLE hnm).op (𝟙 _)),
    fun 𝒰 h𝒰 i ↦ ?_⟩
  · exact (Functor.map_comp _ _ _).symm.trans (congrArg _
      (HypercohomologyEdge.truncGEπ_comp_truncGETower_map K (homOfLE hnm).op))
  · exact (NatIso.isIso_map_iff (derivedPushforwardCohomologyPresheafSourceValueIso f (𝒰.X i) j
      (LerayUnbounded.isKInjective_pushforwardTopos_of_flat f)) _).2
      (isIso_homologyMap_derivedSectionsOverObject_truncGEπ X (f.u.obj (𝒰.X i)) K _
        (fun q p hp ↦ vanishing' V hV 𝒰 h𝒰 i p hp _ (hK q))
        (exists_distTriang_truncGETower A B basisCover degreeBound coverings vanishing K hK) j m hm)

end Relative

end DCAG.Cohomology.OlssonLaszlo
