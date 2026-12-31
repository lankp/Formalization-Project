/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.AffinePushforwardSupport
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.LocallyConstantShift
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.ScalarOnComplex
public import Preliminaries.CohomologyOfSheaves.Perfect.DerivedStalk.ClosedImmersionPushforward
public import SchemeTheory.Divisors.TwistedSheaf.PushforwardTwist
public import SchemeTheory.PropertiesOfSchemes.InvertibleStalkFree

/-!
# Closed immersions and the functions which act as zero

Let $i \colon Z \to X$ be a closed immersion with ideal $\mathcal{I}$, $\mathcal{L}$ an invertible
sheaf and $\varsigma$ a locally constant function on $Z$.  The functions on an open subset $U$ of
$X$ which act as zero on $\mathbf{R}i_*\mathcal{L}[\varsigma]$ over $U$ are the sections of
$\mathcal{I}$.  The support of $\mathbf{R}i_*M$ is the image of the support of $M$, and the support
of $\mathcal{L}[\varsigma]$ is the whole scheme.

## Main results

* `AlgebraicGeometry.IsClosedImmersion.isAnnihilatedByFunction_iff_app_eq_zero`: the first
  statement.
* `AlgebraicGeometry.Scheme.Modules.derivedSupp_derivedPushforward_of_isClosedImmersion` and
  `AlgebraicGeometry.Scheme.Modules.derivedSupp_locallyConstantShift`: the supports.

## References

* [Stacks, Tag 08KS]
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite
open DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces
open DCAG.ClosedImmersion DCAG.Divisors

universe u

attribute [local instance 10000] HasDerivedCategory.standard

namespace AlgebraicGeometry

variable {X Z : Scheme.{u}} (i : Z ⟶ X) [IsClosedImmersion i]

namespace Scheme.Modules

/-- The derived direct image along a closed immersion is the direct image of complexes. -/
def derivedPushforwardIsoOfIsClosedImmersion :
    derivedPushforward i.toLRSHom.toShHom ≅ (pushforward i).mapDerivedCategory :=
  derivedPushforwardIsoMapDerivedCategory i.toLRSHom.toShHom

/-- The cohomology sheaves of the direct image along a closed immersion are the direct images of
the cohomology sheaves. -/
def homologyDerivedPushforwardIsoOfIsClosedImmersion (M : DerivedCategory Z.Modules) (n : ℤ) :
    (DerivedCategory.homologyFunctor X.Modules n).obj
        ((derivedPushforward i.toLRSHom.toShHom).obj M) ≅
      (pushforward i).obj ((DerivedCategory.homologyFunctor Z.Modules n).obj M) :=
  (DerivedCategory.homologyFunctor X.Modules n).mapIso
      ((derivedPushforwardIsoOfIsClosedImmersion i).app M) ≪≫
    (DCAG.PseudoCoherence.mapDerivedCategoryCompHomologyFunctorIso (pushforward i) n).app M

omit [IsClosedImmersion i] in
/-- The action of a function on an open subset $U$ on the sections of $M|_U$ is its action on the
sections of $M$. -/
theorem smul_restrict_eq {U : X.Opens} {V : U.toScheme.Opens} (hV : U.ι ''ᵁ V ≤ U) (a : Γ(X, U))
    (M : X.Modules) (m : Γ((restrictFunctor U.ι).obj M, V)) :
    U.toScheme.presheaf.map (homOfLE (le_top : V ≤ ⊤)).op (U.topIso.inv a) • m =
      X.presheaf.map (homOfLE hV).op a • (show Γ(M, U.ι ''ᵁ V) from m) := by
  have h : (U.ι.appIso V).inv (U.toScheme.presheaf.map (homOfLE (le_top : V ≤ ⊤)).op
      (U.topIso.inv a)) = X.presheaf.map (homOfLE hV).op a := by
    rw [Scheme.Opens.ι_appIso, Scheme.Opens.topIso_inv, Scheme.Opens.toScheme_presheaf_map]
    exact (ConcreteCategory.congr_hom (X.presheaf.map_comp _ _) a).symm
  exact congrArg (fun r : Γ(X, U.ι ''ᵁ V) ↦ r • (show Γ(M, U.ι ''ᵁ V) from m)) h

/-- A function which annihilates the sections of a module annihilates those of an isomorphic
module. -/
theorem smul_eq_zero_of_iso {M N : X.Modules} (e : M ≅ N) {V : X.Opens} {r : Γ(X, V)}
    (h : ∀ m : Γ(M, V), r • m = 0) (n : Γ(N, V)) : r • n = 0 := by
  have h₁ : e.hom.app V (e.inv.app V n) = n :=
    ConcreteCategory.congr_hom (congrArg (fun t ↦ Scheme.Modules.Hom.app t V) e.inv_hom_id) n
  rw [← h₁, ← Scheme.Modules.Hom.app_smul, h, map_zero]

/-- Let $i \colon Z \to X$ be a closed immersion with ideal $\mathcal{I}$.  A section of
$\mathcal{I}$ over an open subset $U$ acts as zero on the restriction of $\mathbf{R}i_*M$ to
$U$. -/
theorem isAnnihilatedByFunction_derivedPushforward (M : DerivedCategory Z.Modules) {U : X.Opens}
    {a : Γ(X, U)} (ha : i.app U a = 0) :
    IsAnnihilatedByFunction (U.topIso.inv a)
      ((dpull U.ι).obj ((derivedPushforward i.toLRSHom.toShHom).obj M)) := by
  let C := DerivedCategory.Q.objPreimage M
  let C' := ((restrictFunctor U.ι).mapHomologicalComplex (.up ℤ)).obj
    (((pushforward i).mapHomologicalComplex (.up ℤ)).obj C)
  have h : IsAnnihilatedByFunction (U.topIso.inv a) (DerivedCategory.Q.obj C') := by
    refine isAnnihilatedByFunction_Q_obj C' fun n V m ↦ ?_
    have hV : U.ι ''ᵁ V ≤ U := U.ι_image_le V
    have h₀ : i.app (U.ι ''ᵁ V) (X.presheaf.map (homOfLE hV).op a) = 0 :=
      (ConcreteCategory.congr_hom (i.naturality (homOfLE hV).op) a).trans
        ((congrArg (Z.presheaf.map _) ha).trans (map_zero _))
    refine (smul_restrict_eq hV a ((pushforward i).obj (C.X n)) m).trans ?_
    exact (congrArg (· • (show Γ(C.X n, i ⁻¹ᵁ U.ι ''ᵁ V) from m)) h₀).trans (zero_smul _ _)
  exact h.of_iso (((restrictFunctor U.ι).mapDerivedCategoryFactors.app _).symm ≪≫
    (restrictFunctor U.ι).mapDerivedCategory.mapIso
      (((pushforward i).mapDerivedCategoryFactors.app C).symm ≪≫
        (pushforward i).mapDerivedCategory.mapIso (DerivedCategory.Q.objObjPreimageIso M) ≪≫
        ((derivedPushforwardIsoOfIsClosedImmersion i).app M).symm) ≪≫
    (derivedRestrictIsoDerivedPullback U.ι).app _)

/-- If a function on an open subset $U$ of $X$ acts as zero on the restriction of $E$ to $U$, then
it annihilates the sections of the cohomology sheaves of $E$ over the open subsets of $U$. -/
theorem IsAnnihilatedByFunction.smul_homology_eq_zero_of_restrict {E : DerivedCategory X.Modules}
    {U : X.Opens} {a : Γ(X, U)}
    (h : IsAnnihilatedByFunction (U.topIso.inv a) ((dpull U.ι).obj E)) (n : ℤ) {V : X.Opens}
    (hV : V ≤ U) (m : Γ((DerivedCategory.homologyFunctor X.Modules n).obj E, V)) :
    X.presheaf.map (homOfLE hV).op a • m = 0 := by
  obtain ⟨V, rfl⟩ : ∃ V' : U.toScheme.Opens, V = U.ι ''ᵁ V' :=
    ⟨U.ι ⁻¹ᵁ V, by rw [U.ι.image_preimage_eq_opensRange_inf, U.opensRange_ι, inf_eq_right.2 hV]⟩
  have h' := (h.of_iso ((derivedRestrictIsoDerivedPullback U.ι).app E).symm).smul_homology_eq_zero
    n V
  exact (smul_restrict_eq hV a _ _).symm.trans (smul_eq_zero_of_iso
    (((restrictFunctor U.ι).mapDerivedCategoryHomologyIso n).app E) h' m)

/-- Let $\mathcal{L}$ be an invertible sheaf on $Z$ and $T$ an open subset of $Z$.  If a function
$a$ on an open subset $U$ of $X$ annihilates the direct image of $\mathcal{L}|_T$, then the germ of
$i^\sharp(a)$ at every point of $T$ is zero. -/
theorem germ_app_eq_zero_of_smul_eq_zero (L : Z.Modules)
    [SheafOfModules.IsInvertible Z.presheaf Z.ringCatSheaf.2 L] (T : Z.Opens) {U : X.Opens}
    (a : Γ(X, U))
    (h : ∀ (V : X.Opens) (hV : V ≤ U)
      (m : Γ((pushforward i).obj ((pushforward T.ι).obj ((restrictFunctor T.ι).obj L)), V)),
        X.presheaf.map (homOfLE hV).op a • m = 0)
    (z : Z) (hz : z ∈ i ⁻¹ᵁ U) (hzT : z ∈ T) : Z.presheaf.germ (i ⁻¹ᵁ U) z hz (i.app U a) = 0 := by
  obtain ⟨W, hW, e, he⟩ := DCAG.InvertibleStalk.exists_germ_isStalkBasis L z
  obtain ⟨V₀, hV₀, hV₀'⟩ := i.isClosedEmbedding.isInducing.isOpen_iff.1 (W ⊓ (i ⁻¹ᵁ U)).2
  let V : X.Opens := ⟨V₀, hV₀⟩ ⊓ U
  have hzV : z ∈ i ⁻¹ᵁ V := ⟨hV₀'.symm.subset ⟨hW, hz⟩, hz⟩
  have hVW : T.ι ''ᵁ (T.ι ⁻¹ᵁ (i ⁻¹ᵁ V)) ≤ W := by
    rintro _ ⟨x, hx, rfl⟩
    exact (hV₀'.subset hx.1).1
  have hzV' : z ∈ T.ι ''ᵁ (T.ι ⁻¹ᵁ (i ⁻¹ᵁ V)) := ⟨⟨z, hzT⟩, hzV, rfl⟩
  have hle : T.ι ''ᵁ (T.ι ⁻¹ᵁ (i ⁻¹ᵁ V)) ≤ i ⁻¹ᵁ U := by
    rintro _ ⟨x, hx, rfl⟩
    exact hx.2
  have key : Z.presheaf.map (homOfLE hle).op (i.app U a) • L.presheaf.map (homOfLE hVW).op e =
      0 := by
    refine (congrArg (· • L.presheaf.map (homOfLE hVW).op e) ?_).trans
      (h V inf_le_right (L.presheaf.map (homOfLE hVW).op e))
    have h₁ := ConcreteCategory.congr_hom (i.naturality (homOfLE (inf_le_right : V ≤ U)).op) a
    have h₂ := ConcreteCategory.congr_hom (T.ι.app_appIso_inv (i ⁻¹ᵁ V))
      (i.app V (X.presheaf.map (homOfLE inf_le_right).op a))
    refine Eq.trans ?_ h₂.symm
    refine Eq.trans ?_ (congrArg (Z.presheaf.map _) h₁.symm)
    exact ConcreteCategory.congr_hom (Z.presheaf.map_comp _ _) (i.app U a)
  have h₂ := congrArg (L.presheaf.germ _ z hzV') key
  rw [Scheme.Modules.germ_smul L hzV', map_zero, L.presheaf.germ_res_apply,
    Z.presheaf.germ_res_apply] at h₂
  exact he.1 (h₂.trans (zero_smul _ _).symm)

/-- The cohomology sheaves of $\mathcal{L}[\varsigma]$ are its terms. -/
def homologyLocallyConstantShiftIso (L : Z.Modules) (s : LocallyConstant Z ℤ) (n : ℤ) :
    (DerivedCategory.homologyFunctor Z.Modules n).obj (locallyConstantShift L s) ≅
      (pushforward (levelSet s (-n)).ι).obj ((restrictFunctor (levelSet s (-n)).ι).obj L) :=
  (DerivedCategory.homologyFunctorFactors Z.Modules n).app (locallyConstantShiftComplex L s) ≪≫
    (ShortComplex.LeftHomologyData.ofZeros ((locallyConstantShiftComplex L s).sc n)
      rfl rfl).homologyIso

/-- The support of the derived direct image along a closed immersion is the image of the
support. -/
theorem derivedSupp_derivedPushforward_of_isClosedImmersion (M : DerivedCategory Z.Modules) :
    derivedSupp ((derivedPushforward i.toLRSHom.toShHom).obj M) = i '' derivedSupp M := by
  rw [derivedSupp_eq_iUnion M, Set.image_iUnion]
  exact Set.iUnion_congr fun n ↦ (SheafOfModules.supp_eq_of_iso
    (homologyDerivedPushforwardIsoOfIsClosedImmersion i M n)).trans
      (supp_pushforward_of_isClosedImmersion i _)

/-- The support of an invertible sheaf is the whole scheme. -/
theorem supp_eq_univ_of_isInvertible (L : Z.Modules)
    [SheafOfModules.IsInvertible Z.presheaf Z.ringCatSheaf.2 L] :
    _root_.SheafOfModules.supp L = Set.univ := by
  refine Set.eq_univ_of_forall fun z ↦ ?_
  obtain ⟨W, hW, e, he⟩ := DCAG.InvertibleStalk.exists_germ_isStalkBasis L z
  have h : Nontrivial (L.presheaf.stalk z) := he.1.nontrivial
  exact (_root_.SheafOfModules.mem_supp_iff_nontrivial_stalk L z).2 h

/-- The support of $\mathcal{L}[\varsigma]$ is the whole scheme, for an invertible sheaf
$\mathcal{L}$. -/
theorem derivedSupp_locallyConstantShift (L : Z.Modules)
    [SheafOfModules.IsInvertible Z.presheaf Z.ringCatSheaf.2 L] (s : LocallyConstant Z ℤ) :
    derivedSupp (locallyConstantShift L s) = Set.univ := by
  refine Set.eq_univ_of_forall fun z ↦ ?_
  obtain ⟨e⟩ := nonempty_derivedPullback_locallyConstantShift_iso L s (s z)
  have h : derivedSupp ((dpull (levelSet s (s z)).ι).obj (locallyConstantShift L s)) =
      Set.univ :=
    (derivedSupp_eq_of_iso e).trans <| (derivedSupp_shift _ _).trans <|
      (derivedSupp_singleFunctor_obj _).trans <| (supp_restrictFunctor _ _).trans <|
      (congrArg _ (supp_eq_univ_of_isInvertible L)).trans Set.preimage_univ
  exact ((derivedSupp_derivedPullback_of_isOpenImmersion _ _).symm.trans h).symm.subset
    (Set.mem_univ (⟨z, rfl⟩ : levelSet s (s z)))

end Scheme.Modules

namespace IsClosedImmersion

open Scheme.Modules

variable {Z' : Scheme.{u}} (i' : Z' ⟶ X) [IsClosedImmersion i']

/-- Let $i \colon Z \to X$ be a closed immersion with ideal $\mathcal{I}$, $\mathcal{L}$ an
invertible sheaf and $\varsigma$ a locally constant function on $Z$.  A function on an open subset
$U$ of $X$ acts as zero on the restriction of $\mathbf{R}i_*\mathcal{L}[\varsigma]$ to $U$ if and
only if it is a section of $\mathcal{I}$. -/
theorem isAnnihilatedByFunction_iff_app_eq_zero (L : Z.Modules)
    [SheafOfModules.IsInvertible Z.presheaf Z.ringCatSheaf.2 L] (s : LocallyConstant Z ℤ)
    {U : X.Opens} (a : Γ(X, U)) :
    IsAnnihilatedByFunction (U.topIso.inv a) ((dpull U.ι).obj
      ((derivedPushforward i.toLRSHom.toShHom).obj (locallyConstantShift L s))) ↔
        i.app U a = 0 := by
  refine ⟨fun h ↦ ?_, isAnnihilatedByFunction_derivedPushforward i _⟩
  refine TopCat.Presheaf.section_ext Z.sheaf (i ⁻¹ᵁ U) _ _ fun z hz ↦ ?_
  refine Eq.trans (germ_app_eq_zero_of_smul_eq_zero i L (levelSet s (-(-s z))) a (fun V hV m ↦ ?_)
    z hz (by simp)) (map_zero _).symm
  let e := homologyDerivedPushforwardIsoOfIsClosedImmersion i (locallyConstantShift L s) (-s z) ≪≫
    (pushforward i).mapIso (homologyLocallyConstantShiftIso L s (-s z))
  exact smul_eq_zero_of_iso e (h.smul_homology_eq_zero_of_restrict (-s z) hV) m

end IsClosedImmersion

end AlgebraicGeometry
