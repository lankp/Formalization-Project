/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.InvertibleComplexes
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.ProjectiveBundle.RankTwoDirectImage
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.ProjectiveBundle.ZeroObjectCriterion
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.TwistedInverseImageFTS.Composition
public import SchemeTheory.ConstructionsOfSchemes.ProjectiveBundle.FibreProjectiveSpace
public import SchemeTheory.MorphismsOfSchemes.Thickenings.ConormalRankBaseChange
import Preliminaries.Categories.Monoidal.AdjunctionUnit
import Preliminaries.Categories.Monoidal.InversePairs

/-!
# Projective line bundles

A projective line bundle over $S$ is the projective bundle of a finite locally free module of rank
two, with its invertible module $\mathcal{O}(1)$.

## Main definitions

* `DCAG.Duality.IsProjectiveLineBundle`: a morphism $p \colon P \to S$ and a module on $P$ are the
  projective bundle and the module $\mathcal{O}(1)$ of a module of rank two.

## Main results

* `DCAG.Duality.IsProjectiveLineBundle.of_isPullback`: base change.
* `DCAG.Duality.IsProjectiveLineBundle.isIso_unit_app`: $K \cong \mathbf{R}p_*\mathbf{L}p^*K$.
* `DCAG.Duality.IsProjectiveLineBundle.isZero_pushforward_inv`: $\mathbf{R}p_*\mathcal{O}(-1) = 0$.
* `DCAG.Duality.IsProjectiveLineBundle.exists_pushforward_inv_sq`: $\mathbf{R}p_*\mathcal{O}(-2)$ is
  an invertible module in degree one.
* `DCAG.Duality.IsProjectiveLineBundle.isZero_of_isZero_pushforward`: $\mathcal{O}$ and
  $\mathcal{O}(-1)$ generate.
-/

@[expose] public noncomputable section

open DCAG CategoryTheory Limits AlgebraicGeometry MonoidalCategory

universe u

namespace DCAG.Duality

open DCAG.RelativeProj DCAG.SymGraded DerivedPushforward
open DCAG.AlgebraicGeometry.ReflexiveModules

attribute [local instance] AlgebraicGeometry.Scheme.Modules.hasDerivedCategory
attribute [local instance] schemeModulesMonoidal schemeModulesSymmetric

local notation "Lp" => quasiCoherentDerivedPullback'
local notation "Rp" => DerivedPushforward.qcqsRestrictedDerivedPushforward
local notation "adjQ" f:max => quasiCoherentDerivedAdjunction f
  (isQuasicoherent_homology_derivedPullback' f)
  (isQuasicoherent_homology_derivedPushforward_of_qcqs f)

/-- A morphism $p \colon P \to S$ with a module $L$ on $P$ is a *projective line bundle* if it is
isomorphic to the projective bundle of a finite locally free module of rank two with
$\mathcal{O}(1)$. -/
def IsProjectiveLineBundle {P S : Scheme.{u}} (p : P ⟶ S) (L : P.Modules) : Prop :=
  ∃ (E : S.Modules) (_ : E.IsQuasicoherent) (_ : Scheme.Modules.IsFiniteLocallyFreeOfRank E 2)
    (b : P ≅ projectiveBundle S E), b.hom ≫ projectiveBundleToBase S E = p ∧
      Nonempty (L ≅ (Scheme.Modules.pullback b.hom).obj (tautologicalDatumTwist E))

section Transport

variable {P P' S : Scheme.{u}} (b : P ⟶ P') [IsIso b]

/-- The derived pullback along an isomorphism is an equivalence. -/
instance isEquivalence_pullback_of_isIso : (Lp b).IsEquivalence :=
  let α := quasiCoherentDerivedPullbackCompIso (inv b) b ≪≫
    quasiCoherentDerivedPullbackCongr (IsIso.inv_hom_id b) ≪≫ quasiCoherentDerivedPullbackIdIso _
      (isQuasicoherent_homology_derivedPullback' _)
  let β := quasiCoherentDerivedPullbackCompIso b (inv b) ≪≫
    quasiCoherentDerivedPullbackCongr (IsIso.hom_inv_id b) ≪≫ quasiCoherentDerivedPullbackIdIso _
      (isQuasicoherent_homology_derivedPullback' _)
  (CategoryTheory.Equivalence.mk (Lp b) (Lp (inv b)) α.symm β).isEquivalence_functor

/-- The derived direct images of a complex and of its pullback along an isomorphism agree. -/
theorem nonempty_pushforward_pullback_iso_of_isIso (p : P ⟶ S) (p' : P' ⟶ S) (h : b ≫ p' = p)
    [CompactSpace S] [QuasiCompact p] [QuasiSeparated p] [QuasiCompact p'] [QuasiSeparated p']
    (K : quasiCoherentDerivedCategory P') :
    Nonempty ((Rp p).obj ((Lp b).obj K) ≅ (Rp p').obj K) := by
  subst h
  have : CompactSpace P' := QuasiCompact.compactSpace_of_compactSpace p'
  exact ⟨((quasiCoherentDerivedPushforwardCompIso b p'
    (isQuasicoherent_homology_derivedPushforward_of_qcqs _)
    (isQuasicoherent_homology_derivedPushforward_of_qcqs _)
    (isQuasicoherent_homology_derivedPushforward_of_qcqs _)).app _).symm ≪≫
      (Rp p').mapIso (asIso ((adjQ b).unit.app K)).symm⟩

end Transport

namespace IsProjectiveLineBundle

variable {P S : Scheme.{u}} {p : P ⟶ S} {L : P.Modules} (h : IsProjectiveLineBundle p L)
include h

/-- The projection of a projective line bundle is proper. -/
theorem isProper : IsProper p := by
  obtain ⟨E, _, hE, b, rfl, -⟩ := h
  have : SheafOfModules.IsFiniteLocallyFreeOfRank.{u, u, u} E (1 + 1) :=
    (Scheme.Modules.isFiniteLocallyFreeOfRank_iff _ _).mp hE
  have := DCAG.ProjectiveBundleFibre.isProper_projectiveBundleToBase_of_rank E 1
  infer_instance

/-- The projection of a projective line bundle is smooth. -/
theorem smooth : Smooth p := by
  obtain ⟨E, _, hE, b, rfl, -⟩ := h
  have : SheafOfModules.IsFiniteLocallyFreeOfRank.{u, u, u} E (1 + 1) :=
    (Scheme.Modules.isFiniteLocallyFreeOfRank_iff _ _).mp hE
  have := DCAG.ProjectiveBundleFibre.smooth_projectiveBundleToBase E 1
  infer_instance

/-- The module $\mathcal{O}(1)$ is invertible. -/
theorem isInvertible : SheafOfModules.IsInvertible P.sheaf.obj P.ringCatSheaf.property L := by
  obtain ⟨E, _, hE, b, -, ⟨e⟩⟩ := h
  have := isInvertible_pullback_obj b.hom _ (isInvertible_tautologicalDatumTwist E)
  exact (isInvertible_iff_nonempty_hasInverse _).mpr
    (((isInvertible_iff_nonempty_hasInverse _).mp this).map fun i ↦
      ⟨i.inv, whiskerRightIso e _ ≪≫ i.isoLeft, whiskerLeftIso _ e ≪≫ i.isoRight⟩)

/-- The base change of a projective line bundle is a projective line bundle. -/
theorem of_isPullback {P' S' : Scheme.{u}} {g' : P' ⟶ P} {p' : P' ⟶ S'} {g : S' ⟶ S}
    (sq : IsPullback g' p' p g) :
    IsProjectiveLineBundle p' ((Scheme.Modules.pullback g').obj L) := by
  obtain ⟨E, _, hE, b, hb, ⟨e⟩⟩ := h
  have hE' := Scheme.Modules.isFiniteLocallyFreeOfRank_pullback_obj g E 2
    ((Scheme.Modules.isFiniteLocallyFreeOfRank_iff _ _).mp hE)
  have : ((Scheme.Modules.pullback g).obj E).IsQuasicoherent :=
    DCAG.Modules.isQuasicoherent_pullback g E inferInstance
  have sq' : IsPullback (g' ≫ b.hom) p' (projectiveBundleToBase S E) g :=
    sq.of_iso (Iso.refl _) b (Iso.refl _) (Iso.refl _) (by simp) (by simp) (by simp [hb]) (by simp)
  let c := sq'.isoIsPullback _ _ (isPullback_projectiveBundleBaseChange g E _ (Iso.refl _))
  have hc : c.hom ≫ projectiveBundleBaseChange g E _ (Iso.refl _) = g' ≫ b.hom :=
    sq'.isoIsPullback_hom_fst _ _ _
  exact ⟨(Scheme.Modules.pullback g).obj E, inferInstance,
    (Scheme.Modules.isFiniteLocallyFreeOfRank_iff _ _).mpr hE', c, sq'.isoIsPullback_hom_snd _ _ _,
    ⟨(Scheme.Modules.pullback g').mapIso e ≪≫ (Scheme.Modules.pullbackComp g' b.hom).app _ ≪≫
      (Scheme.Modules.pullbackCongr hc).symm.app _ ≪≫
        ((Scheme.Modules.pullbackComp c.hom _).app _).symm ≪≫ (Scheme.Modules.pullback c.hom).mapIso
          (tautologicalDatumTwistBaseChangeIso g E _ (Iso.refl _))⟩⟩

variable [CompactSpace S] [QuasiCompact p] [QuasiSeparated p]

omit h [CompactSpace S] in
/-- The projection of the projective bundle of a module of rank two is quasi-compact and
quasi-separated. -/
private theorem qcqs {E : S.Modules} [E.IsQuasicoherent]
    (hE : Scheme.Modules.IsFiniteLocallyFreeOfRank E 2) :
    QuasiCompact (projectiveBundleToBase S E) ∧ QuasiSeparated (projectiveBundleToBase S E) := by
  have : SheafOfModules.IsFiniteLocallyFreeOfRank.{u, u, u} E (1 + 1) :=
    (Scheme.Modules.isFiniteLocallyFreeOfRank_iff _ _).mp hE
  have := DCAG.ProjectiveBundleFibre.isProper_projectiveBundleToBase_of_rank E 1
  exact ⟨inferInstance, inferInstance⟩

/-- The derived direct image of $\mathcal{O}$ is $\mathcal{O}$, and $K \to
\mathbf{R}p_*\mathbf{L}p^*K$ is an isomorphism. -/
theorem isIso_unit_app (K : quasiCoherentDerivedCategory S) : IsIso ((adjQ p).unit.app K) := by
  obtain ⟨E, _, hE, b, hb, -⟩ := h
  obtain ⟨_, _⟩ := qcqs hE
  obtain ⟨e⟩ := nonempty_pushforward_tautologicalTwist_zero_iso E hE
  obtain ⟨k⟩ := nonempty_pushforward_pullback_iso_of_isIso b.hom p _ hb (𝟙_ _)
  have : (𝟙_ (projectiveBundle S E).Modules).IsQuasicoherent :=
    inferInstanceAs (SheafOfModules.unit (projectiveBundle S E).ringCatSheaf).IsQuasicoherent
  have : IsIso ((adjQ p).unit.app (𝟙_ _)) := (adjQ p).isIso_unit_app_tensorUnit_of_iso
    ((Rp p).mapIso ((Functor.Monoidal.εIso (Lp p)).symm ≪≫ Functor.Monoidal.εIso (Lp b.hom)) ≪≫
      k ≪≫ (Rp (projectiveBundleToBase S E)).mapIso (eqToIso
        (tensorUnit_quasiCoherentDerivedCategory _) ≪≫ quasiCoherentSingleIso
          (tautologicalTwistZeroIso E).symm) ≪≫ e)
  exact (adjQ p).isIso_unit_app_of_tensorUnit K

/-- The derived direct image of $\mathcal{O}(-1)$ is zero. -/
theorem isZero_pushforward_inv {L' : quasiCoherentDerivedCategory P}
    (e : lineSingle L h.isInvertible ⊗ L' ≅ 𝟙_ _) : IsZero ((Rp p).obj L') := by
  have hL := h.isInvertible
  obtain ⟨E, _, hE, b, hb, ⟨i⟩⟩ := h
  obtain ⟨_, _⟩ := qcqs hE
  obtain ⟨k⟩ := nonempty_pushforward_pullback_iso_of_isIso b.hom p _ hb
    (lineSingle (tautologicalTwist E (-1)) inferInstance)
  obtain ⟨m⟩ := nonempty_lineSingle_tensor_unit (isInvertible_tautologicalTwist E 1)
    (isInvertible_tautologicalTwist E (-1))
    (tautologicalTwistMulIso E 1 (-1) 0 (by lia) ≪≫ tautologicalTwistZeroIso E)
  obtain ⟨n⟩ := nonempty_lineSingle_pullback b.hom (isInvertible_tautologicalTwist E 1) hL i.symm
  obtain ⟨j⟩ := nonempty_iso_of_tensor_iso e (whiskerRightIso n.symm _ ≪≫
    Functor.Monoidal.μIso (Lp b.hom) _ _ ≪≫ (Lp b.hom).mapIso m ≪≫
      (Functor.Monoidal.εIso (Lp b.hom)).symm)
  exact (isZero_pushforward_tautologicalTwist_neg_one E hE).of_iso ((Rp p).mapIso j ≪≫ k)

/-- The derived direct image of $\mathcal{O}(-2)$ is an invertible module in degree one. -/
theorem exists_pushforward_inv_sq {L' : quasiCoherentDerivedCategory P}
    (e : lineSingle L h.isInvertible ⊗ L' ≅ 𝟙_ _) :
    ∃ (δ : S.Modules) (hδ : SheafOfModules.IsInvertible S.sheaf.obj S.ringCatSheaf.property δ),
      Nonempty ((Rp p).obj (L' ⊗ L') ≅ (lineSingle δ hδ)⟦(-1 : ℤ)⟧) := by
  have hL := h.isInvertible
  obtain ⟨E, _, hE, b, hb, ⟨i⟩⟩ := h
  obtain ⟨_, _⟩ := qcqs hE
  obtain ⟨k⟩ := nonempty_pushforward_pullback_iso_of_isIso b.hom p _ hb
    (lineSingle (tautologicalTwist E (-2)) inferInstance)
  obtain ⟨m⟩ := nonempty_lineSingle_tensor_unit (isInvertible_tautologicalTwist E 1)
    (isInvertible_tautologicalTwist E (-1))
    (tautologicalTwistMulIso E 1 (-1) 0 (by lia) ≪≫ tautologicalTwistZeroIso E)
  obtain ⟨m'⟩ := nonempty_lineSingle_tensor (isInvertible_tautologicalTwist E (-1))
    (isInvertible_tautologicalTwist E (-1)) (isInvertible_tautologicalTwist E (-2))
    (tautologicalTwistMulIso E (-1) (-1) (-2) (by lia))
  obtain ⟨n⟩ := nonempty_lineSingle_pullback b.hom (isInvertible_tautologicalTwist E 1) hL i.symm
  obtain ⟨j⟩ := nonempty_iso_of_tensor_iso e (whiskerRightIso n.symm _ ≪≫
    Functor.Monoidal.μIso (Lp b.hom) _ _ ≪≫ (Lp b.hom).mapIso m ≪≫
      (Functor.Monoidal.εIso (Lp b.hom)).symm)
  have hd := DCAG.Chow.isInvertible_dualSheaf _ (hL := isInvertible_exteriorPower_two E hE)
  have : (show S.Modules from DCAG.SheafOfModules.dualSheaf S.presheaf S.ringCatSheaf.2
      (Scheme.Modules.exteriorPower E 2)).IsQuasicoherent :=
    @AlgebraicGeometry.isQuasicoherent_of_isInvertible S _ hd
  obtain ⟨t⟩ := nonempty_pushforward_tautologicalTwist_neg_two_iso E hE
  exact ⟨_, hd, ⟨(Rp p).mapIso ((j ⊗ᵢ j) ≪≫ Functor.Monoidal.μIso (Lp b.hom) _ _ ≪≫
    (Lp b.hom).mapIso m') ≪≫ k ≪≫ (shiftEquiv _ (1 : ℤ)).unitIso.app _ ≪≫
      (shiftFunctor _ (-1 : ℤ)).mapIso t⟩⟩

/-- A complex $K$ with $\mathbf{R}p_*K = 0 = \mathbf{R}p_*(K \otimes \mathcal{O}(1))$ is zero. -/
theorem isZero_of_isZero_pushforward [QuasiSeparatedSpace S] (K : quasiCoherentDerivedCategory P)
    (h₀ : IsZero ((Rp p).obj K)) (h₁ : IsZero ((Rp p).obj (K ⊗ lineSingle L h.isInvertible))) :
    IsZero K := by
  have hL := h.isInvertible
  obtain ⟨E, _, hE, b, hb, ⟨i⟩⟩ := h
  obtain ⟨_, _⟩ := qcqs hE
  obtain ⟨n⟩ := nonempty_lineSingle_pullback b.hom (isInvertible_tautologicalDatumTwist E) hL i.symm
  let K' := (Lp b.hom).objPreimage K
  let k : (Lp b.hom).obj K' ≅ K := (Lp b.hom).objObjPreimageIso K
  obtain ⟨a₀⟩ := nonempty_pushforward_pullback_iso_of_isIso b.hom p _ hb K'
  obtain ⟨a₁⟩ := nonempty_pushforward_pullback_iso_of_isIso b.hom p _ hb
    (K' ⊗ lineSingle _ (isInvertible_tautologicalDatumTwist E))
  exact ((Lp b.hom).map_isZero (isZero_of_pushforward_twist hE (𝟙 E) K'
    (h₀.of_iso (a₀.symm ≪≫ (Rp p).mapIso k)) (h₁.of_iso (a₁.symm ≪≫ (Rp p).mapIso
      ((Functor.Monoidal.μIso (Lp b.hom) _ _).symm ≪≫ (k ⊗ᵢ n)))))).of_iso k.symm

end IsProjectiveLineBundle

end DCAG.Duality
