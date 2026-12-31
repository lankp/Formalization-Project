/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.AmplePowers
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.InvertibleComplexes
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.QuasiCoherentModules
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.ProperTrace.ShiftedModule
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.RightAdjointPushforward.PullbackComparisonPerfectProper
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.TwistedInverseImageFTS.PseudoFunctor
public import TriangulatedCategories.DivisorAdjunction
import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.BoundedDirectSums
import SchemeTheory.Divisors.ProjectiveBundle.TautologicalRankTwo
import SchemeTheory.Divisors.EffectiveCartierRegularImmersion
import SchemeTheory.MoreOnMorphisms.PerfectMorphism.RegularImmersion
import SchemeTheory.CohomologyOfSchemes.CoherenceCriteria.Basic
import SchemeTheory.PropertiesOfSchemes.SurjectiveEndomorphism
import SchemeTheory.Schemes.AffineBaseChange.StructureSheaf

/-!
# The counit of the right adjoint of the direct image from a divisor

Let $i \colon V \to P$ be the inclusion of an effective Cartier divisor.

## Main results

* `DCAG.Duality.exists_distinguished_counit_properShriek`: the triangle
  $i_*i^!K \to K \to K \otimes \mathcal{O}_P(V)$, in which the first morphism is the counit.
* `DCAG.Duality.nonempty_pushforward_properShriek`:
  $i_*i^!K \cong i_*(i^*K \otimes i^*\mathcal{O}_P(V))[-1]$.

## References

* [Stacks Project, Tag 0AA4](https://stacks.math.columbia.edu/tag/0AA4)
* [Stacks Project, Tag 0A9U](https://stacks.math.columbia.edu/tag/0A9U)
-/

public noncomputable section

open CategoryTheory Limits MonoidalCategory AlgebraicGeometry Pretriangulated

universe u

namespace DCAG.Duality

open DCAG.Duality.DerivedPushforward DCAG.Divisors CayleyTrick

attribute [local instance] AlgebraicGeometry.Scheme.Modules.hasDerivedCategory
attribute [local instance] schemeModulesMonoidal schemeModulesSymmetric

local notation "Lp" => quasiCoherentDerivedPullback'
local notation "Rp" => qcqsRestrictedDerivedPushforward
local notation "adjQ" f:max => quasiCoherentDerivedAdjunction f
  (isQuasicoherent_homology_derivedPullback' f)
  (isQuasicoherent_homology_derivedPushforward_of_qcqs f)
local notation "adjS" f:max => twistedInverseImageAdjunction f
  (isQuasicoherent_homology_derivedPushforward_of_qcqs f)

variable {P V : Scheme.{u}} (i : V ⟶ P)

/-- The direct image under a closed immersion detects isomorphisms among the endomorphisms of a
coherent sheaf whose image has a left inverse. -/
theorem isIso_of_split_pushforward_single [CompactSpace P] [IsClosedImmersion i] {L : V.Modules}
    [L.IsQuasicoherent] [L.IsCoherent]
    (s : singleQuasiCoherentDegreeZero L ⟶ singleQuasiCoherentDegreeZero L)
    (t : (Rp i).obj (singleQuasiCoherentDegreeZero L) ⟶
      (Rp i).obj (singleQuasiCoherentDegreeZero L)) (h : (Rp i).map s ≫ t = 𝟙 _) : IsIso s := by
  let σ : L ⟶ L := (DerivedCategory.singleFunctor V.Modules 0).preimage s.hom
  have hσ : quasiCoherentSingleMap σ = s := by
    ext
    exact (DerivedCategory.singleFunctor V.Modules 0).map_preimage _
  let e := singleCompDerivedPushforwardHomologyIso i 0 0 0 (by simp) ≪≫
    (Scheme.Modules.pushforward i).rightDerivedZeroIsoSelf
  let F := DerivedCategory.homologyFunctor P.Modules 0
  let τ : (Scheme.Modules.pushforward i).obj L ⟶ (Scheme.Modules.pushforward i).obj L :=
    e.inv.app L ≫ F.map t.hom ≫ e.hom.app L
  have hτ : (Scheme.Modules.pushforward i).map σ ≫ τ = 𝟙 _ := by
    have h₁ : F.map ((Rp i).map s).hom ≫ F.map t.hom = 𝟙 _ := by
      rw [← Functor.map_comp]
      exact (congrArg (fun k ↦ F.map k.hom) h).trans (F.map_id _)
    have h₂ : (Scheme.Modules.pushforward i).map σ ≫ e.inv.app L =
        e.inv.app L ≫ F.map ((Rp i).map s).hom := by
      rw [← hσ]
      exact e.inv.naturality σ
    rw [reassoc_of% h₂]
    refine (Category.assoc _ _ _).trans ((congrArg (e.inv.app L ≫ ·) ?_).trans
      (e.inv_hom_id_app L))
    exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ e.hom.app L) h₁).trans
      (Category.id_comp _))
  let τ' := (Scheme.Modules.pushforward i).preimage τ
  have h₃ : σ ≫ τ' = 𝟙 _ := (Scheme.Modules.pushforward i).map_injective (by
    rw [Functor.map_comp, Functor.map_preimage, hτ]
    exact ((Scheme.Modules.pushforward i).map_id L).symm)
  have : Epi τ' := epi_of_epi_fac h₃
  have : IsIso τ' := DCAG.AlgebraicGeometry.isIso_of_epi_of_isCoherent (Iso.refl _) τ'
  have : IsIso σ := IsIso.of_isIso_fac_right h₃
  exact hσ ▸ inferInstanceAs (IsIso (quasiCoherentSingleIso (asIso σ)).hom)

/-- The statement `isIso_of_split_pushforward_single` for an invertible sheaf. -/
theorem isIso_of_split_pushforward_lineSingle [CompactSpace P] [IsLocallyNoetherian V]
    [IsClosedImmersion i] {L : V.Modules}
    (hL : SheafOfModules.IsInvertible V.sheaf.obj V.ringCatSheaf.property L)
    (s : lineSingle L hL ⟶ lineSingle L hL)
    (t : (Rp i).obj (lineSingle L hL) ⟶ (Rp i).obj (lineSingle L hL))
    (h : (Rp i).map s ≫ t = 𝟙 _) : IsIso s :=
  have := AlgebraicGeometry.isQuasicoherent_of_isInvertible L
  have : L.IsCoherent := DCAG.AlgebraicGeometry.CoherenceCriteria.isCoherent_of_isInvertible V L
  isIso_of_split_pushforward_single i s t h

/-- A morphism from a sheaf to the negative shift of a sheaf is zero. -/
theorem eq_zero_of_single_shift_neg {X : Scheme.{u}} {A B : X.Modules} [A.IsQuasicoherent]
    [B.IsQuasicoherent]
    (k : singleQuasiCoherentDegreeZero A ⟶ (singleQuasiCoherentDegreeZero B)⟦(-1 : ℤ)⟧) :
    k = 0 := by
  let e : ((singleQuasiCoherentDegreeZero B)⟦(-1 : ℤ)⟧).obj ≅
      ((DerivedCategory.singleFunctor X.Modules 0).obj B)⟦(-1 : ℤ)⟧ :=
    ((ObjectProperty.ι _).commShiftIso (-1 : ℤ)).app _
  have h₀ : (((DerivedCategory.singleFunctor X.Modules 0).obj B)⟦(-1 : ℤ)⟧).IsGE 1 :=
    DerivedCategory.TStructure.t.isGE_shift _ 0 (-1) 1 (by simp)
  ext
  rw [← cancel_mono e.hom]
  refine (DerivedCategory.TStructure.t.zero_of_isLE_of_isGE (k.hom ≫ e.hom) 0 1 (by simp)
    (inferInstanceAs (((DerivedCategory.singleFunctor X.Modules 0).obj A).IsLE 0)) h₀).trans ?_
  exact zero_comp.symm

variable [IsNoetherian P] [IsNoetherian V]

/-- A factor of an isomorphism is one if the other factors are. -/
private theorem isIso_of_isIso_comp_comp_comp {C : Type*} [Category* C] {A₁ A₂ A₃ A₄ A₅ : C}
    (a : A₁ ⟶ A₂) (x : A₂ ⟶ A₃) (b : A₃ ⟶ A₄) (c : A₄ ⟶ A₅) (_ : IsIso a) (_ : IsIso b)
    (_ : IsIso c)
    (h : IsIso ((a ≫ x ≫ b) ≫ c)) : IsIso x := by
  rwa [isIso_comp_right_iff, isIso_comp_left_iff, isIso_comp_right_iff] at h

/-- The comparison $\mathbf{L}f^*K \otimes f^!\mathcal{O} \to f^!K$ is invertible for a perfect and
proper morphism.  This is
`isIso_twistedInverseImageCompareWithPullback_of_perfect_of_isProper` ([Stacks, Tag 0A9U]). -/
theorem isIso_comparisonMap_of_perfect [IsProper i] [Perfect i]
    (K : quasiCoherentDerivedCategory P) :
    IsIso ((adjQ i).comparisonMap (adjS i) K (𝟙_ _)) := by
  have h := isIso_twistedInverseImageCompareWithPullback_of_perfect_of_isProper i K
  rw [twistedInverseImageCompareWithPullback, compareWithPullback,
    compareWithPullbackTensor_eq_comparisonMap i _ _
      (quasiCoherentDerivedPullbackTensorIso_hom_app i)] at h
  have h₁ : IsIso (((quasiCoherentDerivedTensorIsoCurriedTensor V).hom.app ((Lp i).obj K)).app
      ((twistedInverseImage i (isQuasicoherent_homology_derivedPushforward_of_qcqs i)).obj
        (derivedStructureSheaf P))) := inferInstanceAs (IsIso (𝟙 _))
  have h₂ : IsIso (((quasiCoherentDerivedTensorIsoCurriedTensor P).inv.app K).app
      (derivedStructureSheaf P)) := inferInstanceAs (IsIso (𝟙 _))
  exact isIso_of_isIso_comp_comp_comp _ _ _ _ h₁ (@Functor.map_isIso _ _ _ _ _ _ _ _ h₂)
    (Functor.map_isIso _ _) h

/-- `i^!𝒪_P` through the factorization of `i` over its image. -/
private noncomputable def properShriekImageIso [IsClosedImmersion i] :=
  have hq : i.toImage ≫ i.ker.subschemeι = i := i.toImage_imageι
  let e₄ := (twistedInverseImageCongr hq.symm
    (isQuasicoherent_homology_derivedPushforward_of_qcqs _)
    (isQuasicoherent_homology_derivedPushforward_of_qcqs _)).app (𝟙_ _)
  let e₅ := (twistedInverseImageCompIso i.toImage i.ker.subschemeι
    (isQuasicoherent_homology_derivedPushforward_of_qcqs _)
    (isQuasicoherent_homology_derivedPushforward_of_qcqs _)
    (isQuasicoherent_homology_derivedPushforward_of_qcqs _)).app (𝟙_ _)
  e₄ ≪≫ e₅

/-- The pullback along `i` of `L`, through the factorization of `i` over its image. -/
private noncomputable def pullbackImageTensorUnitIso (L : P.Modules) :
    (Scheme.Modules.pullback i.toImage).obj ((Scheme.Modules.pullback i.ker.subschemeι).obj L ⊗
      (Scheme.Modules.pullback i.ker.subschemeι).obj (𝟙_ P.Modules)) ≅
        (Scheme.Modules.pullback i).obj L :=
  (Scheme.Modules.pullback i.toImage).mapIso
    (whiskerLeftIso _ (DCAG.AlgebraicGeometry.AffineBaseChange.pullbackUnitIso _) ≪≫ ρ_ _) ≪≫
      (Scheme.Modules.pullbackComp i.toImage i.ker.subschemeι).app L ≪≫
        (Scheme.Modules.pullbackCongr i.toImage_imageι).app L

/-- The adjunction formula $i^!\mathcal{O}_P \cong i^*\mathcal{O}_P(V)[-1]$ for the inclusion of an
effective Cartier divisor. -/
theorem nonempty_properShriek_tensorUnit [IsClosedImmersion i]
    [IsEffectiveCartierDivisor i.ker] :
    Nonempty ((properShriek i).obj (𝟙_ _) ≅
      ((Lp i).obj (lineSingle (divisorSheaf i.ker) (isInvertible_divisorSheaf _)))⟦(-1 : ℤ)⟧) := by
  have := LocallyOfFiniteType.isLocallyNoetherian i.ker.subschemeι
  have : CompactSpace i.ker.subscheme := QuasiCompact.compactSpace_of_compactSpace i.ker.subschemeι
  have : IsNoetherian i.ker.subscheme := ⟨⟩
  have : DCAG.Ample.IsInvertibleModule P (𝟙_ P.Modules) := isInvertible_tensorUnit P
  let L := divisorSheaf i.ker
  have hL := isInvertible_divisorSheaf i.ker
  have hL' := DCAG.RelativeProj.isInvertible_pullback_obj i L hL
  have := AlgebraicGeometry.isQuasicoherent_of_isInvertible ((Scheme.Modules.pullback i).obj L)
  let T := (Scheme.Modules.pullback i.ker.subschemeι).obj L ⊗
    (Scheme.Modules.pullback i.ker.subschemeι).obj (𝟙_ P.Modules)
  obtain ⟨e₁⟩ := nonempty_properShriek_subschemeι_obj_iso i.ker (𝟙_ P.Modules) (a := 0)
    (K := 𝟙_ _) ((ObjectProperty.ι _).mapIso
      (eqToIso (tensorUnit_quasiCoherentDerivedCategory P)) ≪≫
        ((shiftFunctorZero _ ℤ).app _).symm)
  let e₂ : ((properShriek i.ker.subschemeι).obj (𝟙_ _)).obj ≅
      ((DerivedCategory.singleFunctor i.ker.subscheme.Modules 0).obj T)⟦(-1 : ℤ)⟧ :=
    e₁ ≪≫ (shiftFunctorZero _ ℤ).app _ ≪≫
      (((DerivedCategory.singleFunctors i.ker.subscheme.Modules).shiftIso (-1) 1 0
        (by simp)).app T).symm
  obtain ⟨e₃⟩ := nonempty_properShriek_obj_iso_of_isIso i.toImage e₂
  obtain ⟨e₇⟩ := nonempty_lineSingle_pullback i hL hL' (Iso.refl _)
  exact ⟨ObjectProperty.isoMk _ ((ObjectProperty.ι _).mapIso (properShriekImageIso i) ≪≫ e₃ ≪≫
    (shiftFunctor _ (-1 : ℤ)).mapIso ((DerivedCategory.singleFunctor V.Modules 0).mapIso
      (pullbackImageTensorUnitIso i L) ≪≫
      (ObjectProperty.ι _).mapIso e₇.symm) ≪≫
        (((ObjectProperty.ι _).commShiftIso (-1 : ℤ)).app _).symm)⟩

variable [IsClosedImmersion i] [IsEffectiveCartierDivisor i.ker]

omit [AlgebraicGeometry.IsNoetherian P] [AlgebraicGeometry.IsNoetherian V] in
/-- The inclusion of an effective Cartier divisor is perfect. -/
theorem perfect_of_isEffectiveCartierDivisor : Perfect i :=
  perfect_of_isRegularImmersion i (isRegularImmersion_of_isEffectiveCartierDivisor i ‹_›)

/-- **The triangle of the counit.**  For an effective Cartier divisor $i \colon V \to P$ and each
$K$ in $D_{qc}(P)$ the triangle $i_*i^!K \to K \to K \otimes \mathcal{O}_P(V)$ is distinguished. -/
theorem exists_distinguished_counit_properShriek {N : quasiCoherentDerivedCategory P}
    (e : N ⊗ lineSingle (divisorSheaf i.ker) (isInvertible_divisorSheaf _) ≅ 𝟙_ _) {a : N ⟶ 𝟙_ _}
    {b : (Rp i).obj ((Lp i).obj (𝟙_ _)) ⟶ N⟦(1 : ℤ)⟧}
    (hj : Triangle.mk a ((adjQ i).unit.app (𝟙_ _)) b ∈ distTriang _)
    (K : quasiCoherentDerivedCategory P) :
    ∃ (m : K ⟶ K ⊗ lineSingle (divisorSheaf i.ker) (isInvertible_divisorSheaf _))
      (h : _ ⟶ ((Rp i).obj ((properShriek i).obj K))⟦(1 : ℤ)⟧),
      Triangle.mk ((adjS i).counit.app K) m h ∈ distTriang _ := by
  have := perfect_of_isEffectiveCartierDivisor i
  have := isIso_comparisonMap_of_perfect i K
  obtain ⟨i₀⟩ := nonempty_properShriek_tensorUnit i
  have hL := DCAG.RelativeProj.isInvertible_pullback_obj i (divisorSheaf i.ker)
    (isInvertible_divisorSheaf _)
  obtain ⟨u⟩ := nonempty_lineSingle_pullback i (isInvertible_divisorSheaf i.ker) hL (Iso.refl _)
  have := AlgebraicGeometry.isQuasicoherent_of_isInvertible
    ((Scheme.Modules.pullback i).obj (divisorSheaf i.ker))
  have hV := isInvertible_tensorUnit V
  have := AlgebraicGeometry.isQuasicoherent_of_isInvertible (𝟙_ V.Modules)
  refine exists_distinguished_counit (adjQ i) (adjS i) e hj (fun k ↦ ?_) i₀ (fun s ⟨t, ht⟩ ↦ ?_) K
  · let κ := eqToIso (tensorUnit_quasiCoherentDerivedCategory V)
    let w := i₀ ≪≫ (shiftFunctor _ (-1 : ℤ)).mapIso u
    rw [← cancel_epi κ.inv, ← cancel_mono w.hom, comp_zero, zero_comp, Category.assoc]
    exact eq_zero_of_single_shift_neg _
  · have h : IsIso (u.inv ≫ s ≫ u.hom) := by
      refine isIso_of_split_pushforward_lineSingle i hL _ ((Rp i).map u.inv ≫ t ≫ (Rp i).map u.hom)
        ?_
      simp only [Functor.map_comp, Category.assoc]
      rw [← Functor.map_comp_assoc _ u.hom, u.hom_inv_id,
        CategoryTheory.Functor.map_id, Category.id_comp,
        reassoc_of% ht, ← Functor.map_comp, u.inv_hom_id, CategoryTheory.Functor.map_id]
    have h' : s = u.hom ≫ (u.inv ≫ s ≫ u.hom) ≫ u.inv := by simp
    rw [h']
    infer_instance

/-- For an effective Cartier divisor $i \colon V \to P$,
$i_*i^!K \cong i_*(i^*K \otimes i^*\mathcal{O}_P(V))[-1]$. -/
theorem nonempty_pushforward_properShriek (K : quasiCoherentDerivedCategory P) :
    Nonempty ((Rp i).obj ((properShriek i).obj K) ≅ ((Rp i).obj ((Lp i).obj K ⊗ (Lp i).obj
      (lineSingle (divisorSheaf i.ker) (isInvertible_divisorSheaf _))))⟦(-1 : ℤ)⟧) := by
  have := perfect_of_isEffectiveCartierDivisor i
  have := isIso_comparisonMap_of_perfect i K
  obtain ⟨i₀⟩ := nonempty_properShriek_tensorUnit i
  exact nonempty_push_rightAdjoint (adjQ i) (adjS i) i₀ K

end DCAG.Duality
