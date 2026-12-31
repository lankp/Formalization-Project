/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.DerivedSupport
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.Modules.DerivedFunctors
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.PseudoCoherent.ThickeningQuasicoherent
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.PushforwardTExactness
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.SupportedDirectSums
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.IdentityKernelStepThree
public import Mathlib.AlgebraicGeometry.ZariskisMainTheorem
public import Preliminaries.DerivedCategories.Modules.AcyclicCohomology
public import SchemeTheory.CohomologyOfSchemes.ProperMapping
public import SchemeTheory.Divisors.AlmostExactness
public import SchemeTheory.MorphismsOfSchemes.FiniteLocallyFree.FiniteFlat
public import SchemeTheory.PropertiesOfSchemes.InvertiblePushforwardSection

/-!
# Modules whose support is finite over the base

Let $f \colon X \to Y$ be a proper morphism to a Jacobson scheme and $F$ a quasi-coherent module of
finite type on $X$ whose support meets the fibre over every closed point of $Y$ in a finite set.
Then the closed subscheme of $X$ defined by the annihilator of $F$ is finite over $Y$. For a complex
$E$ with bounded coherent cohomology let $S$ be the closed subscheme defined by the annihilator of
$\bigoplus_i \mathcal{H}^i(E)$. Every $\mathcal{H}^i(E)$ is a direct image from $S$. If $S$ is
finite over $Y$, then $\mathcal{H}^i(Rf_*E) \cong f_*\mathcal{H}^i(E)$ for every $i$, and
$f_*\mathcal{H}^i(E) = 0$ implies $\mathcal{H}^i(E) = 0$.

## Main definitions

* `AlgebraicGeometry.Scheme.Modules.cohomologySum`: the direct sum of the cohomology sheaves in the
  degrees of an interval.

## Main results

* `AlgebraicGeometry.isFinite_of_finite_preimage_singleton_of_isClosed`: a proper morphism to a
  Jacobson scheme with finite fibres over the closed points is finite.
* `AlgebraicGeometry.Scheme.Modules.isFinite_annihilatorIdeal_subschemeι_comp`: the support is
  finite over the base.
* `AlgebraicGeometry.Scheme.Modules.exists_pushforward_annihilatorIdeal_cohomologySum_iso`: the
  cohomology sheaves are direct images from $S$.
* `AlgebraicGeometry.Scheme.Modules.isZero_homology_of_isZero_pushforward`: the direct image detects
  zero.
* `AlgebraicGeometry.Scheme.Modules.nonempty_homology_derivedPushforward_iso_pushforward_homology`:
  the cohomology sheaves of the derived direct image.

## References

* [Stacks, Tags 02UP, 05JU, 01SB]
-/

public section

open CategoryTheory CategoryTheory.Limits TopologicalSpace
open DCAG.AlgebraicGeometry.AffinePushforwardTExactness
  (isZero_of_isZero_pushforward_of_isAffineHom)

universe u

namespace AlgebraicGeometry

variable {X Y : Scheme.{u}} (f : X ⟶ Y)

/-- A proper morphism to a Jacobson scheme whose fibres over the closed points are finite sets is
finite ([Stacks, Tag 02UP]). -/
theorem isFinite_of_finite_preimage_singleton_of_isClosed [IsProper f] [JacobsonSpace Y]
    (h : ∀ y : Y, IsClosed ({y} : Set Y) → (f ⁻¹' {y}).Finite) : IsFinite f := by
  choose V hV hVfin using fun y : {y : Y // IsClosed ({y} : Set Y)} ↦
    exists_isFinite_morphismRestrict_of_finite_preimage_singleton f y.1 (h y.1 y.2)
  have := DCAG.Morphisms.isFinite_isZariskiLocalAtTarget
  refine IsZariskiLocalAtTarget.of_iSup_eq_top V ?_ hVfin
  by_contra hne
  obtain ⟨y, hy, hyc⟩ := (jacobsonSpace_iff_locallyClosed.1 ‹JacobsonSpace Y›)
    ((⨆ y, V y : Y.Opens) : Set Y)ᶜ (Set.nonempty_compl.2 fun h0 ↦ hne (Opens.ext h0))
    (⨆ y, V y : Y.Opens).isOpen.isClosed_compl.isLocallyClosed
  exact hy (Opens.mem_iSup.2 ⟨⟨y, hyc⟩, hV _⟩)

namespace Scheme.Modules

variable (F : X.Modules)

/-- If the support of a quasi-coherent module $F$ of finite type meets the fibres of the proper
morphism $f$ over the closed points in finite sets, the closed subscheme defined by the annihilator
of $F$ is finite over $Y$. -/
theorem isFinite_annihilatorIdeal_subschemeι_comp [F.IsQuasicoherent] [F.IsFiniteType]
    [IsProper f] [JacobsonSpace Y]
    (h : ∀ y : Y, IsClosed ({y} : Set Y) → (SheafOfModules.supp F ∩ f ⁻¹' {y}).Finite) :
    IsFinite ((annihilatorIdeal F).subschemeι ≫ f) := by
  refine isFinite_of_finite_preimage_singleton_of_isClosed _ fun y hy ↦ ?_
  refine Set.Finite.of_finite_image ((h y hy).subset ?_)
    (annihilatorIdeal F).subschemeι.isClosedEmbedding.injective.injOn
  rintro _ ⟨v, hv, rfl⟩
  refine ⟨?_, hv⟩
  rw [← coe_support_annihilatorIdeal F, ← (annihilatorIdeal F).range_subschemeι]
  exact ⟨v, rfl⟩

/-- If $M$ is the direct image of a quasi-coherent module from a closed subscheme finite over $Y$,
and $f_*M = 0$, then $M = 0$ ([Stacks, Tag 01SB]). -/
private theorem isZero_of_isZero_pushforward_of_pushforward_iso {J : X.IdealSheafData}
    [IsFinite (J.subschemeι ≫ f)] {M : X.Modules} {G : J.subscheme.Modules} (hG : G.IsQuasicoherent)
    (e : (pushforward J.subschemeι).obj G ≅ M) (h : IsZero ((pushforward f).obj M)) : IsZero M := by
  refine ((pushforward J.subschemeι).map_isZero ?_).of_iso e.symm
  refine isZero_of_isZero_pushforward_of_isAffineHom (J.subschemeι ≫ f) G hG (h.of_iso ?_)
  exact ((pushforwardComp J.subschemeι f).app G).symm ≪≫ (pushforward f).mapIso e

/-- A direct summand $M$ of $F$ is the direct image of a quasi-coherent module from the closed
subscheme defined by the annihilator of $F$. -/
private theorem exists_pushforward_annihilatorIdeal_iso_of_retract [F.IsQuasicoherent]
    [F.IsFiniteType] {M : X.Modules} [M.IsQuasicoherent] {ι : M ⟶ F} {π : F ⟶ M} (h : ι ≫ π = 𝟙 M) :
    ∃ G : (annihilatorIdeal F).subscheme.Modules, G.IsQuasicoherent ∧
      Nonempty ((pushforward (annihilatorIdeal F).subschemeι).obj G ≅ M) := by
  let i := (annihilatorIdeal F).subschemeι
  obtain ⟨G, -, -, ⟨e⟩⟩ := exists_isQuasicoherent_isFiniteType_pushforward_annihilatorIdeal F
  have hF := (DCAG.ClosedImmersion.pushforward_essImage_iff i F).mp ⟨G, ⟨e⟩⟩
  have := DCAG.ClosedImmersion.isIso_unit_app_of_smul_eq_zero i M fun U a ha m ↦ by
    have h₁ : π.app U (ι.app U (a • m)) = a • m := by
      rw [← ConcreteCategory.comp_apply, ← Hom.comp_app]
      exact congr(($h).app U (a • m))
    rw [← h₁, Hom.app_smul, hF U a ha, map_zero]
  exact ⟨(pullback i).obj M, inferInstance,
    ⟨(asIso ((pullbackPushforwardAdjunction i).unit.app M)).symm⟩⟩

attribute [local instance 10000] HasDerivedCategory.standard

/-- If $M$ is the direct image of a quasi-coherent module from a closed subscheme finite over $Y$,
then $Rf_*M = f_*M$. -/
private theorem nonempty_derivedPushforwardSingleIso_of_pushforward_iso {J : X.IdealSheafData}
    [IsFinite (J.subschemeι ≫ f)] {M : X.Modules} {G : J.subscheme.Modules} (hG : G.IsQuasicoherent)
    (e : (pushforward J.subschemeι).obj G ≅ M) :
    Nonempty ((derivedPushforward f).obj ((DerivedCategory.singleFunctor X.Modules 0).obj M) ≅
      (DerivedCategory.singleFunctor Y.Modules 0).obj ((pushforward f).obj M)) :=
  ⟨(derivedPushforward f).mapIso ((DerivedCategory.singleFunctor X.Modules 0).mapIso e.symm ≪≫
      (DCAG.Thickenings.derivedPushforwardSingleIso J.subschemeι.toLRSHom.toShHom
        J.subschemeι.isClosedEmbedding G).symm) ≪≫
    (DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces.derivedPushforwardCompIso
      J.subschemeι.toLRSHom.toShHom f.toLRSHom.toShHom).app _ ≪≫
    (DCAG.AlgebraicGeometry.AffinePushforwardTExactness.derivedPushforwardSingleIso
      (J.subschemeι ≫ f) 0 G hG).symm ≪≫
    (DerivedCategory.singleFunctor Y.Modules 0).mapIso
      (((pushforwardComp J.subschemeι f).app G).symm ≪≫ (pushforward f).mapIso e)⟩

section CohomologySum

variable (E : DerivedCategory X.Modules) (a b : ℤ)

/-- The direct sum $\bigoplus_{a \le i \le b} \mathcal{H}^i(E)$ of cohomology sheaves. -/
@[expose] noncomputable def cohomologySum : X.Modules :=
  ∐ fun i : ULift.{u} (Set.Icc a b) ↦ (DerivedCategory.homologyFunctor X.Modules i.down).obj E

variable {E}

/-- A finite direct sum of coherent cohomology sheaves is coherent. -/
theorem isCoherent_cohomologySum
    (hE : ∀ i, ((DerivedCategory.homologyFunctor X.Modules i).obj E).IsCoherent) :
    (cohomologySum E a b).IsCoherent :=
  DCAG.AlgebraicGeometry.ProperMapping.isCoherent_sigma_modules _ fun _ ↦ hE _

/-- The support of $\bigoplus_i \mathcal{H}^i(E)$ is contained in the support of $E$. -/
theorem supp_cohomologySum_subset : SheafOfModules.supp (cohomologySum E a b) ⊆ derivedSupp E := by
  intro x hx
  by_contra hx'
  have h (F : X.Modules) : x ∉ SheafOfModules.supp F ↔
      IsZero ((SheafOfModules.stalkAddCommGroupFunctor X.ringCatSheaf x).obj F) :=
    (SheafOfModules.mem_supp_iff_nontrivial_stalk F x).not.trans
      (not_nontrivial_iff_subsingleton.trans AddCommGrpCat.isZero_iff_subsingleton.symm)
  refine (h _).2 (DCAG.Duality.Supported.supportedModules_sigmaObj X.ringCatSheaf {x}ᶜ _
    (fun i y hy ↦ ?_) x (by simp)) hx
  obtain rfl : y = x := by simpa using hy
  exact (h _).1 fun hi ↦ hx' (supp_homologyFunctor_obj_subset_derivedSupp E _ hi)

/-- If $\mathcal{H}^i(E) = 0$ for $i \neq j$, then $\bigoplus_i \mathcal{H}^i(E)$ is
$\mathcal{H}^j(E)$. -/
theorem nonempty_cohomologySum_iso {j : ℤ} (hj : j ∈ Set.Icc a b)
    (h : ∀ i, i ≠ j → IsZero ((DerivedCategory.homologyFunctor X.Modules i).obj E)) :
    Nonempty (cohomologySum E a b ≅ (DerivedCategory.homologyFunctor X.Modules j).obj E) := by
  classical
  let H (i : ULift.{u} (Set.Icc a b)) := (DerivedCategory.homologyFunctor X.Modules i.down).obj E
  let j' : ULift.{u} (Set.Icc a b) := ⟨j, hj⟩
  let p : ∐ H ⟶ H j' := Limits.Sigma.desc fun i ↦
    if hi : i = j' then eqToHom (congrArg H hi) else 0
  have hp : Sigma.ι H j' ≫ p = 𝟙 (H j') := by simp [p]
  refine ⟨⟨p, Sigma.ι H j', Sigma.hom_ext _ _ fun i ↦ ?_, hp⟩⟩
  by_cases hi : i = j'
  · subst hi
    exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ Sigma.ι H j') hp).trans
      ((Category.id_comp _).trans (Category.comp_id _).symm))
  · exact (h i.down fun hi' ↦ hi (ULift.down_injective (Subtype.ext hi'))).eq_of_src _ _

variable [E.IsGE a] [E.IsLE b]
  (hE : ∀ i, ((DerivedCategory.homologyFunctor X.Modules i).obj E).IsCoherent)

include a b hE

/-- Every cohomology sheaf of $E$ is the direct image of a quasi-coherent module from the closed
subscheme defined by the annihilator of $\bigoplus_i \mathcal{H}^i(E)$. -/
theorem exists_pushforward_annihilatorIdeal_cohomologySum_iso (i : ℤ) :
    ∃ G : (annihilatorIdeal (cohomologySum E a b)).subscheme.Modules, G.IsQuasicoherent ∧
      Nonempty ((pushforward (annihilatorIdeal (cohomologySum E a b)).subschemeι).obj G ≅
        (DerivedCategory.homologyFunctor X.Modules i).obj E) := by
  classical
  have := isCoherent_cohomologySum a b hE
  have := SheafOfModules.isQuasicoherent_of_isCoherent (cohomologySum E a b)
  have := hE i
  have := SheafOfModules.isQuasicoherent_of_isCoherent
    ((DerivedCategory.homologyFunctor X.Modules i).obj E)
  have := (isCoherent_cohomologySum a b hE).isFiniteType
  by_cases hi : i ∈ Set.Icc a b
  · let H (i : ULift.{u} (Set.Icc a b)) := (DerivedCategory.homologyFunctor X.Modules i.down).obj E
    exact exists_pushforward_annihilatorIdeal_iso_of_retract (cohomologySum E a b)
      (Sigma.ι_π_eq_id H ⟨i, hi⟩)
  · refine exists_pushforward_annihilatorIdeal_iso_of_retract (cohomologySum E a b)
      (ι := 0) (π := 0) (IsZero.eq_of_src ?_ _ _)
    rcases lt_or_ge i a with h | h
    · exact DerivedCategory.isZero_of_isGE E a i h
    · exact DerivedCategory.isZero_of_isLE E b i (not_le.1 fun h' ↦ hi ⟨h, h'⟩)

variable [IsFinite ((annihilatorIdeal (cohomologySum E a b)).subschemeι ≫ f)]

/-- If the closed subscheme defined by the annihilator of $\bigoplus_i \mathcal{H}^i(E)$ is finite
over $Y$ and $f_*\mathcal{H}^i(E) = 0$, then $\mathcal{H}^i(E) = 0$. -/
theorem isZero_homology_of_isZero_pushforward {i : ℤ}
    (h : IsZero ((pushforward f).obj ((DerivedCategory.homologyFunctor X.Modules i).obj E))) :
    IsZero ((DerivedCategory.homologyFunctor X.Modules i).obj E) := by
  obtain ⟨G, hG, ⟨e⟩⟩ := exists_pushforward_annihilatorIdeal_cohomologySum_iso a b hE i
  exact isZero_of_isZero_pushforward_of_pushforward_iso f hG e h

/-- Let $E$ be a complex on $X$ with coherent cohomology in the degrees from $a$ to $b$, such that
the closed subscheme defined by the annihilator of $\bigoplus_i \mathcal{H}^i(E)$ is finite over
$Y$. Then $\mathcal{H}^i(Rf_*E) \cong f_*\mathcal{H}^i(E)$ for every $i$. -/
theorem nonempty_homology_derivedPushforward_iso_pushforward_homology (i : ℤ) :
    Nonempty ((DerivedCategory.homologyFunctor Y.Modules i).obj ((derivedPushforward f).obj E) ≅
      (pushforward f).obj ((DerivedCategory.homologyFunctor X.Modules i).obj E)) := by
  have e (i : ℤ) : Nonempty ((derivedPushforward f).obj
      ((DerivedCategory.singleFunctor X.Modules 0).obj
        ((DerivedCategory.homologyFunctor X.Modules i).obj E)) ≅
      (DerivedCategory.singleFunctor Y.Modules 0).obj ((pushforward f).obj
        ((DerivedCategory.homologyFunctor X.Modules i).obj E))) := by
    obtain ⟨G, hG, ⟨e⟩⟩ := exists_pushforward_annihilatorIdeal_cohomologySum_iso a b hE i
    exact nonempty_derivedPushforwardSingleIso_of_pushforward_iso f hG e
  let Φ : DerivedCategory X.Modules ⥤ DerivedCategory Y.Modules := derivedPushforward f
  let : Φ.CommShift ℤ := instCommShiftDerivedPushforward f
  have : Φ.IsTriangulated := isTriangulated_derivedPushforward f.toLRSHom.toShHom
  obtain ⟨-, -, h₃⟩ := DerivedCategory.isGE_isLE_and_nonempty_homology_iso_of_isAcyclicFor
    Φ E a b fun i ↦
      ⟨DerivedCategory.TStructure.t.isGE_of_iso (e i).some.symm 0,
        DerivedCategory.TStructure.t.isLE_of_iso (e i).some.symm 0⟩
  exact ⟨(h₃ i).some ≪≫
    (DerivedCategory.homologyFunctor Y.Modules 0).mapIso (e i).some ≪≫
      (DerivedCategory.singleFunctorCompHomologyFunctorIso Y.Modules 0).app _⟩

end CohomologySum

end Scheme.Modules

end AlgebraicGeometry
