/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.DerivedPullbackFlat
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.DerivedPushforwardAffine
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.SupportPullback.Basic
public import Preliminaries.DerivedCategories.SingleHomology
public import SchemeTheory.Schemes.Modules.SectionDescent
import SchemeTheory.CohomologyOfSchemes.FlatBaseChange.Affine
import SchemeTheory.EtaleMorphismsOfSchemes.RelativeProjSeparated

/-!
# Descent of complexes supported on a section

Let $p \colon P \to Z$ be a quasi-compact and separated morphism of schemes and $E$ a complex on
$P$ whose cohomology sheaves are quasi-coherent of finite type.  Suppose that after a flat,
surjective and quasi-compact base change $Z' \to Z$ the complex $E$ becomes
$Rs'_*\mathcal{L}'[m]$ for a section $s'$ of $p$ and an invertible sheaf $\mathcal{L}'$ on $Z'$.
Then $E \cong Rs_*\mathcal{L}[m]$ for a section $s$ of $p$ with base change $s'$ and an invertible
sheaf $\mathcal{L}$ on $Z$.

## Main results

* `AlgebraicGeometry.Scheme.Modules.exists_section_iso_derivedPushforward_of_isPullback`

## References

* [Stacks, Tags 056J, 05JU, 07T9, 02L4, 02KH, 05B2]
-/

public section

open CategoryTheory Limits

universe u

attribute [local instance 10000] HasDerivedCategory.standard

namespace AlgebraicGeometry.Scheme.Modules

variable {X Y Z Z' P P' : Scheme.{u}}

/-- For an affine morphism `s` and a quasi-coherent sheaf `L`, the complex $Rs_*(L[m])$ is
$(s_*L)[m]$. -/
noncomputable def derivedPushforwardModulesSingleShiftIso (s : X ⟶ Y) [IsAffineHom s]
    (L : X.Modules) [L.IsQuasicoherent] (m : ℤ) :
    (derivedPushforwardModules s).obj (((DerivedCategory.singleFunctor X.Modules 0).obj L)⟦m⟧) ≅
      ((DerivedCategory.singleFunctor Y.Modules 0).obj ((pushforward s).obj L))⟦m⟧ :=
  ((derivedPushforwardModules s).commShiftIso m).app _ ≪≫
    (shiftFunctor _ m).mapIso (derivedPushforwardModulesSingleIso s L).symm

/-- A sheaf of finite type whose pullback along a surjective morphism is zero is zero
([Stacks, Tag 056J]). -/
theorem isZero_of_isZero_pullback (t : Y ⟶ X) [Surjective t] (F : X.Modules) [F.IsFiniteType]
    (h : IsZero ((pullback t).obj F)) : IsZero F := by
  refine SheafOfModules.isZero_of_supp_eq_empty _ ?_
  have := SheafOfModules.supp_eq_empty_of_isZero h
  rwa [SheafOfModules.supp_pullback, Set.preimage_eq_empty_iff, t.surjective.range_eq,
    Set.disjoint_univ] at this

/-- Let `t` be flat and surjective and `E` a complex with cohomology sheaves of finite type such
that $Lt^*E$ is a sheaf `M` in degree $-m$. Then `E` is the sheaf $\mathcal{H}^{-m}(E)$ in degree
$-m$, and the pullback of this sheaf is `M`. -/
theorem nonempty_iso_single_of_derivedPullback (t : Y ⟶ X) [Flat t] [Surjective t]
    (E : DerivedCategory X.Modules)
    (hE : ∀ i, ((DerivedCategory.homologyFunctor X.Modules i).obj E).IsFiniteType)
    (M : Y.Modules) (m : ℤ)
    (e : (derivedPullbackModules t).obj E ≅
      ((DerivedCategory.singleFunctor Y.Modules 0).obj M)⟦m⟧) :
    Nonempty (E ≅ ((DerivedCategory.singleFunctor X.Modules 0).obj
      ((DerivedCategory.homologyFunctor X.Modules (-m)).obj E))⟦m⟧) ∧
    Nonempty ((pullback t).obj ((DerivedCategory.homologyFunctor X.Modules (-m)).obj E) ≅ M) := by
  let e' : (derivedPullbackModules t).obj E ≅
      (DerivedCategory.singleFunctor Y.Modules (-m)).obj M :=
    e ≪≫ ((DerivedCategory.singleFunctors Y.Modules).shiftIso m (-m) 0 (by lia)).app M
  let f (i : ℤ) : (pullback t).obj ((DerivedCategory.homologyFunctor X.Modules i).obj E) ≅
      (DerivedCategory.homologyFunctor Y.Modules i).obj
        ((DerivedCategory.singleFunctor Y.Modules (-m)).obj M) :=
    ((homologyDerivedPullbackIso t i).app E).symm ≪≫
      (DerivedCategory.homologyFunctor Y.Modules i).mapIso e'
  have hzero (i : ℤ) (hi : i ≠ -m) :
      IsZero ((DerivedCategory.homologyFunctor X.Modules i).obj E) :=
    have := hE i
    isZero_of_isZero_pullback t _
      ((DerivedCategory.isZero_homology_singleFunctor_obj_of_ne M hi.symm).of_iso (f i))
  have : E.IsGE (-m) := (DerivedCategory.isGE_iff _ _).2 fun i hi ↦ hzero i hi.ne
  have : E.IsLE (-m) := (DerivedCategory.isLE_iff _ _).2 fun i hi ↦ hzero i hi.ne'
  obtain ⟨N, ⟨v⟩⟩ := E.exists_iso_singleFunctor_obj_of_isGE_of_isLE (-m)
  let v' : (DerivedCategory.homologyFunctor X.Modules (-m)).obj E ≅ N :=
    (DerivedCategory.homologyFunctor _ (-m)).mapIso v ≪≫
      (DerivedCategory.singleFunctorCompHomologyFunctorIso _ (-m)).app N
  exact ⟨⟨v ≪≫ (DerivedCategory.singleFunctor _ (-m)).mapIso v'.symm ≪≫
      (((DerivedCategory.singleFunctors X.Modules).shiftIso m (-m) 0 (by lia)).app _).symm⟩,
    ⟨f (-m) ≪≫ (DerivedCategory.singleFunctorCompHomologyFunctorIso _ (-m)).app M⟩⟩

/-- Let `t : Z' ⟶ Z` be flat, surjective and quasi-compact, `p : P ⟶ Z` quasi-compact and
separated with base changes `p' : P' ⟶ Z'` and `t' : P' ⟶ P`, and `E` a complex on `P` with
quasi-coherent cohomology sheaves of finite type. If $L(t')^*E \cong Rs'_*\mathcal{L}'[m]$ for a
section `s'` of `p'` and an invertible sheaf $\mathcal{L}'$, then
$E \cong Rs_*\mathcal{L}[m]$ for a section `s` of `p` with base change `s'` and an invertible
sheaf $\mathcal{L}$. -/
theorem exists_section_iso_derivedPushforward_of_isPullback {t' : P' ⟶ P} {p' : P' ⟶ Z'}
    {p : P ⟶ Z} {t : Z' ⟶ Z} (h : IsPullback t' p' p t) [Flat t] [Surjective t] [QuasiCompact t]
    [QuasiCompact p] [IsSeparated p] (E : DerivedCategory P.Modules)
    (hq : ∀ i, ((DerivedCategory.homologyFunctor P.Modules i).obj E).IsQuasicoherent)
    (hE : ∀ i, ((DerivedCategory.homologyFunctor P.Modules i).obj E).IsFiniteType)
    (s' : Z' ⟶ P') (hs' : s' ≫ p' = 𝟙 Z') (L' : Z'.Modules)
    (hL' : DCAG.SheafOfModules.IsInvertible Z'.presheaf Z'.ringCatSheaf.property L') (m : ℤ)
    (e : (derivedPullbackModules t').obj E ≅ (derivedPushforwardModules s').obj
      (((DerivedCategory.singleFunctor Z'.Modules 0).obj L')⟦m⟧)) :
    ∃ (s : Z ⟶ P) (L : Z.Modules), s ≫ p = 𝟙 Z ∧ t ≫ s = s' ≫ t' ∧
      DCAG.SheafOfModules.IsInvertible Z.presheaf Z.ringCatSheaf.property L ∧
      Nonempty (E ≅ (derivedPushforwardModules s).obj
        (((DerivedCategory.singleFunctor Z.Modules 0).obj L)⟦m⟧)) := by
  have : Flat t' := MorphismProperty.of_isPullback h.flip inferInstance
  have : Surjective t' := MorphismProperty.of_isPullback h.flip inferInstance
  have : IsSeparated p' := MorphismProperty.of_isPullback h inferInstance
  have := DCAG.AlgebraicGeometry.RelativeProjSeparated.isClosedImmersion_of_section p' s' hs'
  have : DCAG.Ample.IsInvertibleModule Z' L' := hL'
  have := DCAG.AmpleGlobalGeneration.isQuasicoherent_of_isInvertibleModule L'
  obtain ⟨⟨v⟩, ⟨w⟩⟩ := nonempty_iso_single_of_derivedPullback t' E hE _ m
    (e ≪≫ derivedPushforwardModulesSingleShiftIso s' L' m)
  have := hq (-m)
  have := hE (-m)
  obtain ⟨s, hs, hst, hL, ⟨f⟩⟩ := exists_section_iso_pushforward_of_isPullback h _ s' hs' L' hL' w
  have := DCAG.AlgebraicGeometry.RelativeProjSeparated.isClosedImmersion_of_section p s hs
  have := DCAG.AlgebraicGeometry.FlatBaseChange.isQuasicoherent_pushforward_of_qcqs p
    ((DerivedCategory.homologyFunctor P.Modules (-m)).obj E)
  exact ⟨s, _, hs, hst, hL, ⟨v ≪≫ (shiftFunctor _ m).mapIso
    ((DerivedCategory.singleFunctor _ 0).mapIso f) ≪≫
      (derivedPushforwardModulesSingleShiftIso s _ m).symm⟩⟩

end AlgebraicGeometry.Scheme.Modules
