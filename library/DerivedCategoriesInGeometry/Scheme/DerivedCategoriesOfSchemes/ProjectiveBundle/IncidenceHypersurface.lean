/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.ProjectiveBundle.IncidenceDivisor
public import SchemeTheory.Divisors.DivisorsInHypersurface
public import SchemeTheory.Divisors.RegularCodimension
public import SchemeTheory.Schemes.Modules.IncidenceMorphism

/-!
# The incidence hypersurface

Let $\varphi \colon A \to B$ be a morphism of modules of rank two on an integral Cohen–Macaulay
scheme $P$ over a field, with invertible quotients $x \colon A^\vee \to L_1$ and
$v \colon B \to L_2$. Let $D_1$ and $D_2$ be the zeros of $x \varphi^\vee$ and of $v \varphi$, and
$W$ their intersection. They lie in the hypersurface $H$ of zeros of
$v \varphi x^\vee \colon L_1^\vee \to L_2$. If $D_1$ and $D_2$ have regular codimension two and $W$
has codimension three, then $D_1$ and $D_2$ are effective Cartier divisors on $H$ and
Tor-independent.

## Main results

* `DCAG.Duality.exists_incidenceHypersurface`

## References

* [JL22] Q. Jiang, N. C. Leung, *Derived categories of projectivizations and flops*, Theorem 3.1
-/

public section

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory DCAG.Divisors
open AlgebraicGeometry.Scheme.Modules
open DCAG.AlgebraicGeometry.ReflexiveModules

universe u

namespace DCAG.Duality

attribute [local instance] schemeModulesMonoidal schemeModulesSymmetric

/-- If `ι` is a monomorphism, then a cartesian square over `j₁ ≫ ι` and `j₂ ≫ ι` is one over `j₁`
and `j₂`. -/
private lemma isPullback_of_comp_mono {C : Type*} [Category* C] {W D₁ D₂ H P : C} {a₁ : W ⟶ D₁}
    {a₂ : W ⟶ D₂} {j₁ : D₁ ⟶ H} {j₂ : D₂ ⟶ H} {ι : H ⟶ P} [Mono ι]
    (sq : IsPullback a₁ a₂ (j₁ ≫ ι) (j₂ ≫ ι)) : IsPullback a₁ a₂ j₁ j₂ := by
  refine ⟨⟨(cancel_mono ι).1 (by simpa using sq.w)⟩, ⟨PullbackCone.IsLimit.mk _
    (fun s ↦ sq.lift s.fst s.snd (by simp [reassoc_of% s.condition])) (fun s ↦ sq.lift_fst _ _ _)
    (fun s ↦ sq.lift_snd _ _ _) fun s m h h' ↦ sq.hom_ext ?_ ?_⟩⟩
  · rw [h, sq.lift_fst]
  · rw [h', sq.lift_snd]

/-- The intersection of two closed subschemes is locally Noetherian if one of them is. -/
private lemma isLocallyNoetherian_of_isPullback {W D₁ D₂ P : Scheme.{u}} {a₁ : W ⟶ D₁} {a₂ : W ⟶ D₂}
    {κ₁ : D₁ ⟶ P} {κ₂ : D₂ ⟶ P} (sq : IsPullback a₁ a₂ κ₁ κ₂) [IsClosedImmersion κ₂]
    [IsLocallyNoetherian D₁] : IsLocallyNoetherian W :=
  have : IsClosedImmersion a₁ := MorphismProperty.of_isPullback sq.flip inferInstance
  LocallyOfFiniteType.isLocallyNoetherian a₁

/-- The zero locus of a morphism is a closed subscheme of that of a composition with it. -/
private lemma exists_isClosedImmersion_of_isZeroLocus {P H D : Scheme.{u}} {N E L : P.Modules}
    {s : N ⟶ E} {v : E ⟶ L} {ι : H ⟶ P} [IsClosedImmersion ι] {κ : D ⟶ P} [IsClosedImmersion κ]
    (hκ : IsZeroLocus s κ) (hι : IsZeroLocus (s ≫ v) ι) :
    ∃ j : D ⟶ H, IsClosedImmersion j ∧ j ≫ ι = κ := by
  obtain ⟨j, rfl⟩ := exists_factor_of_isZeroLocus hκ hι
  exact ⟨j, .of_comp j ι, rfl⟩

/-- The inclusion of the zero locus of the zero morphism is an isomorphism. -/
private lemma isIso_of_isZeroLocus_zero {P H : Scheme.{u}} {N L : P.Modules} {s : N ⟶ L} {ι : H ⟶ P}
    [IsClosedImmersion ι] (z : IsZeroLocus s ι) (h₀ : s = 0) : IsIso ι := by
  obtain ⟨g, hg⟩ := (z (𝟙 P)).1 (by rw [h₀, Functor.map_zero])
  exact ⟨g, (cancel_mono ι).1 (by simp [hg]), hg⟩

/-- **The incidence hypersurface** ([JL22, Theorem 3.1]), with the classes
$\mathcal{O}(H) = L_1 \otimes L_2$, $\mathcal{O}_H(D_1) \otimes L_2 = L_1 \otimes \det B$ and
$\mathcal{O}_H(D_2) \otimes L_1 = L_2 \otimes \det A^\vee$. -/
theorem exists_incidenceHypersurface {k : Type u} [Field k] {P D₁ D₂ W : Scheme.{u}}
    [IsLocallyNoetherian P] [IsIntegral P] (f : P ⟶ Spec (.of k)) [LocallyOfFiniteType f]
    (hP : IsCohenMacaulay P) {A B L₁ L₂ : P.Modules}
    (hA : SheafOfModules.IsFiniteLocallyFreeOfRank.{u, u, u} A 2)
    (hB : SheafOfModules.IsFiniteLocallyFreeOfRank.{u, u, u} B 2)
    (hA' : SheafOfModules.IsFiniteLocallyFreeOfRank.{u, u, u} (dualSheaf A) 2)
    (hL₁ : SheafOfModules.IsInvertible P.sheaf.obj P.ringCatSheaf.property L₁)
    (hL₂ : SheafOfModules.IsInvertible P.sheaf.obj P.ringCatSheaf.property L₂)
    [IsIso (toDoubleDual A)] (φ : A ⟶ B) (x : dualSheaf A ⟶ L₁) [Epi x] (v : B ⟶ L₂) [Epi v]
    {κ₁ : D₁ ⟶ P} [IsClosedImmersion κ₁] (h₁ : IsZeroLocus (dualMap φ ≫ x) κ₁)
    {κ₂ : D₂ ⟶ P} [IsClosedImmersion κ₂] (h₂ : IsZeroLocus (φ ≫ v) κ₂)
    {a₁ : W ⟶ D₁} {a₂ : W ⟶ D₂} (sq : IsPullback a₁ a₂ κ₁ κ₂) [Nonempty D₁]
    (d₁ : HasRegularCodimension κ₁ 2) (d₂ : HasRegularCodimension κ₂ 2)
    (d : topologicalKrullDim W + 3 ≤ topologicalKrullDim P) :
    ∃ (H : Scheme.{u}) (ι : H ⟶ P) (_ : IsClosedImmersion ι) (j₁ : D₁ ⟶ H) (j₂ : D₂ ⟶ H)
      (_ : IsClosedImmersion j₁) (_ : IsClosedImmersion j₂)
      (_ : IsEffectiveCartierDivisor ι.ker) (_ : IsEffectiveCartierDivisor j₁.ker)
      (_ : IsEffectiveCartierDivisor j₂.ker), j₁ ≫ ι = κ₁ ∧ j₂ ≫ ι = κ₂ ∧
      IsZeroLocus (dualQuotient x ≫ φ ≫ v) ι ∧ IsPullback a₁ a₂ j₁ j₂ ∧ TorIndependent j₂ j₁ ∧
      Nonempty (divisorSheaf ι.ker ≅ L₁ ⊗ L₂) ∧
      Nonempty (divisorSheaf j₁.ker ⊗ (Scheme.Modules.pullback ι).obj L₂ ≅
        (Scheme.Modules.pullback ι).obj L₁ ⊗
          exteriorPower ((Scheme.Modules.pullback ι).obj B) 2) ∧
      Nonempty (divisorSheaf j₂.ker ⊗ (Scheme.Modules.pullback ι).obj L₁ ≅
        (Scheme.Modules.pullback ι).obj L₂ ⊗
          exteriorPower ((Scheme.Modules.pullback ι).obj (dualSheaf A)) 2) := by
  have f₁ := DCAG.Divisors.isFiniteLocallyFree_of_isInvertible P L₁
  have f₂ := DCAG.Divisors.isFiniteLocallyFree_of_isInvertible P L₂
  have := DCAG.Chow.isInvertible_dualSheaf L₁
  obtain ⟨H, ι, hι, z⟩ := exists_isZeroLocus (dualQuotient x ≫ φ ≫ v)
  have z₁ : IsZeroLocus ((dualQuotient x ≫ φ) ≫ v) ι := by rwa [Category.assoc]
  have z₂ : IsZeroLocus (dualMap (φ ≫ v) ≫ x) ι :=
    z.congr fun g ↦ (pullback_map_dualQuotient_comp_eq_zero_iff f₂ f₁ x (φ ≫ v) g).symm
  have h₁' : IsZeroLocus (dualQuotient x ≫ φ) κ₁ :=
    h₁.congr fun g ↦ pullback_map_dualQuotient_comp_eq_zero_iff hB.isFiniteLocallyFree f₁ x φ g
  have h₂' : IsZeroLocus (dualMap (φ ≫ v)) κ₂ :=
    h₂.congr fun g ↦ pullback_map_dualMap_eq_zero_iff hA.isFiniteLocallyFree f₂ (φ ≫ v) g
  obtain ⟨j₁, _, rfl⟩ := exists_isClosedImmersion_of_isZeroLocus h₁' z₁
  obtain ⟨j₂, _, rfl⟩ := exists_isClosedImmersion_of_isZeroLocus h₂' z₂
  have : IsLocallyNoetherian H := LocallyOfFiniteType.isLocallyNoetherian ι
  have : IsLocallyNoetherian D₁ := LocallyOfFiniteType.isLocallyNoetherian j₁
  have : IsLocallyNoetherian D₂ := LocallyOfFiniteType.isLocallyNoetherian j₂
  have : IsLocallyNoetherian W := isLocallyNoetherian_of_isPullback sq
  have sq' := isPullback_of_comp_mono sq
  have l₁ := isLocallyPrincipal_ker_incidence hL₁ hB hL₂ h₁' z₁
  have hH : IsEffectiveCartierDivisor ι.ker := isEffectiveCartierDivisor_ker_of_isZeroLocus
    (hasInverseDual hL₁) _ ι z fun h₀ ↦ d₁.not_isIso hP l₁ (isIso_of_isZeroLocus_zero z h₀)
  have hH' := isLocallyPrincipal_of_isEffectiveCartierDivisor _ hH
  have c₁ := d₁.isEffectiveCartierDivisor hP hH' l₁
  have l₂ := isLocallyPrincipal_ker_incidence hL₂ hA' hL₁ h₂' z₂
  have c₂ := d₂.isEffectiveCartierDivisor hP hH' l₂
  exact ⟨H, ι, hι, j₁, j₂, inferInstance, inferInstance, hH, c₁, c₂, rfl, rfl, z, sq',
    (torIndependent_of_topologicalKrullDim f hP hH c₁ c₂ sq' d).symm,
    nonempty_divisorSheaf_iso_of_isZeroLocus (hasInverseDual hL₁) _ ι z hH,
    nonempty_divisorSheaf_incidence_iso hL₁ hB hL₂ h₁' z₁,
    nonempty_divisorSheaf_incidence_iso hL₂ hA' hL₁ h₂' z₂⟩

end DCAG.Duality
