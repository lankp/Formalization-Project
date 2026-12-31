/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/AffineVanishingUnbounded.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names, docstrings and proofs.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.DerivedTilde
public import Preliminaries.DerivedCategories.DerivedCategory.AcyclicObjects
public import Preliminaries.DerivedCategories.DerivedCategory.RightDerivedFunctorInjective.AcyclicResolutions
public import Preliminaries.DerivedCategories.DerivedCategory.RightDerivedFunctorInjective.DeltaFunctor
public import Mathlib.CategoryTheory.Functor.Derived.PointwiseRightDerived
public import Mathlib.CategoryTheory.Limits.Final
public import Mathlib.CategoryTheory.Localization.CalculusOfFractions
public import Preliminaries.DerivedCategories.DefinedAt
public import Preliminaries.DerivedCategories.DerivedCategory.RightDerivedFunctorInjective.Exactness
public import Preliminaries.DerivedCategories.DerivedCategory.RightDerivedFunctorInjective.Leray
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.DerivedTildeEquivalence
public import Preliminaries.Injectives.DerivedCategory.DerivedLimit
import Preliminaries.DerivedCategories.DerivedCategory.RightDerivedFunctorPlusResolution
import Preliminaries.Tags.EgaSgaAttribute

/-!
# Derived global sections of an unbounded complex

Let `X` be a scheme over a commutative ring `A` and `K` a complex of `𝒪_X`-modules. The morphism
`AlgebraicGeometry.globalSectionsComplexComparison` goes from the complex of global sections
`Γ(X, K)` to the derived global sections `RΓ(X, K)` in `D(A)`.

## Main results

* `DCAG.SmallDerivedCategory.isIso_rightDerivedUnit_app_quotient_iff`: the morphism `F(K) ⟶ RF(K)`
  for a right derived functor is an isomorphism if and only if `F` maps a K-injective resolution of
  `K` to an isomorphism.
* `AlgebraicGeometry.isIso_globalSectionsComplexComparison_iff`: the case of global sections.
* `AlgebraicGeometry.isIso_globalSectionsComplexComparison_of_plus_of_rightAcyclic`: the morphism is
  an isomorphism for a bounded below complex of acyclic modules.
* `AlgebraicGeometry.isIso_globalSectionsComplexComparison_tilde_iff`,
  `AlgebraicGeometry.isIso_derivedTildeGlobalSectionsAdjunction_unit_app_of_quasiIso`: the criterion
  for complexes of quasi-coherent modules on an affine scheme, and for the unit of the adjunction of
  derived global sections.

## References

* [Stacks Project, Tag 015E](https://stacks.math.columbia.edu/tag/015E)
* [Stacks Project, Tag 05T8](https://stacks.math.columbia.edu/tag/05T8)
* [Stacks Project, Tag 06Z0](https://stacks.math.columbia.edu/tag/06Z0)
* [Stacks Project, Tag 070K](https://stacks.math.columbia.edu/tag/070K)
* [Stacks Project, Tag 08D4](https://stacks.math.columbia.edu/tag/08D4)
* [Stacks Project, Tag 08U1](https://stacks.math.columbia.edu/tag/08U1)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Functor CategoryTheory.Limits
  CategoryTheory.Pretriangulated Opposite

universe w₁ w₂ u

namespace DCAG.SmallDerivedCategory

variable {A : Type*} [Category* A] [Abelian A] [HasDerivedCategory A]
  {H : Type*} [Category* H]

/-- A morphism of complexes is an isomorphism in the derived category if and only if it is a
quasi-isomorphism. -/
private theorem isIso_Qh_quotient_map_iff {K L : CochainComplex A ℤ} (s : K ⟶ L) :
    IsIso (DerivedCategory.Qh.map ((HomotopyCategory.quotient A (ComplexShape.up ℤ)).map s)) ↔
      QuasiIso s :=
  (DerivedCategory.isIso_Qh_map_iff _).trans
    ((HomotopyCategory.quotient_map_mem_quasiIso_iff _).trans
      (HomologicalComplex.mem_quasiIso_iff _))

/-- Let every complex have a K-injective resolution, and let `RF` be a right derived functor of `F`.
Let `s : K ⟶ I` be a quasi-isomorphism to a K-injective complex. Then `F(K) ⟶ RF(K)` is an
isomorphism if and only if `F(s)` is one. -/
theorem isIso_rightDerivedUnit_app_quotient_iff
    (hA : ∀ K : CochainComplex A ℤ, ∃ (I : CochainComplex A ℤ) (g : K ⟶ I),
      I.IsKInjective ∧ QuasiIso g)
    (F : HomotopyCategory A (ComplexShape.up ℤ) ⥤ H) (RF : DerivedCategory A ⥤ H)
    (α : F ⟶ DerivedCategory.Qh ⋙ RF)
    [RF.IsRightDerivedFunctor α (HomotopyCategory.quasiIso A (ComplexShape.up ℤ))]
    {K I : CochainComplex A ℤ} (s : K ⟶ I) (hI : I.IsKInjective) (hs : QuasiIso s) :
    IsIso (α.app ((HomotopyCategory.quotient A (ComplexShape.up ℤ)).obj K)) ↔
      IsIso (F.map ((HomotopyCategory.quotient A (ComplexShape.up ℤ)).map s)) := by
  have hαI : IsIso (α.app ((HomotopyCategory.quotient A (ComplexShape.up ℤ)).obj I)) :=
    (Functor.hasPointwiseRightDerivedFunctor_and_isIso_app_of_exists_quasiIso_isKInjective
      F hA).2 DerivedCategory.Qh RF α I hI
  have hQh : IsIso (DerivedCategory.Qh.map
      ((HomotopyCategory.quotient A (ComplexShape.up ℤ)).map s)) := by
    rwa [isIso_Qh_quotient_map_iff]
  have hnat := α.naturality ((HomotopyCategory.quotient A (ComplexShape.up ℤ)).map s)
  dsimp only [Functor.id_map, Functor.comp_map] at hnat
  rw [← isIso_comp_right_iff (α.app ((HomotopyCategory.quotient A (ComplexShape.up ℤ)).obj K))
      (RF.map (DerivedCategory.Qh.map
        ((HomotopyCategory.quotient A (ComplexShape.up ℤ)).map s))),
    ← hnat, isIso_comp_right_iff]

end DCAG.SmallDerivedCategory

namespace AlgebraicGeometry

variable {A : Type u} [CommRing A] {X : Scheme.{u}} (f : X ⟶ Spec (.of A))

/-! ### Exactness and limit preservation of `A`-linear global sections -/

/-- Restriction of scalars along `A ⟶ Γ(X, 𝒪_X)` is left exact. -/
theorem preservesFiniteLimits_restrictScalars_appTop :
    PreservesFiniteLimits (ModuleCat.restrictScalars.{u} (CommRingCat.Hom.hom
      ((Scheme.ΓSpecIso (CommRingCat.of A)).inv ≫ Scheme.Hom.appTop f))) := by
  infer_instance

/-- Restriction of scalars along `A ⟶ Γ(X, 𝒪_X)` preserves countable products. -/
theorem preservesLimitsOfShape_restrictScalars_appTop :
    PreservesLimitsOfShape (Discrete ℕ) (ModuleCat.restrictScalars.{u} (CommRingCat.Hom.hom
      ((Scheme.ΓSpecIso (CommRingCat.of A)).inv ≫ Scheme.Hom.appTop f))) := by
  infer_instance

variable [HasDerivedCategory.{w₁} X.Modules] [HasDerivedCategory.{w₂} (ModuleCat.{u} A)]

/-- The functor of global sections with values in `A`-modules is left exact. -/
instance globalSectionsOver_preservesFiniteLimits :
    PreservesFiniteLimits (globalSectionsOver f) :=
  @comp_preservesFiniteLimits _ _ _ _ _ _ _ _
    (SheafOfModules.Finite.evaluationPreservesFiniteLimits _ _)
    (preservesFiniteLimits_restrictScalars_appTop f)

/-- The functor of global sections with values in `A`-modules preserves countable products. -/
instance globalSectionsOver_preservesLimitsOfShape_discrete_nat :
    PreservesLimitsOfShape (Discrete ℕ) (globalSectionsOver f) :=
  @comp_preservesLimitsOfShape _ _ _ _ _ _ _ _ _ _
    (SheafOfModules.evaluationPreservesLimitsOfShape _ _ _)
    (preservesLimitsOfShape_restrictScalars_appTop f)

/-- The functor of global sections with values in `A`-modules has a right derived functor on the
bounded below derived category. -/
instance globalSectionsOver_hasPointwiseRightDerivedFunctorPlus :
    ((globalSectionsOver f).mapHomotopyCategoryPlus ⋙
        DerivedCategory.Plus.Qh).HasPointwiseRightDerivedFunctor
      (HomotopyCategory.Plus.quasiIso X.Modules) :=
  (HomotopyCategory.Plus.localizerMorphism_derives _).hasPointwiseRightDerivedFunctor

/-- Every `𝒪_X`-module embeds into one that is acyclic for global sections. -/
theorem exists_mono_rightAcyclic_globalSectionsOver (Y : X.Modules) :
    ∃ (Z : X.Modules) (_ : (globalSectionsOver f).rightAcyclic Z) (j : Y ⟶ Z), Mono j :=
  ⟨Injective.under Y, (globalSectionsOver f).rightAcyclic_of_injective _, Injective.ι Y,
    inferInstance⟩

/-- Let `0 ⟶ X₁ ⟶ X₂ ⟶ X₃ ⟶ 0` be an exact sequence of `𝒪_X`-modules. If `X₁` and `X₂` are acyclic
for global sections, then so is `X₃`, and the sequence of global sections is exact. -/
theorem rightAcyclic_X₃_and_shortExact_map_globalSectionsOver
    (S : ShortComplex X.Modules) (hS : S.ShortExact)
    (h₁ : (globalSectionsOver f).rightAcyclic S.X₁)
    (h₂ : (globalSectionsOver f).rightAcyclic S.X₂) :
    (globalSectionsOver f).rightAcyclic S.X₃ ∧
      (S.map (globalSectionsOver f)).ShortExact :=
  (Functor.rightAcyclic_and_shortExact_map_of_shortExact (globalSectionsOver f) S hS).2.1 h₁ h₂

/-! ### The comparison tested on a K-injective resolution -/

/-- Let `s : K ⟶ I` be a quasi-isomorphism to a K-injective complex. The unit of the derived global
sections is an isomorphism at `K` if and only if `Γ(X, s)` is a quasi-isomorphism. -/
theorem isIso_derivedGlobalSectionsOverUnit_app_quotient_iff
    {K I : CochainComplex X.Modules ℤ} (s : K ⟶ I) (hI : I.IsKInjective) (hs : QuasiIso s) :
    IsIso ((derivedGlobalSectionsOverUnit f).app
        ((HomotopyCategory.quotient _ (ComplexShape.up ℤ)).obj K)) ↔
      QuasiIso (((globalSectionsOver f).mapHomologicalComplex (ComplexShape.up ℤ)).map s) := by
  rw [DCAG.SmallDerivedCategory.isIso_rightDerivedUnit_app_quotient_iff
    (Scheme.Modules.exists_quasiIso_isKInjective X) _ _ _ s hI hs]
  exact DCAG.SmallDerivedCategory.isIso_Qh_quotient_map_iff _

/-- Let `s : K ⟶ I` be a quasi-isomorphism to a K-injective complex. The morphism
`Γ(X, K) ⟶ RΓ(X, K)` is an isomorphism if and only if `Γ(X, s)` is a quasi-isomorphism. -/
theorem isIso_globalSectionsComplexComparison_iff
    {K I : CochainComplex X.Modules ℤ} (s : K ⟶ I) (hI : I.IsKInjective) (hs : QuasiIso s) :
    IsIso (globalSectionsComplexComparison f K) ↔
      QuasiIso (((globalSectionsOver f).mapHomologicalComplex (ComplexShape.up ℤ)).map s) := by
  rw [← isIso_derivedGlobalSectionsOverUnit_app_quotient_iff f s hI hs]
  dsimp only [globalSectionsComplexComparison]
  rw [isIso_comp_left_iff, isIso_comp_left_iff, isIso_comp_right_iff]

/-- The morphism `Γ(X, K) ⟶ RΓ(X, K)` is an isomorphism for a K-injective complex `K`. -/
theorem isIso_globalSectionsComplexComparison_of_isKInjective
    {K : CochainComplex X.Modules ℤ} (hK : K.IsKInjective) :
    IsIso (globalSectionsComplexComparison f K) := by
  rw [isIso_globalSectionsComplexComparison_iff f (𝟙 K) hK inferInstance,
    CategoryTheory.Functor.map_id]
  infer_instance

/-! ### The bounded below case -/

/-- The morphism `Γ(X, K) ⟶ RΓ(X, K)` is an isomorphism for a bounded below complex `K` such that
its terms are acyclic for global sections. -/
@[ega "0 11.5.4" "special case"]
theorem isIso_globalSectionsComplexComparison_of_plus_of_rightAcyclic
    (K : CochainComplex X.Modules ℤ) (hK : CochainComplex.plus X.Modules K)
    (hac : ∀ n : ℤ, (globalSectionsOver f).rightAcyclic (K.X n)) :
    IsIso (globalSectionsComplexComparison f K) := by
  obtain ⟨n, hn⟩ := hK
  obtain ⟨L, s, hs, hLinj, hLn⟩ :=
    CochainComplex.Plus.modelCategoryQuillen.exists_quasiIso_injective K n
  have hLK : L.IsKInjective := CochainComplex.isKInjective_of_injective L n
  rw [isIso_globalSectionsComplexComparison_iff f s hLK hs]
  exact Functor.RightAcyclicCriterion.map_quasiIso (globalSectionsOver f)
    (globalSectionsOver f).rightAcyclic (exists_mono_rightAcyclic_globalSectionsOver f)
    (rightAcyclic_X₃_and_shortExact_map_globalSectionsOver f)
    s ⟨n, hn⟩ ⟨n, hLn⟩ hac
    (fun m ↦ have := hLinj m; (globalSectionsOver f).rightAcyclic_of_injective (L.X m))

/-! ### The affine case -/

variable (R : CommRingCat.{u}) [HasDerivedCategory.{w₁} (Spec R).Modules]
  [HasDerivedCategory.{w₂} (ModuleCat.{u} R)]

/-- For a ring `R` the morphism `Γ(Spec R, K) ⟶ RΓ(Spec R, K)` is an isomorphism for the complexes
`K` associated with all complexes of `R`-modules if and only if `Γ(Spec R, s)` is a
quasi-isomorphism for all quasi-isomorphisms `s` from such a complex to a K-injective one. -/
theorem isIso_globalSectionsComplexComparison_tilde_iff :
    (∀ M : CochainComplex (ModuleCat.{u} R) ℤ,
        IsIso (globalSectionsComplexComparison (𝟙 (Spec R))
          (((tilde.functor R).mapHomologicalComplex (ComplexShape.up ℤ)).obj M))) ↔
      ∀ (M : CochainComplex (ModuleCat.{u} R) ℤ) (I : CochainComplex (Spec R).Modules ℤ)
        (s : ((tilde.functor R).mapHomologicalComplex (ComplexShape.up ℤ)).obj M ⟶ I),
        I.IsKInjective → QuasiIso s →
          QuasiIso (((globalSectionsOver (𝟙 (Spec R))).mapHomologicalComplex
            (ComplexShape.up ℤ)).map s) := by
  refine ⟨fun h M I s hI hs ↦ (isIso_globalSectionsComplexComparison_iff (𝟙 (Spec R)) s hI hs).1
    (h M), fun h M ↦ ?_⟩
  obtain ⟨I, s, hI, hs⟩ := Scheme.Modules.exists_quasiIso_isKInjective (Spec R)
    (((tilde.functor R).mapHomologicalComplex (ComplexShape.up ℤ)).obj M)
  exact (isIso_globalSectionsComplexComparison_iff (𝟙 (Spec R)) s hI hs).2 (h M I s hI hs)

/-- Let `Γ(Spec R, s)` be a quasi-isomorphism for all quasi-isomorphisms `s` from a complex
associated with one of `R`-modules to a K-injective complex. Then the unit `M ⟶ RΓ(Spec R, M̃)` is
an isomorphism for all `M` in the derived category of `R`. -/
theorem isIso_derivedTildeGlobalSectionsAdjunction_unit_app_of_quasiIso
    (h : ∀ (M : CochainComplex (ModuleCat.{u} R) ℤ) (I : CochainComplex (Spec R).Modules ℤ)
      (s : ((tilde.functor R).mapHomologicalComplex (ComplexShape.up ℤ)).obj M ⟶ I),
      I.IsKInjective → QuasiIso s →
        QuasiIso (((globalSectionsOver (𝟙 (Spec R))).mapHomologicalComplex
          (ComplexShape.up ℤ)).map s))
    (M : DerivedCategory (ModuleCat.{u} R)) :
    IsIso ((derivedTildeGlobalSectionsAdjunction R).val.unit.app M) :=
  isIso_derivedTildeGlobalSectionsAdjunction_unit_app R
    ((isIso_globalSectionsComplexComparison_tilde_iff R).2 h) M

end AlgebraicGeometry

end
