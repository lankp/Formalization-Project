/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Duality/RightAdjointBoundedBelow.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to what this library needs,
and revised to its conventions.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.UniformBound
public import Preliminaries.Categories.MorphismProperty.NatIsoTransport
public import Preliminaries.CohomologyOfSheaves.KFlat.SequentialColimits
public import Preliminaries.CohomologyOnSites.DerivedTensor.ResolutionByExtensionsByZero
public import Preliminaries.DerivedCategories.DerivedCategory.ExistsKInjectiveResolution
public import Preliminaries.DerivedCategories.Duality.DerivedAmplitude.UpperBounds
public import Preliminaries.DerivedCategories.Duality.QuasiCoherentPushforwardAdjoint
public import Preliminaries.ModulesOnSites.ExtensionByZeroUnitSections
public import Preliminaries.ModulesOnSites.Presheaf.FlatSliceExtension
public import Preliminaries.ModulesOnSites.Presheaf.SliceExtensionFormula
public import Preliminaries.MoreOnAlgebra.DerivedCategory.InverseSystem.Rlim
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.FlatColimits

/-!
# The right adjoint of `Rf_*` on bounded below complexes

Let `f : X ⟶ Y` be a morphism of schemes and `N` an integer such that `Rf_*` maps complexes in
degrees at most `b` to complexes in degrees at most `b + N`.  Then a right adjoint of `Rf_*` on
`D_QCoh` maps complexes in degrees at least `c` to complexes in degrees at least `c - N`.

## Main results

* `DCAG.Duality.isGE_rightAdjoint_obj`: the statement, the argument of [Stacks, Tag 0A9I].

## References

* [Stacks Project, Tag 0A9I](https://stacks.math.columbia.edu/tag/0A9I)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits CategoryTheory.ObjectProperty

universe w u

namespace DCAG.Duality

section FreeModel

variable {X Y : Scheme.{u}} (f : X ⟶ Y)
  [HasDerivedCategory.{w} X.Modules] [HasDerivedCategory.{w} Y.Modules]

/-- The truncation from above of a complex with quasi-coherent cohomology has quasi-coherent
cohomology. -/
theorem isQuasicoherent_homology_truncLE (E : DerivedCategory X.Modules)
    (hE : ∀ i : ℤ, ((DerivedCategory.homologyFunctor X.Modules i).obj E).IsQuasicoherent)
    (d i : ℤ) :
    ((DerivedCategory.homologyFunctor X.Modules i).obj
      ((DerivedCategory.TStructure.t.truncLE d).obj E)).IsQuasicoherent := by
  by_cases hi : i ≤ d
  · have := DerivedCategory.isIso_homologyMap_truncLEι_app d i hi E
    exact AlgebraicGeometry.isQuasicoherent_of_iso X _ _
      (asIso ((DerivedCategory.homologyFunctor X.Modules i).map
        ((DerivedCategory.TStructure.t.truncLEι d).app E))).symm (hE i)
  · exact AlgebraicGeometry.isQuasicoherent_of_isZero X _
      (DerivedCategory.isZero_of_isLE _ d i (by lia))

variable (hpush : ∀ (K : quasiCoherentDerivedCategory X) (i : ℤ),
    ((DerivedCategory.homologyFunctor Y.Modules i).obj
      ((derivedPushforward f).obj K.obj)).IsQuasicoherent)

/-- Let `Rf_*` map the objects of `D_QCoh(𝒪_X)` in degrees at most `b` to complexes in degrees at
most `b + N`, for all `b`.  A right adjoint `a` of `Rf_*` on `D_QCoh` maps objects in degrees at
least `c` to objects in degrees at least `c - N`.  See [Stacks, Tag 0A9I]. -/
theorem isGE_rightAdjoint_obj {a : quasiCoherentDerivedCategory Y ⥤ quasiCoherentDerivedCategory X}
    (adj : quasiCoherentDerivedPushforward f hpush ⊣ a) (N : ℤ)
    (hN : ∀ E : DerivedCategory X.Modules,
      (∀ j : ℤ, ((DerivedCategory.homologyFunctor X.Modules j).obj E).IsQuasicoherent) →
      ∀ b : ℤ, E.IsLE b → ((derivedPushforward f).obj E).IsLE (b + N))
    (K : quasiCoherentDerivedCategory Y) (c : ℤ) (hK : K.obj.IsGE c) :
    ((a.obj K).obj).IsGE (c - N) := by
  obtain ⟨d, hd⟩ : ∃ d : ℤ, c - N = d + 1 := ⟨c - N - 1, by lia⟩
  -- `T`: the truncation of `a(K)` in degrees `≤ d`, again with quasi-coherent cohomology, so
  -- again an object of `D_QCoh(𝒪_X)`.
  have hTq : ∀ i : ℤ, ((DerivedCategory.homologyFunctor X.Modules i).obj
      ((DerivedCategory.TStructure.t.truncLE d).obj (a.obj K).obj)).IsQuasicoherent :=
    fun i ↦ isQuasicoherent_homology_truncLE _ (a.obj K).property d i
  let T : quasiCoherentDerivedCategory X :=
    ⟨(DerivedCategory.TStructure.t.truncLE d).obj (a.obj K).obj, hTq⟩
  -- `Rf_*T` lives in degrees `≤ d + N = c - 1`, while `K` lives in degrees `≥ c`, so every
  -- morphism `Rf_*T ⟶ K` vanishes.
  have hRLE : (((quasiCoherentDerivedPushforward f hpush).obj T).obj).IsLE (d + N) :=
    hN T.obj hTq d inferInstance
  have hzero : ∀ g₁ g₂ : (quasiCoherentDerivedPushforward f hpush).obj T ⟶ K, g₁ = g₂ := by
    intro g₁ g₂
    refine ObjectProperty.hom_ext _ ?_
    rw [DerivedCategory.TStructure.t.zero_of_isLE_of_isGE g₁.hom (d + N) c (by lia) hRLE hK,
      DerivedCategory.TStructure.t.zero_of_isLE_of_isGE g₂.hom (d + N) c (by lia) hRLE hK]
  -- Adjunction transports that to the morphisms `T ⟶ a(K)`, so `τ_{≤ d}a(K) ⟶ a(K)` is zero.
  have hsub : ∀ g₁ g₂ : T ⟶ a.obj K, g₁ = g₂ := fun g₁ g₂ ↦
    (adj.homEquiv T K).symm.injective (hzero _ _)
  have hι : (DerivedCategory.TStructure.t.truncLTι (d + 1)).app (a.obj K).obj = 0 :=
    congrArg InducedCategory.Hom.hom
      (hsub (ObjectProperty.homMk
        ((DerivedCategory.TStructure.t.truncLEι d).app (a.obj K).obj))
        (ObjectProperty.homMk 0))
  -- Every morphism into `a(K)` from an object in degrees `≤ d` factors through that truncation.
  rw [hd]
  refine (DerivedCategory.TStructure.t.isGE_iff_orthogonal d (d + 1) rfl _).2 fun Z g hZ ↦ ?_
  have := hZ
  rw [← DerivedCategory.TStructure.t.liftTruncLT_ι g d (d + 1) rfl, hι, comp_zero]

end FreeModel

end DCAG.Duality
