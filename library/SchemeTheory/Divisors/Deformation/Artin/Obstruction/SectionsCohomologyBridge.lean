/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Deformation/Artin/Obstruction/SectionsCohomologyBridge.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.Tags.StacksAttribute
public import Preliminaries.SheavesOfModules.ClosedImmersion.DerivedPushforwardComparison
public import Preliminaries.CohomologyOfSheaves.CohomologyAffineReduction.Basic
public import Preliminaries.DerivedCategories.HigherDirectImage.RightDerivedPlus
public import Preliminaries.HomologicalAlgebra.Preadditive.Injective.Adjunction
public import Mathlib.CategoryTheory.Adjunction.Evaluation
public import Mathlib.CategoryTheory.Limits.FunctorCategory.Shapes.Products
public import Mathlib.CategoryTheory.Presentable.OrthogonalReflection
public import Mathlib.CategoryTheory.Presentable.Presheaf
public import Mathlib.CategoryTheory.Limits.FunctorCategory.BinaryBiproducts
public import Mathlib.CategoryTheory.ObjectProperty.FiniteLimits
public import Preliminaries.CohomologyOnSites.Cech.InjectivePresheafVanishing
public import Preliminaries.Categories.Abelian.DeltaFunctor.Precomp
public import Preliminaries.CohomologyOnSites.Acyclicity.TotallyAcyclicGlobalSections
public import Preliminaries.ModulesOnSites.Sheaf.BaseRingLinear
public import Preliminaries.ModulesOnSites.Sheaf.TensorRightScalar
public import SchemeTheory.Schemes.Modules.TildeExactness
public import SchemeTheory.MorphismsOfSchemes.FlatMorphisms.BaseChange
public import Preliminaries.SitesAndSheaves.Descent.IsStack.PullbackFiberComp
public import Mathlib.CategoryTheory.Groupoid.Discrete
public import Preliminaries.Categories.TwoFibreProductOver
public import Preliminaries.Categories.FiberedCategory.OfPresheaf
public import Preliminaries.Categories.FiberedInGroupoids.Representability.Criterion
public import Preliminaries.CohomologyOnSites.Modules.GlobalSectionLinear
public import Preliminaries.Categories.FiberedInGroupoids.TwoCategory
public import Mathlib.RingTheory.LocalRing.Pullback
public import SchemeTheory.MorphismsOfSchemes.Smooth.ThickeningRestriction
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Categorical.Basic
public import SchemeTheory.TopologiesOnSchemes.Fppf
public import Preliminaries.SheavesOfModules.Flat.PullbackTensorExact
public import Preliminaries.CohomologyOfSheaves.SpectralLimitVertex.VanishingFromCechAcyclicity
public import Mathlib.Algebra.Homology.DerivedCategory.Ext.Map
public import Preliminaries.CohomologyOfSheaves.CechOfPresheavesOfModules.TermFunctorExactness

/-!
# A δ-functor followed by an exact functor

A cohomological δ-functor followed by an exact functor is a cohomological δ-functor. It is
effaceable, hence universal, if the first one is effaceable.

## Main definitions

* `CategoryTheory.DeltaFunctor.postcomp`: the δ-functor `n ↦ Fⁿ ⋙ Φ` for an exact functor `Φ`.

## Main results

* `CategoryTheory.DeltaFunctor.Effaceable.postcomp`: postcomposition with an exact functor preserves
  effaceability, hence yields a universal δ-functor ([Stacks, Tag 010T]).

## References

* [Stacks Project, Tag 010Q](https://stacks.math.columbia.edu/tag/010Q)
* [Stacks Project, Tag 010T](https://stacks.math.columbia.edu/tag/010T)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry

universe v₁ u₁ v₂ u₂ v₃ u₃ u

/-! ### Components of an isomorphism of δ-functors -/

namespace CategoryTheory.DeltaFunctor

/-! ### Postcomposing a δ-functor with an exact functor -/

section

variable {A : Type u₁} [Category.{v₁} A] [Preadditive A]
  {B : Type u₂} [Category.{v₂} B] [Abelian B]
  {C : Type u₃} [Category.{v₃} C] [Abelian C]
  (Φ : B ⥤ C) [Φ.Additive] [PreservesFiniteLimits Φ] [PreservesFiniteColimits Φ]

/-- **A cohomological δ-functor followed by an exact functor is a cohomological δ-functor.**
Its degree-`n` component is `Fⁿ ⋙ Φ` and its connecting morphism at a short exact sequence `S`
is the image `Φ(δ)` of the connecting morphism of `F` at `S`. The long exact sequence of the
result is the image under `Φ` of that of `F`, which is exact because `Φ` is. -/
def postcomp (F : DeltaFunctor A B) : DeltaFunctor A C where
  functor n := F.functor n ⋙ Φ
  additive _ := inferInstance
  δ hS n := Φ.map (F.δ hS n)
  map_g_δ hS n := by
    rw [Functor.comp_map, ← Φ.map_comp, F.map_g_δ, Φ.map_zero]
  δ_map_f hS n := by
    rw [Functor.comp_map, ← Φ.map_comp, F.δ_map_f, Φ.map_zero]
  mono_map_f hS := by
    have := F.mono_map_f hS
    exact Φ.map_mono _
  exact_map hS n := (F.exact_map hS n).map Φ
  exact_δ₁ hS n := (F.exact_δ₁ hS n).map Φ
  exact_δ₂ hS n := (F.exact_δ₂ hS n).map Φ
  δ_naturality hS hT φ n := by
    rw [Functor.comp_map, Functor.comp_map, ← Φ.map_comp, ← Φ.map_comp,
      F.δ_naturality hS hT φ n]

variable (F : DeltaFunctor A B)

/-- The component functors of the postcomposed δ-functor. -/
@[simp]
theorem postcomp_functor (n : ℕ) : (F.postcomp Φ).functor n = F.functor n ⋙ Φ := rfl

/-- The connecting morphism of the postcomposed δ-functor is the image of the original one. -/
@[simp]
theorem postcomp_δ {S : ShortComplex A} (hS : S.ShortExact) (n : ℕ) :
    (F.postcomp Φ).δ hS n = Φ.map (F.δ hS n) := rfl

end

section Effaceable

variable {A : Type u₁} [Category.{v₁} A] [Abelian A]
  {B : Type u₂} [Category.{v₂} B] [Abelian B]
  {C : Type u₃} [Category.{v₃} C] [Abelian C]
  (Φ : B ⥤ C) [Φ.Additive] [PreservesFiniteLimits Φ] [PreservesFiniteColimits Φ]
  (F : DeltaFunctor A B)

/-- An effacement for `F` is an effacement for `F` followed by `Φ`: `Φ` carries the zero map
`Fⁿ⁺¹(ι) = 0` to zero. -/
def Effacement.postcomp {X : A} {n : ℕ} (e : F.Effacement X n) :
    (F.postcomp Φ).Effacement X n where
  I := e.I
  ι := e.ι
  map_ι := by rw [postcomp_functor, Functor.comp_map, e.map_ι, Φ.map_zero]

/-- **The postcomposition of an effaceable δ-functor with an exact functor is effaceable.** -/
instance Effaceable.postcomp [F.Effaceable] : (F.postcomp Φ).Effaceable where
  nonempty X n := ⟨(Effaceable.effacement F X n).postcomp Φ F⟩

end Effaceable

end CategoryTheory.DeltaFunctor

end
