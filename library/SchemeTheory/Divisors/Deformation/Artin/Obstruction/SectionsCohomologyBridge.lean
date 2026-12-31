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
# The spellings of the cohomology of a module on a scheme agree as δ-functors

Let `X` be a scheme and `G` an `𝒪_X`-module. The cohomology `Hⁿ(X, G)` has several spellings in
this library: the right derived functors of `R`-linear global sections, for any morphism
`π : X ⟶ Spec R` (`Deformation.Artin.SectionsSheaf.cohomologyDeltaFunctor`, the spelling in which
the obstruction modules of Stacks 07YH are built); the long exact cohomology sequence of the
ringed space `X` (`DCAG.Cohomology.ModuleDelta.cohomologyDeltaFunctor`); and the cohomology of
the underlying abelian sheaf (`DCAG.Cohomology.AbelianColimit.H'deltaFunctor`), which agrees
with the others by Stacks 03FD. Once the module structures of the values are forgotten, all of
them are universal cohomological δ-functors (Stacks 010S) on the category of `𝒪_X`-modules, with
values in abelian groups and with global sections as degree-zero part. By Stacks 010U any two of
them are therefore identified by a unique isomorphism of δ-functors which is the identity on
global sections. In particular `|Hⁿ(X, -)|` does not depend on the affine base `Spec R` over
which `X` is regarded (`spellingIso`).

The same argument identifies the cohomology of `X` along an exact direct image: for a closed
immersion `i : X' ⟶ X` — or any morphism whose direct image of modules is exact —
`G ↦ |Hⁿ(X, i_* G)|` is a universal δ-functor on `𝒪_{X'}`-modules —
`i_*` need not preserve injective objects, but it carries them to modules acyclic for global
sections (Stacks 01EX, part (2)), which is all that universality needs — and the canonical
comparison `|Hⁿ(X, i_* G)| ≅ |Hⁿ(X', G)|` is the unique isomorphism of δ-functors that is the
identity `Γ(X, i_* G) = Γ(X', G)` in degree zero (`thickeningIso`).

Forgetting module structures uses one general construction: a cohomological δ-functor followed
by an exact functor is a cohomological δ-functor (`CategoryTheory.DeltaFunctor.postcomp`).

## Main definitions

* `CategoryTheory.DeltaFunctor.postcomp`: the δ-functor `n ↦ Fⁿ ⋙ Φ` for an exact functor `Φ`,
  with `postcompHom` and `postcompIso` on morphisms and isomorphisms.

## Main results

* `CategoryTheory.DeltaFunctor.Effaceable.postcomp`: postcomposition with an exact functor
  preserves effaceability, hence (Stacks 010T) yields a universal δ-functor.

## Implementation notes

The comparisons are made with values in abelian groups because that is the only common target:
the `R`-linear and the `R'`-linear cohomologies of `X` land in different module categories, and
the cohomology of the underlying abelian sheaf carries no module structure at all.

Each comparison is pinned in degree zero only, as Stacks 010U pins it; no formula is claimed for
its positive-degree components.

`AlgebraicGeometry.Scheme.Modules` is a semireducible definition with its own `Category`
instance, so instances stated for functors between categories `Scheme.Modules _` are not found
for the same functors between the categories `SheafOfModules _.ringCatSheaf` in which the
cohomology δ-functors are stated. `modulesPushforward` is `Scheme.Modules.pushforward` with source
and target spelled `SheafOfModules`, and carries its additivity and exactness instances, so that
`ShortComplex.map` and `CategoryTheory.DeltaFunctor.precomp` elaborate along it. The identity
`Γ(X, i_* G) = Γ(X', G)` holds by unfolding the direct image; it is crossed once, in
`pushforwardSecFIso`, so that every other statement is well typed without unfolding.

For the same reason `abelianZeroIso` is written with source the degree-zero part of
`DCAG.Cohomology.AbelianColimit.H'deltaFunctor` on the nose, through the corepresentation of
global sections, rather than as `DCAG.Cohomology.ModuleSpacePullback.H'functorZeroIso`
whiskered: the two agree by `rfl` (`abelianZeroIso_hom_app_apply`), but the kernel checks that
agreement at the level of functors only by unfolding `Ext`, which takes about twenty
seconds per declaration that relies on it.

## References

* [Stacks Project, Tag 010Q](https://stacks.math.columbia.edu/tag/010Q)
* [Stacks Project, Tag 010S](https://stacks.math.columbia.edu/tag/010S)
* [Stacks Project, Tag 010T](https://stacks.math.columbia.edu/tag/010T)
* [Stacks Project, Tag 010U](https://stacks.math.columbia.edu/tag/010U)
* [Stacks Project, Tag 01EX](https://stacks.math.columbia.edu/tag/01EX)
* [Stacks Project, Tag 03FD](https://stacks.math.columbia.edu/tag/03FD)
* [Stacks Project, Tag 07YH](https://stacks.math.columbia.edu/tag/07YH)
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
