/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/ProjSheafFunctoriality/Exact.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.ModulesOnSites.Sheaf.StalkwiseExactness
public import SchemeTheory.ConstructionsOfSchemes.ProjSheafFunctoriality.Abelian
public import SchemeTheory.ConstructionsOfSchemes.ProjStalkGlobalSections.Exactness
import Preliminaries.Tags.EgaSgaAttribute

/-!
# The functor `M ↦ M̃` on `Proj` is exact

Let `𝒮` be a nonnegatively graded ring. The functor `M ↦ M̃` from `ℤ`-graded `𝒮`-modules to sheaves
of modules on `Proj 𝒮` is additive and exact [Stacks, Tag 01M7].

## Main results

* `associatedModuleSheafMap_add`: the morphism `M̃ ⟶ Ñ` is additive in the degree-preserving map.
* `instAdditiveAssociatedModuleSheafFunctor`: the functor `M ↦ M̃` is additive.
* `shortExact_map_associatedModuleSheafFunctor`: the functor `M ↦ M̃` carries short exact sequences
  of graded modules to short exact sequences of sheaves of modules.
* `preservesHomology_associatedModuleSheafFunctor`: the functor `M ↦ M̃` preserves homology.
* `preservesFiniteColimits_associatedModuleSheafFunctor`: the functor `M ↦ M̃` preserves finite
  colimits.

## References

* [Stacks Project, Tag 01M7](https://stacks.math.columbia.edu/tag/01M7)
* [Stacks Project, Tag 01AG](https://stacks.math.columbia.edu/tag/01AG)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace AlgebraicGeometry DirectSum
open DCAG.GradedLocalization
open DCAG.AlgebraicGeometry.ProjStalkGlobalSections

namespace DCAG.AlgebraicGeometry.ProjSheafFunctoriality

universe u v w t t'

open GradedModuleCat

attribute [local instance] ProjectiveSpectrum.isPrime
attribute [local instance_reducible] ProjectiveSpectrum.top
attribute [local implicit_reducible] TopCat.Sheaf sheafCompose

/-! ### Additivity -/

section Additive

variable {S : Type u} {M N : Type v} {σ : Type w} {τ : Type t} {υ : Type t'}
  [CommRing S] [AddCommGroup M] [Module S M] [AddCommGroup N] [Module S N]
  [SetLike σ S] [AddSubgroupClass σ S] (𝒮 : ℕ → σ) [GradedRing 𝒮]
  [SetLike τ M] [AddSubgroupClass τ M] (𝒨 : ℤ → τ) [DirectSum.Decomposition 𝒨]
  [SetLike.GradedSMul 𝒮 𝒨]
  [SetLike υ N] [AddSubgroupClass υ N] (𝒩 : ℤ → υ) [DirectSum.Decomposition 𝒩]
  [SetLike.GradedSMul 𝒮 𝒩]

omit [Decomposition 𝒨] [Decomposition 𝒩] in
/-- The morphism `M̃ ⟶ Ñ` is additive in the degree-preserving map. -/
theorem associatedModuleSheafMap_add (φ ψ : M →ₗ[S] N)
    (hφ : ∀ i (m : M), m ∈ 𝒨 i → φ m ∈ 𝒩 i) (hψ : ∀ i (m : M), m ∈ 𝒨 i → ψ m ∈ 𝒩 i)
    (hφψ : ∀ i (m : M), m ∈ 𝒨 i → (φ + ψ) m ∈ 𝒩 i) :
    associatedModuleSheafMap 𝒮 𝒨 𝒩 (φ + ψ) hφψ =
      associatedModuleSheafMap 𝒮 𝒨 𝒩 φ hφ + associatedModuleSheafMap 𝒮 𝒨 𝒩 ψ hψ := by
  ext U a
  apply Subtype.ext
  funext y
  change LocalizedModule.map y.1.asHomogeneousIdeal.toIdeal.primeCompl (φ + ψ) (a.1 y) =
    LocalizedModule.map y.1.asHomogeneousIdeal.toIdeal.primeCompl φ (a.1 y) +
      LocalizedModule.map y.1.asHomogeneousIdeal.toIdeal.primeCompl ψ (a.1 y)
  induction a.1 y using LocalizedModule.induction_on with
  | _ m s => simp

end Additive

section Functor

variable {S : Type u} {σ : Type w} [CommRing S] [SetLike σ S] [AddSubgroupClass σ S]
  (𝒮 : ℕ → σ) [GradedRing 𝒮]

/-- The functor `M ↦ M̃` is additive. -/
instance instAdditiveAssociatedModuleSheafFunctor :
    (associatedModuleSheafFunctor.{u, v, w} 𝒮).Additive where
  map_add {X Y f g} :=
    associatedModuleSheafMap_add 𝒮 X.grade Y.grade f.toLinearMap g.toLinearMap
      f.map_grade g.map_grade (f + g).map_grade

/-! ### Exactness -/

/-- [Stacks, Tag 01M7] The functor `M ↦ M̃` carries short exact sequences of graded modules to short
exact sequences of sheaves of modules. -/
@[stacks 01M7 "exactness"]
theorem shortExact_map_associatedModuleSheafFunctor
    (T : ShortComplex (GradedModuleCat.{u, u, w} 𝒮)) (hT : T.ShortExact) :
    (T.map (associatedModuleSheafFunctor 𝒮)).ShortExact := by
  have hinj : Function.Injective T.f.toLinearMap := (mono_iff_injective T.f).1 hT.mono_f
  have hsurj : Function.Surjective T.g.toLinearMap := (epi_iff_surjective T.g).1 hT.epi_g
  have hexact : Function.Exact T.f.toLinearMap T.g.toLinearMap := exact_of_shortExact hT
  rw [SheafOfModules.shortExact_iff_stalkFunctor_map_shortExact]
  intro x
  obtain ⟨h₁, h₂, h₃⟩ := associatedModuleSheafStalkMap_shortExact 𝒮 T.X₁.grade T.X₂.grade
    T.X₃.grade T.f.toLinearMap T.f.map_grade T.g.toLinearMap T.g.map_grade hinj hsurj hexact x
  refine ModuleCat.shortComplex_shortExact _ (fun z ↦ ?_) (fun a b hab ↦ ?_) (fun c ↦ ?_)
  · exact (h₂ z).trans (exists_congr fun a ↦ Iff.rfl)
  · exact h₁ hab
  · exact h₃ c

/-- The functor `M ↦ M̃` preserves homology. -/
@[sga "6 VI 2.3.3" "special case"]
theorem preservesHomology_associatedModuleSheafFunctor :
    (associatedModuleSheafFunctor.{u, u, w} 𝒮).PreservesHomology :=
  ((Functor.exact_tfae (associatedModuleSheafFunctor.{u, u, w} 𝒮)).out 1 3).1
    (shortExact_map_associatedModuleSheafFunctor 𝒮)

attribute [local instance] preservesHomology_associatedModuleSheafFunctor

/-- The functor `M ↦ M̃` preserves finite colimits. -/
theorem preservesFiniteColimits_associatedModuleSheafFunctor :
    PreservesFiniteColimits (associatedModuleSheafFunctor.{u, u, w} 𝒮) :=
  Functor.preservesFiniteColimits_of_preservesHomology _

end Functor

end DCAG.AlgebraicGeometry.ProjSheafFunctoriality

end
