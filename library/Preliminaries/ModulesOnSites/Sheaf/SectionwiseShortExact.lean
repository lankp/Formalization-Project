/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/SectionwiseShortExact.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Presheaf.EpiMono
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Abelian
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Limits
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import Mathlib.CategoryTheory.Functor.ReflectsIso.Exact

/-!
# Sectionwise criteria for exactness of a short complex of sheaves of modules

A short complex of presheaves of modules is exact as soon as it is exact on sections over
every object, because the evaluation functors are jointly faithful and
`PresheafOfModules R₀` is abelian, hence balanced.  For *sheaves* of modules the same
criterion holds, even though a sectionwise exact sequence of sheaves is in general only
"locally exact": the forgetful functor to presheaves of modules is fully faithful, so it
reflects monomorphisms, epimorphisms and limits, and exactness can be read off the kernel of
the first map.

## Main results

* `PresheafOfModules.exact_of_sectionwise` and `PresheafOfModules.shortExact_of_sectionwise`:
  the criteria for presheaves of modules.
* `SheafOfModules.mono_of_sectionwise_injective` and
  `SheafOfModules.epi_of_sectionwise_surjective`: a sectionwise injective (surjective)
  morphism of sheaves of modules is a monomorphism (epimorphism).
* `SheafOfModules.exact_of_sectionwise`: a short complex of sheaves of modules whose maps
  on sections are injective and exact in the middle is exact.

## Implementation notes

Exactness in the middle needs only sectionwise injectivity of the first map and sectionwise
exactness; sectionwise surjectivity of the second map is used solely to produce `Epi`, which
is strictly weaker, whence the `_of_epi` variant.

The transport of exactness from presheaves back to sheaves goes through the kernel-fork
description of exactness: `CategoryTheory.ShortComplex.Exact.fIsKernel` upstairs,
`CategoryTheory.Limits.KernelFork.isLimitMapConeEquiv` to move the cone along the fully
faithful forgetful functor, `CategoryTheory.Limits.isLimitOfReflects`, and finally
`CategoryTheory.ShortComplex.exact_of_f_is_kernel`.  Sheafification is not involved.

The instances `HasSheafify` and `GrothendieckTopology.WEqualsLocallyBijective` on the sheaf
statements are those of Mathlib's `Abelian (SheafOfModules R)` instance: `ShortComplex.Exact`
needs homology, hence cokernels, hence sheafification.  The two `Mono`/`Epi` lemmas are stated
before them and so do not need them.
-/

@[expose] public section

universe v v' u u'

open CategoryTheory Limits Opposite

namespace PresheafOfModules

variable {C : Type u'} [Category.{v'} C] {R₀ : Cᵒᵖ ⥤ RingCat.{u}}

/-- The evaluation functors `PresheafOfModules R₀ ⥤ ModuleCat (R₀.obj X)` are jointly
faithful: a morphism of presheaves of modules is determined by its components. -/
lemma jointlyFaithful_evaluation :
    JointlyFaithful (fun (X : Cᵒᵖ) ↦ evaluation.{v} R₀ X) where
  map_injective h := by
    ext X x
    exact ConcreteCategory.congr_hom (h X) x

/-- A short complex of presheaves of modules which is exact on sections over every object is
exact. -/
lemma exact_of_sectionwise (S : ShortComplex (PresheafOfModules.{v} R₀))
    (hex : ∀ X : Cᵒᵖ, Function.Exact (S.f.app X) (S.g.app X)) :
    S.Exact :=
  (jointlyFaithful_evaluation.jointlyReflectsIsomorphisms.exact_iff S).2 fun X ↦
    ModuleCat.shortComplex_exact _ (hex X)

end PresheafOfModules

namespace SheafOfModules

variable {C : Type u'} [Category.{v'} C] {J : GrothendieckTopology C} {R : Sheaf J RingCat.{u}}

/-- A morphism of sheaves of modules which is injective on sections over every object is a
monomorphism. -/
lemma mono_of_sectionwise_injective {M N : SheafOfModules.{v} R} (φ : M ⟶ N)
    (hφ : ∀ T : Cᵒᵖ, Function.Injective (φ.val.app T)) :
    Mono φ :=
  (forget R).mono_of_mono_map (PresheafOfModules.mono_of_injective (f := φ.val) hφ)

/-- A morphism of sheaves of modules which is surjective on sections over every object is an
epimorphism. -/
lemma epi_of_sectionwise_surjective {M N : SheafOfModules.{v} R} (φ : M ⟶ N)
    (hφ : ∀ T : Cᵒᵖ, Function.Surjective (φ.val.app T)) :
    Epi φ :=
  (forget R).epi_of_epi_map (PresheafOfModules.epi_of_surjective (f := φ.val) hφ)

end SheafOfModules

end
