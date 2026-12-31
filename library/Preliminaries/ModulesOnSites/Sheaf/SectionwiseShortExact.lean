/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/SectionwiseShortExact.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings.
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Presheaf.EpiMono
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Abelian
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Limits
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import Mathlib.CategoryTheory.Functor.ReflectsIso.Exact

/-!
# Exactness, monomorphisms and epimorphisms on sections
-/

@[expose] public section

universe v v' u u'

open CategoryTheory Limits Opposite

namespace PresheafOfModules

variable {C : Type u'} [Category.{v'} C] {R₀ : Cᵒᵖ ⥤ RingCat.{u}}

/-- A morphism of presheaves of modules is determined by its values on sections. -/
lemma jointlyFaithful_evaluation :
    JointlyFaithful (fun (X : Cᵒᵖ) ↦ evaluation.{v} R₀ X) where
  map_injective h := by
    ext X x
    exact ConcreteCategory.congr_hom (h X) x

/-- A short complex of presheaves of modules is exact if it is exact on the sections over every
object. -/
lemma exact_of_sectionwise (S : ShortComplex (PresheafOfModules.{v} R₀))
    (hex : ∀ X : Cᵒᵖ, Function.Exact (S.f.app X) (S.g.app X)) :
    S.Exact :=
  (jointlyFaithful_evaluation.jointlyReflectsIsomorphisms.exact_iff S).2 fun X ↦
    ModuleCat.shortComplex_exact _ (hex X)

end PresheafOfModules

namespace SheafOfModules

variable {C : Type u'} [Category.{v'} C] {J : GrothendieckTopology C} {R : Sheaf J RingCat.{u}}

/-- A morphism of sheaves of modules is a monomorphism if it is injective on sections. -/
lemma mono_of_sectionwise_injective {M N : SheafOfModules.{v} R} (φ : M ⟶ N)
    (hφ : ∀ T : Cᵒᵖ, Function.Injective (φ.val.app T)) :
    Mono φ :=
  (forget R).mono_of_mono_map (PresheafOfModules.mono_of_injective (f := φ.val) hφ)

/-- A morphism of sheaves of modules is an epimorphism if it is surjective on sections. -/
lemma epi_of_sectionwise_surjective {M N : SheafOfModules.{v} R} (φ : M ⟶ N)
    (hφ : ∀ T : Cᵒᵖ, Function.Surjective (φ.val.app T)) :
    Epi φ :=
  (forget R).epi_of_epi_map (PresheafOfModules.epi_of_surjective (f := φ.val) hφ)

end SheafOfModules
