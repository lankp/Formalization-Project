/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/CohomologyFinitenessCoproduct/RingBase.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.CommutativeAlgebra.Ideal.Annihilator.FlatBaseChange
public import Preliminaries.MoreOnAlgebra.DerivedCategory.LocallySmall
public import SchemeTheory.CohomologyOfSchemes.CoherenceCriteria.Basic
public import SchemeTheory.CohomologyOfSchemes.CohomologyFinitenessNoetherian.Basic
public import SchemeTheory.Descent.Finiteness.PushforwardFinite
public import SchemeTheory.Divisors.MorphismWeaklyAssociated.Pushforward
public import SchemeTheory.LimitsOfSchemes.DerivedFunctorAdditive
public import SchemeTheory.PropertiesOfSchemes.AmpleTransport.Basic
public import SchemeTheory.PropertiesOfSchemes.PrincipalOpens.Sections

/-!
# Finiteness of cohomology from a generating family

Let `X` be proper over the spectrum of a Noetherian ring `A` and `𝒯` a family of coherent modules
with cohomology finite over `A` such that every coherent module is a quotient of a finite coproduct
of members of `𝒯`.  Then the cohomology of every coherent module is finite over `A`.

## Main results

* `AlgebraicGeometry.forall_moduleFinite_cohomology_ringBase_of_epi_coproduct`: this statement.
* `AlgebraicGeometry.moduleFinite_cohomology_ringBase_coproduct`: the cohomology of a finite
  coproduct of modules with finite cohomology is finite.

## References

* [Stacks Project, Tag 02O6](https://stacks.math.columbia.edu/tag/02O6)
-/

-- The locally small models of the derived categories, which are not global instances.
attribute [local instance] ModuleCat.hasDerivedCategory
attribute [local instance] AlgebraicGeometry.Scheme.Modules.hasDerivedCategory

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open AlgebraicGeometry
open DCAG.Cohomology.AffineBase

universe v u

namespace AlgebraicGeometry

attribute [local instance] HasDerivedCategory.standard
attribute [local instance] Abelian.hasFiniteBiproducts

variable (A : Type u) [CommRing A] {X : Scheme.{u}} (f : X ⟶ Spec (.of A))
  {ι : Type v} (T : ι → X.Modules)

/-- Let `E` be a finite family of modules whose `n`-th cohomology is a finite module over `A`.  The
`n`-th cohomology of the coproduct `∐ E` is a finite module over `A`. -/
theorem moduleFinite_cohomology_ringBase_coproduct {J : Type} [Finite J] (E : J → X.Modules) (n : ℕ)
    (h : ∀ j, Module.Finite A
      ((ModuleCat.restrictScalars ((Scheme.ΓSpecIso (.of A)).inv ≫ f.appTop).hom).obj
        (((moduleGlobalSections X).rightDerived n).obj (E j)))) :
    Module.Finite A
      ((ModuleCat.restrictScalars ((Scheme.ΓSpecIso (.of A)).inv ≫ f.appTop).hom).obj
        (((moduleGlobalSections X).rightDerived n).obj (∐ E))) :=
  let G := (moduleGlobalSections X).rightDerived n
  let Φ := ModuleCat.restrictScalars ((Scheme.ΓSpecIso (.of A)).inv ≫ f.appTop).hom
  let e : Φ.obj (G.obj (∐ E)) ≅ ModuleCat.of A (∀ j, Φ.obj (G.obj (E j))) :=
    Φ.mapIso (G.mapIso (biproduct.isoCoproduct E).symm ≪≫ G.mapBiproduct E) ≪≫
      Φ.mapBiproduct (G.obj ∘ E) ≪≫ ModuleCat.biproductIsoPi _
  have := h
  Module.Finite.equiv (M := ∀ j, Φ.obj (G.obj (E j))) e.toLinearEquiv.symm

/-- **Stacks 02O6.** Let `X` be proper over the spectrum of a Noetherian ring `A`, and let `𝒯` be a
family of coherent modules whose cohomology is finite over `A` in every degree.  If every coherent
module on `X` is a quotient of a finite coproduct of members of `𝒯`, then the cohomology of every
coherent module is finite over `A` in every degree. -/
theorem forall_moduleFinite_cohomology_ringBase_of_epi_coproduct [IsNoetherianRing A]
    [IsProper f]
    (hTcoh : ∀ a : ι, SheafOfModules.IsCoherent (T a))
    (hTfin : ∀ (a : ι) (n : ℕ), Module.Finite A
      ((ModuleCat.restrictScalars ((Scheme.ΓSpecIso (.of A)).inv ≫ f.appTop).hom).obj
        (((moduleGlobalSections X).rightDerived n).obj (T a))))
    (hgen : ∀ G : X.Modules, SheafOfModules.IsCoherent G →
      ∃ (r : ℕ) (d : Fin r → ι), ∃ φ : (∐ fun j => T (d j)) ⟶ G, Epi φ) :
    ∀ G : X.Modules, SheafOfModules.IsCoherent G → ∀ n : ℕ, Module.Finite A
      ((ModuleCat.restrictScalars ((Scheme.ΓSpecIso (.of A)).inv ≫ f.appTop).hom).obj
        (((moduleGlobalSections X).rightDerived n).obj G)) :=
  forall_moduleFinite_cohomology_ringBase_of_exists_epi A f fun G hG =>
    have ⟨r, d, φ, hφ⟩ := hgen G hG
    ⟨∐ fun j : Fin r => T (d j),
      DCAG.SheafOfModules.isCoherent_sigma _ fun j => hTcoh (d j),
      fun n => moduleFinite_cohomology_ringBase_coproduct A f _ n fun j => hTfin (d j) n, φ, hφ⟩

end AlgebraicGeometry

end
