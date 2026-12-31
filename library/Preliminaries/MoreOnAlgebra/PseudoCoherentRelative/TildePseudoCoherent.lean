/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Homology/PseudoCoherentRelative/TildePseudoCoherent.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import Mathlib.CategoryTheory.Adjunction.Additive
public import Preliminaries.Categories.Functor.NatIsoMonoEpi
public import Preliminaries.CohomologyOfSheaves.StrictlyPerfect.LocalLiftingOverASlice
public import Preliminaries.CohomologyOfSheaves.StrictlyPerfect.LocalNullHomotopy
public import Preliminaries.CohomologyOfSheaves.StrictlyPerfect.LocalRepresentation
public import Preliminaries.CohomologyOfSheaves.StrictlyPerfect.Truncation
public import Preliminaries.DerivedCategories.StrictlyPerfectApproximation
public import Preliminaries.ModulesOnSites.OverFunctorFree
public import Preliminaries.ModulesOnSites.RingedSpace.RestrictTransitive
public import Preliminaries.ModulesOnSites.Sheaf.EpiLocallySurjective
public import SchemeTheory.MoreOnMorphisms.PseudoCoherent.Relative
public import SchemeTheory.MorphismsOfSchemes.PseudoCoherentFrom
public import SchemeTheory.MorphismsOfSchemes.Support.FiniteType
public import Preliminaries.CohomologyOfSheaves.PseudoCoherence.HomologyMap
public import SchemeTheory.Schemes.Modules.TildeExactness
public import Preliminaries.CohomologyOfSheaves.PseudoCoherence.Basic
public import Preliminaries.CohomologyOfSheaves.PseudoCoherence.Representatives
public import Preliminaries.CohomologyOfSheaves.StrictlyPerfectRestriction.RestrictModules
public import Preliminaries.MoreOnAlgebra.Homology.PseudoCoherent
public import Preliminaries.MoreOnAlgebra.PseudoCoherent.Characterization
public import SchemeTheory.Schemes.PseudoCoherentRelative.TildeExact
public import SchemeTheory.Schemes.PseudoCoherentRelative.TildeFiniteFree
public import Preliminaries.Tags.StacksAttribute

/-!
# The sheaf complex of a pseudo-coherent complex of modules is pseudo-coherent

Let `M^•` be a complex of modules over a commutative ring `R`.  If `M^•` is `m`-pseudo-coherent,
then so is the complex `(M^•)^~` on `Spec R`.  This is one half of [Stacks 08E7]; the other is in
`PseudoCoherentRelative.TildeConverse`.

A bounded complex `E^•` of finite free modules approximates `M^•` in the derived category.  The
approximation is a left fraction of morphisms of complexes `E^• ⟶ G^• ⟵ M^•`.  The exact functor
`M ↦ M^~` takes it to a left fraction of complexes of sheaves whose source is strictly perfect.

## Main results

* `DCAG.AffineTilde.isPseudoCoherentComplexFrom_tildeComplex`: `(M^•)^~` is `m`-pseudo-coherent as a
  complex.
* `DCAG.AffineTilde.isPseudoCoherentFrom_tildeComplex`: `(M^•)^~` is `m`-pseudo-coherent as an
  object of the derived category.

## References

* [Stacks Project, Tag 08E7](https://stacks.math.columbia.edu/tag/08E7)
* [Stacks Project, Tag 08CC](https://stacks.math.columbia.edu/tag/08CC)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.RingedSpace
  TopologicalSpace

attribute [local instance] HasDerivedCategory.standard

universe u

namespace DCAG.AffineTilde

variable {R : CommRingCat.{u}}

/-- The complex `(M^•)^~` of `𝒪_{Spec R}`-modules.  An abbreviation, so that the lemmas on
`CategoryTheory.Functor.mapHomologicalComplex` apply to it. -/
abbrev tildeComplex (M : CochainComplex (ModuleCat.{u} R) ℤ) :
    CochainComplex (Spec R).Modules ℤ :=
  ((tilde.functor R).mapHomologicalComplex (ComplexShape.up ℤ)).obj M

/-- A bounded complex of finite free modules is zero outside a finite set of degrees. -/
theorem finite_support_of_isBoundedFiniteFree {E : CochainComplex (ModuleCat.{u} R) ℤ}
    (hE : PseudoCoherence.IsBoundedFiniteFree E) :
    {i : ℤ | ¬ IsZero (E.X i)}.Finite := by
  obtain ⟨⟨a, b, hab⟩, _⟩ :=
    (PseudoCoherence.isBoundedFiniteFree_iff_exists_window E).1 hE
  refine (Set.finite_Icc a b).subset fun i hi ↦ ⟨?_, ?_⟩ <;> by_contra h
  exacts [hi (hab i (.inl (by lia))), hi (hab i (.inr (by lia)))]

/-- If `M^•` is `m`-pseudo-coherent, then so is the complex `(M^•)^~`. -/
theorem isPseudoCoherentComplexFrom_tildeComplex (M : CochainComplex (ModuleCat.{u} R) ℤ) (m : ℤ)
    (h : PseudoCoherence.IsPseudoCoherentFrom (DerivedCategory.Q.obj M) m) :
    IsPseudoCoherentComplexFrom
      (X := (Spec R).toRingedSpace) (tildeComplex M) m := by
  have := AlgebraicGeometry.tilde.preservesFiniteLimits R
  have := preservesFiniteColimits_tildeFunctor R
  obtain ⟨E, hE, α, hα, hα₀⟩ := h
  obtain ⟨G, γ, s, hs, hfac⟩ := DerivedCategory.left_fac α
  have hSP : StrictlyPerfect.IsStrictlyPerfect (X := (Spec R).toRingedSpace) (tildeComplex E) :=
    isStrictlyPerfect_tildeComplex E (finite_support_of_isBoundedFiniteFree hE)
      fun i => ⟨(hE.finiteFree i).1, (hE.finiteFree i).2⟩
  intro x
  exact exists_local_strictlyPerfect_approximation (U := ⊤)
    (isStrictlyPerfect_restrictComplex hSP ⊤) m
    (restrictComplexMap
      (((tilde.functor R).mapHomologicalComplex (ComplexShape.up ℤ)).map γ) ⊤)
    (fun j hj => isIso_homologyMap_restrictComplexMap _ ⊤ j
      (isIso_homologyMap_mapHomologicalComplex (tilde.functor R) γ j
        (isIso_homologyMap_of_left_fac α γ s hs hfac j (hα j hj))))
    (epi_homologyMap_restrictComplexMap _ ⊤ m
      (epi_homologyMap_mapHomologicalComplex (tilde.functor R) γ m
        (epi_homologyMap_of_left_fac α γ s hs hfac m hα₀)))
    (restrictComplexMap
      (((tilde.functor R).mapHomologicalComplex (ComplexShape.up ℤ)).map s) ⊤)
    (fun j => isIso_homologyMap_restrictComplexMap _ ⊤ j
      (isIso_homologyMap_mapHomologicalComplex (tilde.functor R) s j
        (isIso_homologyMap_of_isIso_Q_map s hs j)))
    x (Opens.mem_top x)

/-- **Stacks 08E7, from modules to sheaves.**  If `M^•` is `m`-pseudo-coherent, then so is `(M^•)^~`
as an object of `D(𝒪_{Spec R})`. -/
@[stacks 08E7 "m-pseudo-coherent, the direction from modules to sheaves"]
theorem isPseudoCoherentFrom_tildeComplex (M : CochainComplex (ModuleCat.{u} R) ℤ) (m : ℤ)
    (h : PseudoCoherence.IsPseudoCoherentFrom (DerivedCategory.Q.obj M) m) :
    IsPseudoCoherentFrom
      (X := (Spec R).toRingedSpace) (DerivedCategory.Q.obj (tildeComplex M)) m :=
  IsPseudoCoherentComplexFrom.isPseudoCoherentFrom_Q
    (X := (Spec R).toRingedSpace) (isPseudoCoherentComplexFrom_tildeComplex M m h)

/-- If `(M^•)^~` is `m`-pseudo-coherent as an object of `D(𝒪_{Spec R})`, then it is so as a complex.
-/
theorem isPseudoCoherentComplexFrom_tildeComplex_of_isPseudoCoherentFrom
    (M : CochainComplex (ModuleCat.{u} R) ℤ) (m : ℤ)
    (h : IsPseudoCoherentFrom
      (X := (Spec R).toRingedSpace) (DerivedCategory.Q.obj (tildeComplex M)) m) :
    IsPseudoCoherentComplexFrom
      (X := (Spec R).toRingedSpace) (tildeComplex M) m :=
  isPseudoCoherentComplexFrom_of_iso _ m h _ (Iso.refl _)

end DCAG.AffineTilde

end
