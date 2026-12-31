/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/MoreMorphisms/CohenMacaulaySlice/StalkMap.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Preliminaries.MoreOnAlgebra.RingTheory.Koszul.Quasiregular
public import Preliminaries.CommutativeAlgebra.Sequence.Regular.Basic
public import Preliminaries.CommutativeAlgebra.Sequence.QuasiRegular.Basic.SpreadToStandardOpen
public import Preliminaries.CommutativeAlgebra.Sequence.QuasiRegular.Basic.RegularIsQuasiRegular
public import Preliminaries.CommutativeAlgebra.Flat.RegularSequenceOverBase
public import Mathlib.RingTheory.Smooth.Fiber
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Algebra.Homology.Embedding.CochainComplex
public import Mathlib.AlgebraicGeometry.Morphisms.FinitePresentation
public import Preliminaries.MoreOnAlgebra.FlatQuotient

/-!
# Stalk maps of a morphism locally of finite presentation

## Main results

* `DCAG.AlgebraicGeometry.essentiallyOfFinitePresentation_stalkMap`: if `f : X ⟶ S` is locally of
  finite presentation, then `𝒪_{S, f x} ⟶ 𝒪_{X, x}` is essentially of finite presentation.

## References

* [Stacks Project, Lemma 38.10.10 (Tag 05I8)](https://stacks.math.columbia.edu/tag/05I8)
-/

@[expose] public section

open CategoryTheory TopologicalSpace AlgebraicGeometry

namespace DCAG.AlgebraicGeometry

universe u

variable {X S : Scheme.{u}}

/-- Let `V ⊆ f⁻¹ U` be opens and `x ∈ V`. The restriction `Γ(S, U) → Γ(X, V)` followed by the germ
at `x` is the germ at `f x` followed by the stalk map of `f`. -/
private theorem germ_comp_appLE_eq_stalkMap_comp_germ (f : X ⟶ S) {x : X}
    {U : S.Opens} {V : X.Opens} (hVU : V ≤ f ⁻¹ᵁ U) (hx : x ∈ V) :
    (X.presheaf.germ V x hx).hom.comp (f.appLE U V hVU).hom =
      (f.stalkMap x).hom.comp (S.presheaf.germ U (f x) (hVU hx)).hom := by
  rw [← CommRingCat.hom_comp, ← CommRingCat.hom_comp, f.germ_stalkMap U x (hVU hx)]
  simp [Scheme.Hom.appLE]

/-- For `f : X ⟶ S` locally of finite presentation and `x : X`, the local ring `𝒪_{X, x}` is a
localization of an `𝒪_{S, f x}`-algebra of finite presentation. -/
theorem essentiallyOfFinitePresentation_stalkMap (f : X ⟶ S)
    [LocallyOfFinitePresentation f] (x : X) :
    (f.stalkMap x).hom.EssentiallyOfFinitePresentation := by
  obtain ⟨_, ⟨U, (hU : IsAffineOpen U), rfl⟩, hxU, -⟩ :=
    S.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ (f x)) isOpen_univ
  obtain ⟨_, ⟨V, (hV : IsAffineOpen V), rfl⟩, hxV, hVU⟩ :=
    X.isBasis_affineOpens.exists_subset_of_mem_open hxU (U.2.preimage f.continuous)
  let : Algebra Γ(S, U) Γ(X, V) := (f.appLE U V hVU).hom.toAlgebra
  have : Algebra.FinitePresentation Γ(S, U) Γ(X, V) := f.finitePresentation_appLE hU hV hVU
  let : Algebra Γ(S, U) (S.presheaf.stalk (f x)) := S.presheaf.algebra_section_stalk ⟨f x, hVU hxV⟩
  let : Algebra Γ(X, V) (X.presheaf.stalk x) := X.presheaf.algebra_section_stalk ⟨x, hxV⟩
  let : Algebra (S.presheaf.stalk (f x)) (X.presheaf.stalk x) := (f.stalkMap x).hom.toAlgebra
  let : Algebra Γ(S, U) (X.presheaf.stalk x) :=
    ((X.presheaf.germ V x hxV).hom.comp (f.appLE U V hVU).hom).toAlgebra
  have : IsScalarTower Γ(S, U) Γ(X, V) (X.presheaf.stalk x) := .of_algebraMap_eq' rfl
  have : IsScalarTower Γ(S, U) (S.presheaf.stalk (f x)) (X.presheaf.stalk x) :=
    .of_algebraMap_eq' (germ_comp_appLE_eq_stalkMap_comp_germ f hVU hxV)
  let p : Ideal Γ(S, U) := (hU.primeIdealOf ⟨f x, hVU hxV⟩).asIdeal
  let q : Ideal Γ(X, V) := (hV.primeIdealOf ⟨x, hxV⟩).asIdeal
  have : IsLocalization.AtPrime (S.presheaf.stalk (f x)) p := hU.isLocalization_stalk ⟨f x, hVU hxV⟩
  have : IsLocalization.AtPrime (X.presheaf.stalk x) q := hV.isLocalization_stalk ⟨x, hxV⟩
  have hcomap : q.comap (f.appLE U V hVU).hom = p :=
    congrArg PrimeSpectrum.asIdeal (IsAffineOpen.comap_primeIdealOf_appLE U hU V hV hVU hxV)
  refine Koszul.essentiallyOfFinitePresentation_localization p.primeCompl q.primeCompl ?_
  rintro _ ⟨s, hs, rfl⟩ hmem
  exact hs (hcomap ▸ Ideal.mem_comap.mpr hmem)

end DCAG.AlgebraicGeometry
