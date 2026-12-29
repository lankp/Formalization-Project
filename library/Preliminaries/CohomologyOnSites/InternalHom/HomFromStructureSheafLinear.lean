/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/Cohomology/InternalHom/HomFromStructureSheafLinear.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.CohomologyOnSites.InternalHom.DerivedSectionsTargetNaturality
public import Preliminaries.CohomologyOnSites.InternalHom.DerivedHomAdditive
public import Preliminaries.ModulesOnSites.GlobalSmulFunctoriality
public import Mathlib.Algebra.Homology.DerivedCategory.Linear

/-!
# `Hom(K, M) = Hom(𝒪, RSheafHom(K, M))`, linearly over the base

Let `(C, 𝒪)` be a ringed site and `A` a commutative ring mapping to the global sections of `𝒪`,
so that `𝒪`-modules and `D(𝒪)` are `A`-linear (`DCAG.SheafOfModules.linearOver`).  Stacks 08JA
identifies `Hom_{D(𝒪)}(K, M)` with the degree-zero global hypercohomology of the derived internal
Hom `RSheafHom(K, M)`, which is `Hom_{D(𝒪)}(𝒪, RSheafHom(K, M))`.  This file records the composite
identification `Hom(K, M) ≃ Hom(𝒪, RSheafHom(K, M))` and shows that it is `A`-linear: both
identifications are natural in `M`, and `RSheafHom(K, -)` carries multiplication by a global
section to multiplication by that section
(`AlgebraicGeometry.RingedSite.derivedSheafHom_map_globalSectionToEnd`).

## References

* [Stacks Project, Tag 08JA](https://stacks.math.columbia.edu/tag/08JA)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open DCAG.Cohomology.ModuleSections
open scoped IsMulCommutative

namespace DerivedCategory

variable {C : Type*} [Category C] [Abelian C] [HasDerivedCategory C]
  {R₁ R₂ : Type*} [Ring R₁] [Ring R₂] [Linear R₁ C] [Linear R₂ C]

/-- **Two linear structures that agree on identities of `C` agree on identities of `D(C)`.**  Both
are transported along the localization `Q`, which is linear for each, and every object of `D(C)`
is isomorphic to the class of a complex. -/
theorem smul_id_eq_smul_id_of_forall (r₁ : R₁) (r₂ : R₂) (h : ∀ B : C, r₁ • 𝟙 B = r₂ • 𝟙 B)
    (N : DerivedCategory C) : r₁ • 𝟙 N = r₂ • 𝟙 N := by
  have hB : r₁ • 𝟙 (Q.objPreimage N) = r₂ • 𝟙 (Q.objPreimage N) := by
    ext n
    simp only [HomologicalComplex.smul_f_apply, HomologicalComplex.id_f]
    exact h _
  have hQ : r₁ • 𝟙 (Q.obj (Q.objPreimage N)) = r₂ • 𝟙 (Q.obj (Q.objPreimage N)) := by
    rw [← Q.map_id, ← Functor.Linear.map_smul, ← Functor.Linear.map_smul, hB]
  simpa using (Q.objObjPreimageIso N).inv ≫= hQ =≫ (Q.objObjPreimageIso N).hom

end DerivedCategory

end
