/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/ProjectiveBundle/LocalSection.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to what this library needs;
names, docstrings and proofs.
-/
module

public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import Preliminaries.CohomologyOfSheaves.SectionsExact.LongExactSequence
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.StalkFreeCover
public import SchemeTheory.CohomologyOfSchemes.SectionEpiAffine.Basic
public import SchemeTheory.ConstructionsOfSchemes.ProjectiveBundle.InvertibleSituation
public import SchemeTheory.ConstructionsOfSchemes.ProjectiveBundle.TautologicalDatumExists
public import SchemeTheory.ConstructionsOfSchemes.RelativeProj.MappingInSheafGraded
public import SchemeTheory.DeRhamCohomology.DeRham.LineBundle.TrivializingAffineCover
public import SchemeTheory.Descent.FlatBaseChange
public import SchemeTheory.Divisors.ProjectiveBundle.TrivializedQuotient
public import SchemeTheory.Divisors.SymmetricDehomogenize.Basic

/-!
# The global functions on an open subscheme

Two forms of the ring of functions on an open `V` of a scheme are identified: the functions on the
inverse image of `V` under its inclusion and the global functions on `V`.

## Main definitions

* `DCAG.RelativeProj.preimageSelfTopRingHom`: the ring homomorphism `Γ(V, V.ι ⁻¹ᵁ V) → Γ(V, ⊤)`.

## Main results

* `DCAG.RelativeProj.appLE_self_top_eq_topIso_inv`

## References

* [Stacks Project, Tag 0B3V](https://stacks.math.columbia.edu/tag/0B3V)
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite TopologicalSpace

universe u

namespace DCAG.RelativeProj

variable {X : Scheme.{u}} {F L : X.Modules} [F.IsQuasicoherent] (V : X.Opens)

/-- The restriction homomorphism from the functions on `V.ι ⁻¹ᵁ V` to the global functions on `V`.
-/
public def preimageSelfTopRingHom :
    V.toScheme.ringCatSheaf.obj.obj (op (V.ι ⁻¹ᵁ V)) →+* Γ(V.toScheme, ⊤) :=
  (V.toScheme.presheaf.map
    (homOfLE (by simp : (⊤ : V.toScheme.Opens) ≤ V.ι ⁻¹ᵁ V)).op).hom

/-- Pullback of functions along the inclusion of `V`, from `V` to all of `V`, is the inverse of
`V.topIso`. -/
public theorem appLE_self_top_eq_topIso_inv :
    V.ι.appLE V ⊤ (by simp) = V.topIso.inv := by
  rw [Scheme.Opens.ι_appLE, Scheme.Opens.topIso_inv]
  exact congrArg X.presheaf.map (Subsingleton.elim _ _)

end DCAG.RelativeProj

end
