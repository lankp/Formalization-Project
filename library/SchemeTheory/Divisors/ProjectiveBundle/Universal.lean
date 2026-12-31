/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/ProjectiveBundle/Universal.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import SchemeTheory.Divisors.InvertibleQuotient.EpiIso
public import SchemeTheory.Descent.PullbackSectionsSheaf.UnitComparison
public import SchemeTheory.Divisors.ProjectiveBundle.TautologicalBaseChange
public import SchemeTheory.LimitsOfSchemes.Invertible
public import SchemeTheory.MorphismsOfSchemes.AffineQcohPushforward.Basic
public import SchemeTheory.PropertiesOfSchemes.Ample.StructureSheaf

/-!
# Tautological data over a scheme without points

## Main definitions

* `DCAG.Modules.isoOfIsEmpty`: any two sheaves of modules over a scheme with no points are
  isomorphic.

## Main results

* `DCAG.Modules.subsingleton_sections_of_isEmpty`: sections of a sheaf of modules over a scheme with
  no points are unique.
* `DCAG.Modules.subsingleton_hom_of_isEmpty`: so are morphisms of such sheaves.
* `DCAG.RelativeProj.TautologicalDatum.isUniversal_of_isEmpty`: every tautological datum over a
  scheme with no points is universal.

## References

* [Stacks Project, Tag 01O4](https://stacks.math.columbia.edu/tag/01O4)
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry CategoryTheory.Limits

universe u

namespace DCAG.Modules

/-- **The sections of a sheaf of modules over a scheme with no points are trivial.** The only
open of such a scheme is `⊥`, over which the structure sheaf has the zero ring as its sections,
and a module over the zero ring is trivial. -/
theorem subsingleton_sections_of_isEmpty (X : Scheme.{u}) [IsEmpty X] (M : X.Modules)
    (U : X.Opens) : Subsingleton Γ(M, U) := by
  obtain rfl : U = ⊥ := le_bot_iff.mp fun x _ => isEmptyElim (α := X) x
  exact Module.subsingleton Γ(X, ⊥) _

/-- **There is at most one morphism between two sheaves of modules over a scheme with no
points**, two morphisms agreeing on the sections over every open. -/
theorem subsingleton_hom_of_isEmpty (X : Scheme.{u}) [IsEmpty X] (M N : X.Modules) :
    Subsingleton (M ⟶ N) := by
  refine ⟨fun f g => Scheme.Modules.hom_ext f g fun U => ?_⟩
  ext x
  exact (subsingleton_sections_of_isEmpty X N U).elim _ _

/-- **Any two sheaves of modules over a scheme with no points are isomorphic**, the zero
morphisms being mutually inverse because there is no other morphism to be. -/
def isoOfIsEmpty (X : Scheme.{u}) [IsEmpty X] (M N : X.Modules) : M ≅ N :=
  letI := subsingleton_hom_of_isEmpty X M M
  letI := subsingleton_hom_of_isEmpty X N N
  { hom := 0
    inv := 0
    hom_inv_id := Subsingleton.elim _ _
    inv_hom_id := Subsingleton.elim _ _ }

end DCAG.Modules

namespace DCAG.RelativeProj

open DCAG.Divisors

variable {X : Scheme.{u}} {F : X.Modules} [F.IsQuasicoherent]

/-- **Every tautological datum over a scheme with no points is universal.** The projection
`π : 𝐏(F) ⟶ X` is an isomorphism, its target having no points, so it has exactly one section;
and any two sheaves of modules on such a scheme are isomorphic by a unique morphism, so that
section classifies every invertible quotient. -/
instance TautologicalDatum.isUniversal_of_isEmpty [IsEmpty X] (D : TautologicalDatum X F) :
    D.IsUniversal where
  exists_classifies Q := by
    refine ⟨inv (projectiveBundleToBase X F), IsIso.inv_hom_id _, ?_⟩
    refine (D.classifies_iff _ _ Q).mpr ⟨DCAG.Modules.isoOfIsEmpty X _ _, ?_⟩
    exact (DCAG.Modules.subsingleton_hom_of_isEmpty X F Q.L).elim _ _
  eq_of_classifies σ σ' hσ hσ' _ _ _ :=
    (cancel_mono (projectiveBundleToBase X F)).mp (by rw [hσ, hσ'])

end DCAG.RelativeProj

end
