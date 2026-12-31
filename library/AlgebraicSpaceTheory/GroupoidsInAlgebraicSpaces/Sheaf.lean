/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Groupoids/Quotient/Sheaf.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import AlgebraicSpaceTheory.GroupoidsInAlgebraicSpaces.Presheaf
public import Mathlib.Algebra.Category.Grp.AB
public import Preliminaries.SitesAndSheaves.Sheafification.LocalRepresentatives
public import SchemeTheory.TopologiesOnSchemes.Fppf.Sheafification

/-!
# The quotient sheaf of a pre-relation

The quotient sheaf `U/R` of a pre-relation `j : R ⟶ U ×_Z U` is the fppf sheafification of its
quotient presheaf.

## Main definitions

* `AlgebraicGeometry.Space.quotientSheaf`: the quotient sheaf `U/R`.
* `AlgebraicGeometry.Space.toQuotientSheaf`: the canonical map `U ⟶ U/R`.
* `AlgebraicGeometry.Space.quotientSheafDesc`: the map from `U/R` that a map from `U` induces if it
  is constant on the relation.

## Main results

* `AlgebraicGeometry.Space.isLocallySurjective_toQuotientSheaf`: `U ⟶ U/R` is locally
  surjective.
* `AlgebraicGeometry.Space.toQuotientSheaf_quotientSheafDesc` and
  `AlgebraicGeometry.Space.quotientSheafDesc_unique`: the universal property of `U/R`.

## References

* [Stacks Project](https://stacks.math.columbia.edu), Tags 044I, 044J
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

namespace AlgebraicGeometry.Space

universe u

variable {site : BigFppfSite.{u}} {S : Scheme.{u}} {hS : site.Contains S}
  {Z : (BigFppfOver site S hS)ᵒᵖ ⥤ Type u} {R U : Over Z}

/-- The quotient sheaf `U/R` of a pre-relation: the fppf sheafification of its quotient
presheaf. -/
@[stacks 044J "quotient by a pre-relation"]
noncomputable abbrev quotientSheaf (j : PreRelation R U) :
    Sheaf (BigFppfOver.topology site S hS) (Type u) :=
  (presheafToSheaf (BigFppfOver.topology site S hS) (Type u)).obj (quotientPresheaf j)

/-- The canonical map from `U` to the quotient sheaf. -/
noncomputable abbrev toQuotientSheaf (j : PreRelation R U) : U.left ⟶ (quotientSheaf j).obj :=
  coequalizer.π j.target.left j.source.left ≫
    toSheafify (BigFppfOver.topology site S hS) (quotientPresheaf j)

/-- The canonical map from `U` to the quotient sheaf is locally surjective for the fppf topology. -/
theorem isLocallySurjective_toQuotientSheaf (j : PreRelation R U) :
    Presheaf.IsLocallySurjective (BigFppfOver.topology site S hS) (toQuotientSheaf j) := by
  let π : U.left ⟶ quotientPresheaf j := coequalizer.π j.target.left j.source.left
  have : Epi π := coequalizer.π_epi
  have : Presheaf.IsLocallySurjective (BigFppfOver.topology site S hS) π :=
    Presheaf.isLocallySurjective_of_surjective _ _ fun X ↦
      (CategoryTheory.epi_iff_surjective _).1 ((NatTrans.epi_iff_epi_app _).1 inferInstance X)
  have := DCAG.Sheafification.isLocallySurjective_toSheafify_type
    (BigFppfOver.topology site S hS) (quotientPresheaf j)
  exact inferInstanceAs (Presheaf.IsLocallySurjective (BigFppfOver.topology site S hS)
    (π ≫ toSheafify _ (quotientPresheaf j)))

/-- The composites of the target and the source map with the canonical map to the quotient sheaf
agree. -/
@[stacks 044J "relation equalized by the quotient projection"]
theorem target_comp_toQuotientSheaf (j : PreRelation R U) :
    j.target.left ≫ toQuotientSheaf j = j.source.left ≫ toQuotientSheaf j :=
  congrArg (fun f ↦ f ≫ toSheafify (BigFppfOver.topology site S hS) (quotientPresheaf j))
    (coequalizer.condition j.target.left j.source.left)

/-- A map from `U` to a sheaf that is constant on the relation induces a map from the quotient
sheaf. -/
noncomputable def quotientSheafDesc (j : PreRelation R U)
    (A : Sheaf (BigFppfOver.topology site S hS) (Type u)) (k : U.left ⟶ A.obj)
    (h : j.target.left ≫ k = j.source.left ≫ k) : quotientSheaf j ⟶ A :=
  ⟨sheafifyLift (BigFppfOver.topology site S hS) (coequalizer.desc k h) A.property⟩

/-- The induced map from the quotient sheaf restricts to the given map on `U`. -/
@[stacks 044J "descent of maps from the quotient"]
theorem toQuotientSheaf_quotientSheafDesc (j : PreRelation R U)
    (A : Sheaf (BigFppfOver.topology site S hS) (Type u)) (k : U.left ⟶ A.obj)
    (h : j.target.left ≫ k = j.source.left ≫ k) :
    toQuotientSheaf j ≫ (quotientSheafDesc j A k h).hom = k := by
  change (coequalizer.π j.target.left j.source.left ≫
      toSheafify (BigFppfOver.topology site S hS) (quotientPresheaf j)) ≫
    sheafifyLift (BigFppfOver.topology site S hS) (coequalizer.desc k h) A.property = k
  unfold quotientPresheaf
  rw [Category.assoc, toSheafify_sheafifyLift, coequalizer.π_desc]

/-- A map from the quotient sheaf is determined by its restriction to `U`. -/
@[stacks 044J "uniqueness of descent"]
theorem quotientSheafDesc_unique (j : PreRelation R U)
    (A : Sheaf (BigFppfOver.topology site S hS) (Type u)) (k : U.left ⟶ A.obj)
    (h : j.target.left ≫ k = j.source.left ≫ k) (d : quotientSheaf j ⟶ A)
    (hd : toQuotientSheaf j ≫ d.hom = k) : d = quotientSheafDesc j A k h := by
  apply Sheaf.hom_ext
  apply sheafifyLift_unique
  apply (cancel_epi (coequalizer.π j.target.left j.source.left)).1
  rw [coequalizer.π_desc]
  exact hd

end AlgebraicGeometry.Space

end
