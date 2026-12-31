/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/MoreMorphisms/GenericFibre/ResidueFieldSquare.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import SchemeTheory.MoreOnMorphisms.GenericFibre.CommonOpen
public import SchemeTheory.MoreOnMorphisms.GenericFibre.GenericResidueFieldOfSpec

/-!
# Residue field squares over an affine base

Two homomorphisms from the residue field of `Spec R` at a point agree if they agree on `R`. So the
compatibility of an isomorphism of the generic residue fields of two integral schemes over `Spec R`
can be checked on global sections.

## Main results

* `AlgebraicGeometry.residueFieldMap_comp_eq_of_appTop`
* `AlgebraicGeometry.exists_nonempty_open_iso_of_residueFieldIso_of_appTop`: integral schemes of
  finite type over `Spec R` with isomorphic generic residue fields share a nonempty open.

## References

* [Stacks Project, Lemma 37.27.5 (Tag 0559)](https://stacks.math.columbia.edu/tag/0559)
* [Stacks Project, Lemma 29.51.7 (Tag 0552)](https://stacks.math.columbia.edu/tag/0552)
-/

@[expose] public section

open CategoryTheory

universe u

namespace AlgebraicGeometry

/-- Let `sX : X ⟶ Spec R` and `sY : Y ⟶ Spec R`, let `x` and `y` be points with the same image in
`Spec R` and let `g` be a morphism of the residue fields at `x` and `y`. If the two composites out
of the global sections of `Spec R` agree, then `g` commutes with the residue field maps of `sX` and
`sY`. -/
theorem residueFieldMap_comp_eq_of_appTop {R : CommRingCat.{u}} {X Y : Scheme.{u}}
    (sX : X ⟶ Spec R) (sY : Y ⟶ Spec R) {x : X} {y : Y} (h : sX x = sY y)
    (g : X.residueField x ⟶ Y.residueField y)
    (hglobal : sX.appTop ≫ X.Γevaluation x ≫ g = sY.appTop ≫ Y.Γevaluation y) :
    h ▸ (sX.residueFieldMap x ≫ g) = sY.residueFieldMap y := by
  rw [cast_residueField_hom h]
  refine Spec.map_injective ((cancel_mono ((Spec R).fromSpecResidueField (sY y))).1 ?_)
  change Spec.map (((Spec R).residueFieldCongr h.symm).hom ≫ sX.residueFieldMap x ≫ g) ≫ _ = _
  rw [Scheme.Hom.SpecMap_residueFieldMap_fromSpecResidueField,
    ← specMap_ΓSpecIso_inv_appTop_Γevaluation, ← hglobal]
  simp only [Spec.map_comp, Category.assoc, Scheme.residueFieldCongr_fromSpecResidueField,
    Scheme.Hom.SpecMap_residueFieldMap_fromSpecResidueField]
  rw [← specMap_ΓSpecIso_inv_appTop_Γevaluation, Spec.map_comp, Spec.map_comp, Category.assoc]

/-- Over an affine base, with the compatibility of the residue field isomorphism checked on global
sections: two integral schemes locally of finite type over the spectrum of a domain, whose generic
points both lie over the generic point of the base and whose residue fields there are isomorphic
compatibly with the global sections, have isomorphic nonempty open subschemes over the base. -/
theorem exists_nonempty_open_iso_of_residueFieldIso_of_appTop {R : CommRingCat.{u}} [IsDomain R]
    {X Y : Scheme.{u}} (sX : X ⟶ Spec R) (sY : Y ⟶ Spec R) [IsIntegral X] [IsIntegral Y]
    [LocallyOfFiniteType sX] [LocallyOfFiniteType sY]
    (hX : sX (genericPoint X) = genericPoint (Spec R))
    (hY : sY (genericPoint Y) = genericPoint (Spec R))
    (e : X.residueField (genericPoint X) ≅ Y.residueField (genericPoint Y))
    (hglobal : sX.appTop ≫ X.Γevaluation (genericPoint X) ≫ e.hom =
      sY.appTop ≫ Y.Γevaluation (genericPoint Y)) :
    ∃ (U : X.Opens) (V : Y.Opens), (U : Set X).Nonempty ∧ (V : Set Y).Nonempty ∧
      ∃ e' : U.toScheme ≅ V.toScheme, e'.hom ≫ V.ι ≫ sY = U.ι ≫ sX :=
  exists_nonempty_open_iso_of_residueFieldIso sX sY (hX.trans hY.symm) e
    (residueFieldMap_comp_eq_of_appTop sX sY (hX.trans hY.symm) e.hom hglobal)

end AlgebraicGeometry
