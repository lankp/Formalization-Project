/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/MoreMorphisms/GenericFibre/ModelComparison.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import SchemeTheory.MoreOnMorphisms.GenericFibre.FractionFieldModel
public import SchemeTheory.MoreOnMorphisms.GenericFibre.ResidueFieldSquare

/-!
# Comparing an integral scheme with the spectrum of a model of its function field

Let `X` be an integral scheme of finite type over `Spec R` whose generic point lies over the generic
point of `Spec R`, and let `S` be a domain over `R` whose field of fractions is the residue field of
`X` at its generic point. Then `X` and `Spec S` have isomorphic nonempty open subschemes over
`Spec R`.

## Main results

* `AlgebraicGeometry.exists_nonempty_open_iso_spec_of_isFractionRing`

## References

* [Stacks Project, Lemma 37.27.5 (Tag 0559)](https://stacks.math.columbia.edu/tag/0559)
* [Stacks Project, Lemma 29.51.7 (Tag 0552)](https://stacks.math.columbia.edu/tag/0552)
-/

@[expose] public section

open CategoryTheory

universe u

namespace AlgebraicGeometry

/-- Let `R` and `S` be domains with an injective ring homomorphism `R ⟶ S`, and let `X` be an
integral scheme locally of finite type over `Spec R` whose generic point lies over the generic point
of `Spec R`. If the residue field of `X` at its generic point is a field of fractions of `S`,
compatibly with the structure morphism of `X`, then `X` and `Spec S` have isomorphic nonempty open
subschemes over `Spec R`. -/
theorem exists_nonempty_open_iso_spec_of_isFractionRing {R S : CommRingCat.{u}} [IsDomain R]
    [IsDomain S] (f : R ⟶ S) (hf : Function.Injective f.hom) {X : Scheme.{u}} [IsIntegral X]
    (sX : X ⟶ Spec R) [LocallyOfFiniteType sX] [LocallyOfFiniteType (Spec.map f)]
    (hX : sX (genericPoint X) = genericPoint (Spec R))
    [Algebra S (X.residueField (genericPoint X))]
    (hfrac : IsFractionRing S (X.residueField (genericPoint X)))
    (hcompat : f ≫ CommRingCat.ofHom (algebraMap S (X.residueField (genericPoint X))) =
      (Scheme.ΓSpecIso R).inv ≫ sX.appTop ≫ X.Γevaluation (genericPoint X)) :
    ∃ (U : X.Opens) (V : (Spec S).Opens), (U : Set X).Nonempty ∧
      (V : Set (Spec S)).Nonempty ∧
      ∃ e' : U.toScheme ≅ V.toScheme, e'.hom ≫ V.ι ≫ Spec.map f = U.ι ≫ sX := by
  obtain ⟨e, he⟩ := exists_residueFieldIso_appTop_of_isFractionRing f sX hfrac hcompat
  exact exists_nonempty_open_iso_of_residueFieldIso_of_appTop sX (Spec.map f) hX
    (map_genericPoint_Spec_map f hf) e he

end AlgebraicGeometry
