/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/Cohomology/Slice/HomologyLocalityPerDegree.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names, docstrings and proofs.
-/
module

public import Preliminaries.CohomologyOnSites.Slice.QuasiIsomorphismLocality

/-!
# Isomorphisms on cohomology in one degree are local on the site

Let `R` be a sheaf of rings on a site `(C, J)` and `φ : K ⟶ L` a morphism of complexes of
`R`-modules. Whether `H^n(φ)` is an isomorphism can be checked on a family of objects that covers
the final object. For a quasi-isomorphism the family may depend on the degree.

## Main results

* `DCAG.SheafOfModules.isIso_homologyMap_of_coversTop`: the statement in one degree.
* `DCAG.SheafOfModules.quasiIso_of_coversTop_degreewise`: the statement on quasi-isomorphisms.

## References

* [Stacks Project, Tag 01SB](https://stacks.math.columbia.edu/tag/01SB)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite

universe t w v u

namespace DCAG.SheafOfModules

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C} {R : Sheaf J RingCat.{w}}
  [J.WEqualsLocallyBijective AddCommGrpCat.{w}] [HasSheafify J AddCommGrpCat.{w}]
  [∀ V : C, HasWeakSheafify (J.over V) AddCommGrpCat.{w}]
  [∀ V : C, (J.over V).WEqualsLocallyBijective AddCommGrpCat.{w}]

variable {K L : CochainComplex (SheafOfModules.{w} R) ℤ}

/-- Let `V : ι → C` be a family of objects that covers the final object of the site. If the
restriction of `φ` to every `V i` induces an isomorphism on `H^n`, then so does `φ`. -/
theorem isIso_homologyMap_of_coversTop {ι : Type t} {V : ι → C} (hV : J.CoversTop V)
    (φ : K ⟶ L) (n : ℤ)
    (hφ : ∀ i, IsIso (HomologicalComplex.homologyMap
      (((SheafOfModules.overFunctor.{w} R (V i)).mapHomologicalComplex
        (ComplexShape.up ℤ)).map φ) n)) :
    IsIso (HomologicalComplex.homologyMap φ n) :=
  DCAG.AlgebraicGeometry.QcohRestrictEquiv.isIso_of_isIso_over hV _
    fun i ↦ (isIso_overFunctor_map_homologyMap_iff (V i) φ n).2 (hφ i)

/-- For every `n` let `V n` be a family of objects that covers the final object of the site. If the
restriction of `φ` to every member of `V n` induces an isomorphism on `H^n`, for every `n`, then `φ`
is a quasi-isomorphism. -/
theorem quasiIso_of_coversTop_degreewise {ι : ℤ → Type t} {V : (n : ℤ) → ι n → C}
    (hV : ∀ n : ℤ, J.CoversTop (V n)) (φ : K ⟶ L)
    (hφ : ∀ (n : ℤ) (i : ι n), IsIso (HomologicalComplex.homologyMap
      (((SheafOfModules.overFunctor.{w} R (V n i)).mapHomologicalComplex
        (ComplexShape.up ℤ)).map φ) n)) :
    QuasiIso φ :=
  (quasiIso_iff φ).2 fun n ↦
    (quasiIsoAt_iff_isIso_homologyMap φ n).2
      (isIso_homologyMap_of_coversTop (hV n) φ n (hφ n))

end DCAG.SheafOfModules

end
