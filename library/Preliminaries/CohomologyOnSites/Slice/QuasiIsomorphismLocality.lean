/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/Cohomology/Slice/QuasiIsomorphismLocality.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names, docstrings and proofs.
-/
module

public import Preliminaries.CohomologyOnSites.Slice.RestrictionOfComplexes
public import Preliminaries.ModulesOnSites.QcohRestrictEquiv.IsoLocality
public import Preliminaries.ModulesOnSites.Sheaf.CokernelFinitePresentation

/-!
# Quasi-isomorphisms of complexes of sheaves of modules are local on the site

Let `R` be a sheaf of rings on a site `(C, J)` and `φ : K ⟶ L` a morphism of complexes of
`R`-modules. Restriction to a slice is exact, so it commutes with cohomology. If the restrictions of
`φ` to the members of a family of objects that covers the final object are quasi-isomorphisms, then
so is `φ`.

## Main results

* `DCAG.SheafOfModules.preservesHomology_overFunctor`: restriction to a slice preserves homology.
* `DCAG.SheafOfModules.isIso_overFunctor_map_homologyMap_iff`: the restriction of `H^n(φ)` is an
  isomorphism if and only if the map that the restriction of `φ` induces in degree `n` is one.
* `DCAG.SheafOfModules.quasiIso_of_coversTop`: quasi-isomorphisms are local on the site.

## References

* [Stacks Project, Tag 01SB](https://stacks.math.columbia.edu/tag/01SB)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite

universe w v u

namespace DCAG.SheafOfModules

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C} {R : Sheaf J RingCat.{w}}
  [J.WEqualsLocallyBijective AddCommGrpCat.{w}] [HasSheafify J AddCommGrpCat.{w}]
  [∀ V : C, HasWeakSheafify (J.over V) AddCommGrpCat.{w}]
  [∀ V : C, (J.over V).WEqualsLocallyBijective AddCommGrpCat.{w}]

/-- The restriction of sheaves of modules to a slice of the site preserves homology. -/
theorem preservesHomology_overFunctor (V : C) :
    (SheafOfModules.overFunctor.{w} R V).PreservesHomology := by
  let F := SheafOfModules.overFunctor.{w} R V
  have : PreservesFiniteLimits F := LocalCokernel.overFunctor_preservesFiniteLimits V
  have : F.PreservesEpimorphisms := LocalCokernel.overFunctor_preservesEpimorphisms V
  exact F.preservesHomology_of_preservesEpis_and_kernels

variable {K L : CochainComplex (SheafOfModules.{w} R) ℤ}

/-- The restriction of a quasi-isomorphism to a slice of the site is a quasi-isomorphism. -/
theorem quasiIso_overFunctor_mapHomologicalComplex_map (V : C) (φ : K ⟶ L) [QuasiIso φ] :
    QuasiIso (((SheafOfModules.overFunctor.{w} R V).mapHomologicalComplex
      (ComplexShape.up ℤ)).map φ) :=
  have := preservesHomology_overFunctor (R := R) V
  inferInstance

/-- The restriction to the slice over `V` of the map `H^n(φ)` is an isomorphism if and only if the
map that the restriction of `φ` induces on `H^n` is one. -/
theorem isIso_overFunctor_map_homologyMap_iff (V : C) (φ : K ⟶ L) (n : ℤ) :
    IsIso ((SheafOfModules.overFunctor.{w} R V).map (HomologicalComplex.homologyMap φ n)) ↔
      IsIso (HomologicalComplex.homologyMap
        (((SheafOfModules.overFunctor.{w} R V).mapHomologicalComplex
          (ComplexShape.up ℤ)).map φ) n) :=
  have := preservesHomology_overFunctor (R := R) V
  (NatIso.isIso_map_iff (ShortComplex.homologyFunctorIso (SheafOfModules.overFunctor.{w} R V))
    ((HomologicalComplex.shortComplexFunctor _ (ComplexShape.up ℤ) n).map φ)).symm

/-- Let `V : ι → C` be a family of objects that covers the final object of the site. If the
restriction of a morphism `φ` of complexes to every `V i` is a quasi-isomorphism, then so is `φ`. -/
theorem quasiIso_of_coversTop {ι : Type*} {V : ι → C} (hV : J.CoversTop V) (φ : K ⟶ L)
    (hφ : ∀ i, QuasiIso (((SheafOfModules.overFunctor.{w} R (V i)).mapHomologicalComplex
      (ComplexShape.up ℤ)).map φ)) :
    QuasiIso φ := by
  simp only [quasiIso_iff, quasiIsoAt_iff_isIso_homologyMap] at hφ ⊢
  exact fun n ↦ DCAG.AlgebraicGeometry.QcohRestrictEquiv.isIso_of_isIso_over hV _
    fun i ↦ (isIso_overFunctor_map_homologyMap_iff (V i) φ n).2 (hφ i n)

end DCAG.SheafOfModules

end
