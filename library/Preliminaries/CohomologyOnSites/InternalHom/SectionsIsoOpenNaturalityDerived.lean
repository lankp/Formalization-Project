/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/Cohomology/InternalHom/SectionsIsoOpenNaturalityDerived.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.CohomologyOnSites.InternalHom.DerivedSectionsOnDerivedObjects
public import Preliminaries.CohomologyOnSites.InternalHom.IntoAKInjectiveComplex
public import Preliminaries.CohomologyOnSites.InternalHom.IntoAKInjectiveComplexGlobalValue
public import Preliminaries.CohomologyOnSites.InternalHom.HomComplexFunctoriality
public import Preliminaries.ModulesOnSites.Sheaf.CokernelFinitePresentation
public import SchemeTheory.Descent.AssociatedModule.UnitQuasicoherent
public import SchemeTheory.Descent.FpqcHomSheafRefinement
public import SchemeTheory.Descent.AssociatedModule.GlobalGenerators
public import SchemeTheory.Descent.AssociatedModule.ObjectRestriction
public import SchemeTheory.TopologiesOnSchemes.QuasicoherentSiteEquivalence
public import SchemeTheory.Descent.QuasiCoherent.DescentData
public import Preliminaries.ModulesOnSites.Presheaf.InternalHomSections
public import SchemeTheory.Descent.Topologies.BigFppfStructureSheaf
public import SchemeTheory.TopologiesOnSchemes.Fppf.FibreProducts
public import Preliminaries.Tags.StacksAttribute
public import SchemeTheory.TopologiesOnSchemes.Fppf.Precoverage
public import Preliminaries.ModulesOnSites.Sheaf.IteratedSlice
public import SchemeTheory.PropertiesOfSchemes.QuasicoherentPullbackScheme
public import SchemeTheory.Schemes.FunctorialityQuasiCoherent.Basic.SliceRestriction
public import SchemeTheory.Schemes.FunctorialityQuasiCoherent.Basic.PresentationDescent
public import SchemeTheory.Schemes.FunctorialityQuasiCoherent.Basic.BasicOpenLocalization
public import SchemeTheory.Schemes.FunctorialityQuasiCoherent.Basic.Pushforward
public import Preliminaries.ModulesOnSites.Sites.OverMapComp
public import Preliminaries.DerivedCategories.DerivedCategory.MapDerivedCategoryComparisons
public import Preliminaries.DerivedCategories.HomotopyCategory.ExactFunctorHomology
public import Preliminaries.CohomologyOnSites.InternalHom.HomComplex
public import Preliminaries.CohomologyOnSites.Localization.RestrictionOfModules
public import Preliminaries.CohomologyOnSites.Slice.RestrictionOfComplexes
public import Preliminaries.CohomologyOnSites.Slice.RestrictionOfDerivedHoms

/-!
# The local description of derived-category morphisms is compatible with restriction

Let `(C, O)` be a ringed site, let `L` be a complex of `O`-modules and let `I` be a K-injective
complex of `O`-modules. The identification
`AlgebraicGeometry.RingedSite.sheafHomSectionHomologyEquivDerivedCategoryHom` of the degree-zero
cohomology of the sections over an object `V` of the site of the internal Hom complex
`SheafHom(L, I)` with the group `Hom_{D(O|_V)}(L|_V, I|_V)` is compatible with restriction along
an arrow `g : W ⟶ V` of the site, that is,

```
H^0(Γ(V, SheafHom(L, I)))  ⟶  H^0(Γ(W, SheafHom(L, I)))
          ↓                              ↓
Hom_{D(O|_V)}(L|_V, I|_V)  ⟶  Hom_{D(O|_W)}(L|_W, I|_W)
```

commutes, the horizontal maps being
`AlgebraicGeometry.RingedSite.sectionComplexRestrict` read on `homologyMap` and
`AlgebraicGeometry.RingedSite.restrictDerivedSectionHom`.

## Main definitions

* `CochainComplex.HomComplex.cocycleOfCycle`: the cocycle attached to a cycle of a complex of
  abelian groups mapping to a Hom complex.

## Main results

* `CochainComplex.HomComplex.homologyAddEquiv_homologyMap`: the cohomology of a Hom complex,
  identified with the group of cohomology classes of cocycles, carries the map induced on
  homology by a morphism into that Hom complex to the class of the image cocycle.

## References

* [Stacks Project, Tag 0A94](https://stacks.math.columbia.edu/tag/0A94)
* [Stacks Project, Tag 0A8Y](https://stacks.math.columbia.edu/tag/0A8Y)
* [Stacks Project, Tag 0D68](https://stacks.math.columbia.edu/tag/0D68)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite CochainComplex.HomComplex

universe v u u'

/-! ### Cohomology classes attached to cycles -/

namespace CochainComplex.HomComplex

variable {D : Type u'} [Category.{v} D] [Preadditive D] {K M : CochainComplex D ℤ}

/-- A morphism of complexes of abelian groups carries the class of a cycle to the class of the
image cycle. -/
private theorem homologyMap_homologyπ_apply {S T : CochainComplex AddCommGrpCat.{v} ℤ}
    (ψ : S ⟶ T) (n : ℤ) (z : (S.cycles n)) :
    HomologicalComplex.homologyMap ψ n (S.homologyπ n z) =
      T.homologyπ n (HomologicalComplex.cyclesMap ψ n z) := by
  simpa only [ConcreteCategory.comp_apply] using
    ConcreteCategory.congr_hom (HomologicalComplex.homologyπ_naturality ψ n) z

/-- A morphism of complexes of abelian groups carries the underlying element of a cycle to the
underlying element of the image cycle. -/
private theorem iCycles_cyclesMap_apply {S T : CochainComplex AddCommGrpCat.{v} ℤ}
    (ψ : S ⟶ T) (n : ℤ) (z : (S.cycles n)) :
    AddCommGrpCat.Hom.hom (T.iCycles n) (HomologicalComplex.cyclesMap ψ n z) =
      AddCommGrpCat.Hom.hom (ψ.f n) (AddCommGrpCat.Hom.hom (S.iCycles n) z) := by
  simpa only [ConcreteCategory.comp_apply] using
    ConcreteCategory.congr_hom (HomologicalComplex.cyclesMap_i ψ n) z

/-- **The cohomology class of a cycle, as a cohomology class of cocycles.** The identification
`CochainComplex.HomComplex.homologyAddEquiv` of the degree-`n` homology of a Hom complex with the
degree-`n` cohomology classes of cocycles sends the class of a cycle to the class of the cocycle
that cycle is. -/
theorem homologyAddEquiv_homologyπ (K M : CochainComplex D ℤ) (n : ℤ)
    (z : ((K.HomComplex M).cycles n)) :
    homologyAddEquiv K M n ((K.HomComplex M).homologyπ n z) =
      CohomologyClass.mk ((leftHomologyData K M n).cyclesIso.hom z) :=
  ConcreteCategory.congr_hom
    (ShortComplex.LeftHomologyData.homologyπ_comp_homologyIso_hom ((K.HomComplex M).sc n)
      (leftHomologyData K M n)) z

/-- **The cocycle named by a cycle of a complex of abelian groups over a Hom complex.** A
morphism of complexes of abelian groups `ψ : S ⟶ Hom^•(K, M)` carries a degree-`n` cycle of `S`
to a degree-`n` cocycle from `K` to `M`. -/
def cocycleOfCycle {S : CochainComplex AddCommGrpCat.{v} ℤ} (ψ : S ⟶ K.HomComplex M) (n : ℤ)
    (z : (S.cycles n)) : Cocycle K M n :=
  (leftHomologyData K M n).cyclesIso.hom (HomologicalComplex.cyclesMap ψ n z)

/-- The underlying cochain of `CochainComplex.HomComplex.cocycleOfCycle` is the image of the
underlying cochain of the cycle. -/
theorem cocycleOfCycle_coe {S : CochainComplex AddCommGrpCat.{v} ℤ} (ψ : S ⟶ K.HomComplex M)
    (n : ℤ) (z : (S.cycles n)) :
    (cocycleOfCycle ψ n z : Cochain K M n) =
      AddCommGrpCat.Hom.hom (ψ.f n) (AddCommGrpCat.Hom.hom (S.iCycles n) z) := by
  exact (ConcreteCategory.congr_hom (leftHomologyData K M n).cyclesIso_hom_comp_i
    ((HomologicalComplex.cyclesMap ψ n) z)).trans (iCycles_cyclesMap_apply ψ n z)

/-- **The cohomology of a Hom complex, read on a morphism into it.** The map induced on homology
by a morphism of complexes of abelian groups `ψ : S ⟶ Hom^•(K, M)` sends the class of a cycle to
the class of the cocycle named by its image. -/
theorem homologyAddEquiv_homologyMap {S : CochainComplex AddCommGrpCat.{v} ℤ}
    (ψ : S ⟶ K.HomComplex M) (n : ℤ) (z : (S.cycles n)) (x : Cocycle K M n)
    (hx : (x : Cochain K M n) =
      AddCommGrpCat.Hom.hom (ψ.f n) (AddCommGrpCat.Hom.hom (S.iCycles n) z)) :
    homologyAddEquiv K M n (HomologicalComplex.homologyMap ψ n (S.homologyπ n z)) =
      CohomologyClass.mk x := by
  rw [homologyMap_homologyπ_apply, homologyAddEquiv_homologyπ]
  congr 1
  exact Subtype.ext ((cocycleOfCycle_coe ψ n z).trans hx.symm)

/-- **A degree-zero cocycle, read as a morphism of complexes through the shift.** The morphism
`K ⟶ M⟦(0 : ℤ)⟧` that a degree-zero cocycle names, followed by the normalisation of the
degree-zero shift, is the morphism `K ⟶ M` of
`CochainComplex.HomComplex.Cocycle.homOf`. -/
theorem Cocycle.equivHomShift_symm_comp_shiftFunctorZero (x : Cocycle K M 0) :
    Cocycle.equivHomShift.symm x ≫ ((shiftFunctorZero (CochainComplex D ℤ) ℤ).app M).hom =
      Cocycle.homOf x := by
  refine HomologicalComplex.hom_ext _ _ fun p => ?_
  simp only [Iso.app_hom, Cocycle.equivHomShift_symm_apply, HomologicalComplex.comp_f,
    Cocycle.homOf_f, Cocycle.rightShift_coe, CochainComplex.shiftFunctorZero_hom_app_f,
    (x : Cochain K M 0).rightShift_v 0 0 (zero_add 0) p p (add_zero p) p (add_zero p),
    CochainComplex.shiftFunctorObjXIso, HomologicalComplex.XIsoOfEq,
    eqToIso.inv, eqToIso.hom, Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]

end CochainComplex.HomComplex

end
