/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/Cohomology/InternalHom/QuasiIsoInvariance.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names, docstrings and proofs.
-/
module

public import Mathlib.Algebra.Homology.Functor
public import Preliminaries.CohomologyOnSites.InternalHom.HomComplexFunctoriality
public import Preliminaries.CohomologyOnSites.Localization.RestrictionKInjectiveEssentiallySmall
public import Preliminaries.CohomologyOnSites.Localization.RestrictionOfModules
public import Preliminaries.CohomologyOnSites.Slice.QuasiIsomorphismLocality
public import Preliminaries.DerivedCategories.HomotopyCategory.HomComplexQuasiIso
import Preliminaries.Tags.StacksAttribute

/-!
# The internal Hom complex and quasi-isomorphisms

Let `(C, O)` be a ringed site. Quasi-isomorphisms `L' ⟶ L` and `I' ⟶ I` of complexes of `O`-modules,
with `I` and `I'` K-injective, induce a quasi-isomorphism `SheafHom(L, I') ⟶ SheafHom(L', I)`.

## Main results

* `AlgebraicGeometry.RingedSite.quasiIso_of_sheafification_quasiIso`: a morphism of complexes of
  sheaves of modules is a quasi-isomorphism if it is one of complexes of presheaves of modules.
* `AlgebraicGeometry.RingedSite.homMap_quasiIso`: the statement on internal Hom complexes.

## References

* [Stacks Project, Tag 0A95](https://stacks.math.columbia.edu/tag/0A95)
-/

@[expose] public noncomputable section

open CategoryTheory Opposite CochainComplex.HomComplex

open DCAG.SheafOfModules.Tensor (ringSheaf)

universe c u

namespace AlgebraicGeometry.RingedSite

/-- A morphism of complexes of sheaves of modules is a quasi-isomorphism if the morphism of the
underlying complexes of presheaves of modules is one. -/
theorem quasiIso_of_sheafification_quasiIso {D : Type c} [Category.{u} D]
    {K : GrothendieckTopology D} (R : Sheaf K RingCat.{u})
    [HasWeakSheafify K AddCommGrpCat.{max c u}]
    [K.WEqualsLocallyBijective AddCommGrpCat.{max c u}]
    {A B : CochainComplex (SheafOfModules.{max c u} R) ℤ} (f : A ⟶ B)
    (hf : QuasiIso (((SheafOfModules.forget R).mapHomologicalComplex (ComplexShape.up ℤ)).map f)) :
    QuasiIso f := by
  let F := SheafOfModules.forget R
  let G := PresheafOfModules.sheafification (𝟙 R.obj)
  let cc := ComplexShape.up ℤ
  let _ : G.Additive := Functor.additive_of_preserves_binary_products G
  let sf := (G.mapHomologicalComplex cc).map ((F.mapHomologicalComplex cc).map f)
  have hsf : QuasiIso sf :=
    HomologicalComplex.quasiIso_map_of_preservesHomology ((F.mapHomologicalComplex cc).map f) G
  let e : F.mapHomologicalComplex cc ⋙ G.mapHomologicalComplex cc ≅
      𝟭 (CochainComplex (SheafOfModules.{max c u} R) ℤ) :=
    Functor.mapHomologicalComplexCompIso (Iso.refl (F ⋙ G)) cc ≪≫
      NatIso.mapHomologicalComplex
        (asIso (PresheafOfModules.sheafificationAdjunction (𝟙 R.obj)).counit) cc ≪≫
      Functor.mapHomologicalComplexIdIso _ cc
  exact quasiIso_of_arrow_mk_iso sf f
    (Arrow.isoMk (e.app A) (e.app B) (by simpa [sf] using (e.hom.naturality f).symm))

variable (X : RingedSite.{c, u, u}) [EssentiallySmall.{u} X.C]
  [HasSheafify X.J AddCommGrpCat.{u}]
  [X.J.WEqualsLocallyBijective AddCommGrpCat.{u}]
  [∀ U : X.C, HasWeakSheafify (X.J.over U) AddCommGrpCat.{u}]
  [∀ U : X.C, (X.J.over U).WEqualsLocallyBijective AddCommGrpCat.{u}]
  [HasWeakSheafify X.J AddCommGrpCat.{max c u}]
  [X.J.WEqualsLocallyBijective AddCommGrpCat.{max c u}]
  {I' I L' L : CochainComplex (SheafOfModules.{u} (ringSheaf X.O)) ℤ}

omit [HasWeakSheafify X.J AddCommGrpCat.{max c u}]
  [X.J.WEqualsLocallyBijective AddCommGrpCat.{max c u}] in
/-- Quasi-isomorphisms `l : L' ⟶ L` and `i : I' ⟶ I`, with `I` and `I'` K-injective, induce a
quasi-isomorphism on the sections over `U` of the internal Hom complexes. -/
private lemma quasiIso_sections_homMap (i : I' ⟶ I) [QuasiIso i] [I'.IsKInjective]
    [I.IsKInjective] (l : L' ⟶ L) [QuasiIso l] (U : X.C) :
    QuasiIso (((sheafToPresheaf X.J AddCommGrpCat ⋙
      (evaluation X.Cᵒᵖ AddCommGrpCat).obj (op U)).mapHomologicalComplex
        (ComplexShape.up ℤ)).map
          (((SheafOfModules.toSheaf
            (ringSheaf X.O)).mapHomologicalComplex
              (ComplexShape.up ℤ)).map (homMap X l i))) := by
  have hPH : (SheafOfModules.overFunctor.{u}
      (ringSheaf X.O) U).PreservesHomology :=
    DCAG.SheafOfModules.preservesHomology_overFunctor U
  have hq : ∀ {A B : CochainComplex (SheafOfModules.{u} (ringSheaf X.O)) ℤ} (f : A ⟶ B)
      [QuasiIso f],
      QuasiIso (restrictComplexMap X U f) := fun f _ ↦
    HomologicalComplex.quasiIso_map_of_preservesHomology f (SheafOfModules.overFunctor _ U)
  have hk : ∀ (K : CochainComplex (SheafOfModules.{u} (ringSheaf X.O)) ℤ) [K.IsKInjective],
      (restrictComplex X K U).IsKInjective := fun K _ ↦
    DCAG.Cohomology.Localization.isKInjective_over_of_essentiallySmall X.J
      (ringSheaf X.O) U K
  have := hq i
  have := hq l
  have := hk I'
  have := hk I
  let lU := restrictComplexMap X U l
  let iU := restrictComplexMap X U i
  have : QuasiIso (homComplexMap lU iU) := homComplexMap_quasiIso lU iU
  refine (quasiIso_iff_comp_right _ ((sheafHomComplex X L' I).sectionsIso U).hom).1 ?_
  convert (inferInstance :
    QuasiIso (((sheafHomComplex X L I').sectionsIso U).hom ≫ homComplexMap lU iU)) using 1
  refine HomologicalComplex.hom_ext _ _ fun n ↦ ConcreteCategory.hom_ext _ _ fun s ↦
    Cochain.ext _ _ fun p q hpq ↦ ?_
  exact (sectionsIso_homMap_v X l i U n p q hpq s).trans (cochainMap_v lU iU n p q hpq _).symm

/-- Quasi-isomorphisms `l : L' ⟶ L` and `i : I' ⟶ I`, with `I` and `I'` K-injective, induce a
quasi-isomorphism `SheafHom(L, I') ⟶ SheafHom(L', I)`. -/
@[stacks 0A95]
theorem homMap_quasiIso (i : I' ⟶ I) [QuasiIso i] [I'.IsKInjective] [I.IsKInjective]
    (l : L' ⟶ L) [QuasiIso l] : QuasiIso (homMap X l i) := by
  refine quasiIso_of_sheafification_quasiIso (ringSheaf X.O)
    (homMap X l i) ?_
  refine (HomologicalComplex.quasiIso_map_iff_of_preservesHomology _
    (PresheafOfModules.toPresheaf (ringSheaf X.O).obj)).1 ?_
  rw [HomologicalComplex.quasiIso_iff_evaluation]
  exact fun U ↦ quasiIso_sections_homMap X i l U.unop

end AlgebraicGeometry.RingedSite

end
