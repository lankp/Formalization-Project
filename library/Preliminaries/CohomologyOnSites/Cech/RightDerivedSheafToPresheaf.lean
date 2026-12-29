/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/Cohomology/Cech/RightDerivedSheafToPresheaf.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Category.Grp.AB
public import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Sheaf
public import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.EnoughInjectives
public import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.HasExt
public import Mathlib.CategoryTheory.Abelian.RightDerived
public import Mathlib.CategoryTheory.Sites.SheafCohomology.Basic
public import Preliminaries.CohomologyOnSites.HigherDirectImage.CohomologyPresheafLocallyZero
public import Preliminaries.MoreOnAlgebra.HomComplex.RHom
import Preliminaries.Tags.StacksAttribute

/-!
# Derived functors of the inclusion of abelian sheaves into presheaves

Let `(C, J)` be a small site. The inclusion `sheafToPresheaf J AddCommGrpCat` of abelian
sheaves into abelian presheaves is left exact: this is Mathlib's instance saying that it
preserves finite limits, and it is recorded here as the first half of [Stacks, Tag 03AY].

Its higher right derived functors are the cohomology presheaves. The objectwise half of that
statement is proved here: for an abelian sheaf `G` and `p : ℕ` there is an isomorphism
`((sheafToPresheaf J AddCommGrpCat).rightDerived p).obj G ≅ G.cohomologyPresheaf p`,
obtained by computing the right derived functor on the chosen injective resolution of `G`
(`InjectiveResolution.isoRightDerivedObj`) and then identifying the homology presheaves of the
resulting section complex with the cohomology presheaves. The latter identification is the
bridge `DCAG.Cohomology.Locality.extEquivSectionHomology` of Section 21.7, which already carries
  its
naturality in the object of the site.

The remaining naturality in the sheaf `G` needs the same bridge to be natural in `G`, and this
file supplies the pieces of that argument which do not refer to a morphism of resolutions:
`homComplexPostcomp` and `homologyAddEquiv_postcomp` describe the covariant functoriality of a
Hom complex and its effect on cohomology classes, and the `_naturality` lemmas below record that
each of the four comparison isomorphisms making up
  `DCAG.Cohomology.Locality.extEquivSectionHomology` is
natural in its complex.

## Main definitions

* `homComplexPostcomp`: postcomposition with `g : L ⟶ L'` as a morphism of Hom complexes
  `Hom^•(K, L) ⟶ Hom^•(K, L')`.

## Main results

* `homologyAddEquiv_postcomp`: `CochainComplex.HomComplex.homologyAddEquiv` turns the map induced
  on homology by `homComplexPostcomp K g` into `cohomologyClassPostcomp K g n`.
* `DCAG.Cohomology.homComplexSingleIsoCoyoneda_naturality`,
  `DCAG.Cohomology.auxIso_naturality_complex`,
  `DCAG.Cohomology.mapExtendIso_naturality_complex`,
  `DCAG.Cohomology.mapExtendHomologyIso_naturality_complex`,
  `DCAG.Cohomology.homComplexHomologyEquivSectionHomology_naturality_coeff`: naturality in the
  complex of the four comparison isomorphisms of Section 21.7.

## Implementation notes

`homComplexPostcomp` and `homologyAddEquiv_postcomp` are stated in the root namespace, next to
the `cocyclePostcompAddMonoidHom` and `cohomologyClassPostcomp` of
`Preliminaries.MoreOnAlgebra.HomComplex.RHom` that they are about.

`cohomologyPresheafIsoResolution` states its source as
`(HomologicalComplex.homologyFunctor _ _ p).obj (DCAG.Cohomology.Locality.sectionComplex G I)`
  rather than
`(DCAG.Cohomology.Locality.sectionComplex G I).homology p`. The two are definitionally equal, but
  only the
first form is the literal target of `InjectiveResolution.isoRightDerivedObj`, so only it lets the
two isomorphisms be composed without a reducibility override.

## References

* [Stacks Project, Tag 03AY](https://stacks.math.columbia.edu/tag/03AY)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u v

/-- Postcomposition with `g : L ⟶ L'`, as a morphism of Hom complexes
`Hom^•(K, L) ⟶ Hom^•(K, L')`. Degreewise it is `cocyclePostcompAddMonoidHom`, and on homology it
induces `cohomologyClassPostcomp`. -/
noncomputable def homComplexPostcomp {A : Type u} [Category.{v} A] [Abelian A]
    (K : CochainComplex A ℤ) {L L' : CochainComplex A ℤ} (g : L ⟶ L') :
    CochainComplex.HomComplex K L ⟶ CochainComplex.HomComplex K L' where
  f n := AddCommGrpCat.ofHom
    { toFun := fun z ↦ z.comp (CochainComplex.HomComplex.Cochain.ofHom g) (add_zero n)
      map_zero' := by cat_disch
      map_add' := by cat_disch }
  comm' i j hij := by
    subst j
    ext z
    exact CochainComplex.HomComplex.δ_comp_ofHom z g (i + 1)

/-- The identification `Hⁿ(Hom^•(K, L)) ≃+ CohomologyClass K L n` of
`CochainComplex.HomComplex.homologyAddEquiv` turns the map induced on homology by
`homComplexPostcomp K g` into `cohomologyClassPostcomp K g n`. -/
theorem homologyAddEquiv_postcomp {A : Type u} [Category.{v} A] [Abelian A]
    (K : CochainComplex A ℤ) {L L' : CochainComplex A ℤ} (g : L ⟶ L') (n : ℤ)
    (η : (K.HomComplex L).homology n) :
    cohomologyClassPostcomp K g n (CochainComplex.HomComplex.homologyAddEquiv K L n η) =
      CochainComplex.HomComplex.homologyAddEquiv K L' n
        ((HomologicalComplex.homologyMap (homComplexPostcomp K g) n) η) := by
  have key (M : CochainComplex A ℤ) (w : (K.HomComplex M).cycles n) :
      CochainComplex.HomComplex.homologyAddEquiv K M n ((K.HomComplex M).homologyπ n w) =
        CochainComplex.HomComplex.CohomologyClass.mk
          ((CochainComplex.HomComplex.leftHomologyData K M n).cyclesIso.hom w) :=
    ConcreteCategory.congr_hom
      (ShortComplex.LeftHomologyData.homologyπ_comp_homologyIso_hom
        ((K.HomComplex M).sc n) (CochainComplex.HomComplex.leftHomologyData K M n)) w
  have hπ : Function.Surjective (ConcreteCategory.hom ((K.HomComplex L).homologyπ n)) :=
    (AddCommGrpCat.epi_iff_surjective _).mp inferInstance
  obtain ⟨z, rfl⟩ := hπ η
  let a : CochainComplex.HomComplex.Cocycle K L n :=
    (CochainComplex.HomComplex.leftHomologyData K L n).cyclesIso.hom z
  have hmap :
      (CochainComplex.HomComplex.leftHomologyData K L' n).cyclesIso.hom
          ((HomologicalComplex.cyclesMap (homComplexPostcomp K g) n) z) =
        a.postcomp g := by
    apply Subtype.ext
    have h1 := ConcreteCategory.congr_hom
      (CochainComplex.HomComplex.leftHomologyData K L' n).cyclesIso_hom_comp_i
      ((HomologicalComplex.cyclesMap (homComplexPostcomp K g) n) z)
    have h2 := ConcreteCategory.congr_hom
      (HomologicalComplex.cyclesMap_i (homComplexPostcomp K g) n) z
    have h3 := ConcreteCategory.congr_hom
      (CochainComplex.HomComplex.leftHomologyData K L n).cyclesIso_hom_comp_i z
    simp only [ConcreteCategory.comp_apply] at h1 h2 h3
    refine h1.trans ?_
    refine h2.trans ?_
    change ((HomologicalComplex.iCycles (K.HomComplex L) n) z).comp _ (add_zero n) =
      a.1.comp _ (add_zero n)
    congr 1
  have hnat := ConcreteCategory.congr_hom
    (HomologicalComplex.homologyπ_naturality (homComplexPostcomp K g) n) z
  simp only [ConcreteCategory.comp_apply] at hnat
  rw [hnat, key L z, key L', hmap]
  exact cohomologyClassPostcomp_mk K g n a

namespace DCAG.Cohomology

add_to_stacks 03AY "left exact"
  CategoryTheory.Sheaf.instPreservesFiniteLimitsFunctorOppositeSheafToPresheafOfHasFiniteLimits
add_to_sga "3 IV 4.4.1" "(i)"
  CategoryTheory.Sheaf.instPreservesFiniteLimitsFunctorOppositeSheafToPresheafOfHasFiniteLimits
add_to_sga "4 II 4.1" "special case"
  CategoryTheory.Sheaf.instPreservesFiniteLimitsFunctorOppositeSheafToPresheafOfHasFiniteLimits

section Resolution

variable {A : Type u} [Category.{v} A] [Abelian A]

/-- `DCAG.Cohomology.Locality.homComplexSingleIsoCoyoneda` is natural in its cochain complex: it
  intertwines
`homComplexPostcomp` with the degreewise action of `Hom(X, -)`. -/
theorem homComplexSingleIsoCoyoneda_naturality (X : A)
    {K L : CochainComplex A ℤ} (g : K ⟶ L) :
    homComplexPostcomp ((CochainComplex.singleFunctor A 0).obj X) g ≫
      (DCAG.Cohomology.Locality.homComplexSingleIsoCoyoneda X L).hom =
    (DCAG.Cohomology.Locality.homComplexSingleIsoCoyoneda X K).hom ≫
      ((preadditiveCoyoneda.obj (Opposite.op X)).mapHomologicalComplex
        (ComplexShape.up ℤ)).map g := by
  ext n α
  obtain ⟨z, rfl⟩ := CochainComplex.HomComplex.Cochain.fromSingleMk_surjective α n (by ring)
  simp only [Functor.mapHomologicalComplex_obj_X, HomologicalComplex.comp_f,
    AddCommGrpCat.hom_comp, AddMonoidHom.coe_comp, Functor.mapHomologicalComplex_map_f]
  change (CochainComplex.HomComplex.Cochain.fromSingleEquiv (by ring : (0 : ℤ) + n = n))
      ((CochainComplex.HomComplex.Cochain.fromSingleMk z (by ring : (0 : ℤ) + n = n)).comp
        (CochainComplex.HomComplex.Cochain.ofHom g) (add_zero n)) =
    (CochainComplex.HomComplex.Cochain.fromSingleEquiv (by ring : (0 : ℤ) + n = n))
      (CochainComplex.HomComplex.Cochain.fromSingleMk z (by ring : (0 : ℤ) + n = n)) ≫ g.f n
  rw [← CochainComplex.HomComplex.Cochain.fromSingleMk_postcomp]
  simp

end Resolution

end DCAG.Cohomology
