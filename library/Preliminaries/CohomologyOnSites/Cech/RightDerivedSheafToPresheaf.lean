/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/Cohomology/Cech/RightDerivedSheafToPresheaf.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names, docstrings and proofs.
-/
module

public import Mathlib.CategoryTheory.Abelian.RightDerived
public import Preliminaries.CohomologyOnSites.HigherDirectImage.CohomologyPresheafLocallyZero
public import Preliminaries.MoreOnAlgebra.HomComplex.RHom
import Preliminaries.Tags.StacksAttribute

/-!
# Functoriality of Hom complexes in the second variable

A morphism `L ⟶ L'` of cochain complexes induces a morphism of the Hom complexes from `K`. On
cohomology it is the postcomposition of homotopy classes, and for an object `K` in degree zero it is
the morphism that `Hom(K, -)` induces degreewise.

The inclusion of sheaves into presheaves is left exact by Mathlib.

## Main definitions

* `homComplexPostcomp`

## Main results

* `homologyAddEquiv_postcomp`
* `DCAG.Cohomology.homComplexSingleIsoCoyoneda_naturality`

## References

* [Stacks Project, Tag 03AY](https://stacks.math.columbia.edu/tag/03AY)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits CochainComplex.HomComplex

universe u v

variable {A : Type u} [Category.{v} A] [Abelian A]

/-- The morphism of Hom complexes that postcomposition with `g : L ⟶ L'` gives. -/
noncomputable def homComplexPostcomp (K : CochainComplex A ℤ) {L L' : CochainComplex A ℤ}
    (g : L ⟶ L') : CochainComplex.HomComplex K L ⟶ CochainComplex.HomComplex K L' where
  f n := AddCommGrpCat.ofHom
    { toFun := fun z ↦ z.comp (Cochain.ofHom g) (add_zero n)
      map_zero' := by simp
      map_add' := by simp }
  comm' i _ hij := by
    subst hij
    ext z
    exact δ_comp_ofHom z g (i + 1)

private theorem homologyAddEquiv_homologyπ (K L : CochainComplex A ℤ) (n : ℤ)
    (z : (K.HomComplex L).cycles n) :
    homologyAddEquiv K L n ((K.HomComplex L).homologyπ n z) =
      CohomologyClass.mk ((leftHomologyData K L n).cyclesIso.hom z) :=
  ConcreteCategory.congr_hom (leftHomologyData K L n).homologyπ_comp_homologyIso_hom z

/-- On cohomology, `homComplexPostcomp K g` is the postcomposition of cohomology classes. -/
theorem homologyAddEquiv_postcomp (K : CochainComplex A ℤ) {L L' : CochainComplex A ℤ}
    (g : L ⟶ L') (n : ℤ) (η : (K.HomComplex L).homology n) :
    cohomologyClassPostcomp K g n (homologyAddEquiv K L n η) =
      homologyAddEquiv K L' n ((HomologicalComplex.homologyMap (homComplexPostcomp K g) n) η) := by
  obtain ⟨z, rfl⟩ := (AddCommGrpCat.epi_iff_surjective ((K.HomComplex L).homologyπ n)).1
    inferInstance η
  have h : (leftHomologyData K L' n).cyclesIso.hom
      ((HomologicalComplex.cyclesMap (homComplexPostcomp K g) n) z) =
        ((leftHomologyData K L n).cyclesIso.hom z).postcomp g :=
    Subtype.ext ((ConcreteCategory.congr_hom (leftHomologyData K L' n).cyclesIso_hom_comp_i _).trans
      ((ConcreteCategory.congr_hom
        (HomologicalComplex.cyclesMap_i (homComplexPostcomp K g) n) z).trans
          (congrArg ((homComplexPostcomp K g).f n) (ConcreteCategory.congr_hom
            (leftHomologyData K L n).cyclesIso_hom_comp_i z).symm)))
  rw [homologyAddEquiv_homologyπ]
  exact (cohomologyClassPostcomp_mk K g n _).trans ((congrArg CohomologyClass.mk h).symm.trans
    ((homologyAddEquiv_homologyπ K L' n _).symm.trans (congrArg _ (ConcreteCategory.congr_hom
      (HomologicalComplex.homologyπ_naturality (homComplexPostcomp K g) n) z).symm)))

namespace DCAG.Cohomology

add_to_stacks 03AY "left exact"
  CategoryTheory.Sheaf.instPreservesFiniteLimitsFunctorOppositeSheafToPresheafOfHasFiniteLimits
add_to_sga "3 IV 4.4.1" "(i)"
  CategoryTheory.Sheaf.instPreservesFiniteLimitsFunctorOppositeSheafToPresheafOfHasFiniteLimits
add_to_sga "4 II 4.1" "special case"
  CategoryTheory.Sheaf.instPreservesFiniteLimitsFunctorOppositeSheafToPresheafOfHasFiniteLimits

/-- For an object `X` in degree zero, `homComplexPostcomp` is the morphism that `Hom(X, -)` induces
degreewise. -/
theorem homComplexSingleIsoCoyoneda_naturality (X : A) {K L : CochainComplex A ℤ} (g : K ⟶ L) :
    homComplexPostcomp ((CochainComplex.singleFunctor A 0).obj X) g ≫
      (DCAG.Cohomology.Locality.homComplexSingleIsoCoyoneda X L).hom =
    (DCAG.Cohomology.Locality.homComplexSingleIsoCoyoneda X K).hom ≫
      ((preadditiveCoyoneda.obj (Opposite.op X)).mapHomologicalComplex
        (ComplexShape.up ℤ)).map g := by
  ext n α
  obtain ⟨z, rfl⟩ := Cochain.fromSingleMk_surjective α n (zero_add n)
  change Cochain.fromSingleEquiv (zero_add n)
      ((Cochain.fromSingleMk z (zero_add n)).comp (Cochain.ofHom g) (add_zero n)) =
    Cochain.fromSingleEquiv (zero_add n) (Cochain.fromSingleMk z (zero_add n)) ≫ g.f n
  rw [← Cochain.fromSingleMk_postcomp]
  simp

end DCAG.Cohomology
