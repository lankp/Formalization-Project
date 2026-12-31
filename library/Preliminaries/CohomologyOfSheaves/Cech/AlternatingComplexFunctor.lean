/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Topology/Sheaves/Cohomology/Cech/AlternatingComplexFunctor.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names, docstrings and proofs.
-/
module

public import Mathlib.Algebra.Category.Grp.Abelian
public import Mathlib.Algebra.Homology.Embedding.Extend
public import Mathlib.Algebra.Homology.TotalComplex
public import Preliminaries.CohomologyOfSheaves.Cech.AlternatingComplex
import Preliminaries.DerivedCategories.TricomplexRotation
import Preliminaries.Tags.EgaSgaAttribute

/-!
# The alternating Čech complex as a functor, and the total alternating Čech complex

Let `X` be a topological space and let `U : I → Opens X` be a family of open subsets. A morphism of
abelian presheaves on `X` acts on Čech cochains by applying it to every section, and this action
preserves the alternating condition, so the alternating Čech complex of
`DCAG.Cech.alternatingCechComplex` is a functor of the coefficient presheaf. Extending that functor
by zero from `ℕ` to `ℤ` and applying it degreewise to a complex of abelian presheaves gives a double
complex, the *alternating Čech bicomplex*, with total complex `Tot(Č_alt(U, F^•))`. The global
sections of `F^•` map to it by `DCAG.Cech.globalSectionsToAlternatingCech`.

## Main definitions

* `DCAG.Cech.cochainMap`: a morphism of abelian presheaves acting on Čech cochains.
* `DCAG.Cech.alternatingCochainMap` and `DCAG.Cech.alternatingCechMap`: the same action on
  alternating cochains, and the resulting morphism of alternating Čech complexes.
* `DCAG.Cech.alternatingCechComplexFunctor`: the alternating Čech complex as a functor of
  the coefficient presheaf.
* `DCAG.Cech.alternatingCechComplexFunctorInt`: the same, extended by zero to a
  `ℤ`-indexed complex.
* `DCAG.Cech.alternatingCechBicomplexFunctor`: the alternating Čech bicomplex of a complex
  of abelian presheaves, with the Čech degree placed first.
* `DCAG.Cech.alternatingCechTotalComplexFunctor`: its total complex.

## Main results

* `DCAG.Cech.cochainMap_cechD`: the action on cochains commutes with the Čech differential.
* `DCAG.Cech.cochainMap_isAlternating`: it preserves the alternating condition.
* `DCAG.Cech.restr_app`: restriction of sections commutes with a morphism of presheaves.

## References

* [Stacks Project, Tag 01FH](https://stacks.math.columbia.edu/tag/01FH)
* [Stacks Project, Tag 012Z](https://stacks.math.columbia.edu/tag/012Z)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits ComplexShape Opposite TopologicalSpace

universe u v w

namespace DCAG.Cech

open CechCochains

variable {X : TopCat.{u}} {I : Type v} (U : I → Opens X)

section Functoriality

variable {F G : (Opens X)ᵒᵖ ⥤ AddCommGrpCat.{w}}

/-- Restriction of sections commutes with a morphism of abelian presheaves. -/
lemma restr_app (a : F ⟶ G) {V W : Opens X} (h : W ≤ V) (x : (F.obj (op V) : Type w)) :
    restr G h (a.app (op V) x) = a.app (op W) (restr F h x) :=
  (ConcreteCategory.congr_hom (a.naturality (homOfLE h).op) x).symm

/-- A morphism of abelian presheaves acts on Čech cochains by applying it to every section. -/
def cochainMap (a : F ⟶ G) (p : ℕ) : Cochain U F p →+ Cochain U G p where
  toFun s := fun i ↦ a.app (op (inter U i)) (s i)
  map_zero' := by funext i; exact map_zero _
  map_add' s t := by funext i; exact map_add _ _ _

/-- The action of a morphism of presheaves on a cochain, evaluated at a tuple of indices. -/
@[simp]
lemma cochainMap_apply (a : F ⟶ G) (p : ℕ) (s : Cochain U F p) (i : Fin (p + 1) → I) :
    cochainMap U a p s i = a.app (op (inter U i)) (s i) := rfl

/-- The action of a morphism of presheaves on Čech cochains commutes with the Čech
differential. -/
lemma cochainMap_cechD (a : F ⟶ G) (p : ℕ) (s : Cochain U F p) :
    cochainMap U a (p + 1) (cechD U F p s) = cechD U G p (cochainMap U a p s) := by
  funext i
  rw [cochainMap_apply, cechD_apply, cechD_apply, map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  exact (map_zsmul _ _ _).trans (congrArg _ (restr_app a (inter_le_omit U i j) _).symm)

/-- The action of a morphism of presheaves on Čech cochains preserves the alternating
condition. -/
lemma cochainMap_isAlternating (a : F ⟶ G) (p : ℕ) {s : Cochain U F p}
    (hs : IsAlternating U F s) : IsAlternating U G (cochainMap U a p s) := by
  refine ⟨fun i hi ↦ ?_, fun i j k hjk ↦ ?_⟩
  · rw [cochainMap_apply, hs.1 i hi, map_zero]
  · change a.app (op (inter U (i ∘ Equiv.swap j k))) (s (i ∘ Equiv.swap j k)) = _
    rw [hs.2 i j k hjk, map_neg]
    congr 1
    exact ConcreteCategory.congr_hom (a.naturality _) (s i)

/-- A morphism of abelian presheaves acting on the groups of alternating Čech cochains. -/
def alternatingCochainMap (a : F ⟶ G) (p : ℕ) :
    AddCommGrpCat.of (alternatingSubgroup U F p) ⟶
      AddCommGrpCat.of (alternatingSubgroup U G p) :=
  AddCommGrpCat.ofHom <|
    ((cochainMap U a p).comp (alternatingSubgroup U F p).subtype).codRestrict
      (alternatingSubgroup U G p) (fun s ↦ cochainMap_isAlternating U a p s.2)

/-- The morphism of alternating Čech complexes induced by a morphism of abelian presheaves. -/
noncomputable def alternatingCechMap (a : F ⟶ G) :
    alternatingCechComplex U F ⟶ alternatingCechComplex U G :=
  CochainComplex.ofHom (alternatingCochainMap U a) (fun p ↦ by
    rw [alternatingCechComplex_d, alternatingCechComplex_d]
    apply AddCommGrpCat.hom_ext
    apply AddMonoidHom.ext
    intro s
    apply Subtype.ext
    exact (cochainMap_cechD U a p s.1).symm)

/-- The degree `p` component of `alternatingCechMap U a` is `alternatingCochainMap U a p`. -/
@[simp]
lemma alternatingCechMap_f (a : F ⟶ G) (p : ℕ) :
    (alternatingCechMap U a).f p = alternatingCochainMap U a p := rfl

end Functoriality

/-- **The alternating Čech complex as a functor** of the coefficient presheaf: the alternating Čech
complex of a family of opens, as a functor of the abelian presheaf of coefficients. -/
@[simps obj]
noncomputable def alternatingCechComplexFunctor :
    ((Opens X)ᵒᵖ ⥤ AddCommGrpCat.{w}) ⥤ CochainComplex AddCommGrpCat.{max v w} ℕ where
  obj F := alternatingCechComplex U F
  map a := alternatingCechMap U a
  map_id F := by
    apply HomologicalComplex.Hom.ext
    funext p
    apply AddCommGrpCat.hom_ext
    apply AddMonoidHom.ext
    intro s
    exact Subtype.ext rfl
  map_comp a b := by
    apply HomologicalComplex.Hom.ext
    funext p
    apply AddCommGrpCat.hom_ext
    apply AddMonoidHom.ext
    intro s
    exact Subtype.ext rfl

/-- The alternating Čech complex functor preserves zero morphisms. -/
instance alternatingCechComplexFunctor_preservesZeroMorphisms :
    (alternatingCechComplexFunctor.{u, v, w} U).PreservesZeroMorphisms where
  map_zero _ _ := HomologicalComplex.Hom.ext <| funext fun _ ↦
    AddCommGrpCat.hom_ext <| AddMonoidHom.ext fun _ ↦ Subtype.ext rfl

/-- The alternating Čech complex is an additive functor of the coefficient presheaf. -/
instance alternatingCechComplexFunctor_additive :
    (alternatingCechComplexFunctor.{u, v, w} U).Additive where
  map_add := HomologicalComplex.Hom.ext <| funext fun _ ↦
    AddCommGrpCat.hom_ext <| AddMonoidHom.ext fun _ ↦ Subtype.ext rfl

/-- The alternating Čech complex extended by zero to a `ℤ`-indexed complex, functorially in
the coefficient presheaf. -/
noncomputable def alternatingCechComplexFunctorInt :
    ((Opens X)ᵒᵖ ⥤ AddCommGrpCat.{w}) ⥤ CochainComplex AddCommGrpCat.{max v w} ℤ :=
  alternatingCechComplexFunctor U ⋙ embeddingUpNat.extendFunctor AddCommGrpCat.{max v w}

/-- The `ℤ`-indexed alternating Čech complex functor preserves zero morphisms. -/
instance alternatingCechComplexFunctorInt_preservesZeroMorphisms :
    (alternatingCechComplexFunctorInt.{u, v, w} U).PreservesZeroMorphisms :=
  inferInstanceAs (alternatingCechComplexFunctor U ⋙
    embeddingUpNat.extendFunctor AddCommGrpCat.{max v w}).PreservesZeroMorphisms

/-- The `ℤ`-indexed alternating Čech complex is an additive functor of the coefficient
presheaf. -/
instance alternatingCechComplexFunctorInt_additive :
    (alternatingCechComplexFunctorInt.{u, v, w} U).Additive :=
  inferInstanceAs (alternatingCechComplexFunctor U ⋙
    embeddingUpNat.extendFunctor AddCommGrpCat.{max v w}).Additive

/-- Applying the integer-indexed alternating Čech complex degreewise to a complex of abelian
presheaves, with the Čech degree placed first. -/
@[ega "0 12.4.5", ega "III 6.6.1" "The bicomplex C^•(U"]
noncomputable def alternatingCechBicomplexFunctor :
    CochainComplex ((Opens X)ᵒᵖ ⥤ AddCommGrpCat.{w}) ℤ ⥤
      HomologicalComplex₂ AddCommGrpCat.{max v w} (up ℤ) (up ℤ) :=
  (alternatingCechComplexFunctorInt U).mapHomologicalComplex (up ℤ) ⋙
    HomologicalComplex₂.flipFunctor AddCommGrpCat.{max v w} (up ℤ) (up ℤ)

/-- The functor sending a complex of abelian presheaves to the total complex of its
alternating Čech bicomplex, that is, to `Tot(Č_alt(U, F^•))`. -/
noncomputable def alternatingCechTotalComplexFunctor :
    CochainComplex ((Opens X)ᵒᵖ ⥤ AddCommGrpCat.{w}) ℤ ⥤
      CochainComplex AddCommGrpCat.{max v w} ℤ :=
  alternatingCechBicomplexFunctor U ⋙
    HomologicalComplex₂.totalFunctor AddCommGrpCat.{max v w} (up ℤ) (up ℤ) (up ℤ)

/-- The alternating Čech bicomplex is an additive functor of the complex of presheaves. -/
instance alternatingCechBicomplexFunctor_additive :
    (alternatingCechBicomplexFunctor.{u, v, w} U).Additive :=
  inferInstanceAs ((alternatingCechComplexFunctorInt U).mapHomologicalComplex (up ℤ) ⋙
    HomologicalComplex₂.flipFunctor AddCommGrpCat.{max v w} (up ℤ) (up ℤ)).Additive

/-- The total alternating Čech complex is an additive functor of the complex of presheaves. -/
instance alternatingCechTotalComplexFunctor_additive :
    (alternatingCechTotalComplexFunctor.{u, v, w} U).Additive :=
  inferInstanceAs (alternatingCechBicomplexFunctor U ⋙
    HomologicalComplex₂.totalFunctor AddCommGrpCat.{max v w} (up ℤ) (up ℤ) (up ℤ)).Additive

end DCAG.Cech

end
