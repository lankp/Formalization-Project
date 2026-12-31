/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/Cohomology/DerivedPullback/PullbackTensorComplex.lean,
StacksFrontier/CategoryTheory/Sites/Cohomology/DerivedPullback/
PullbackTensorTotalAssociativity.lean,
StacksFrontier/CategoryTheory/Sites/Cohomology/DerivedPullback/PullbackToposUnitorCoherence.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; the statements on modules;
docstrings.
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Adjunction
public import Preliminaries.ModulesOnSites.Sheaf.GradedAlgebraSheafification
public import Preliminaries.ModulesOnSites.Sheaf.PullbackTensor

/-!
# Naturality of the pull-back of a tensor product

Let `f : (Sh(C), O) ⟶ (Sh(D), O')` be a morphism of ringed topoi. The isomorphism
`f^*(A ⊗ B) ≅ f^*A ⊗ f^*B` and its inverse are natural in the `O'`-modules `A` and `B`. A morphism
`k` on `f^*A ⊗ f^*B` composed with it corresponds to `k` under
`Hom(f^*(A ⊗ B), N) ≅ Hom(f^*A ⊗ f^*B, N)`.

## Main definitions

* `DCAG.Sheaves.DerivedPullback.pullbackTensorComparisonHom`: `f^*(A ⊗ B) ⟶ f^*A ⊗ f^*B`.

## Main results

* `DCAG.SheafOfModules.pullbackTensorIso_hom_naturality_map`
* `DCAG.Sheaves.DerivedPullback.pullbackTensorComparisonHom_comp`

## References

* [Stacks Project, Tag 03EL](https://stacks.math.columbia.edu/tag/03EL)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open DCAG.Sheaves.RingedToposModules
open DCAG.SheafOfModules.Tensor (ringSheaf sheafTensor)

universe w w' v u v' u'

namespace DCAG.SheafOfModules

/-- A commutative square with two isomorphisms gives one with their inverses. -/
private lemma inv_naturality {C : Type*} [Category* C] {A B A' B' : C} {x : A ⟶ A'} {y : B ⟶ B'}
    (i : A ≅ B) (i' : A' ≅ B') (h : x ≫ i'.hom = i.hom ≫ y) : y ≫ i'.inv = i.inv ≫ x := by
  rw [Iso.comp_inv_eq, Category.assoc, h, Iso.inv_hom_id_assoc]

variable {X : RingedTopos.{v, u, w}} {Y : RingedTopos.{v', u', w'}}
  [X.J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
  [Y.J.HasSheafCompose (forget₂ CommRingCat.{w'} RingCat.{w'})]
  [X.J.HasSheafCompose (forget RingCat.{w})] [Y.J.HasSheafCompose (forget RingCat.{w'})]
  [X.J.HasSheafCompose (forget AddCommGrpCat.{w})]
  [Y.J.HasSheafCompose (forget AddCommGrpCat.{w'})]
  [HasWeakSheafify X.J AddCommGrpCat.{w}] [X.J.WEqualsLocallyBijective AddCommGrpCat.{w}]
  [HasWeakSheafify Y.J AddCommGrpCat.{w'}] [Y.J.WEqualsLocallyBijective AddCommGrpCat.{w'}]
  (f : RingedToposHom X Y)

/-- The isomorphism `f^*(A ⊗ B) ≅ f^*A ⊗ f^*B` is natural in `A` and `B`. -/
lemma pullbackTensorIso_hom_naturality_map
    {A A' B B' : SheafOfModules.{w'} (ringSheaf Y.O)} (a : A ⟶ A') (b : B ⟶ B') :
    f.pullbackModules.map (((sheafTensor.{u', v', w', w', w'} Y.O).map a).app B ≫
          ((sheafTensor.{u', v', w', w', w'} Y.O).obj A').map b) ≫
        (pullbackTensorIso f).hom.app (A', B') =
      (pullbackTensorIso f).hom.app (A, B) ≫
        (((sheafTensor.{u, v, w, w, w} X.O).map (f.pullbackModules.map a)).app
            (f.pullbackModules.obj B) ≫
          ((sheafTensor.{u, v, w, w, w} X.O).obj (f.pullbackModules.obj A')).map
            (f.pullbackModules.map b)) :=
  (pullbackTensorIso f).hom.naturality ((a, b) : ((A, B) : _ × _) ⟶ (A', B'))

/-- The isomorphism `f^*(A ⊗ B) ≅ f^*A ⊗ f^*B` is natural in `B`. -/
lemma pullbackTensorIso_hom_naturality_snd (A : SheafOfModules.{w'} (ringSheaf Y.O))
    {B B' : SheafOfModules.{w'} (ringSheaf Y.O)} (b : B ⟶ B') :
    f.pullbackModules.map (((sheafTensor.{u', v', w', w', w'} Y.O).obj A).map b) ≫
        (pullbackTensorIso f).hom.app (A, B') =
      (pullbackTensorIso f).hom.app (A, B) ≫
        ((sheafTensor.{u, v, w, w, w} X.O).obj (f.pullbackModules.obj A)).map
          (f.pullbackModules.map b) := by
  have h := pullbackTensorIso_hom_naturality_map f (𝟙 A) b
  simp only [CategoryTheory.Functor.map_id, NatTrans.id_app, Category.id_comp] at h
  exact h.trans (congrArg _ (Category.id_comp _))

/-- The isomorphism `f^*(A ⊗ B) ≅ f^*A ⊗ f^*B` is natural in `A`. -/
lemma pullbackTensorIso_hom_naturality_fst {A A' : SheafOfModules.{w'} (ringSheaf Y.O)}
    (a : A ⟶ A') (B : SheafOfModules.{w'} (ringSheaf Y.O)) :
    f.pullbackModules.map (((sheafTensor.{u', v', w', w', w'} Y.O).map a).app B) ≫
        (pullbackTensorIso f).hom.app (A', B) =
      (pullbackTensorIso f).hom.app (A, B) ≫
        ((sheafTensor.{u, v, w, w, w} X.O).map (f.pullbackModules.map a)).app
          (f.pullbackModules.obj B) := by
  simpa only [CategoryTheory.Functor.map_id, Category.comp_id] using
    pullbackTensorIso_hom_naturality_map f a (𝟙 B)

/-- The isomorphism `f^*A ⊗ f^*B ≅ f^*(A ⊗ B)` is natural in `A`. -/
theorem pullbackTensorIso_inv_naturality_fst {A A' : SheafOfModules.{w'} (ringSheaf Y.O)}
    (a : A ⟶ A') (B : SheafOfModules.{w'} (ringSheaf Y.O)) :
    ((sheafTensor X.O).map (f.pullbackModules.map a)).app (f.pullbackModules.obj B) ≫
        (pullbackTensorIso f).inv.app (A', B) =
      (pullbackTensorIso f).inv.app (A, B) ≫
        f.pullbackModules.map (((sheafTensor Y.O).map a).app B) :=
  inv_naturality ((pullbackTensorIso f).app (A, B)) ((pullbackTensorIso f).app (A', B))
    (pullbackTensorIso_hom_naturality_fst f a B)

/-- The isomorphism `f^*A ⊗ f^*B ≅ f^*(A ⊗ B)` is natural in `B`. -/
theorem pullbackTensorIso_inv_naturality_snd (A : SheafOfModules.{w'} (ringSheaf Y.O))
    {B B' : SheafOfModules.{w'} (ringSheaf Y.O)} (b : B ⟶ B') :
    ((sheafTensor X.O).obj (f.pullbackModules.obj A)).map (f.pullbackModules.map b) ≫
        (pullbackTensorIso f).inv.app (A, B') =
      (pullbackTensorIso f).inv.app (A, B) ≫
        f.pullbackModules.map (((sheafTensor Y.O).obj A).map b) :=
  inv_naturality ((pullbackTensorIso f).app (A, B)) ((pullbackTensorIso f).app (A, B'))
    (pullbackTensorIso_hom_naturality_snd f A b)

end DCAG.SheafOfModules

namespace DCAG.Sheaves.DerivedPullback

variable {X : RingedTopos.{v, u, w}} {Y : RingedTopos.{v', u', w'}}
  [X.J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
  [Y.J.HasSheafCompose (forget₂ CommRingCat.{w'} RingCat.{w'})]
  [X.J.HasSheafCompose (forget RingCat.{w})] [Y.J.HasSheafCompose (forget RingCat.{w'})]
  [X.J.HasSheafCompose (forget AddCommGrpCat.{w})]
  [Y.J.HasSheafCompose (forget AddCommGrpCat.{w'})]
  [HasWeakSheafify X.J AddCommGrpCat.{w}] [X.J.WEqualsLocallyBijective AddCommGrpCat.{w}]
  [HasWeakSheafify Y.J AddCommGrpCat.{w'}] [Y.J.WEqualsLocallyBijective AddCommGrpCat.{w'}]
  (f : RingedToposHom X Y) (A B : SheafOfModules.{w'} (ringSheaf Y.O))

/-- The morphism `f^*(A ⊗ B) ⟶ f^*A ⊗ f^*B`, which corresponds to the identity of `f^*A ⊗ f^*B`. -/
def pullbackTensorComparisonHom :
    f.pullbackModules.obj (((sheafTensor.{u', v', w', w', w'} Y.O).obj A).obj B) ⟶
      ((sheafTensor.{u, v, w, w, w} X.O).obj (f.pullbackModules.obj A)).obj
        (f.pullbackModules.obj B) :=
  (DCAG.SheafOfModules.pullbackTensorHomEquiv f A B _).symm (𝟙 _)

/-- The morphism `f^*(A ⊗ B) ⟶ f^*A ⊗ f^*B` followed by `k` corresponds to `k`. -/
lemma pullbackTensorComparisonHom_comp {N : SheafOfModules.{w} (ringSheaf X.O)}
    (k : ((sheafTensor.{u, v, w, w, w} X.O).obj (f.pullbackModules.obj A)).obj
      (f.pullbackModules.obj B) ⟶ N) :
    pullbackTensorComparisonHom f A B ≫ k =
      (DCAG.SheafOfModules.pullbackTensorHomEquiv f A B N).symm k := by
  apply (DCAG.SheafOfModules.pullbackTensorHomEquiv f A B N).injective
  refine (DCAG.SheafOfModules.pullbackTensorHomEquiv_naturality f A B _ k).trans ?_
  exact ((congrArg (· ≫ k) (Equiv.apply_symm_apply _ _)).trans (Category.id_comp k)).trans
    (Equiv.apply_symm_apply _ k).symm

end DCAG.Sheaves.DerivedPullback

end
