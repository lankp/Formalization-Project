/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/Cohomology/InternalHom/CompositionRestriction.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names, docstrings and proofs.
-/
module

public import Preliminaries.CohomologyOfSheaves.Sites.Cohomology.InternalHom.CompositionMorphism
public import Preliminaries.CohomologyOnSites.InternalHom.DerivedHomRestriction
public import Preliminaries.CohomologyOnSites.InternalHom.TensorHomInterchange
public import Preliminaries.CohomologyOnSites.TensorComplex.RestrictionSections

/-!
# The composition morphism of internal Hom complexes and restriction

Let `X` be a ringed site, `U` an object of its category and `K`, `L`, `M` complexes of
`O`-modules. The restriction to the site over `U` of the composition morphism
`Tot(SheafHom(L, M) ⊗_O SheafHom(K, L)) ⟶ SheafHom(K, M)` is the composition morphism of the
restrictions of `K`, `L` and `M`.

## Main results

* `AlgebraicGeometry.RingedSite.tensorTotalOverIso_naturality`: the isomorphism
  `Tot(A ⊗_O B)|_U ≅ Tot(A|_U ⊗ B|_U)` is natural in `A` and `B`.
* `AlgebraicGeometry.RingedSite.compositionMap_restrict_square`: the compatibility with the
  composition morphism.

## References

* [Stacks Project, Tag 0A91](https://stacks.math.columbia.edu/tag/0A91)
* [Stacks Project, Tag 04IX](https://stacks.math.columbia.edu/tag/04IX)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits MonoidalCategory Opposite
open DCAG.SheafOfModules.Tensor DCAG.SheafOfModules.UliftTensor

universe u

namespace AlgebraicGeometry.RingedSite

attribute [local instance] HasDerivedCategory.standard
attribute [local instance] ringSheafSectionsCommRing presheafOfModulesMonoidalCategory
  curriedTensorPreservesZeroMorphisms curriedTensorObjPreservesZeroMorphisms
  ringSheafOverSectionsCommRing

variable (X : RingedSite.{u, u, u}) (U : X.C)
  [HasWeakSheafify X.J AddCommGrpCat.{u}] [X.J.WEqualsLocallyBijective AddCommGrpCat.{u}]
  [HasWeakSheafify (X.J.over U) AddCommGrpCat.{u}]
  [(X.J.over U).WEqualsLocallyBijective AddCommGrpCat.{u}]

/-- For `φ : Tot(A ⊗_O B) ⟶ C`, the value of `φ|_U` at the section of `Tot(A ⊗_O B)|_U` given by a
pure tensor over `U` is the value of `φ` at the pure tensor. -/
theorem restrictComplexMap_tensorTotalOverIso_inv
    {A B C : CochainComplex (SheafOfModules.{u} (ringSheaf X.O)) ℤ}
    (φ : tensorTotal X A B ⟶ C) (W : (X.over U).C) (t r : ℤ)
    (a : ((restrictComplex X A U).X t).val.obj (op W))
    (b : ((restrictComplex X B U).X r).val.obj (op W)) :
    ((restrictComplexMap X U φ).f (t + r)).val.app (op W)
      (((tensorTotalOverIso X U A B).inv.f (t + r)).val.app (op W)
        (tensorTotalSectionAt (X.over U) (restrictComplex X A U) (restrictComplex X B U)
          W t r (t + r) rfl a b)) =
      (φ.f (t + r)).val.app (op W.left) (tensorTotalSectionAt X A B W.left t r (t + r) rfl a b) :=
  congrArg _ (tensorTotalOverIso_inv_tensorTotalSectionAt X U A B W t r (t + r) rfl a b)

/-- The isomorphism `Tot(A ⊗_O B)|_U ≅ Tot(A|_U ⊗ B|_U)` is natural in `A` and `B`. -/
theorem tensorTotalOverIso_naturality
    {A A' B B' : CochainComplex (SheafOfModules.{u} (ringSheaf X.O)) ℤ}
    (g : A ⟶ A') (h : B ⟶ B') :
    restrictComplexMap X U (tensorTotalMap X g h) ≫ (tensorTotalOverIso X U A' B').hom =
      (tensorTotalOverIso X U A B).hom ≫
        tensorTotalMap (X.over U) (restrictComplexMap X U g) (restrictComplexMap X U h) := by
  apply (Iso.inv_comp_eq (tensorTotalOverIso X U A B)).mp
  refine tensorTotal_hom_ext (X.over U) fun W t r a b ↦ ?_
  refine (congrArg (((tensorTotalOverIso X U A' B').hom.f (t + r)).val.app (op W))
    ((restrictComplexMap_tensorTotalOverIso_inv X U (tensorTotalMap X g h) W t r a b).trans
      (tensorTotalMap_tensorTotalSectionAt X g h W.left t r (t + r) rfl a b))).trans ?_
  exact (tensorTotalOverIso_hom_tensorTotalSectionAt X U A' B' W t r (t + r) rfl
    ((g.f t).val.app (op W.left) a) ((h.f r).val.app (op W.left) b)).trans
      (tensorTotalMap_tensorTotalSection (X.over U) (restrictComplexMap X U g)
        (restrictComplexMap X U h) W t r a b).symm

variable (K L M : CochainComplex (SheafOfModules.{u} (ringSheaf X.O)) ℤ)

/-- The restriction to the site over `U` of the composition morphism
`Tot(SheafHom(L, M) ⊗_O SheafHom(K, L)) ⟶ SheafHom(K, M)` is the composition morphism of `K|_U`,
`L|_U` and `M|_U`, under the isomorphisms `SheafHom(A, B)|_U ≅ SheafHom(A|_U, B|_U)` and
`Tot(A ⊗_O B)|_U ≅ Tot(A|_U ⊗ B|_U)`. -/
theorem compositionMap_restrict_square :
    (tensorTotalOverIso X U (sheafHomComplex X L M).obj (sheafHomComplex X K L).obj).inv ≫
        restrictComplexMap X U (compositionMap X K L M) ≫
          (sheafHomRestrictionComplexIso X U K M).hom =
      tensorTotalMap (X.over U) (sheafHomRestrictionComplexIso X U L M).hom
          (sheafHomRestrictionComplexIso X U K L).hom ≫
        compositionMap (X.over U) (restrictComplex X K U) (restrictComplex X L U)
          (restrictComplex X M U) := by
  refine tensorTotalHomSection_ext (X.over U) fun W₁ W₂ i t r a q haq x y z ↦ ?_
  let x' := ((sheafHomRestrictionComplexIso X U L M).hom.f t).val.app (op W₁) x
  let y' := ((sheafHomRestrictionComplexIso X U K L).hom.f r).val.app (op W₁) y
  have hright := (congrArg (((compositionMap (X.over U) (restrictComplex X K U)
      (restrictComplex X L U) (restrictComplex X M U)).f (t + r)).val.app (op W₁))
    (tensorTotalMap_tensorTotalSection (X.over U) (sheafHomRestrictionComplexIso X U L M).hom
      (sheafHomRestrictionComplexIso X U K L).hom W₁ t r x y)).trans
    (compositionMap_tensorTotalSection (X.over U) (restrictComplex X K U)
      (restrictComplex X L U) (restrictComplex X M U) W₁ t r x' y')
  have hleft := (restrictComplexMap_tensorTotalOverIso_inv X U (compositionMap X K L M)
    W₁ t r x y).trans (compositionMap_tensorTotalSection X K L M W₁.left t r x y)
  refine (sheafHomRestrictionComplexIso_apply X U K M (op W₁) (op (Over.mk i)) (t + r) a q haq
    _ z).trans ?_
  refine (congrArg (fun s ↦ applyHomSectionOver X (sheafHomComplex X K M) W₁.left W₂.left i.left
    (t + r) a q haq s z) hleft).trans ?_
  refine Eq.trans ?_ ((congrArg (fun s ↦ applyHomSectionOver (X.over U)
    (sheafHomComplex (X.over U) (restrictComplex X K U) (restrictComplex X M U))
    W₁ W₂ i (t + r) a q haq s z) hright).trans (compositionSection_applyOver (X.over U) W₁ W₂ i
      t r (t + r) a (a + r) q rfl rfl (by lia) x' y' z)).symm
  refine (compositionSection_applyOver X W₁.left W₂.left i.left t r (t + r) a (a + r) q rfl rfl
    (by lia) x y z).trans ?_
  refine Eq.trans ?_ (sheafHomRestrictionComplexIso_apply X U L M (op W₁) (op (Over.mk i))
    t (a + r) q (by lia) x _).symm
  exact congrArg (applyHomSectionOver X (sheafHomComplex X L M) W₁.left W₂.left i.left
    t (a + r) q (by lia) x) (sheafHomRestrictionComplexIso_apply X U K L (op W₁)
      (op (Over.mk i)) r a (a + r) rfl y z).symm

/-- `compositionMap_restrict_square` with the isomorphism of the source on the right. -/
theorem compositionMap_restrict_square_hom :
    restrictComplexMap X U (compositionMap X K L M) ≫
        (sheafHomRestrictionComplexIso X U K M).hom =
      (tensorTotalOverIso X U (sheafHomComplex X L M).obj (sheafHomComplex X K L).obj).hom ≫
        tensorTotalMap (X.over U) (sheafHomRestrictionComplexIso X U L M).hom
            (sheafHomRestrictionComplexIso X U K L).hom ≫
          compositionMap (X.over U) (restrictComplex X K U) (restrictComplex X L U)
            (restrictComplex X M U) :=
  (Iso.inv_comp_eq _).1 (compositionMap_restrict_square X U K L M)

end AlgebraicGeometry.RingedSite

end
