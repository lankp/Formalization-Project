/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/Cohomology/TensorComplex/AssociatorSections.lean and
StacksFrontier/CategoryTheory/Sites/Cohomology/TensorComplex/AssociatorOnLocalSections.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names, docstrings and proofs.
-/
module

public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.QuasicoherentClosure
public import Mathlib.CategoryTheory.Monoidal.Rigid.Basic
public import Preliminaries.CohomologyOnSites.DerivedTensor.AssociativityGeneral
public import Preliminaries.CohomologyOnSites.TensorComplex.LocalSections
public import Preliminaries.DifferentialGradedAlgebra.Cohomology
public import Preliminaries.ModulesOnSites.Sheaf.CoherenceClosure
public import Preliminaries.ModulesOnSites.Sheaf.GlobalPresentationOfPresentation
public import Preliminaries.ModulesOnSites.Sheaf.MonoidalStrictSheafTensorAgree
public import Preliminaries.ModulesOnSites.Sheaf.RingPresheaf
public import Preliminaries.ModulesOnSites.Sheaf.TensorProductRightExact
public import Preliminaries.ModulesOnSites.Sheaf.TensorSheafBraidingSections

/-!
# The associator of total tensor products on the sections `(x ⊗ y) ⊗ z`

Let `(C, O)` be a ringed site and let `A`, `B`, `D` be complexes of `O`-modules. The associator
`Tot(Tot(A ⊗_O B) ⊗_O D) ≅ Tot(A ⊗_O Tot(B ⊗_O D))` sends `(x ⊗ y) ⊗ z` to `x ⊗ (y ⊗ z)`.

## Main definitions

* `AlgebraicGeometry.RingedSite.moduleTensorSection`: the section `s ⊗ t` of the tensor product of
  two modules.

## Main results

* `AlgebraicGeometry.RingedSite.moduleAssociator_moduleTensorSection`: the associator of the tensor
  product of modules on sections.
* `AlgebraicGeometry.RingedSite.associator_tensorComplexSection`,
  `AlgebraicGeometry.RingedSite.tensorComplexAssociator_hom_tensorComplexSection`: the associator of
  complexes on sections.

## References

* [Stacks Project, Tag 01CA](https://stacks.math.columbia.edu/tag/01CA)
* [Stacks Project, Tag 0FPQ](https://stacks.math.columbia.edu/tag/0FPQ)
-/

@[expose] public noncomputable section

open CategoryTheory MonoidalCategory Opposite DCAG.SheafOfModules.Tensor
open scoped TensorProduct

namespace AlgebraicGeometry.RingedSite

universe u

attribute [local instance] ringSheafSectionsCommRing presheafOfModulesMonoidalCategory
  SheafOfModules.monoidalCategorySheafTensor SheafOfModules.symmetricCategorySheafTensor
  SheafOfModules.monoidalPreadditiveSheafTensor SheafOfModules.monoidalClosedSheafTensor
  SheafOfModules.preservesColimit_tensorRight_sheafTensor
  DCAG.Cohomology.MonoidalComplexesOfModules.cochainComplexMonoidalCategory

/-- Two composites that agree have the same values on sections. -/
private lemma val_app_apply_of_comp_eq_comp {X : RingedSite.{u, u, u}}
    {P Q Q' R : SheafOfModules.{u} (ringSheaf X.O)} {f : P ⟶ Q} {g : Q ⟶ R} {f' : P ⟶ Q'}
    {g' : Q' ⟶ R} (h : f ≫ g = f' ≫ g') (W : X.Cᵒᵖ) (x : P.val.obj W) :
    g.val.app W (f.val.app W x) = g'.val.app W (f'.val.app W x) :=
  congrArg (fun φ ↦ φ.val.app W x) h

section WeakSheafification

variable (X : RingedSite.{u, u, u})
  [HasWeakSheafify X.J AddCommGrpCat.{u}] [X.J.WEqualsLocallyBijective AddCommGrpCat.{u}]

/-! ### The tensor product of modules -/

section Modules

variable (U : X.Cᵒᵖ)

/-- The section `s ⊗ t` of `F ⊗_O G` over `U`, for sections `s` of `F` and `t` of `G` over `U`. -/
def moduleTensorSection (F G : SheafOfModules.{u} (ringSheaf X.O))
    (s : F.val.obj U) (t : G.val.obj U) :
    (((sheafTensor.{u, u, u, u, u} X.O).obj F).obj G).val.obj U :=
  ((sheafificationAdjunction X.O).unit.app (F.val ⊗ G.val)).app U
    (s ⊗ₜ[(ringSheaf X.O).obj.obj U] t)

variable [X.J.HasSheafCompose (forget₂ CommRingCat.{u} RingCat.{u})]

/-- The morphism `f ⊗ 1` sends `s ⊗ t` to `f(s) ⊗ t`. -/
theorem moduleTensorSection_whiskerRight {F F' : SheafOfModules.{u} (ringSheaf X.O)} (f : F ⟶ F')
    (N : SheafOfModules.{u} (ringSheaf X.O)) (s : F.val.obj U) (t : N.val.obj U) :
    (((sheafTensor.{u, u, u, u, u} X.O).map f).app N).val.app U
        (moduleTensorSection X U F N s t) =
      moduleTensorSection X U F' N (f.val.app U s) t :=
  DCAG.SheafOfModules.tensorSections_tensorMapAt X.O.obj
    (DCAG.SheafOfModules.isSheaf_ringPresheaf X.O) U F F' N N f (𝟙 N)
    s t

/-- The morphism `1 ⊗ g` sends `s ⊗ t` to `s ⊗ g(t)`. -/
theorem moduleTensorSection_whiskerLeft (M : SheafOfModules.{u} (ringSheaf X.O))
    {G G' : SheafOfModules.{u} (ringSheaf X.O)} (g : G ⟶ G')
    (s : M.val.obj U) (t : G.val.obj U) :
    (((sheafTensor.{u, u, u, u, u} X.O).obj M).map g).val.app U
        (moduleTensorSection X U M G s t) =
      moduleTensorSection X U M G' s (g.val.app U t) :=
  DCAG.SheafOfModules.tensorSections_tensorMapAt X.O.obj
    (DCAG.SheafOfModules.isSheaf_ringPresheaf X.O) U M M G G' (𝟙 M) g
    s t

/-- The associator `(F ⊗_O G) ⊗_O H ≅ F ⊗_O (G ⊗_O H)` sends `(s ⊗ t) ⊗ u` to `s ⊗ (t ⊗ u)`. -/
theorem moduleAssociator_moduleTensorSection (F G H : SheafOfModules.{u} (ringSheaf X.O))
    (s : F.val.obj U) (t : G.val.obj U) (u : H.val.obj U) :
    ((α_ F G H).hom.val.app U)
        (moduleTensorSection X U (((sheafTensor.{u, u, u, u, u} X.O).obj F).obj G) H
          (moduleTensorSection X U F G s t) u) =
      moduleTensorSection X U F (((sheafTensor.{u, u, u, u, u} X.O).obj G).obj H) s
        (moduleTensorSection X U G H t u) := by
  rw [_root_.SheafOfModules.associator_eq_strict]
  exact DCAG.SheafOfModules.associator_hom_val_app_tmul X.O.obj
    (DCAG.SheafOfModules.isSheaf_ringPresheaf X.O) F G H U s t u

end Modules

/-! ### The total tensor product of complexes -/

section Complexes

variable [(sheafTensor.{u, u, u, u, u} X.O).Additive]
  [∀ M, ((sheafTensor.{u, u, u, u, u} X.O).obj M).Additive]
  [∀ (K L : CochainComplex (SheafOfModules.{u} (ringSheaf X.O)) ℤ),
    HomologicalComplex.HasMapBifunctor K L (sheafTensor X.O) (ComplexShape.up ℤ)]
  (A B D : CochainComplex (SheafOfModules.{u} (ringSheaf X.O)) ℤ)

/-- On `(A^a ⊗_O B^b) ⊗_O D^d` the associator of complexes is the associator of modules. -/
theorem ι₁₂_comp_associator_hom_f (a b d j : ℤ) (h : a + b + d = j) :
    HomologicalComplex.mapBifunctor₁₂.ι
        (sheafTensor.{u, u, u, u, u} X.O) (sheafTensor.{u, u, u, u, u} X.O)
        A B D (ComplexShape.up ℤ) (ComplexShape.up ℤ) a b d j
        (by simp [ComplexShape.r, ComplexShape.π]; lia) ≫ (α_ A B D).hom.f j =
      (α_ (A.X a) (B.X b) (D.X d)).hom ≫
        HomologicalComplex.mapBifunctor₂₃.ι
          (sheafTensor.{u, u, u, u, u} X.O) (sheafTensor.{u, u, u, u, u} X.O)
          A B D (ComplexShape.up ℤ) (ComplexShape.up ℤ) (ComplexShape.up ℤ) a b d j
          (by simp [ComplexShape.r, ComplexShape.π]; lia) := by
  apply HomologicalComplex.ι_mapBifunctorAssociatorX_hom

variable [X.J.HasSheafCompose (forget₂ CommRingCat.{u} RingCat.{u})]

/-- The section `(x ⊗ y) ⊗ z` is the image of the section `(x ⊗ y) ⊗ z` of
`(A^a ⊗_O B^b) ⊗_O D^d`. -/
private theorem tensorComplexSection_eq_ι₁₂ (W : X.C) (a b d j : ℤ) (h : a + b + d = j)
    (x : (A.X a).val.obj (op W)) (y : (B.X b).val.obj (op W)) (z : (D.X d).val.obj (op W)) :
    tensorComplexSection X (a + b) d j h
        (tensorComplexSection X a b (a + b) rfl x y) z =
      (HomologicalComplex.mapBifunctor₁₂.ι
        (sheafTensor.{u, u, u, u, u} X.O) (sheafTensor.{u, u, u, u, u} X.O)
        A B D (ComplexShape.up ℤ) (ComplexShape.up ℤ) a b d j
        (by simp [ComplexShape.r, ComplexShape.π]; lia)).val.app (op W)
        (moduleTensorSection X (op W)
          (((sheafTensor.{u, u, u, u, u} X.O).obj (A.X a)).obj (B.X b))
          (D.X d) (moduleTensorSection X (op W) (A.X a) (B.X b) x y) z) := by
  rw [HomologicalComplex.mapBifunctor₁₂.ι_eq _ _ A B D (ComplexShape.up ℤ) (ComplexShape.up ℤ)
      a b d (a + b) j rfl (by simpa using h),
    comp_val_app_apply, moduleTensorSection_whiskerRight]
  rfl

/-- The section `x ⊗ (y ⊗ z)` is the image of the section `x ⊗ (y ⊗ z)` of
`A^a ⊗_O (B^b ⊗_O D^d)`. -/
private theorem tensorComplexSection_eq_ι₂₃ (W : X.C) (a b d j : ℤ) (h : a + (b + d) = j)
    (x : (A.X a).val.obj (op W)) (y : (B.X b).val.obj (op W)) (z : (D.X d).val.obj (op W)) :
    tensorComplexSection X a (b + d) j h x
        (tensorComplexSection X b d (b + d) rfl y z) =
      (HomologicalComplex.mapBifunctor₂₃.ι
        (sheafTensor.{u, u, u, u, u} X.O) (sheafTensor.{u, u, u, u, u} X.O)
        A B D (ComplexShape.up ℤ) (ComplexShape.up ℤ) (ComplexShape.up ℤ) a b d j
        (by simp [ComplexShape.r, ComplexShape.π]; lia)).val.app (op W)
        (moduleTensorSection X (op W) (A.X a)
          (((sheafTensor.{u, u, u, u, u} X.O).obj (B.X b)).obj (D.X d))
          x (moduleTensorSection X (op W) (B.X b) (D.X d) y z)) := by
  rw [HomologicalComplex.mapBifunctor₂₃.ι_eq _ _ A B D (ComplexShape.up ℤ) (ComplexShape.up ℤ)
      (ComplexShape.up ℤ) a b d (b + d) j rfl (by simpa using h),
    comp_val_app_apply, moduleTensorSection_whiskerLeft]
  rfl

/-- The associator of complexes sends `(x ⊗ y) ⊗ z` to `x ⊗ (y ⊗ z)`. -/
theorem associator_tensorComplexSection
    (W : X.C) (a b d j : ℤ) (h : a + b + d = j) (h' : a + (b + d) = j)
    (x : (A.X a).val.obj (op W)) (y : (B.X b).val.obj (op W)) (z : (D.X d).val.obj (op W)) :
    ((α_ A B D).hom.f j).val.app (op W)
        (tensorComplexSection X (a + b) d j h
          (tensorComplexSection X a b (a + b) rfl x y) z) =
      tensorComplexSection X a (b + d) j h' x
        (tensorComplexSection X b d (b + d) rfl y z) := by
  rw [tensorComplexSection_eq_ι₂₃ X A B D W a b d j h' x y z]
  refine (congrArg (((α_ A B D).hom.f j).val.app (op W))
    (tensorComplexSection_eq_ι₁₂ X A B D W a b d j h x y z)).trans ?_
  have e := val_app_apply_of_comp_eq_comp (ι₁₂_comp_associator_hom_f X A B D a b d j h) (op W)
    (moduleTensorSection X (op W) (((sheafTensor.{u, u, u, u, u} X.O).obj (A.X a)).obj (B.X b))
      (D.X d) (moduleTensorSection X (op W) (A.X a) (B.X b) x y) z)
  rw [moduleAssociator_moduleTensorSection] at e
  exact e

end Complexes

end WeakSheafification

/-- The associator `Tot(Tot(A ⊗_O F) ⊗_O B) ≅ Tot(A ⊗_O Tot(F ⊗_O B))` sends `(a ⊗ x) ⊗ b` to
`a ⊗ (x ⊗ b)`. -/
theorem tensorComplexAssociator_hom_tensorComplexSection (X : RingedSite.{u, u, u})
    [HasSheafify X.J AddCommGrpCat.{u}] [X.J.WEqualsLocallyBijective AddCommGrpCat.{u}]
    {A F B : CochainComplex (SheafOfModules.{u} (ringSheaf X.O)) ℤ} (t p r s q c : ℤ)
    (hs : t + p = s) (hq : p + r = q) (hc : s + r = c) (hc' : t + q = c) {W : X.C}
    (a : (A.X t).val.obj (op W)) (x : (F.X p).val.obj (op W)) (b : (B.X r).val.obj (op W)) :
    ((DCAG.SheafOfModules.DerivedTensorProduct.tensorComplexAssociator A F B).hom.f c).val.app
        (op W) (tensorComplexSection X s r c hc (tensorComplexSection X t p s hs a x) b) =
      tensorComplexSection X t q c hc' a (tensorComplexSection X p r q hq x b) := by
  subst hs hq
  exact associator_tensorComplexSection X A F B W t p r c hc hc' a x b

end AlgebraicGeometry.RingedSite

end
