/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/Cohomology/TensorComplex/TotalComplex.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Preliminaries.CohomologyOnSites.TensorComplex.MonoidalStructureOnPresheaves

/-!
# The total tensor product of complexes of modules on a ringed site

Let `(C, O)` be a ringed site and let `A`, `B` be complexes of `O`-modules. The total tensor product
`Tot(A ⊗_O B)` is the sheafification of the total complex of the double complex with the presheaf
tensor products `A^t ⊗ B^r` as terms.

## Main definitions

* `AlgebraicGeometry.RingedSite.tensorTotalPresheaf`: the total complex of the presheaf tensor
  products, with its summands `AlgebraicGeometry.RingedSite.tensorTotalPresheafTerm` and their
  inclusions `AlgebraicGeometry.RingedSite.ιTensorTotalPresheaf`.
* `AlgebraicGeometry.RingedSite.tensorTotal`, `AlgebraicGeometry.RingedSite.tensorTotalMap`: the
  complex `Tot(A ⊗_O B)` and its functoriality.
* `AlgebraicGeometry.RingedSite.tensorTotalSection`: the section `a ⊗ b` of `Tot(A ⊗_O B)`.
* `AlgebraicGeometry.RingedSite.sheafifyLift`: the morphism out of the sheafification of a complex
  of presheaves of modules that a morphism to a complex of sheaves induces.

## References

* [Stacks Project, Tag 06YM](https://stacks.math.columbia.edu/tag/06YM)
* [Stacks Project, Tag 0A92](https://stacks.math.columbia.edu/tag/0A92)
-/

@[expose] public section

open CategoryTheory MonoidalCategory Opposite

universe u

namespace AlgebraicGeometry.RingedSite

variable (X : RingedSite.{u, u, u})

attribute [local instance] ringSheafSectionsCommRing presheafOfModulesMonoidalCategory
  curriedTensorPreservesZeroMorphisms curriedTensorObjPreservesZeroMorphisms

/-- The complex of presheaves of modules underlying a complex of sheaves of modules. -/
noncomputable abbrev underlyingPresheafComplex
    (K : CochainComplex (SheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf X.O)) ℤ) :
    CochainComplex (PresheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf X.O).obj) ℤ :=
  ((SheafOfModules.forget.{u} (DCAG.SheafOfModules.Tensor.ringSheaf X.O)).mapHomologicalComplex
    (ComplexShape.up ℤ)).obj K

/-- The total complex of the double complex with the presheaf tensor products `A^t ⊗ B^r` as
terms. -/
noncomputable abbrev tensorTotalPresheaf
    (A B : CochainComplex (SheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf X.O)) ℤ) :
    CochainComplex (PresheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf X.O).obj) ℤ :=
  HomologicalComplex.mapBifunctor (underlyingPresheafComplex X A) (underlyingPresheafComplex X B)
    (curriedTensor (PresheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf X.O).obj))
    (ComplexShape.up ℤ)

/-- The presheaf tensor product `A^t ⊗ B^r`. -/
noncomputable abbrev tensorTotalPresheafTerm
    (A B : CochainComplex (SheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf X.O)) ℤ)
    (t r : ℤ) :
    PresheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf X.O).obj :=
  ((curriedTensor (PresheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf X.O).obj)).obj
      ((underlyingPresheafComplex X A).X t)).obj ((underlyingPresheafComplex X B).X r)

/-- The inclusion of the summand `A^t ⊗ B^r` into the term of degree `c = t + r` of
`tensorTotalPresheaf`. -/
noncomputable abbrev ιTensorTotalPresheaf
    (A B : CochainComplex (SheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf X.O)) ℤ)
    (t r c : ℤ) (h : t + r = c) :
    tensorTotalPresheafTerm X A B t r ⟶ (tensorTotalPresheaf X A B).X c :=
  HomologicalComplex.ιMapBifunctor (underlyingPresheafComplex X A) (underlyingPresheafComplex X B)
    (curriedTensor (PresheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf X.O).obj))
    (ComplexShape.up ℤ) t r c
    (show ComplexShape.π (ComplexShape.up ℤ) (ComplexShape.up ℤ) (ComplexShape.up ℤ) (t, r) = c by
      simpa using h)

/-- The total tensor product `Tot(A ⊗_O B)` of two complexes of sheaves of modules: the
sheafification of `tensorTotalPresheaf`. -/
noncomputable abbrev tensorTotal
    (A B : CochainComplex (SheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf X.O)) ℤ) :
    CochainComplex (SheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf X.O)) ℤ :=
  ((PresheafOfModules.sheafification
    (𝟙 (DCAG.SheafOfModules.Tensor.ringSheaf X.O).obj)).mapHomologicalComplex
    (ComplexShape.up ℤ)).obj (tensorTotalPresheaf X A B)

/-- The morphism `Tot(A ⊗_O B) ⟶ Tot(A' ⊗_O B')` induced by morphisms `A ⟶ A'` and `B ⟶ B'`. -/
noncomputable abbrev tensorTotalMap
    {A A' B B' : CochainComplex (SheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf X.O)) ℤ}
    (f : A ⟶ A') (g : B ⟶ B') :
    tensorTotal X A B ⟶ tensorTotal X A' B' :=
  ((PresheafOfModules.sheafification
    (𝟙 (DCAG.SheafOfModules.Tensor.ringSheaf X.O).obj)).mapHomologicalComplex
    (ComplexShape.up ℤ)).map
      (HomologicalComplex.mapBifunctorMap
        (((SheafOfModules.forget.{u}
          (DCAG.SheafOfModules.Tensor.ringSheaf X.O)).mapHomologicalComplex
          (ComplexShape.up ℤ)).map f)
        (((SheafOfModules.forget.{u}
          (DCAG.SheafOfModules.Tensor.ringSheaf X.O)).mapHomologicalComplex
          (ComplexShape.up ℤ)).map g)
        (curriedTensor (PresheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf X.O).obj))
        (ComplexShape.up ℤ))

/-- The section `a ⊗ b` of `Tot(A ⊗_O B)^(t + r)` over `U` given by sections `a` of `A^t` and `b` of
`B^r`. -/
noncomputable abbrev tensorTotalSection
    (A B : CochainComplex (SheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf X.O)) ℤ)
    (U : X.C) (t r : ℤ)
    (a : (A.X t).val.obj (op U)) (b : (B.X r).val.obj (op U)) :
    ((tensorTotal X A B).X (t + r)).val.obj (op U) :=
  (((PresheafOfModules.sheafificationAdjunction
    (𝟙 (DCAG.SheafOfModules.Tensor.ringSheaf X.O).obj)).unit.app
    ((tensorTotalPresheaf X A B).X (t + r))).app (op U))
    ((ιTensorTotalPresheaf X A B t r (t + r) rfl).app (op U)
      (a ⊗ₜ[(DCAG.SheafOfModules.Tensor.ringSheaf X.O).obj.obj (op U)] b))

/-- The morphism of complexes `A^# ⟶ B` induced by a morphism `A ⟶ B` from a complex of presheaves
of modules to a complex of sheaves of modules. -/
noncomputable def sheafifyLift
    {A : CochainComplex (PresheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf X.O).obj) ℤ}
    {B : CochainComplex (SheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf X.O)) ℤ}
    (f : A ⟶ underlyingPresheafComplex X B) :
    ((PresheafOfModules.sheafification
      (𝟙 (DCAG.SheafOfModules.Tensor.ringSheaf X.O).obj)).mapHomologicalComplex
      (ComplexShape.up ℤ)).obj A ⟶ B where
  f n := ((PresheafOfModules.sheafificationAdjunction
    (𝟙 (DCAG.SheafOfModules.Tensor.ringSheaf X.O).obj)).homEquiv _ _).symm
    (f.f n)
  comm' i j _ :=
    (Adjunction.homEquiv_naturality_right_square
      (PresheafOfModules.sheafificationAdjunction
        (𝟙 (DCAG.SheafOfModules.Tensor.ringSheaf X.O).obj))
      (A.d i j) (f.f j) (f.f i) (B.d i j) (f.comm i j).symm).symm

/-- The composite of the unit `A^n ⟶ (A^#)^n` with `sheafifyLift f` is `f`. -/
lemma sheafifyLift_unit
    {A : CochainComplex (PresheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf X.O).obj) ℤ}
    {B : CochainComplex (SheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf X.O)) ℤ}
    (f : A ⟶ underlyingPresheafComplex X B) (n : ℤ) :
    (PresheafOfModules.sheafificationAdjunction
      (𝟙 (DCAG.SheafOfModules.Tensor.ringSheaf X.O).obj)).unit.app (A.X n) ≫
        ((sheafifyLift X f).f n).val = f.f n :=
  ((PresheafOfModules.sheafificationAdjunction
    (𝟙 (DCAG.SheafOfModules.Tensor.ringSheaf X.O).obj)).homEquiv _ _).apply_symm_apply
    (f.f n)

/-- The morphism `sheafifyLift f` sends the image of a section `x` of `A^n` to `f(x)`. -/
lemma sheafifyLift_unit_apply
    {A : CochainComplex (PresheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf X.O).obj) ℤ}
    {B : CochainComplex (SheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf X.O)) ℤ}
    (f : A ⟶ underlyingPresheafComplex X B) (n : ℤ) (U : X.Cᵒᵖ) (x : (A.X n).obj U) :
    ((sheafifyLift X f).f n).val.app U
        (((PresheafOfModules.sheafificationAdjunction
          (𝟙 (DCAG.SheafOfModules.Tensor.ringSheaf X.O).obj)).unit.app
          (A.X n)).app U x) = (f.f n).app U x :=
  congrArg (fun g ↦ g.app U x) (sheafifyLift_unit X f n)

end AlgebraicGeometry.RingedSite

end
