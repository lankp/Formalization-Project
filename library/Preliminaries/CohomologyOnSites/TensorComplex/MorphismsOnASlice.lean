/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/Cohomology/TensorComplex/MorphismsOnASlice.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names, docstrings and proofs.
-/
module

public import Preliminaries.CohomologyOnSites.TensorComplex.MonoidalStructureOnPresheaves
public import Preliminaries.CohomologyOnSites.TensorComplex.Restriction

/-!
# Morphisms out of the restriction of a total tensor product to a slice site

Let `(C, O)` be a ringed site, `U` an object of `C`, and let `K`, `L` be complexes of `O`-modules.
A morphism of `O|_U`-modules out of `Tot(K ⊗_O L)^c|_U` is the same as a family of morphisms of
presheaves of modules out of `(K^t ⊗ L^r)|_U` for `t + r = c`. It is determined by its values on the
sections `k ⊗ l`.

## Main definitions

* `CategoryTheory.GradedObject.descMapObjOfPreserves`: morphisms out of the image of a coproduct
  under a functor that preserves it.
* `AlgebraicGeometry.RingedSite.overSheafTensorLift`: the morphism `(A ⊗_O B)|_U ⟶ N` induced by a
  morphism of presheaves `(A ⊗ B)|_U ⟶ N`.
* `AlgebraicGeometry.RingedSite.tensorComplexOverMk`: the morphism `Tot(K ⊗_O L)^c|_U ⟶ N` induced
  by a family of morphisms of presheaves `(K^t ⊗ L^r)|_U ⟶ N`.
* `AlgebraicGeometry.RingedSite.tensorComplexOverSection`: the section `k ⊗ l` of
  `Tot(K ⊗_O L)^c|_U`.

## Main results

* `AlgebraicGeometry.RingedSite.tensorComplexOverMk_section`: the value of `tensorComplexOverMk f`
  at `k ⊗ l`.
* `AlgebraicGeometry.RingedSite.tensorComplexOverSection_hom_ext`: morphisms that agree on the
  sections `k ⊗ l` are equal.

## References

* [Stacks Project, Tag 06YM](https://stacks.math.columbia.edu/tag/06YM)
* [Stacks Project, Tag 0A90](https://stacks.math.columbia.edu/tag/0A90)
* [Stacks Project, Tag 03EO](https://stacks.math.columbia.edu/tag/03EO)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits MonoidalCategory Opposite
open DCAG.SheafOfModules.Tensor DCAG.SheafOfModules.TensorLocalProperties

namespace CategoryTheory.GradedObject

variable {I J : Type*} {C D : Type*} [Category C] [Category D]
  (G : C ⥤ D) (Z : GradedObject I C) (p : I → J) [Z.HasMap p] (j : J)
  [PreservesColimit (Discrete.functor (Z.mapObjFun p j)) G]

/-- A functor that preserves the coproduct of the objects `Z i` with `p i = j` sends it to a
coproduct. -/
def isColimitMapCofanMapObj :
    IsColimit (Cofan.mk (G.obj (Z.mapObj p j))
      (fun i : p ⁻¹' {j} ↦ G.map (Z.ιMapObj p i.1 j i.2))) :=
  Limits.isColimitCofanMkObjOfIsColimit G _ _ (Z.isColimitCofanMapObj p j)

variable {A : D}

/-- The morphism `G(∐ Z i) ⟶ A` induced by a family of morphisms `G(Z i) ⟶ A`, where `i` runs
through the indices with `p i = j`. -/
def descMapObjOfPreserves (φ : ∀ (i : I) (_ : p i = j), G.obj (Z i) ⟶ A) :
    G.obj (Z.mapObj p j) ⟶ A :=
  Cofan.IsColimit.desc (isColimitMapCofanMapObj G Z p j) (fun ⟨i, hi⟩ ↦ φ i hi)

/-- The morphism `descMapObjOfPreserves φ` is `φ i` on `G(Z i)`. -/
lemma ι_descMapObjOfPreserves (φ : ∀ (i : I) (_ : p i = j), G.obj (Z i) ⟶ A)
    (i : I) (hi : p i = j) :
    G.map (Z.ιMapObj p i j hi) ≫ descMapObjOfPreserves G Z p j φ = φ i hi :=
  Cofan.IsColimit.fac (isColimitMapCofanMapObj G Z p j) _ ⟨i, hi⟩

/-- Two morphisms out of `G(∐ Z i)` that agree on every `G(Z i)` are equal. -/
lemma mapObj_ext_of_preserves {f g : G.obj (Z.mapObj p j) ⟶ A}
    (h : ∀ (i : I) (hi : p i = j),
      G.map (Z.ιMapObj p i j hi) ≫ f = G.map (Z.ιMapObj p i j hi) ≫ g) : f = g :=
  Cofan.IsColimit.hom_ext (isColimitMapCofanMapObj G Z p j) _ _ (fun ⟨i, hi⟩ ↦ h i hi)

end CategoryTheory.GradedObject

namespace AlgebraicGeometry.RingedSite

universe u

attribute [local instance] ringSheafSectionsCommRing presheafOfModulesMonoidalCategory
  ringSheafOverSectionsCommRing

variable (X : RingedSite.{u, u, u}) (U : X.C)
  [HasWeakSheafify X.J AddCommGrpCat.{u}] [X.J.WEqualsLocallyBijective AddCommGrpCat.{u}]

/-! ### The tensor product of two modules -/

/-- The restriction `(A ⊗ B)|_U ⟶ (A ⊗_O B)|_U` to `C/U` of the unit of sheafification. -/
def overSheafTensorUnit (A B : SheafOfModules.{u} (ringSheaf X.O)) :
    overPresheaf X U (A.val ⊗ B.val) ⟶
      ((((sheafTensor.{u, u, u, u, u} X.O).obj A).obj B).over U).val :=
  (overPresheafMap X U ((sheafificationAdjunction X.O).unit.app (A.val ⊗ B.val)) :
    overPresheaf X U (A.val ⊗ B.val) ⟶ (((sheafification X.O).obj (A.val ⊗ B.val)).over U).val)

/-- The morphism `(A ⊗ B)|_U ⟶ (A ⊗_O B)|_U` is locally injective. -/
instance isLocallyInjective_overSheafTensorUnit (A B : SheafOfModules.{u} (ringSheaf X.O)) :
    PresheafOfModules.IsLocallyInjective (X.J.over U) (overSheafTensorUnit X U A B) :=
  Presheaf.isLocallyInjective_whisker (X.J.over U) X.J (Over.forget U)
    ((PresheafOfModules.toPresheaf _).map ((sheafificationAdjunction X.O).unit.app _))

/-- The morphism `(A ⊗ B)|_U ⟶ (A ⊗_O B)|_U` is locally surjective. -/
instance isLocallySurjective_overSheafTensorUnit (A B : SheafOfModules.{u} (ringSheaf X.O)) :
    PresheafOfModules.IsLocallySurjective (X.J.over U) (overSheafTensorUnit X U A B) :=
  Presheaf.isLocallySurjective_whisker (X.J.over U) X.J (Over.forget U)
    ((PresheafOfModules.toPresheaf _).map ((sheafificationAdjunction X.O).unit.app _))

variable {X U}

section

variable {A B : SheafOfModules.{u} (ringSheaf X.O)}
  {N : SheafOfModules.{u} ((ringSheaf X.O).over U)}

/-- The morphism of sheaves `(A ⊗_O B)|_U ⟶ N` induced by a morphism of presheaves
`(A ⊗ B)|_U ⟶ N`. -/
def overSheafTensorLift (f : overPresheaf X U (A.val ⊗ B.val) ⟶ N.val) :
    (((sheafTensor.{u, u, u, u, u} X.O).obj A).obj B).over U ⟶ N :=
  ⟨(moduleHomEquivOfLocallyBijective (overSheafTensorUnit X U A B) N.isSheaf).symm f⟩

/-- The composite of `(A ⊗ B)|_U ⟶ (A ⊗_O B)|_U` and `overSheafTensorLift f` is `f`. -/
lemma overSheafTensorUnit_comp_overSheafTensorLift
    (f : overPresheaf X U (A.val ⊗ B.val) ⟶ N.val) :
    overSheafTensorUnit X U A B ≫ (overSheafTensorLift f).val = f :=
  (moduleHomEquivOfLocallyBijective (overSheafTensorUnit X U A B)
    N.isSheaf).apply_symm_apply f

end

/-! ### The total tensor product of two complexes -/

variable [(sheafTensor.{u, u, u, u, u} X.O).Additive]
  [∀ A, ((sheafTensor.{u, u, u, u, u} X.O).obj A).Additive]
  [∀ (K₁ K₂ : HomologicalComplex (SheafOfModules.{u} (ringSheaf.{u, u, u} X.O))
      (ComplexShape.up ℤ)),
    HomologicalComplex.HasMapBifunctor K₁ K₂ (sheafTensor.{u, u, u, u, u} X.O)
      (ComplexShape.up ℤ)]

variable (X U) in
/-- The restriction to `C/U` of the inclusion of `K^t ⊗_O L^r` into `Tot(K ⊗_O L)^c`. -/
abbrev tensorComplexOverι (K L : CochainComplex (SheafOfModules.{u} (ringSheaf X.O)) ℤ)
    (t r c : ℤ) (htr : t + r = c) :
    (((sheafTensor.{u, u, u, u, u} X.O).obj (K.X t)).obj (L.X r)).over U ⟶
      ((((tensorComplex.{u, u, u} X.O).obj K).obj L).X c).over U :=
  (HomologicalComplex.ιMapBifunctor
    (show CochainComplex (SheafOfModules.{u} (ringSheaf X.O)) ℤ from K)
    (show CochainComplex (SheafOfModules.{u} (ringSheaf X.O)) ℤ from L)
    (sheafTensor.{u, u, u, u, u} X.O) (ComplexShape.up ℤ) t r c (by simpa using htr)).over U

variable {K L : CochainComplex (SheafOfModules.{u} (ringSheaf X.O)) ℤ}
  {N : SheafOfModules.{u} ((ringSheaf X.O).over U)} {c : ℤ}

/-- The morphism `Tot(K ⊗_O L)^c|_U ⟶ N` induced by a family of morphisms
`(K^t ⊗_O L^r)|_U ⟶ N`. -/
def tensorComplexOverDesc
    (f : ∀ (t r : ℤ) (_ : t + r = c),
      (((sheafTensor.{u, u, u, u, u} X.O).obj (K.X t)).obj (L.X r)).over U ⟶ N) :
    ((((tensorComplex.{u, u, u} X.O).obj K).obj L).X c).over U ⟶ N :=
  GradedObject.descMapObjOfPreserves
    (show SheafOfModules.{u} (ringSheaf X.O) ⥤ SheafOfModules.{u} ((ringSheaf X.O).over U) from
      SheafOfModules.overFunctor.{u} (ringSheaf X.O) U)
    (sheafTensorBicomplex X K L).toGradedObject
    (ComplexShape.π (ComplexShape.up ℤ) (ComplexShape.up ℤ) (ComplexShape.up ℤ)) c
    (fun i hi ↦ f i.1 i.2 (by simpa using hi))

/-- The morphism `tensorComplexOverDesc f` is `f t r` on `(K^t ⊗_O L^r)|_U`. -/
lemma ι_tensorComplexOverDesc
    (f : ∀ (t r : ℤ) (_ : t + r = c),
      (((sheafTensor.{u, u, u, u, u} X.O).obj (K.X t)).obj (L.X r)).over U ⟶ N)
    (t r : ℤ) (htr : t + r = c) :
    tensorComplexOverι X U K L t r c htr ≫ tensorComplexOverDesc f = f t r htr :=
  GradedObject.ι_descMapObjOfPreserves
    (show SheafOfModules.{u} (ringSheaf X.O) ⥤ SheafOfModules.{u} ((ringSheaf X.O).over U) from
      SheafOfModules.overFunctor.{u} (ringSheaf X.O) U) (sheafTensorBicomplex X K L).toGradedObject
    (ComplexShape.π (ComplexShape.up ℤ) (ComplexShape.up ℤ) (ComplexShape.up ℤ)) c _ (t, r)
    (by simpa using htr)

/-- Two morphisms out of `Tot(K ⊗_O L)^c|_U` that agree on every `(K^t ⊗_O L^r)|_U` are equal. -/
lemma tensorComplexOver_hom_ext
    {φ ψ : ((((tensorComplex.{u, u, u} X.O).obj K).obj L).X c).over U ⟶ N}
    (h : ∀ (t r : ℤ) (htr : t + r = c),
      tensorComplexOverι X U K L t r c htr ≫ φ = tensorComplexOverι X U K L t r c htr ≫ ψ) :
    φ = ψ :=
  GradedObject.mapObj_ext_of_preserves _ (sheafTensorBicomplex X K L).toGradedObject
    (ComplexShape.π (ComplexShape.up ℤ) (ComplexShape.up ℤ) (ComplexShape.up ℤ)) c
    (fun i hi ↦ h i.1 i.2 (by simpa using hi))

/-- The morphism `Tot(K ⊗_O L)^c|_U ⟶ N` induced by a family of morphisms of presheaves
`(K^t ⊗ L^r)|_U ⟶ N`. -/
def tensorComplexOverMk
    (f : ∀ (t r : ℤ) (_ : t + r = c),
      overPresheaf X U ((K.X t).val ⊗ (L.X r).val) ⟶ N.val) :
    ((((tensorComplex.{u, u, u} X.O).obj K).obj L).X c).over U ⟶ N :=
  tensorComplexOverDesc (fun t r htr ↦ overSheafTensorLift (f t r htr))

/-- The morphism `tensorComplexOverMk f` is induced by `f t r` on `(K^t ⊗_O L^r)|_U`. -/
lemma ι_tensorComplexOverMk
    (f : ∀ (t r : ℤ) (_ : t + r = c),
      overPresheaf X U ((K.X t).val ⊗ (L.X r).val) ⟶ N.val)
    (t r : ℤ) (htr : t + r = c) :
    tensorComplexOverι X U K L t r c htr ≫ tensorComplexOverMk f =
      overSheafTensorLift (f t r htr) :=
  ι_tensorComplexOverDesc _ t r htr

/-- The section `k ⊗ l` of `Tot(K ⊗_O L)^c|_U` over an object `g : W ⟶ U` of `C/U`, for sections `k`
of `K^t` and `l` of `L^r` over `W`. -/
def tensorComplexOverSection (t r c : ℤ) (htr : t + r = c) {W : X.C} (g : W ⟶ U)
    (k : (K.X t).val.obj (op W)) (l : (L.X r).val.obj (op W)) :
    ((((tensorComplex.{u, u, u} X.O).obj K).obj L).X c).over U |>.val.obj (op (Over.mk g)) :=
  (tensorComplexOverι X U K L t r c htr).val.app (op (Over.mk g))
    ((overSheafTensorUnit X U (K.X t) (L.X r)).app (op (Over.mk g))
      (k ⊗ₜ[(ringSheaf X.O).obj.obj (op W)] l))

/-- The morphism `tensorComplexOverMk f` sends the section `k ⊗ l` to `f t r (k ⊗ l)`. -/
lemma tensorComplexOverMk_section
    (f : ∀ (t r : ℤ) (_ : t + r = c),
      overPresheaf X U ((K.X t).val ⊗ (L.X r).val) ⟶ N.val)
    (t r : ℤ) (htr : t + r = c) {W : X.C} (g : W ⟶ U)
    (k : (K.X t).val.obj (op W)) (l : (L.X r).val.obj (op W)) :
    (tensorComplexOverMk f).val.app (op (Over.mk g))
        (tensorComplexOverSection t r c htr g k l) =
      (f t r htr).app (op (Over.mk g)) (k ⊗ₜ[(ringSheaf X.O).obj.obj (op W)] l) := by
  have h := congrArg (fun z ↦ z.app (op (Over.mk g))
    (k ⊗ₜ[(ringSheaf X.O).obj.obj (op W)] l))
    (overSheafTensorUnit_comp_overSheafTensorLift (f t r htr))
  rw [← ι_tensorComplexOverMk] at h
  simp only [SheafOfModules.comp_val, PresheafOfModules.comp_app] at h
  exact h

/-- Two morphisms out of `Tot(K ⊗_O L)^c|_U` that agree on the sections `k ⊗ l` are equal. -/
lemma tensorComplexOverSection_hom_ext
    {φ ψ : ((((tensorComplex.{u, u, u} X.O).obj K).obj L).X c).over U ⟶ N}
    (h : ∀ (t r : ℤ) (htr : t + r = c) (W : X.C) (g : W ⟶ U)
      (k : (K.X t).val.obj (op W)) (l : (L.X r).val.obj (op W)),
      φ.val.app (op (Over.mk g)) (tensorComplexOverSection t r c htr g k l) =
        ψ.val.app (op (Over.mk g)) (tensorComplexOverSection t r c htr g k l)) :
    φ = ψ :=
  tensorComplexOver_hom_ext fun t r htr ↦
    hom_ext_of_locallyBijective (overSheafTensorUnit X U (K.X t) (L.X r)) <|
      PresheafOfModules.hom_ext fun V ↦
        ModuleCat.MonoidalCategory.tensor_ext fun k l ↦ h t r htr V.unop.left V.unop.hom k l

end AlgebraicGeometry.RingedSite

end
