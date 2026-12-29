/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/Cohomology/TensorComplex/AssociatorSections.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: names of modules.
-/
module

public import Preliminaries.CohomologyOnSites.DerivedTensor.AssociativityGeneral
public import Preliminaries.CohomologyOnSites.InternalHom.EvaluationMorphism
public import Preliminaries.CohomologyOnSites.TensorComplex.LocalSections
public import Preliminaries.ModulesOnSites.Sheaf.MonoidalStrictSheafTensorAgree
public import Preliminaries.ModulesOnSites.Sheaf.TensorAssociatorSections
public import Preliminaries.ModulesOnSites.Sheaf.TensorEncodings

/-!
# The associator of total tensor complexes on local pure tensors

Let `(C, O)` be a ringed site and `A`, `F`, `B` complexes of `O`-modules. The associator
`Tot(Tot(A ⊗_O F) ⊗_O B) ≅ Tot(A ⊗_O Tot(F ⊗_O B))` of the monoidal structure on complexes
re-brackets local pure tensors with no sign: `(a ⊗ x) ⊗ b ↦ a ⊗ (x ⊗ b)`.

## Main results

* `AlgebraicGeometry.RingedSite.ι_tensorComplexAssociator_hom`: the associator on a summand
  `(A^t ⊗ F^p) ⊗ B^r`, as a morphism of sheaves of `O`-modules.
* `AlgebraicGeometry.RingedSite.tensorComplexAssociator_hom_tensorComplexSection`: the associator
  on a local pure tensor.

## Implementation notes

The computation on local pure tensors is carried out with the unit of
`DCAG.SheafOfModules.Tensor.sheafificationForgetAdjunction`, whose values are sections of the
underlying presheaf `((DCAG.SheafOfModules.Tensor.sheafification R).obj P).val`, the spelling in
which `⊗_O` and its maps act on sections; the local pure tensors themselves are built from the
unit of `DCAG.SheafOfModules.Tensor.sheafificationAdjunction`, and the two agree on sections
(`DCAG.SheafOfModules.Tensor.sheafificationForgetAdjunction_unit_app_app_apply`). The
associator of `SheafOfModules.monoidalCategorySheafTensor` is evaluated through its agreement
`SheafOfModules.associator_eq_strict` with the associator of
`DCAG.SheafOfModules.Strict.monoidalCategory`, whose section formula is
`DCAG.SheafOfModules.associator_hom_val_app_tmul`.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits MonoidalCategory Opposite

namespace AlgebraicGeometry.RingedSite

universe u

variable (X : RingedSite.{u, u, u})
  [HasSheafify X.J AddCommGrpCat.{u}] [X.J.WEqualsLocallyBijective AddCommGrpCat.{u}]

attribute [local instance] ringSheafSectionsCommRing presheafOfModulesMonoidalCategory
  _root_.SheafOfModules.monoidalCategorySheafTensor

variable (A F B :
  CochainComplex (SheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf X.O)) ℤ)

/-- **The associator of total tensor complexes on a summand.** On `(A^t ⊗_O F^p) ⊗_O B^r` it is
the associator of sheaves of `O`-modules followed by the inclusion of the summand
`A^t ⊗_O (F^p ⊗_O B^r)`. -/
theorem ι_tensorComplexAssociator_hom (t p r s q c : ℤ)
    (hs : ComplexShape.π (ComplexShape.up ℤ) (ComplexShape.up ℤ) (ComplexShape.up ℤ) (t, p) = s)
    (hq : ComplexShape.π (ComplexShape.up ℤ) (ComplexShape.up ℤ) (ComplexShape.up ℤ) (p, r) = q)
    (hc : ComplexShape.π (ComplexShape.up ℤ) (ComplexShape.up ℤ) (ComplexShape.up ℤ) (s, r) = c)
    (hc' : ComplexShape.π (ComplexShape.up ℤ) (ComplexShape.up ℤ) (ComplexShape.up ℤ)
      (t, q) = c) :
    ((DCAG.SheafOfModules.Tensor.sheafTensor X.O).map
        (HomologicalComplex.ιMapBifunctor A F (DCAG.SheafOfModules.Tensor.sheafTensor X.O)
          (ComplexShape.up ℤ) t p s hs)).app (B.X r) ≫
      HomologicalComplex.ιMapBifunctor
        (((DCAG.SheafOfModules.Tensor.tensorComplex X.O).obj A).obj F) B
        (DCAG.SheafOfModules.Tensor.sheafTensor X.O) (ComplexShape.up ℤ) s r c hc ≫
      (DCAG.SheafOfModules.DerivedTensorProduct.tensorComplexAssociator A F B).hom.f c =
    (α_ (A.X t) (F.X p) (B.X r)).hom ≫
      ((DCAG.SheafOfModules.Tensor.sheafTensor X.O).obj (A.X t)).map
        (HomologicalComplex.ιMapBifunctor F B (DCAG.SheafOfModules.Tensor.sheafTensor X.O)
          (ComplexShape.up ℤ) p r q hq) ≫
      HomologicalComplex.ιMapBifunctor A
        (((DCAG.SheafOfModules.Tensor.tensorComplex X.O).obj F).obj B)
        (DCAG.SheafOfModules.Tensor.sheafTensor X.O) (ComplexShape.up ℤ) t q c hc' := by
  have h1 := HomologicalComplex.mapBifunctor₁₂.ι_eq (DCAG.SheafOfModules.Tensor.sheafTensor X.O)
    (DCAG.SheafOfModules.Tensor.sheafTensor X.O) A F B (ComplexShape.up ℤ) (ComplexShape.up ℤ)
    t p r s c hs hc
  have h2 := HomologicalComplex.mapBifunctor₂₃.ι_eq (DCAG.SheafOfModules.Tensor.sheafTensor X.O)
    (DCAG.SheafOfModules.Tensor.sheafTensor X.O) A F B (ComplexShape.up ℤ) (ComplexShape.up ℤ)
    (ComplexShape.up ℤ) t p r q c hq hc'
  refine (Category.assoc _ _ _).symm.trans ?_
  refine (congrArg (fun φ => φ ≫ (DCAG.SheafOfModules.DerivedTensorProduct.tensorComplexAssociator
    A F B).hom.f c) h1.symm).trans ?_
  refine (HomologicalComplex.ι_mapBifunctorAssociatorX_hom
    (F₁₂ := DCAG.SheafOfModules.Tensor.sheafTensor X.O)
    (G := DCAG.SheafOfModules.Tensor.sheafTensor X.O)
    (F := DCAG.SheafOfModules.Tensor.sheafTensor X.O)
    (G₂₃ := DCAG.SheafOfModules.Tensor.sheafTensor X.O)
    (curriedAssociatorNatIso _) A F B (ComplexShape.up ℤ) (ComplexShape.up ℤ) (ComplexShape.up ℤ)
    t p r c _).trans ?_
  exact congrArg (fun φ => (α_ (A.X t) (F.X p) (B.X r)).hom ≫ φ) h2

variable {A F B}

/-- Naturality, on sections, of the unit of
`DCAG.SheafOfModules.Tensor.sheafificationForgetAdjunction`, the sealed sheafification with
the plain forgetful functor as right adjoint. -/
private lemma forgetUnit_naturality_apply
    {P Q : PresheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf X.O).obj} (φ : P ⟶ Q)
    (U : X.Cᵒᵖ) (x : P.obj U) :
    ((DCAG.SheafOfModules.Tensor.sheafification X.O).map φ).val.app U
        (((DCAG.SheafOfModules.Tensor.sheafificationForgetAdjunction X.O).unit.app P).app U x) =
      ((DCAG.SheafOfModules.Tensor.sheafificationForgetAdjunction X.O).unit.app Q).app U
        (φ.app U x) :=
  congrArg (fun z ↦ z.app U x)
    ((DCAG.SheafOfModules.Tensor.sheafificationForgetAdjunction X.O).unit.naturality φ).symm

/-- The local pure tensor is the inclusion of the summand applied to the image of the pure tensor
under the unit of `DCAG.SheafOfModules.Tensor.sheafificationAdjunction`: this is its
definition. -/
private lemma tensorComplexSection_eq_unit {K L :
      CochainComplex (SheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf X.O)) ℤ}
    (t r c : ℤ) (htr : t + r = c) {W : X.C}
    (k : (K.X t).val.obj (op W)) (l : (L.X r).val.obj (op W)) :
    tensorComplexSection X t r c htr k l =
      (HomologicalComplex.ιMapBifunctor K L (DCAG.SheafOfModules.Tensor.sheafTensor X.O)
          (ComplexShape.up ℤ) t r c (by simpa using htr)).val.app (op W)
        (((DCAG.SheafOfModules.Tensor.sheafificationAdjunction X.O).unit.app
          ((K.X t).val ⊗ (L.X r).val)).app (op W)
            (k ⊗ₜ[(DCAG.SheafOfModules.Tensor.ringSheaf X.O).obj.obj (op W)] l)) := rfl

/-- The local pure tensor is the inclusion of the summand applied to the image of the pure tensor
under the unit of `DCAG.SheafOfModules.Tensor.sheafificationForgetAdjunction`. -/
private lemma tensorComplexSection_eq_forgetUnit {K L :
      CochainComplex (SheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf X.O)) ℤ}
    (t r c : ℤ) (htr : t + r = c) {W : X.C}
    (k : (K.X t).val.obj (op W)) (l : (L.X r).val.obj (op W)) :
    tensorComplexSection X t r c htr k l =
      (HomologicalComplex.ιMapBifunctor K L (DCAG.SheafOfModules.Tensor.sheafTensor X.O)
          (ComplexShape.up ℤ) t r c (by simpa using htr)).val.app (op W)
        (((DCAG.SheafOfModules.Tensor.sheafificationForgetAdjunction X.O).unit.app
          ((K.X t).val ⊗ (L.X r).val)).app (op W)
            (k ⊗ₜ[(DCAG.SheafOfModules.Tensor.ringSheaf X.O).obj.obj (op W)] l)) :=
  (tensorComplexSection_eq_unit X t r c htr k l).trans
    (congrArg ((HomologicalComplex.ιMapBifunctor K L (DCAG.SheafOfModules.Tensor.sheafTensor X.O)
      (ComplexShape.up ℤ) t r c (by simpa using htr)).val.app (op W))
      (DCAG.SheafOfModules.Tensor.sheafificationForgetAdjunction_unit_app_app_apply X.O
        ((K.X t).val ⊗ (L.X r).val) (op W)
          (k ⊗ₜ[(DCAG.SheafOfModules.Tensor.ringSheaf X.O).obj.obj (op W)] l))).symm

section Units

variable {M M' N N' P : SheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf X.O)}
  {W : X.C}

/-- The unit of the sheafification carries a pure tensor `f(m) ⊗ n` to the image of the class of
`m ⊗ n` under `f ⊗_O N`. -/
private lemma forgetUnit_map_tmul (f : M ⟶ M') (m : M.val.obj (op W)) (n : N.val.obj (op W)) :
    ((DCAG.SheafOfModules.Tensor.sheafificationForgetAdjunction X.O).unit.app
        (M'.val ⊗ N.val)).app (op W)
        (f.val.app (op W) m ⊗ₜ[(DCAG.SheafOfModules.Tensor.ringSheaf X.O).obj.obj (op W)] n) =
      (((DCAG.SheafOfModules.Tensor.sheafTensor X.O).map f).app N).val.app (op W)
        (((DCAG.SheafOfModules.Tensor.sheafificationForgetAdjunction X.O).unit.app
          (M.val ⊗ N.val)).app (op W)
            (m ⊗ₜ[(DCAG.SheafOfModules.Tensor.ringSheaf X.O).obj.obj (op W)] n)) :=
  (forgetUnit_naturality_apply X (f.val ▷ N.val) (op W)
    (m ⊗ₜ[(DCAG.SheafOfModules.Tensor.ringSheaf X.O).obj.obj (op W)] n)).symm

/-- The unit of the sheafification carries a pure tensor `m ⊗ g(n)` to the image of the class of
`m ⊗ n` under `M ⊗_O g`. -/
private lemma forgetUnit_tmul_map (g : N ⟶ N') (m : M.val.obj (op W)) (n : N.val.obj (op W)) :
    ((DCAG.SheafOfModules.Tensor.sheafificationForgetAdjunction X.O).unit.app
        (M.val ⊗ N'.val)).app (op W)
        (m ⊗ₜ[(DCAG.SheafOfModules.Tensor.ringSheaf X.O).obj.obj (op W)] g.val.app (op W) n) =
      (((DCAG.SheafOfModules.Tensor.sheafTensor X.O).obj M).map g).val.app (op W)
        (((DCAG.SheafOfModules.Tensor.sheafificationForgetAdjunction X.O).unit.app
          (M.val ⊗ N.val)).app (op W)
            (m ⊗ₜ[(DCAG.SheafOfModules.Tensor.ringSheaf X.O).obj.obj (op W)] n)) :=
  (forgetUnit_naturality_apply X (M.val ◁ g.val) (op W)
    (m ⊗ₜ[(DCAG.SheafOfModules.Tensor.ringSheaf X.O).obj.obj (op W)] n)).symm

/-- The associator of sheaves of `O`-modules on an iterated sheafified pure tensor. -/
private lemma associator_hom_forgetUnit_tmul
    (m : M.val.obj (op W)) (n : N.val.obj (op W)) (p : P.val.obj (op W)) :
    (α_ M N P).hom.val.app (op W)
      (((DCAG.SheafOfModules.Tensor.sheafificationForgetAdjunction X.O).unit.app
        ((((DCAG.SheafOfModules.Tensor.sheafTensor X.O).obj M).obj N).val ⊗ P.val)).app (op W)
        (((DCAG.SheafOfModules.Tensor.sheafificationForgetAdjunction X.O).unit.app
          (M.val ⊗ N.val)).app (op W)
            (m ⊗ₜ[(DCAG.SheafOfModules.Tensor.ringSheaf X.O).obj.obj (op W)] n)
          ⊗ₜ[(DCAG.SheafOfModules.Tensor.ringSheaf X.O).obj.obj (op W)] p)) =
      ((DCAG.SheafOfModules.Tensor.sheafificationForgetAdjunction X.O).unit.app
        (M.val ⊗ (((DCAG.SheafOfModules.Tensor.sheafTensor X.O).obj N).obj P).val)).app (op W)
        (m ⊗ₜ[(DCAG.SheafOfModules.Tensor.ringSheaf X.O).obj.obj (op W)]
          ((DCAG.SheafOfModules.Tensor.sheafificationForgetAdjunction X.O).unit.app
            (N.val ⊗ P.val)).app (op W)
              (n ⊗ₜ[(DCAG.SheafOfModules.Tensor.ringSheaf X.O).obj.obj (op W)] p)) := by
  rw [_root_.SheafOfModules.associator_eq_strict]
  exact DCAG.SheafOfModules.associator_hom_val_app_tmul X.O.obj
    (DCAG.SheafOfModules.TensorEncodings.isSheaf_structureRingPresheaf X.O) M N P (op W) m n p

end Units

/-- **The associator of total tensor complexes on local pure tensors**:
`(a ⊗ x) ⊗ b ↦ a ⊗ (x ⊗ b)`, with no sign. -/
theorem tensorComplexAssociator_hom_tensorComplexSection (t p r s q c : ℤ) (hs : t + p = s)
    (hq : p + r = q) (hc : s + r = c) (hc' : t + q = c) {W : X.C}
    (a : (A.X t).val.obj (op W)) (x : (F.X p).val.obj (op W)) (b : (B.X r).val.obj (op W)) :
    ((DCAG.SheafOfModules.DerivedTensorProduct.tensorComplexAssociator A F B).hom.f c).val.app
        (op W) (tensorComplexSection X s r c hc (tensorComplexSection X t p s hs a x) b) =
      tensorComplexSection X t q c hc' a (tensorComplexSection X p r q hq x b) := by
  rw [tensorComplexSection_eq_forgetUnit X s r c hc, tensorComplexSection_eq_forgetUnit X t p s hs,
    tensorComplexSection_eq_forgetUnit X t q c hc', tensorComplexSection_eq_forgetUnit X p r q hq]
  refine (congrArg (fun y ↦
    ((DCAG.SheafOfModules.DerivedTensorProduct.tensorComplexAssociator A F B).hom.f c).val.app
      (op W) ((HomologicalComplex.ιMapBifunctor
        (((DCAG.SheafOfModules.Tensor.tensorComplex X.O).obj A).obj F) B
        (DCAG.SheafOfModules.Tensor.sheafTensor X.O) (ComplexShape.up ℤ) s r c
        (by simpa using hc)).val.app (op W) y))
    (forgetUnit_map_tmul X (HomologicalComplex.ιMapBifunctor A F
      (DCAG.SheafOfModules.Tensor.sheafTensor X.O) (ComplexShape.up ℤ) t p s
        (by simpa using hs)) _ b)).trans
    (Eq.trans ?_ (congrArg (fun y ↦ (HomologicalComplex.ιMapBifunctor A
      (((DCAG.SheafOfModules.Tensor.tensorComplex X.O).obj F).obj B)
      (DCAG.SheafOfModules.Tensor.sheafTensor X.O) (ComplexShape.up ℤ) t q c
        (by simpa using hc')).val.app (op W) y)
      (forgetUnit_tmul_map X (HomologicalComplex.ιMapBifunctor F B
        (DCAG.SheafOfModules.Tensor.sheafTensor X.O) (ComplexShape.up ℤ) p r q
          (by simpa using hq)) a _)).symm)
  rw [← associator_hom_forgetUnit_tmul]
  exact PresheafOfModules.hom_congr_apply' (congrArg SheafOfModules.Hom.val
    (ι_tensorComplexAssociator_hom X A F B t p r s q c (by simpa using hs) (by simpa using hq)
      (by simpa using hc) (by simpa using hc'))) (op W) _

end AlgebraicGeometry.RingedSite

end
