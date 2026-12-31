/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/TwistMultTransport/Structural.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs.
-/
module

public import SchemeTheory.ConstructionsOfSchemes.ChartTransNonNested.TwistSectionOn
public import SchemeTheory.ConstructionsOfSchemes.ProjInclusionDegreeSection.Basic
public import SchemeTheory.ConstructionsOfSchemes.ProjMapCard.Multiplication
public import SchemeTheory.ConstructionsOfSchemes.TwistTensor.Basic

/-!
# The isomorphism `(f ≫ g)^* ≅ f^* g^*` is monoidal

For modules `P` and `Q` on a scheme `Z` and morphisms `f : X ⟶ Y`, `g : Y ⟶ Z`, the
isomorphism `(f ≫ g)^* ≅ f^* g^*` is compatible with the comparisons `h^*(P ⊗ Q) ≅ h^*P ⊗ h^*Q` of
[Stacks, Tag 01CD].

## Main results

* `DCAG.AlgebraicGeometry.TwistMultTransport.comparison_pullbackComp`
* `DCAG.AlgebraicGeometry.TwistMultTransport.comparison_pullbackComp_hom`

## References

* [Stacks Project, Tag 01CD](https://stacks.math.columbia.edu/tag/01CD)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite
open DCAG.RingedSpace PresheafOfModules RingedSpaceModuleAdjunction
open DCAG.AlgebraicGeometry.ProjMapCard DCAG.AlgebraicGeometry.PullbackUnit
open scoped TensorProduct

namespace DCAG.AlgebraicGeometry.TwistMultTransport

attribute [local implicit_reducible] TopCat.Presheaf.IsSheaf

universe u

variable {X Y Z : Scheme.{u}}

/-- The value of a composite of two morphisms on a section, given the value of the first. -/
private theorem sheaf_comp_apply_eq {Site : Type*} [Category Site]
    {topology : GrothendieckTopology Site} {coefficient : Sheaf topology RingCat.{u}}
    {source middle target : SheafOfModules.{u} coefficient}
    (first : source ⟶ middle) (second : middle ⟶ target) (openSet : Siteᵒᵖ)
    (sectionValue : source.val.obj openSet) (value : middle.val.obj openSet)
    (hypothesis : Hom.app first.val openSet sectionValue = value) :
    Hom.app (first ≫ second).val openSet sectionValue = Hom.app second.val openSet value :=
  congrArg (fun element ↦ Hom.app second.val openSet element) hypothesis

/-! ### The Tag 01CD comparison against the structural isomorphisms -/

/-- The image of `a ⊗ b` in the sections of the tensor product sheaf. -/
private abbrev unitTmul (T : RingedSpace.{u, u}) (A B : SheafOfModules.{u} (structureRingSheaf T))
    (U : Opens T.carrier) (a : A.val.obj (op U)) (b : B.val.obj (op U)) :
    ((Functor.uncurry.obj (DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u}
      ⟨T.presheaf, T.IsSheaf⟩)).obj (A, B)).val.obj (op U) :=
  Hom.app ((DCAG.SheafOfModules.Tensor.sheafificationAdjunction ⟨T.presheaf, T.IsSheaf⟩).unit.app
    (PresheafOfModules.tensorObj (O := T.presheaf) A.val B.val)) (op U) (a ⊗ₜ b)

/-- The left side of `comparison_pullbackComp` on the image of `x ⊗ y`. -/
private theorem comparison_pullbackComp_unit_left (f : X ⟶ Y) (g : Y ⟶ Z)
    (P Q : SheafOfModules.{u} (structureRingSheaf Z.toRingedSpace))
    (W : Opens Z.carrier) (x : P.val.obj (op W)) (y : Q.val.obj (op W)) :
    Hom.app ((DCAG.PullbackTensorIso.pullbackTensorIso
            (f ≫ g).toLRSHom.toShHom).hom.app (P, Q) ≫
          ((Functor.uncurry.obj (DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u}
              ⟨((X.toRingedSpace)).presheaf, ((X.toRingedSpace)).IsSheaf⟩)).map (X :=
              ((Scheme.Modules.pullback (f ≫ g)).obj P, (Scheme.Modules.pullback (f ≫ g)).obj Q))
              (Y := ((Scheme.Modules.pullback f).obj ((Scheme.Modules.pullback g).obj P),
              (Scheme.Modules.pullback f).obj ((Scheme.Modules.pullback g).obj Q)))
              ((((Scheme.Modules.pullbackComp f g).inv.app P),
              ((Scheme.Modules.pullbackComp f g).inv.app Q)) : (_, _) ⟶ (_, _)))).val
        (op ((opensMap (f ≫ g).toLRSHom.toShHom).obj W))
        (pullbackUnit (f ≫ g).toLRSHom.toShHom
          (((Functor.uncurry.obj (DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u}
              ⟨((Z.toRingedSpace)).presheaf, ((Z.toRingedSpace)).IsSheaf⟩))).obj (P, Q)) (op W)
          (unitTmul Z.toRingedSpace P Q W x y)) =
      unitTmul X.toRingedSpace ((Scheme.Modules.pullback f).obj ((Scheme.Modules.pullback g).obj P))
        ((Scheme.Modules.pullback f).obj ((Scheme.Modules.pullback g).obj Q)) ((f ≫ g) ⁻¹ᵁ W)
        (pullbackSectionOn f _ (g ⁻¹ᵁ W) (pullbackSectionOn g P W x))
        (pullbackSectionOn f _ (g ⁻¹ᵁ W) (pullbackSectionOn g Q W y)) := by
  refine Eq.trans (sheaf_comp_apply_eq
    ((DCAG.PullbackTensorIso.pullbackTensorIso (f ≫ g).toLRSHom.toShHom).hom.app (P, Q))
    ((Functor.uncurry.obj (DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u}
      ⟨X.toRingedSpace.presheaf, X.toRingedSpace.IsSheaf⟩)).map
      (X := ((Scheme.Modules.pullback (f ≫ g)).obj P, (Scheme.Modules.pullback (f ≫ g)).obj Q))
      (Y := ((Scheme.Modules.pullback f).obj ((Scheme.Modules.pullback g).obj P),
        (Scheme.Modules.pullback f).obj ((Scheme.Modules.pullback g).obj Q)))
      ((Scheme.Modules.pullbackComp f g).inv.app P, (Scheme.Modules.pullbackComp f g).inv.app Q))
    (op ((f ≫ g) ⁻¹ᵁ W)) _ _
    (comparison_pullbackUnit_tensorSheafUnit (f ≫ g).toLRSHom.toShHom P Q W x y)) ?_
  refine Eq.trans (tensorSheaf_map_unit_tmul X.toRingedSpace
    ((Scheme.Modules.pullbackComp f g).inv.app P)
    ((Scheme.Modules.pullbackComp f g).inv.app Q) (op ((f ≫ g) ⁻¹ᵁ W)) _ _) ?_
  exact congrArg₂ (unitTmul X.toRingedSpace _ _ ((f ≫ g) ⁻¹ᵁ W))
    (pullbackComp_inv_pullbackSectionOn f g P W x) (pullbackComp_inv_pullbackSectionOn f g Q W y)

/-- The right side of `comparison_pullbackComp` on the image of `x ⊗ y`. -/
private theorem comparison_pullbackComp_unit_right (f : X ⟶ Y) (g : Y ⟶ Z)
    (P Q : SheafOfModules.{u} (structureRingSheaf Z.toRingedSpace))
    (W : Opens Z.carrier) (x : P.val.obj (op W)) (y : Q.val.obj (op W)) :
    unitTmul X.toRingedSpace ((Scheme.Modules.pullback f).obj ((Scheme.Modules.pullback g).obj P))
        ((Scheme.Modules.pullback f).obj ((Scheme.Modules.pullback g).obj Q)) ((f ≫ g) ⁻¹ᵁ W)
        (pullbackSectionOn f _ (g ⁻¹ᵁ W) (pullbackSectionOn g P W x))
        (pullbackSectionOn f _ (g ⁻¹ᵁ W) (pullbackSectionOn g Q W y)) =
      Hom.app ((Scheme.Modules.pullbackComp f g).inv.app
            (((Functor.uncurry.obj (DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u}
                ⟨((Z.toRingedSpace)).presheaf, ((Z.toRingedSpace)).IsSheaf⟩))).obj (P, Q)) ≫
          (Scheme.Modules.pullback f).map
              ((DCAG.PullbackTensorIso.pullbackTensorIso g.toLRSHom.toShHom).hom.app (P, Q)) ≫
            (DCAG.PullbackTensorIso.pullbackTensorIso f.toLRSHom.toShHom).hom.app
              ((Scheme.Modules.pullback g).obj P, (Scheme.Modules.pullback g).obj Q)).val
        (op ((opensMap (f ≫ g).toLRSHom.toShHom).obj W))
        (pullbackUnit (f ≫ g).toLRSHom.toShHom
          (((Functor.uncurry.obj (DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u}
              ⟨((Z.toRingedSpace)).presheaf, ((Z.toRingedSpace)).IsSheaf⟩))).obj (P, Q)) (op W)
          (unitTmul Z.toRingedSpace P Q W x y)) := by
  refine Eq.trans ?_ (congrArg
    (((Scheme.Modules.pullback f).map
        ((DCAG.PullbackTensorIso.pullbackTensorIso g.toLRSHom.toShHom).hom.app (P, Q)) ≫
      (DCAG.PullbackTensorIso.pullbackTensorIso f.toLRSHom.toShHom).hom.app
        ((Scheme.Modules.pullback g).obj P, (Scheme.Modules.pullback g).obj Q)).val.app
      (op ((f ≫ g) ⁻¹ᵁ W)))
    (pullbackComp_inv_pullbackSectionOn f g
      (((Functor.uncurry.obj (DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u}
          ⟨((Z.toRingedSpace)).presheaf, ((Z.toRingedSpace)).IsSheaf⟩))).obj (P, Q)) W
      (unitTmul Z.toRingedSpace P Q W x y))).symm
  refine Eq.trans ?_ (congrArg
    (((DCAG.PullbackTensorIso.pullbackTensorIso f.toLRSHom.toShHom).hom.app
        ((Scheme.Modules.pullback g).obj P, (Scheme.Modules.pullback g).obj Q)).val.app
      (op (f ⁻¹ᵁ (g ⁻¹ᵁ W))))
    (pullbackUnit_naturality f.toLRSHom.toShHom
      ((DCAG.PullbackTensorIso.pullbackTensorIso g.toLRSHom.toShHom).hom.app (P, Q))
      (op (g ⁻¹ᵁ W)) _)).symm
  refine Eq.trans ?_ (congrArg
    (((DCAG.PullbackTensorIso.pullbackTensorIso f.toLRSHom.toShHom).hom.app
        ((Scheme.Modules.pullback g).obj P, (Scheme.Modules.pullback g).obj Q)).val.app
      (op (f ⁻¹ᵁ (g ⁻¹ᵁ W))))
    (congrArg (pullbackUnit f.toLRSHom.toShHom _ (op (g ⁻¹ᵁ W)))
      (comparison_pullbackUnit_tensorSheafUnit g.toLRSHom.toShHom P Q W x y))).symm
  exact (comparison_pullbackUnit_tensorSheafUnit f.toLRSHom.toShHom
    ((Scheme.Modules.pullback g).obj P) ((Scheme.Modules.pullback g).obj Q) (g ⁻¹ᵁ W)
    (pullbackUnit g.toLRSHom.toShHom P (op W) x)
    (pullbackUnit g.toLRSHom.toShHom Q (op W) y)).symm

/-- The comparison `(f ≫ g)^*(P ⊗ Q) ≅ (f ≫ g)^*P ⊗ (f ≫ g)^*Q`, followed by the isomorphisms to
`f^*g^*P ⊗ f^*g^*Q`, is the isomorphism `(f ≫ g)^*(P ⊗ Q) ≅ f^*g^*(P ⊗ Q)` followed by the
comparisons for `g` and for `f`. -/
theorem comparison_pullbackComp (f : X ⟶ Y) (g : Y ⟶ Z)
    (P Q : SheafOfModules.{u} (structureRingSheaf Z.toRingedSpace)) :
    (DCAG.PullbackTensorIso.pullbackTensorIso (f ≫ g).toLRSHom.toShHom).hom.app (P, Q) ≫
        ((Functor.uncurry.obj (DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u}
            ⟨((X.toRingedSpace)).presheaf, ((X.toRingedSpace)).IsSheaf⟩)).map (X :=
            ((Scheme.Modules.pullback (f ≫ g)).obj P, (Scheme.Modules.pullback (f ≫ g)).obj Q))
            (Y := ((Scheme.Modules.pullback f).obj ((Scheme.Modules.pullback g).obj P),
            (Scheme.Modules.pullback f).obj ((Scheme.Modules.pullback g).obj Q)))
            ((((Scheme.Modules.pullbackComp f g).inv.app P),
            ((Scheme.Modules.pullbackComp f g).inv.app Q)) : (_, _) ⟶ (_, _))) =
      (Scheme.Modules.pullbackComp f g).inv.app
          (((Functor.uncurry.obj (DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u}
              ⟨((Z.toRingedSpace)).presheaf, ((Z.toRingedSpace)).IsSheaf⟩))).obj (P, Q)) ≫
        (Scheme.Modules.pullback f).map
            ((DCAG.PullbackTensorIso.pullbackTensorIso g.toLRSHom.toShHom).hom.app (P, Q)) ≫
          (DCAG.PullbackTensorIso.pullbackTensorIso f.toLRSHom.toShHom).hom.app
            ((Scheme.Modules.pullback g).obj P, (Scheme.Modules.pullback g).obj Q) :=
  pullbackTensor_hom_ext (f ≫ g).toLRSHom.toShHom P Q _ _ fun W x y ↦
    (comparison_pullbackComp_unit_left f g P Q W x y).trans
      (comparison_pullbackComp_unit_right f g P Q W x y)

/-! ### The remaining structural comparisons -/

/-- The tensor product of two identities is the identity. -/
theorem tensorSheafMap_id (W : RingedSpace.{u, u})
    (A B : SheafOfModules.{u} (structureRingSheaf W)) :
    ((Functor.uncurry.obj (DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u} ⟨((W)).presheaf,
        ((W)).IsSheaf⟩)).map (((𝟙 A), (𝟙 B)) : (_, _) ⟶ (_, _))) = 𝟙 _ :=
  ((Functor.uncurry.obj (DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u} ⟨((W)).presheaf,
      ((W)).IsSheaf⟩))).map_id (A, B)

/-- The tensor product of two composites is the composite of the tensor products. -/
theorem tensorSheafMap_comp (W : RingedSpace.{u, u})
    {A A' A'' B B' B'' : SheafOfModules.{u} (structureRingSheaf W)}
    (a : A ⟶ A') (a' : A' ⟶ A'') (b : B ⟶ B') (b' : B' ⟶ B'') :
    ((Functor.uncurry.obj (DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u} ⟨((W)).presheaf,
        ((W)).IsSheaf⟩)).map (((a ≫ a'), (b ≫ b')) : (_, _) ⟶ (_, _))) =
      ((Functor.uncurry.obj (DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u}
          ⟨((W)).presheaf, ((W)).IsSheaf⟩)).map ((a, b) : (_, _) ⟶ (_, _))) ≫
        ((Functor.uncurry.obj (DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u}
            ⟨((W)).presheaf, ((W)).IsSheaf⟩)).map ((a', b') : (_, _) ⟶ (_, _))) :=
  (DCAG.SheafOfModules.TensorStalkRingedSpace.tensorSheafMap_comp W a a' b b').symm

/-- The tensor product of two endomorphisms equal to the identity is the identity. -/
private theorem tensorSheafMap_eq_id (W : RingedSpace.{u, u})
    {A B : SheafOfModules.{u} (structureRingSheaf W)} {a : A ⟶ A} {b : B ⟶ B}
    (ha : a = 𝟙 A) (hb : b = 𝟙 B) :
    ((Functor.uncurry.obj (DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u} ⟨((W)).presheaf,
        ((W)).IsSheaf⟩)).map ((a, b) : (_, _) ⟶ (_, _))) = 𝟙 _ :=
  (congrArg ((Functor.uncurry.obj (DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u}
      ⟨W.presheaf, W.IsSheaf⟩)).map (X := (A, B)) (Y := (A, B))) (Prod.ext ha hb)).trans
    (tensorSheafMap_id W _ _)

section Cancel

variable {C : Type*} [Category C]

/-- A commutative square remains commutative when two opposite isomorphisms are inverted. -/
private theorem comp_cancel_swap {A A' B B' : C} {ch : A' ⟶ A} {c : A ⟶ A'} {d : A ⟶ B}
    {t : B ⟶ B'} {t' : B' ⟶ B} {e : A' ⟶ B'} (hc : ch ≫ c = 𝟙 A') (ht : t ≫ t' = 𝟙 B)
    (h : d ≫ t = c ≫ e) : e ≫ t' = ch ≫ d := by
  rw [← Category.comp_id d, ← ht, ← Category.assoc d t t', h, Category.assoc,
    ← Category.assoc ch c, hc, Category.id_comp]

end Cancel

/-- The statement of `comparison_pullbackComp` with the isomorphisms `f^*g^* ≅ (f ≫ g)^*` in the
other direction. -/
theorem comparison_pullbackComp_hom (f : X ⟶ Y) (g : Y ⟶ Z)
    (P Q : SheafOfModules.{u} (structureRingSheaf Z.toRingedSpace)) :
    ((Scheme.Modules.pullback f).map
            ((DCAG.PullbackTensorIso.pullbackTensorIso g.toLRSHom.toShHom).hom.app (P, Q)) ≫
          (DCAG.PullbackTensorIso.pullbackTensorIso f.toLRSHom.toShHom).hom.app
            ((Scheme.Modules.pullback g).obj P, (Scheme.Modules.pullback g).obj Q)) ≫
        ((Functor.uncurry.obj (DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u}
            ⟨((X.toRingedSpace)).presheaf, ((X.toRingedSpace)).IsSheaf⟩)).map (X :=
            ((Scheme.Modules.pullback f).obj ((Scheme.Modules.pullback g).obj P),
            (Scheme.Modules.pullback f).obj ((Scheme.Modules.pullback g).obj Q))) (Y :=
            ((Scheme.Modules.pullback (f ≫ g)).obj P, (Scheme.Modules.pullback (f ≫ g)).obj Q))
            ((((Scheme.Modules.pullbackComp f g).hom.app P),
            ((Scheme.Modules.pullbackComp f g).hom.app Q)) : (_, _) ⟶ (_, _))) =
      (Scheme.Modules.pullbackComp f g).hom.app
          (((Functor.uncurry.obj (DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u}
              ⟨((Z.toRingedSpace)).presheaf, ((Z.toRingedSpace)).IsSheaf⟩))).obj (P, Q)) ≫
        (DCAG.PullbackTensorIso.pullbackTensorIso
          (f ≫ g).toLRSHom.toShHom).hom.app (P, Q) :=
  comp_cancel_swap (Iso.hom_inv_id_app (Scheme.Modules.pullbackComp f g) _)
    ((tensorSheafMap_comp X.toRingedSpace _ _ _ _).symm.trans
      (tensorSheafMap_eq_id X.toRingedSpace (Iso.inv_hom_id_app (Scheme.Modules.pullbackComp f g) P)
        (Iso.inv_hom_id_app (Scheme.Modules.pullbackComp f g) Q)))
    (comparison_pullbackComp f g P Q)

end DCAG.AlgebraicGeometry.TwistMultTransport
