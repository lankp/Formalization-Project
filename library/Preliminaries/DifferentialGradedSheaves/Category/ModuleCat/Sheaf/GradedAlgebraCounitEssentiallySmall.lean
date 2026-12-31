/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/GradedAlgebraCounitEssentiallySmall.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.ModulesOnSites.RingedSite
public import Preliminaries.ModulesOnSites.Sheaf.GradedAlgebraUnitEssentiallySmall

/-!
# Pullback and direct image of sheaves of graded algebras

Let `f : (Sh(C), O_C) ⟶ (Sh(D), O_D)` be a morphism of ringed topoi such that the site of `D` is
essentially small. The pullback of sheaves of graded algebras is left adjoint to the direct image.
The unit and the counit are in each degree those of the adjunction for sheaves of modules.

## Main definitions

* `DCAG.Sheaves.GradedAlgebraEssentiallySmall.counitApp`: the counit `f^* f_* A ⟶ A`
* `DCAG.Sheaves.GradedAlgebraEssentiallySmall.gradedAlgebraPullbackPushforwardAdjunction`:
  the adjunction

## Main results

* `DCAG.Sheaves.GradedAlgebraEssentiallySmall.scalarExtension_ext_left`,
  `DCAG.Sheaves.GradedAlgebraEssentiallySmall.scalarExtension_bilinear_ext`: maps out of an
  extension of scalars that agree on pure tensors are equal
* `DCAG.Sheaves.GradedAlgebraEssentiallySmall.counit_mul_scalarUnit`: the counit preserves
  products of pure tensors

## References

* [Stacks Project, Tag 03D7](https://stacks.math.columbia.edu/tag/03D7)
* [Stacks Project, Tag 0FQX](https://stacks.math.columbia.edu/tag/0FQX)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Sheaf
open AlgebraicGeometry TensorProduct DCAG.PresheafOfModules.ChangeOfRings
open DCAG.Sheaves.ToposPullback DCAG.Sheaves.ToposPushforward
open DCAG.Sheaves.RingedToposModules
open DCAG.Sheaves.GradedAlgebraExtendScalars
open DCAG.Sheaves.GradedAlgebraInverseImage
open DCAG.Sheaves.GradedAlgebraPullback
open DCAG.Sites.SheafSection
open scoped DCAG.Sites.SheafSection.OfEssentiallySmall

namespace DCAG.Sheaves.GradedAlgebraEssentiallySmall

universe v u₁ w

variable {X Y : RingedTopos.{v, u₁, w}}
  [X.J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
  [Y.J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
  [X.J.HasSheafCompose (forget RingCat.{w})] [Y.J.HasSheafCompose (forget RingCat.{w})]
  [X.J.HasSheafCompose (forget AddCommGrpCat.{w})]
  [Y.J.HasSheafCompose (forget AddCommGrpCat.{w})]
  [HasWeakSheafify X.J AddCommGrpCat.{w}] [X.J.WEqualsLocallyBijective AddCommGrpCat.{w}]
  [EssentiallySmall.{w} Y.C]
  (f : AlgebraicGeometry.RingedToposHom X Y)

/-! ### Local generation of an extension of scalars by the change-of-rings unit -/

/-- The extension of scalars along the inverse-image form of the structure map: the
change-of-rings half of the pullback of sheaves of modules. -/
public noncomputable abbrev scalarExtend
    (M : SheafOfModules.{w}
      (inverseImageRingSheaf f.toToposHom (DCAG.SheafOfModules.Tensor.ringSheaf Y.O))) :
    SheafOfModules.{w} (DCAG.SheafOfModules.Tensor.ringSheaf X.O) :=
  (extendScalarsFSharp f.toRingedToposModulesHom).obj M

/-- The change-of-rings unit, read on a local section: the pure tensor `1 ⊗ x`. -/
public noncomputable abbrev scalarUnitAt
    (M : SheafOfModules.{w}
      (inverseImageRingSheaf f.toToposHom (DCAG.SheafOfModules.Tensor.ringSheaf Y.O)))
    (U : X.Cᵒᵖ) (x : M.val.obj U) : (scalarExtend f M).val.obj U :=
  ((scalarAdjunction f).unit.app M).val.app U x

omit [X.J.HasSheafCompose (forget AddCommGrpCat.{w})]
  [Y.J.HasSheafCompose (forget AddCommGrpCat.{w})] in
omit [EssentiallySmall.{w} Y.C] in
/-- A property of the sections of an extension of scalars that holds for the sections `1 ⊗ x`, that
is preserved by sums, scalars and restriction, and that is local, holds for all sections. -/
public theorem scalarExtension_induction
    (M : SheafOfModules.{w}
      (inverseImageRingSheaf f.toToposHom (DCAG.SheafOfModules.Tensor.ringSheaf Y.O)))
    (predicate : ∀ U : X.Cᵒᵖ, (scalarExtend f M).val.obj U → Prop)
    (zero : ∀ U, predicate U 0)
    (add : ∀ U x y, predicate U x → predicate U y → predicate U (x + y))
    (smul : ∀ (U : X.Cᵒᵖ) (r : (DCAG.SheafOfModules.Tensor.ringSheaf X.O).obj.obj U) x,
      predicate U x → predicate U (r • x))
    (restriction : ∀ {U V : X.Cᵒᵖ} (g : U ⟶ V) x, predicate U x →
      predicate V (DCAG.sectionRestrict (scalarExtend f M).val g x))
    (locality : ∀ (U : X.Cᵒᵖ) x (cover : Sieve U.unop), cover ∈ X.J U.unop →
      (∀ (V : X.C) (g : V ⟶ U.unop), cover g →
        predicate (Opposite.op V) (DCAG.sectionRestrict (scalarExtend f M).val g.op x)) →
      predicate U x)
    (generator : ∀ U x, predicate U (scalarUnitAt f M U x)) :
    ∀ U x, predicate U x := by
  let sub : (scalarExtend f M).Submodule :=
    { obj := fun U ↦
        { carrier := {x | predicate U x}
          zero_mem' := zero U
          add_mem' := add U _ _
          smul_mem' := fun r {x} hx ↦ smul U r x hx }
      map := fun g x hx ↦ restriction g x hx
      isSheaf := fun {U} x cover ↦ locality U x _ cover (fun _ _ member ↦ member) }
  exact fun U x ↦ scalarExtension_submodule_eq_top f M sub generator U x

omit [X.J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
  [X.J.HasSheafCompose (forget RingCat.{w})]
  [X.J.HasSheafCompose (forget AddCommGrpCat.{w})]
  [Y.J.HasSheafCompose (forget AddCommGrpCat.{w})]
  [HasWeakSheafify X.J AddCommGrpCat.{w}]
  [X.J.WEqualsLocallyBijective AddCommGrpCat.{w}] in
/-- Two local sections of a sheaf of modules whose restrictions along a covering sieve agree are
equal. -/
public theorem moduleSection_eq_of_cover
    (P : SheafOfModules.{w} (DCAG.SheafOfModules.Tensor.ringSheaf X.O))
    (U : X.Cᵒᵖ) (cover : Sieve U.unop) (covering : cover ∈ X.J U.unop)
    (left right : P.val.obj U)
    (local_eq : ∀ (V : X.C) (g : V ⟶ U.unop), cover g →
      DCAG.sectionRestrict P.val g.op left = DCAG.sectionRestrict P.val g.op right) :
    left = right := by
  have sheaf := (isSheaf_iff_isSheaf_of_type X.J _).mp
    (DCAG.underlyingModuleSheaf X.J P).property
  exact (sheaf cover covering).isSeparatedFor.ext local_eq

omit [EssentiallySmall.{w} Y.C] in
omit [X.J.HasSheafCompose (forget AddCommGrpCat.{w})]
  [Y.J.HasSheafCompose (forget AddCommGrpCat.{w})] in
/-- The change-of-rings unit commutes with restriction. -/
private theorem scalarUnitAt_sectionRestrict
    (M : SheafOfModules.{w}
      (inverseImageRingSheaf f.toToposHom (DCAG.SheafOfModules.Tensor.ringSheaf Y.O)))
    {U V : X.Cᵒᵖ} (g : U ⟶ V) (x : M.val.obj U) :
    scalarUnitAt f M V (DCAG.sectionRestrict M.val g x) =
      DCAG.sectionRestrict (scalarExtend f M).val g (scalarUnitAt f M U x) :=
  PresheafOfModules.naturality_apply ((scalarAdjunction f).unit.app M).val g x

omit [EssentiallySmall.{w} Y.C] in
omit [X.J.HasSheafCompose (forget AddCommGrpCat.{w})]
  [Y.J.HasSheafCompose (forget AddCommGrpCat.{w})] in
/-- Two additive maps on the sections of an extension of scalars that are linear and compatible with
restriction are equal if they agree on the sections `1 ⊗ x`. -/
public theorem scalarExtension_ext_left
    (M : SheafOfModules.{w}
      (inverseImageRingSheaf f.toToposHom (DCAG.SheafOfModules.Tensor.ringSheaf Y.O)))
    (P : SheafOfModules.{w} (DCAG.SheafOfModules.Tensor.ringSheaf X.O))
    {T : X.Cᵒᵖ → Type w} (rest : ∀ {U V : X.Cᵒᵖ}, (U ⟶ V) → T U → T V)
    (L R : ∀ U : X.Cᵒᵖ, (scalarExtend f M).val.obj U → T U → P.val.obj U)
    (Lzero : ∀ U t, L U 0 t = 0) (Rzero : ∀ U t, R U 0 t = 0)
    (Ladd : ∀ U a b t, L U (a + b) t = L U a t + L U b t)
    (Radd : ∀ U a b t, R U (a + b) t = R U a t + R U b t)
    (Lsmul : ∀ (U : X.Cᵒᵖ) (r : (DCAG.SheafOfModules.Tensor.ringSheaf X.O).obj.obj U) a t,
      L U (r • a) t = r • L U a t)
    (Rsmul : ∀ (U : X.Cᵒᵖ) (r : (DCAG.SheafOfModules.Tensor.ringSheaf X.O).obj.obj U) a t,
      R U (r • a) t = r • R U a t)
    (Lnat : ∀ {U V : X.Cᵒᵖ} (g : U ⟶ V) a t, DCAG.sectionRestrict P.val g (L U a t) =
      L V (DCAG.sectionRestrict (scalarExtend f M).val g a) (rest g t))
    (Rnat : ∀ {U V : X.Cᵒᵖ} (g : U ⟶ V) a t, DCAG.sectionRestrict P.val g (R U a t) =
      R V (DCAG.sectionRestrict (scalarExtend f M).val g a) (rest g t))
    (generators : ∀ U x t, L U (scalarUnitAt f M U x) t = R U (scalarUnitAt f M U x) t) :
    ∀ U a t, L U a t = R U a t := by
  have key : ∀ (W : X.Cᵒᵖ) (z : (scalarExtend f M).val.obj W),
      ∀ (V : X.Cᵒᵖ) (g : W ⟶ V) (t : T V),
        L V (DCAG.sectionRestrict (scalarExtend f M).val g z) t =
          R V (DCAG.sectionRestrict (scalarExtend f M).val g z) t := by
    refine scalarExtension_induction f M
      (fun W z ↦ ∀ (V : X.Cᵒᵖ) (g : W ⟶ V) (t : T V),
        L V (DCAG.sectionRestrict (scalarExtend f M).val g z) t =
          R V (DCAG.sectionRestrict (scalarExtend f M).val g z) t) ?_ ?_ ?_ ?_ ?_ ?_
    · intro W V g t
      rw [map_zero, Lzero, Rzero]
    · intro W z z' hz hz' V g t
      rw [map_add, Ladd, Radd, hz V g t, hz' V g t]
    · intro W r z hz V g t
      rw [DCAG.sectionRestrict_smul, Lsmul, Rsmul, hz V g t]
    · intro W V g z hz Z h t
      rw [← DCAG.sectionRestrict_comp, hz Z (g ≫ h) t]
    · intro W z cover covering local_h V g t
      refine moduleSection_eq_of_cover P V (cover.pullback g.unop)
        (X.J.pullback_stable g.unop covering) _ _ fun Z h member ↦ ?_
      rw [Lnat, Rnat, ← DCAG.sectionRestrict_comp]
      have inst := local_h Z (h ≫ g.unop) member (Opposite.op Z) (CategoryStruct.id _)
        (rest h.op t)
      rw [DCAG.sectionRestrict_id] at inst
      exact inst
    · intro W z V g t
      rw [← scalarUnitAt_sectionRestrict, generators]
  intro U a t
  have equation := key U a U (CategoryStruct.id U) t
  rwa [DCAG.sectionRestrict_id] at equation

omit [EssentiallySmall.{w} Y.C] in
omit [X.J.HasSheafCompose (forget AddCommGrpCat.{w})]
  [Y.J.HasSheafCompose (forget AddCommGrpCat.{w})] in
/-- Two bilinear maps on two extensions of scalars are equal if they agree on the sections `1 ⊗ x`
and `1 ⊗ y`. -/
public theorem scalarExtension_bilinear_ext
    (M N : SheafOfModules.{w}
      (inverseImageRingSheaf f.toToposHom (DCAG.SheafOfModules.Tensor.ringSheaf Y.O)))
    (P : SheafOfModules.{w} (DCAG.SheafOfModules.Tensor.ringSheaf X.O))
    (left right : SheafOfModules.BilinearMap (scalarExtend f M) (scalarExtend f N) P)
    (generators : ∀ (U : X.Cᵒᵖ) (x : M.val.obj U) (y : N.val.obj U),
      left.app U (scalarUnitAt f M U x) (scalarUnitAt f N U y) =
        right.app U (scalarUnitAt f M U x) (scalarUnitAt f N U y)) :
    ∀ (U : X.Cᵒᵖ) a b, left.app U a b = right.app U a b := by
  have step : ∀ (U : X.Cᵒᵖ) (a : (scalarExtend f M).val.obj U) (y : N.val.obj U),
      left.app U a (scalarUnitAt f N U y) = right.app U a (scalarUnitAt f N U y) := by
    refine scalarExtension_ext_left f M P (T := fun U ↦ N.val.obj U)
      (fun g y ↦ DCAG.sectionRestrict N.val g y)
      (fun U a y ↦ left.app U a (scalarUnitAt f N U y))
      (fun U a y ↦ right.app U a (scalarUnitAt f N U y))
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ generators
    · exact fun U y ↦ congrArg (fun k ↦ k (scalarUnitAt f N U y)) (map_zero (left.app U))
    · exact fun U y ↦ congrArg (fun k ↦ k (scalarUnitAt f N U y)) (map_zero (right.app U))
    · exact fun U a b y ↦
        congrArg (fun k ↦ k (scalarUnitAt f N U y)) (map_add (left.app U) a b)
    · exact fun U a b y ↦
        congrArg (fun k ↦ k (scalarUnitAt f N U y)) (map_add (right.app U) a b)
    · exact fun U r a y ↦ left.map_smul_left U r a _
    · exact fun U r a y ↦ right.map_smul_left U r a _
    · exact fun {U V} g a y ↦ (left.naturality g a _).trans
        (congrArg (left.app V (DCAG.sectionRestrict (scalarExtend f M).val g a))
          (scalarUnitAt_sectionRestrict f N g y).symm)
    · exact fun {U V} g a y ↦ (right.naturality g a _).trans
        (congrArg (right.app V (DCAG.sectionRestrict (scalarExtend f M).val g a))
          (scalarUnitAt_sectionRestrict f N g y).symm)
  refine fun U a b ↦ ?_
  refine scalarExtension_ext_left f N P (T := fun U ↦ (scalarExtend f M).val.obj U)
    (fun g a ↦ DCAG.sectionRestrict (scalarExtend f M).val g a)
    (fun U b a ↦ left.app U a b) (fun U b a ↦ right.app U a b)
    (fun U a ↦ map_zero (left.app U a)) (fun U a ↦ map_zero (right.app U a))
    (fun U b b' a ↦ map_add (left.app U a) b b') (fun U b b' a ↦ map_add (right.app U a) b b')
    (fun U r b a ↦ left.map_smul_right U r a b) (fun U r b a ↦ right.map_smul_right U r a b)
    (fun {U V} g b a ↦ left.naturality g a b) (fun {U V} g b a ↦ right.naturality g a b)
    (fun U y a ↦ step U a y) U b a

/-! ### Postcomposition of a bilinear map with a morphism of presheaves of modules -/

section Postcomp

variable {C : Type u₁} [Category.{v} C] {R : Cᵒᵖ ⥤ RingCat.{w}}
  {M N P Q : PresheafOfModules.{w} R}

/-- The composite of a bilinear map with a morphism out of its target. -/
public noncomputable def bilinearPostcomp (b : DCAG.BilinearMap M N P) (g : P ⟶ Q) :
    DCAG.BilinearMap M N Q where
  app U := AddMonoidHom.mk'
    (fun x ↦ AddMonoidHom.comp (ConcreteCategory.hom (g.app U)).toAddMonoidHom (b.app U x))
    (fun x x' ↦ AddMonoidHom.ext fun y ↦ by
      change (ConcreteCategory.hom (g.app U)) (b.app U (x + x') y) = _
      rw [b.map_add_left, map_add]
      rfl)
  map_smul_left U r x y := by
    change (ConcreteCategory.hom (g.app U)) (b.app U (r • x) y) =
      r • (ConcreteCategory.hom (g.app U)) (b.app U x y)
    rw [b.map_smul_left, _root_.map_smul]
  map_smul_right U r x y := by
    change (ConcreteCategory.hom (g.app U)) (b.app U x (r • y)) =
      r • (ConcreteCategory.hom (g.app U)) (b.app U x y)
    rw [b.map_smul_right, _root_.map_smul]
  naturality {U V} k x y := by
    change Q.map k ((ConcreteCategory.hom (g.app U)) (b.app U x y)) =
      (ConcreteCategory.hom (g.app V)) (b.app V (M.map k x) (N.map k y))
    rw [← PresheafOfModules.naturality_apply g k, b.naturality k]

end Postcomp

/-! ### The counit on underlying sheaves of sets -/

omit [HasWeakSheafify X.J AddCommGrpCat.{w}] [X.J.WEqualsLocallyBijective AddCommGrpCat.{w}]
    [EssentiallySmall.{w} Y.C] in
/-- The direct image of a morphism of sheaves of modules along a morphism of ringed topoi is,
on underlying sheaves of sets, the direct image of the underlying morphism. -/
public theorem moduleSheafFunctor_map_pushforwardModules_map
    {M N : SheafOfModules.{w} (DCAG.SheafOfModules.Tensor.ringSheaf X.O)} (g : M ⟶ N) :
    (Sheaf.moduleSheafFunctor (DCAG.SheafOfModules.Tensor.ringSheaf Y.O)).map
        (f.pushforwardModules.map g) =
      f.toToposHom.pushforward.map
        ((Sheaf.moduleSheafFunctor (DCAG.SheafOfModules.Tensor.ringSheaf X.O)).map g) := rfl

omit [EssentiallySmall.{w} Y.C] in
/-- The map from the inverse image of `f_* M` to `f^* f_* M` followed by the counit is the counit of
the inverse image and the direct image. -/
public theorem pullbackScalarUnit_comp_counit
    (N : SheafOfModules.{w} (DCAG.SheafOfModules.Tensor.ringSheaf X.O)) :
    pullbackScalarUnit f (f.pushforwardModules.obj N) ≫
        (Sheaf.moduleSheafFunctor (DCAG.SheafOfModules.Tensor.ringSheaf X.O)).map
          (f.pullbackAdjPushforwardModulesViaComparison.counit.app N) =
      f.toToposHom.adj.counit.app (DCAG.underlyingModuleSheaf X.J N) := by
  refine (f.toToposHom.adj.homEquiv
    (DCAG.underlyingModuleSheaf Y.J (f.pushforwardModules.obj N))
    (DCAG.underlyingModuleSheaf X.J N)).injective ?_
  refine Eq.trans (f.toToposHom.adj.homEquiv_naturality_right
    (pullbackScalarUnit f (f.pushforwardModules.obj N)) _) ?_
  refine Eq.trans (congrArg (fun k ↦ k ≫ f.toToposHom.pushforward.map
      ((Sheaf.moduleSheafFunctor (DCAG.SheafOfModules.Tensor.ringSheaf X.O)).map
        (f.pullbackAdjPushforwardModulesViaComparison.counit.app N)))
    (moduleSheafFunctor_map_pullbackUnit f (f.pushforwardModules.obj N)).symm) ?_
  refine Eq.trans (congrArg (fun k ↦
      (Sheaf.moduleSheafFunctor (DCAG.SheafOfModules.Tensor.ringSheaf Y.O)).map
        (f.pullbackAdjPushforwardModulesViaComparison.unit.app (f.pushforwardModules.obj N)) ≫ k)
    (moduleSheafFunctor_map_pushforwardModules_map f
      (f.pullbackAdjPushforwardModulesViaComparison.counit.app N)).symm) ?_
  refine Eq.trans
    (((Sheaf.moduleSheafFunctor (DCAG.SheafOfModules.Tensor.ringSheaf Y.O)).map_comp _ _).symm) ?_
  refine Eq.trans
    (congrArg (Sheaf.moduleSheafFunctor (DCAG.SheafOfModules.Tensor.ringSheaf Y.O)).map
      (f.pullbackAdjPushforwardModulesViaComparison.right_triangle_components N)) ?_
  refine Eq.trans
    ((Sheaf.moduleSheafFunctor (DCAG.SheafOfModules.Tensor.ringSheaf Y.O)).map_id _) ?_
  exact ((congrArg (f.toToposHom.adj.homEquiv _ _)
      (f.toToposHom.adj.homEquiv_symm_id
        (DCAG.underlyingModuleSheaf X.J N)).symm).trans
    (Equiv.apply_symm_apply _ _)).symm

/-! ### Multiplicativity of the counit of the adjunction of topoi -/

omit [EssentiallySmall.{w} Y.C] in
omit [X.J.HasSheafCompose (forget AddCommGrpCat.{w})]
  [Y.J.HasSheafCompose (forget AddCommGrpCat.{w})]
  [HasWeakSheafify X.J AddCommGrpCat.{w}]
  [X.J.WEqualsLocallyBijective AddCommGrpCat.{w}] in
/-- The adjunct of a component of the counit of the adjunction of topoi is the identity. -/
public theorem homEquiv_counit_app (B : Sheaf X.J (Type w)) :
    f.toToposHom.adj.homEquiv (f.toToposHom.pushforward.obj B) B
        (f.toToposHom.adj.counit.app B) =
      CategoryTheory.CategoryStruct.id (f.toToposHom.pushforward.obj B) :=
  (congrArg (f.toToposHom.adj.homEquiv _ _)
      (f.toToposHom.adj.homEquiv_symm_id B).symm).trans
    (Equiv.apply_symm_apply _ _)

omit [X.J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
  [X.J.HasSheafCompose (forget RingCat.{w})]
  [HasWeakSheafify X.J AddCommGrpCat.{w}]
  [X.J.WEqualsLocallyBijective AddCommGrpCat.{w}] in
/-- The multiplication of a sheaf of graded algebras, read as a morphism of the underlying
sheaves of sets, evaluated on a local section of the product. -/
public theorem mulSheafHom_app
    (A : SheafOfModules.GradedAlgebra.{w, w} (DCAG.SheafOfModules.Tensor.ringSheaf X.O))
    (i j : ℤ) (V : X.Cᵒᵖ)
    (w : (DCAG.underlyingModuleSheaf X.J (A.piece i) ⨯
      DCAG.underlyingModuleSheaf X.J (A.piece j)).obj.obj V) :
    (mulSheafHom A i j).hom.app V w =
      (A.mul i j).app V
        ((Limits.prod.fst : DCAG.underlyingModuleSheaf X.J (A.piece i) ⨯
          DCAG.underlyingModuleSheaf X.J (A.piece j) ⟶ _).hom.app V w)
        ((Limits.prod.snd : DCAG.underlyingModuleSheaf X.J (A.piece i) ⨯
          DCAG.underlyingModuleSheaf X.J (A.piece j) ⟶ _).hom.app V w) := rfl

omit [HasWeakSheafify X.J AddCommGrpCat.{w}] [X.J.WEqualsLocallyBijective AddCommGrpCat.{w}] in
/-- The section over `U` of a morphism `p` out of a direct image, transposed, is `p` applied to the
transposed section. -/
private theorem pushedSectionEquiv_map_apply
    (M : SheafOfModules.{w} (DCAG.SheafOfModules.Tensor.ringSheaf X.O)) {B : Sheaf X.J (Type w)}
    (p : B ⟶ DCAG.underlyingModuleSheaf X.J M) {U : Y.Cᵒᵖ}
    (z : (f.toToposHom.pushforward.obj B).obj.obj U) {V : X.Cᵒᵖ} (e) :
    (pushedSectionEquiv f M U ((f.toToposHom.pushforward.map p).hom.app U z)).hom.app V e =
      p.hom.app V ((transposedSectionEquiv f U B z).hom.app V e) :=
  (congrArg (fun k ↦ k.hom.app V e)
    ((pushedSectionEquiv_eq_transposedSectionEquiv f M U _).trans
      (transposedSectionEquiv_comp f U p z))).trans
    (sheafHom_comp_app_apply X.J (transposedSectionEquiv f U B z) p V e)

/-- The direct image of the multiplication of a sheaf of graded algebras is the multiplication of
the direct image, through the comparison of products. -/
public theorem prodComparison_comp_mulSheafHom
    (A : SheafOfModules.GradedAlgebra.{w, w} (DCAG.SheafOfModules.Tensor.ringSheaf X.O))
    (i j : ℤ) :
    Limits.prodComparison f.toToposHom.pushforward
          (DCAG.underlyingModuleSheaf X.J (A.piece i))
          (DCAG.underlyingModuleSheaf X.J (A.piece j)) ≫
        mulSheafHom (pushforwardGradedAlgebra f A) i j =
      f.toToposHom.pushforward.map (mulSheafHom A i j) := by
  refine Sheaf.hom_ext_sections fun U z ↦ ?_
  refine Eq.trans ((Sheaf.sectionsFunctor Y.J U).map_comp_apply _ _ z) ?_
  refine Eq.trans (congrArg
    ((Sheaf.sectionsFunctor Y.J U).map (mulSheafHom (pushforwardGradedAlgebra f A) i j))
    (CategoryTheory.Functor.map_prodComparison_apply (P := Sheaf.sectionsFunctor Y.J U)
      f.toToposHom.pushforward (DCAG.underlyingModuleSheaf X.J (A.piece i))
      (DCAG.underlyingModuleSheaf X.J (A.piece j)) z)) ?_
  refine Eq.trans (sections_mulSheafHom (pushforwardGradedAlgebra f A) i j U _ _) ?_
  refine Eq.trans (pushforwardGradedAlgebra_mul_app f A i j U _ _) ?_
  refine Eq.trans ?_ (Sheaf.sectionsFunctor_map_apply
    (f.toToposHom.pushforward.map (mulSheafHom A i j)) z).symm
  refine (transposedSectionEquiv f U
    (DCAG.underlyingModuleSheaf X.J (A.piece (i + j)))).injective ?_
  refine Eq.trans ?_ (transposedSectionEquiv_comp f U (mulSheafHom A i j) z).symm
  refine Sheaf.hom_ext_sections fun V e ↦ ?_
  refine Eq.trans (Sheaf.sectionsFunctor_map_apply _ e) ?_
  refine Eq.trans ?_ (Sheaf.sectionsFunctor_map_apply
    (transposedSectionEquiv f U (pieceSheaf A i ⨯ pieceSheaf A j) z ≫ mulSheafHom A i j)
    e).symm
  refine Eq.trans (congrArg (fun k ↦ k.hom.app V e)
    (pushedSectionEquiv_eq_transposedSectionEquiv f (A.piece (i + j)) U _).symm) ?_
  refine Eq.trans (transposedMultiplicationAt_apply f A i j U _ _ V e) ?_
  have hi := pushedSectionEquiv_map_apply f (A.piece i) Limits.prod.fst z e
  have hj := pushedSectionEquiv_map_apply f (A.piece j) Limits.prod.snd z e
  refine Eq.trans (congrArg₂ (fun a b ↦ (A.mul i j).app V a b) hi hj) ?_
  refine Eq.trans (mulSheafHom_app A i j V _).symm ?_
  exact (sheafHom_comp_app_apply X.J (transposedSectionEquiv f U _ z)
    (mulSheafHom A i j) V e).symm

/-- The inverse image of the multiplication of `f_* A` followed by the counit is the product of the
counits followed by the multiplication of `A`. -/
public theorem inverseImage_mulSheafHom_comp_counit
    (A : SheafOfModules.GradedAlgebra.{w, w} (DCAG.SheafOfModules.Tensor.ringSheaf X.O))
    (i j : ℤ) :
    f.toToposHom.inverseImage.map (mulSheafHom (pushforwardGradedAlgebra f A) i j) ≫
        f.toToposHom.adj.counit.app (DCAG.underlyingModuleSheaf X.J (A.piece (i + j))) =
      Limits.prod.lift
          (f.toToposHom.inverseImage.map (Limits.prod.fst :
              f.toToposHom.pushforward.obj (DCAG.underlyingModuleSheaf X.J (A.piece i)) ⨯
                f.toToposHom.pushforward.obj
                  (DCAG.underlyingModuleSheaf X.J (A.piece j)) ⟶ _) ≫
            f.toToposHom.adj.counit.app (DCAG.underlyingModuleSheaf X.J (A.piece i)))
          (f.toToposHom.inverseImage.map (Limits.prod.snd :
              f.toToposHom.pushforward.obj (DCAG.underlyingModuleSheaf X.J (A.piece i)) ⨯
                f.toToposHom.pushforward.obj
                  (DCAG.underlyingModuleSheaf X.J (A.piece j)) ⟶ _) ≫
            f.toToposHom.adj.counit.app (DCAG.underlyingModuleSheaf X.J (A.piece j))) ≫
        mulSheafHom A i j := by
  refine Eq.trans ?_ (Eq.trans (Category.assoc _ _ _).symm
    (congrArg (fun k ↦ k ≫ mulSheafHom A i j) (Limits.prod.lift_map _ _ _ _)))
  refine (homEquiv_binary_iff f.toToposHom.adj
    (B := DCAG.underlyingModuleSheaf X.J (A.piece (i + j)))
    (B₁ := DCAG.underlyingModuleSheaf X.J (A.piece i))
    (B₂ := DCAG.underlyingModuleSheaf X.J (A.piece j))
    (f.toToposHom.adj.counit.app (DCAG.underlyingModuleSheaf X.J (A.piece (i + j))))
    (f.toToposHom.adj.counit.app (DCAG.underlyingModuleSheaf X.J (A.piece i)))
    (f.toToposHom.adj.counit.app (DCAG.underlyingModuleSheaf X.J (A.piece j)))
    (mulSheafHom (pushforwardGradedAlgebra f A) i j) (mulSheafHom A i j)
    (mulSheafHom (pushforwardGradedAlgebra f A) i j)
    (prodComparison_comp_mulSheafHom f A i j)).mpr ?_
  rw [homEquiv_counit_app, homEquiv_counit_app, homEquiv_counit_app]
  exact (Category.comp_id (mulSheafHom (pushforwardGradedAlgebra f A) i j)).trans
    ((Category.id_comp (mulSheafHom (pushforwardGradedAlgebra f A) i j)).symm.trans
      (congrArg (fun k ↦ k ≫ mulSheafHom (pushforwardGradedAlgebra f A) i j)
        Limits.prod.map_id_id.symm))

omit [EssentiallySmall.{w} Y.C] in
omit [X.J.HasSheafCompose (forget AddCommGrpCat.{w})]
  [Y.J.HasSheafCompose (forget AddCommGrpCat.{w})]
  [HasWeakSheafify X.J AddCommGrpCat.{w}] [X.J.WEqualsLocallyBijective AddCommGrpCat.{w}] in
/-- The counit after the inverse image of a morphism `k`, on a pair of sections. -/
private theorem map_inverseImage_map_comp_counit_apply {B₁ B₂ : Sheaf Y.J (Type w)}
    {B : Sheaf X.J (Type w)} (k : B₁ ⨯ B₂ ⟶ f.toToposHom.pushforward.obj B) {U : X.Cᵒᵖ}
    (x : (f.toToposHom.inverseImage.obj B₁).obj.obj U)
    (y : (f.toToposHom.inverseImage.obj B₂).obj.obj U)
    (t : (f.toToposHom.inverseImage.obj (f.toToposHom.pushforward.obj B)).obj.obj U)
    (h : (Sheaf.sectionsFunctor X.J U).map (f.toToposHom.inverseImage.map k)
      (CategoryTheory.Functor.prodObjMk
        (P := transportSections X.J f.toToposHom.inverseImage U) x y) = t) :
    (Sheaf.sectionsFunctor X.J U).map
        (f.toToposHom.inverseImage.map k ≫ f.toToposHom.adj.counit.app B)
        (CategoryTheory.Functor.prodObjMk
          (P := transportSections X.J f.toToposHom.inverseImage U) x y) =
      (f.toToposHom.adj.counit.app B).hom.app U t :=
  ((Sheaf.sectionsFunctor X.J U).map_comp_apply _ _ _).trans
    ((Sheaf.sectionsFunctor_map_apply _ _).trans (congrArg _ h))

/-- The counit of the inverse image and the direct image preserves products of homogeneous sections.
-/
public theorem counit_mul_inverseImageSections
    (A : SheafOfModules.GradedAlgebra.{w, w} (DCAG.SheafOfModules.Tensor.ringSheaf X.O))
    (i j : ℤ) (U : X.Cᵒᵖ)
    (x : ((inverseImageGradedAlgebra f.toToposHom (DCAG.SheafOfModules.Tensor.ringSheaf Y.O)
      (pushforwardGradedAlgebra f A)).piece i).val.obj U)
    (y : ((inverseImageGradedAlgebra f.toToposHom (DCAG.SheafOfModules.Tensor.ringSheaf Y.O)
      (pushforwardGradedAlgebra f A)).piece j).val.obj U) :
    (f.toToposHom.adj.counit.app
          (DCAG.underlyingModuleSheaf X.J (A.piece (i + j)))).hom.app U
        (((inverseImageGradedAlgebra f.toToposHom (DCAG.SheafOfModules.Tensor.ringSheaf Y.O)
          (pushforwardGradedAlgebra f A)).mul i j).app U x y) =
      (A.mul i j).app U
        ((f.toToposHom.adj.counit.app
          (DCAG.underlyingModuleSheaf X.J (A.piece i))).hom.app U x)
        ((f.toToposHom.adj.counit.app
          (DCAG.underlyingModuleSheaf X.J (A.piece j))).hom.app U y) := by
  have happ := congrArg
    (fun k ↦ (Sheaf.sectionsFunctor X.J U).map k
      (CategoryTheory.Functor.prodObjMk
        (P := transportSections X.J f.toToposHom.inverseImage U) x y))
    (inverseImage_mulSheafHom_comp_counit f A i j)
  refine Eq.trans ?_ (Eq.trans happ ?_)
  · exact (((Sheaf.sectionsFunctor X.J U).map_comp_apply _ _ _).trans
      (Sheaf.sectionsFunctor_map_apply _ _)).symm
  · have hx := map_inverseImage_map_comp_counit_apply f _ x y _
      (CategoryTheory.Functor.map_fst_prodObjMk
      (P := transportSections X.J f.toToposHom.inverseImage U) x y)
    have hy := map_inverseImage_map_comp_counit_apply f _ x y _
      (CategoryTheory.Functor.map_snd_prodObjMk
      (P := transportSections X.J f.toToposHom.inverseImage U) x y)
    refine Eq.trans ((Sheaf.sectionsFunctor X.J U).map_comp_apply _ _ _) ?_
    refine Eq.trans ?_ (sections_mulSheafHom A i j U
      ((f.toToposHom.adj.counit.app
        (DCAG.underlyingModuleSheaf X.J (A.piece i))).hom.app U x)
      ((f.toToposHom.adj.counit.app
        (DCAG.underlyingModuleSheaf X.J (A.piece j))).hom.app U y))
    refine congrArg ((Sheaf.sectionsFunctor X.J U).map (mulSheafHom A i j)) ?_
    refine Eq.trans (CategoryTheory.Functor.map_lift_apply _ _ _) ?_
    exact congrArg₂ (fun a b ↦ CategoryTheory.Functor.prodObjMk
      (P := Sheaf.sectionsFunctor X.J U)
      (A := DCAG.underlyingModuleSheaf X.J (A.piece i))
      (B := DCAG.underlyingModuleSheaf X.J (A.piece j)) a b) hx hy

/-! ### The counit as a homomorphism of sheaves of graded algebras -/

omit [EssentiallySmall.{w} Y.C] in
/-- On the sections `1 ⊗ x` the counit `f^* f_* A ⟶ A` is the counit of the inverse image and the
direct image. -/
public theorem counit_scalarUnit_app
    (N : SheafOfModules.{w} (DCAG.SheafOfModules.Tensor.ringSheaf X.O))
    (V : X.Cᵒᵖ)
    (z : ((inverseImageModules f.toToposHom (DCAG.SheafOfModules.Tensor.ringSheaf Y.O)).obj
      (f.pushforwardModules.obj N)).val.obj V) :
    (f.pullbackAdjPushforwardModulesViaComparison.counit.app N).val.app V
        ((pullbackScalarUnit f (f.pushforwardModules.obj N)).hom.app V z) =
      (f.toToposHom.adj.counit.app (DCAG.underlyingModuleSheaf X.J N)).hom.app V z :=
  (sheafHom_comp_app_apply X.J
        (pullbackScalarUnit f (f.pushforwardModules.obj N))
        ((Sheaf.moduleSheafFunctor (DCAG.SheafOfModules.Tensor.ringSheaf X.O)).map
          (f.pullbackAdjPushforwardModulesViaComparison.counit.app N)) V z).symm.trans
    (congrArg (fun k ↦ k.hom.app V z) (pullbackScalarUnit_comp_counit f N))

/-- The counit `f^* f_* A ⟶ A` preserves products of the sections `1 ⊗ x`. -/
public theorem counit_mul_scalarUnit
    (A : SheafOfModules.GradedAlgebra.{w, w} (DCAG.SheafOfModules.Tensor.ringSheaf X.O))
    (i j : ℤ) (V : X.Cᵒᵖ)
    (a : ((inverseImageGradedAlgebra f.toToposHom (DCAG.SheafOfModules.Tensor.ringSheaf Y.O)
      (pushforwardGradedAlgebra f A)).piece i).val.obj V)
    (b : ((inverseImageGradedAlgebra f.toToposHom (DCAG.SheafOfModules.Tensor.ringSheaf Y.O)
      (pushforwardGradedAlgebra f A)).piece j).val.obj V) :
    (f.pullbackAdjPushforwardModulesViaComparison.counit.app (A.piece (i + j))).val.app V
        (((toposPullbackGradedAlgebra f.toRingedToposModulesHom
            (pushforwardGradedAlgebra f A)).mul i j).app V
          ((pullbackScalarUnit f (f.pushforwardModules.obj (A.piece i))).hom.app V a)
          ((pullbackScalarUnit f (f.pushforwardModules.obj (A.piece j))).hom.app V b)) =
      (A.mul i j).app V
        ((f.pullbackAdjPushforwardModulesViaComparison.counit.app (A.piece i)).val.app V
          ((pullbackScalarUnit f (f.pushforwardModules.obj (A.piece i))).hom.app V a))
        ((f.pullbackAdjPushforwardModulesViaComparison.counit.app (A.piece j)).val.app V
          ((pullbackScalarUnit f (f.pushforwardModules.obj (A.piece j))).hom.app V b)) := by
  refine Eq.trans (congrArg
    (fun t ↦
      (f.pullbackAdjPushforwardModulesViaComparison.counit.app (A.piece (i + j))).val.app V t)
    (pullbackScalarUnit_mul f (pushforwardGradedAlgebra f A) i j V a b).symm) ?_
  refine Eq.trans (counit_scalarUnit_app f (A.piece (i + j)) V _) ?_
  refine Eq.trans (counit_mul_inverseImageSections f A i j V a b) ?_
  exact congrArg₂ (fun s t ↦ (A.mul i j).app V s t)
    (counit_scalarUnit_app f (A.piece i) V a).symm
    (counit_scalarUnit_app f (A.piece j) V b).symm

/-- The counit `f^* f_* A ⟶ A` as a homomorphism of sheaves of graded algebras. -/
public noncomputable def counitApp
    (A : SheafOfModules.GradedAlgebra.{w, w} (DCAG.SheafOfModules.Tensor.ringSheaf X.O)) :
    (pullFunctor f).obj ((pushFunctor f).obj A) ⟶ A where
  app n := f.pullbackAdjPushforwardModulesViaComparison.counit.app (A.piece n)
  map_mul i j U x y :=
    let B := inverseImageGradedAlgebra f.toToposHom (DCAG.SheafOfModules.Tensor.ringSheaf Y.O)
      (pushforwardGradedAlgebra f A)
    let ε := fun n ↦ (f.pullbackAdjPushforwardModulesViaComparison.counit.app (A.piece n)).val
    scalarExtension_bilinear_ext f (B.piece i) (B.piece j) (A.piece (i + j))
      (bilinearPostcomp (M := (scalarExtend f (B.piece i)).val)
        (N := (scalarExtend f (B.piece j)).val) (P := (scalarExtend f (B.piece (i + j))).val)
        (Q := (A.piece (i + j)).val)
        (((pullFunctor f).obj ((pushFunctor f).obj A)).mul i j) (ε (i + j)))
      (DCAG.BilinearMap.compRight
        (DCAG.BilinearMap.compLeft (M := (scalarExtend f (B.piece i)).val) (A.mul i j) (ε i))
        (N := (scalarExtend f (B.piece j)).val) (ε j))
      (counit_mul_scalarUnit f A i j) U x y

/-! ### The adjunction -/

/-- The pullback of sheaves of graded algebras along a morphism of ringed topoi is left adjoint to
the direct image. -/
@[stacks 0FQX "part (3): adjunction for graded algebras"]
public noncomputable def gradedAlgebraPullbackPushforwardAdjunction :
    Σ G : SheafOfModules.GradedAlgebra.{w, w} (DCAG.SheafOfModules.Tensor.ringSheaf X.O) ⥤
        SheafOfModules.GradedAlgebra.{w, w} (DCAG.SheafOfModules.Tensor.ringSheaf Y.O),
      { _adj : (gradedAlgebraPullbackSpecification f.toRingedToposModulesHom).1 ⊣ G //
        ∀ A, G.obj A = pushforwardGradedAlgebra f A } :=
  adjunctionOfGradedUnitCounit f (unitApp f)
    (counitApp f) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

end DCAG.Sheaves.GradedAlgebraEssentiallySmall

end
