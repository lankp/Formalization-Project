/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Morphism/TwistMulLeg.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import SchemeTheory.ConstructionsOfSchemes.TwistMultTransport.Structural
public import SchemeTheory.ConstructionsOfSchemes.ProjInclusionTwist.Basic

/-!
# Multiplicative families of morphisms, and the transport of one along a leg

This file is the generic half of the graded-algebra clause of Tag 07ZG. Nothing below mentions
`AlgebraicGeometry.Proj`, a twisting sheaf or a graded ring: the objects are modules on arbitrary
schemes and the morphisms are free. That is deliberate, and it is the discipline
`StacksFrontier/AlgebraicGeometry/TwistMultCompat/Generic.lean` records: at the concrete types of
Tag 07ZG the elaborator cannot afford to decompose a composite of pseudofunctoriality components
against free morphisms more than once per declaration, so every step is taken here instead, where
the decomposition is free.

## The normal form

Write `pbMul f mul` for the inverse image of a morphism-level product along `f`, with the Tag 01CD
comparison cancelled off the source, so that it is again a morphism *out of a tensor product
sheaf*. The statement "the family `a` carries the product `mulP` to the product `mulQ`" is then an
equation between two morphisms out of one tensor product sheaf,

`mulP ≫ a (m + n) = (a m ⊗ a n) ≫ mulQ`,

with `⊗` spelled as the action on morphisms of the uncurried
`DCAG.SheafOfModules.Tensor.sheafTensor`. Every lemma below
is of that shape, and they compose: `mul_comp` concatenates two of them, `mul_inv` inverts one
whose family is invertible, and `mul_pullback` applies the inverse image functor to one.

## Main definitions

* `DCAG.AlgebraicGeometry.TwistMulLeg.pbMul`: the inverse image of a morphism-level product,
  read out of the tensor product sheaf of the inverse images.

  This is the shape of `DCAG.AlgebraicGeometry.RelativeProjMapTwist.chartSourceIso` and of
  `chartTargetIso` **on the nose** — both are `legIso` by `rfl`, which is what makes the whole
  transport affordable: the "factor-by-factor identification of `relativeTwistChart` with its
  four factors" that the implementation notes of
  `StacksFrontier/AlgebraicGeometry/Morphism/TwistMulChart.lean` record as missing is not a theorem
  to be proved but a definition to be stated in the right generality.

## Main results

* `DCAG.AlgebraicGeometry.TwistMulLeg.mul_pullbackComp` and `mul_pullbackCongr`: the
  pseudofunctoriality and congruence isomorphisms of the inverse image are multiplicative for the
  pulled-back products.

## Implementation notes

**No retraction is needed.** `DCAG.AlgebraicGeometry.TwistMultCompat.transport_six`, the
six-factor transport Tag 01NO uses, takes a retraction `k ≫ j = 𝟙` of a second morphism out of
the middle scheme, and the implementation notes of
`StacksFrontier/AlgebraicGeometry/Morphism/TwistMulChart.lean` record that Tag 07ZG has no such
retraction — the domain of definition of a general `ψ` over an affine open is a proper open of the
spectrum — and conclude that "a sibling of `transport_six` for two legs over one isomorphism is
owed". It is not. `transport_six` needs the retraction because it lands on modules living on the
*outer* scheme, which it reaches by identifying an inverse image with the identity. `leg_mul`
lands on `ρ^*hU^*N` and identifies nothing, so it applies to one leg at a time with no hypothesis
beyond the factorisation; the two legs of Tag 07ZG are then two instances of it, joined by
`mul_comp` and `mul_inv`. The conjugating isomorphism `ρ` enters as an ordinary morphism and its
invertibility is never used here.

**The category algebra is done at `{C : Type*} [Category C]` and the sheaf content is isolated.**
`mul_comp_gen`, `mul_inv_gen`, `mul_id_gen` and `swap_of_inv` take the tensor product only as an
unconstrained object with unconstrained morphisms between the tensor objects, so that `rw` and
`simp only [Category.assoc]` can be used in their proofs; at `X.Modules` they cannot, because
`AlgebraicGeometry.Scheme.Modules` is a `def` and the category instance is therefore invisible at
the transparency a rewrite builds its motive at. The functoriality of the tensor product then
enters exactly three times, as the `htab`/`htt`/`ht` hypotheses of those three lemmas, discharged
by `DCAG.AlgebraicGeometry.TwistMultTransport.tensorSheafMap_comp` and `tensorSheafMap_id`.
This is the device `library/SchemeTheory/ConstructionsOfSchemes/TwistMultTransport/Structural.lean`
records for
the same reason.

## References

* [Stacks Project, Tag 07ZG](https://stacks.math.columbia.edu/tag/07ZG)
* [Stacks Project, Tag 01CD](https://stacks.math.columbia.edu/tag/01CD)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite
open DCAG.AlgebraicGeometry.TwistMultTransport
namespace DCAG.AlgebraicGeometry.TwistMulLeg

universe u

attribute [local implicit_reducible] TopCat.Sheaf sheafCompose

/-! ### The category algebra, at the level of variables

A "product" is here nothing but a morphism out of an unconstrained object, and a "family" nothing
but a morphism between two such objects together with a morphism between the two targets. The
four lemmas of this section are therefore statements about an arbitrary category, and their proofs
may use `rw`. -/

section Generic

variable {C : Type*} [Category C]

/-- **Two-sided cancellation.** From a commuting square `ab ≫ x = c ≫ e`, a left inverse `uv` of
`ab` and a right inverse `d` of `e`, the square with `ab` and `e` inverted commutes. -/
public theorem swap_of_inv {P Q R T : C} {ab : P ⟶ Q} {uv : Q ⟶ P} {x : Q ⟶ R} {c : P ⟶ T}
    {e : T ⟶ R} {d : R ⟶ T} (huv : uv ≫ ab = 𝟙 Q) (hed : e ≫ d = 𝟙 T)
    (h : ab ≫ x = c ≫ e) : uv ≫ c = x ≫ d := by
  calc uv ≫ c = uv ≫ (c ≫ (e ≫ d)) := by rw [hed, Category.comp_id]
    _ = (uv ≫ (c ≫ e)) ≫ d := by simp only [Category.assoc]
    _ = x ≫ d := by rw [← h, ← Category.assoc, huv, Category.id_comp]

/-- **A naturality square conjugated by the two components of an isomorphism.** Both isomorphisms
are explicit arguments, which is load-bearing: given them, the four objects of `swap_of_inv` are
fixed and only the two sides of the square are unified. Reached instead by unification — with the
cancellation facts supplied as separate hypotheses — the same step reports `(deterministic)
timeout at whnf` at the concrete types below, because the tensor product sheaf has two spellings
there (a three-argument application and an application of the bifunctor) and the elaborator
converts one against the other while searching. -/
public theorem conj_nat_gen {P Q R T : C} (i : P ≅ Q) (j : T ≅ R) {c : P ⟶ T} {x : Q ⟶ R}
    (h : i.hom ≫ x = c ≫ j.hom) : i.inv ≫ c = x ≫ j.inv :=
  swap_of_inv i.inv_hom_id j.hom_inv_id h

/-- **The multiplicativity of a family, for products presented as `u ≫ m`.**

This is the one piece of category algebra the concrete lemmas below are built from, and it is
stated here rather than unfolded at the concrete types on purpose.

**The two products are variables and their splittings are hypotheses**, which is load-bearing.
`pbMul` is by definition the composite `u ≫ m`, but its *declared* type spells the tensor product
sheaf as `DCAG.SheafOfModules.TensorStalkRingedSpace.tensorSheaf` over
`DCAG.RingedSpace.structureSheafRing`, while the type of its first factor — a component of
`DCAG.PullbackTensorIso.pullbackTensorIso` — spells it as an application of the bifunctor
`DCAG.RingedSpace.tensorSheaf` over `DCAG.RingedSpace.structureRingSheaf`. The two are
definitionally equal and print almost alike, and converting one against the other inside a goal of
this size costs the whole deterministic budget: with `mulP` and `mulQ` written as `u ≫ m` in the
conclusion, both concrete applications below reported `(deterministic) timeout at whnf` at the
`exact`. Taking the splittings as hypotheses confines that conversion to `pbMul_eq`, which is one
`rfl` in a declaration of its own, and leaves nothing to convert here. -/
public theorem mul_of_split_gen {TP TQ Ap Aq Pmn Qmn : C} {mulP : TP ⟶ Pmn} {mulQ : TQ ⟶ Qmn}
    {u : TP ⟶ Ap} {m : Ap ⟶ Pmn} {u' : TQ ⟶ Aq} {m' : Aq ⟶ Qmn}
    {t : TP ⟶ TQ} {amn : Pmn ⟶ Qmn} {a : Ap ⟶ Aq}
    (hP : mulP = u ≫ m) (hQ : mulQ = u' ≫ m')
    (hu : u ≫ a = t ≫ u') (hm : m ≫ amn = a ≫ m') :
    mulP ≫ amn = t ≫ mulQ := by
  rw [hP, hQ, Category.assoc, hm, ← Category.assoc, hu, Category.assoc]

end Generic

/-! ### The inverse image of a morphism-level product -/

variable {W Z Y T V X : Scheme.{u}}

/-- **The inverse image of a morphism-level product along `f`.** The inverse Tag 01CD comparison
between the tensor product of the inverse images and the inverse image of the tensor product,
followed by the inverse image of the product; the comparison is invertible unconditionally, which
is what makes the definition possible.

`DCAG.AlgebraicGeometry.RelativeProjMapTwist.pullbackRelativeTwistMul` is this at the glued twist
algebra, and is equal to it by `rfl`. -/
public def pbMul (f : X ⟶ Y) {Pm Pn Pmn : Y.Modules}
    (mul : (((DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u}
      ⟨((Y.toRingedSpace)).presheaf, ((Y.toRingedSpace)).IsSheaf⟩).obj (Pm)).obj (Pn)) ⟶ Pmn) :
    (((DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u} ⟨((X.toRingedSpace)).presheaf,
      ((X.toRingedSpace)).IsSheaf⟩).obj (((Scheme.Modules.pullback f).obj Pm))).obj
      (((Scheme.Modules.pullback f).obj Pn))) ⟶
      (Scheme.Modules.pullback f).obj Pmn :=
  (DCAG.PullbackTensorIso.pullbackTensorIso f.toLRSHom.toShHom).inv.app (Pm, Pn) ≫
    (Scheme.Modules.pullback f).map mul

/-- **`pbMul` split into its two factors.** True by `rfl`, and stated as a declaration of its own
so that the conversion between the two spellings of the tensor product sheaf is paid here, once,
with nothing else in the budget; see the implementation note on `mul_of_split_gen`. -/
public theorem pbMul_eq (f : X ⟶ Y) {Pm Pn Pmn : Y.Modules}
    (mul : (((DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u}
      ⟨((Y.toRingedSpace)).presheaf, ((Y.toRingedSpace)).IsSheaf⟩).obj (Pm)).obj (Pn)) ⟶ Pmn) :
    pbMul f mul =
      (DCAG.PullbackTensorIso.pullbackTensorIso f.toLRSHom.toShHom).inv.app (Pm, Pn) ≫
        (Scheme.Modules.pullback f).map mul := rfl

/-- The forward Tag 01CD comparison composed with `pbMul` is the inverse image of the product. -/
public theorem comparison_comp_pbMul (f : X ⟶ Y) {Pm Pn Pmn : Y.Modules}
    (mul : (((DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u}
      ⟨((Y.toRingedSpace)).presheaf, ((Y.toRingedSpace)).IsSheaf⟩).obj (Pm)).obj (Pn)) ⟶ Pmn) :
    (DCAG.PullbackTensorIso.pullbackTensorIso f.toLRSHom.toShHom).hom.app (Pm, Pn) ≫
        pbMul f mul = (Scheme.Modules.pullback f).map mul :=
  Eq.trans (Category.assoc _ _ _).symm
    (Eq.trans
      (congrArg (fun k => k ≫ (Scheme.Modules.pullback f).map mul)
        (Iso.hom_inv_id_app
          (DCAG.PullbackTensorIso.pullbackTensorIso f.toLRSHom.toShHom) (Pm, Pn)))
      (Category.id_comp _))

/-! ### The structural isomorphisms of the inverse image are multiplicative -/

/-- **The inverse Tag 01CD comparison for a composite, against the pseudofunctoriality
isomorphism.** The `inv`-direction of `DCAG.AlgebraicGeometry.TwistMultCompat`'s
`comparison_pullbackComp_hom`, obtained from it by `conj_nat_gen` at the composite isomorphism
whose factors are the two comparisons. Its own declaration: the `whnf` cost of the conversion
between the two spellings of the tensor product sheaf is cumulative over a declaration, and this
step and `pullbackComp_hom_split` do not both fit beside `mul_of_split_gen`. -/
public theorem conj_comparison_pullbackComp (k : W ⟶ Z) (h : Z ⟶ Y) (Pm Pn : Y.Modules) :
    (DCAG.PullbackTensorIso.pullbackTensorIso k.toLRSHom.toShHom).inv.app
          ((Scheme.Modules.pullback h).obj Pm, (Scheme.Modules.pullback h).obj Pn) ≫
        ((Scheme.Modules.pullback k).map
            ((DCAG.PullbackTensorIso.pullbackTensorIso
              h.toLRSHom.toShHom).inv.app (Pm, Pn)) ≫
          (Scheme.Modules.pullbackComp k h).hom.app
            (((Functor.uncurry.obj (DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u}
              ⟨((Y.toRingedSpace)).presheaf, ((Y.toRingedSpace)).IsSheaf⟩))).obj (Pm, Pn))) =
      ((Functor.uncurry.obj (DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u}
        ⟨((W.toRingedSpace)).presheaf, ((W.toRingedSpace)).IsSheaf⟩)).map
        ((((Scheme.Modules.pullbackComp k h).hom.app Pm), ((Scheme.Modules.pullbackComp k h).hom.app
        Pn)) : (_, _) ⟶ (_, _))) ≫
        (DCAG.PullbackTensorIso.pullbackTensorIso
          (k ≫ h).toLRSHom.toShHom).inv.app (Pm, Pn) :=
  (Category.assoc _ _ _).symm.trans
    (conj_nat_gen
      ((Scheme.Modules.pullback k).mapIso
          ((DCAG.PullbackTensorIso.pullbackTensorIso h.toLRSHom.toShHom).app (Pm, Pn)) ≪≫
        (DCAG.PullbackTensorIso.pullbackTensorIso k.toLRSHom.toShHom).app
          ((Scheme.Modules.pullback h).obj Pm, (Scheme.Modules.pullback h).obj Pn))
      ((DCAG.PullbackTensorIso.pullbackTensorIso (k ≫ h).toLRSHom.toShHom).app (Pm, Pn))
      (comparison_pullbackComp_hom k h Pm Pn))

/-- **The inverse image along `k` of `pbMul h mul`, followed by the pseudofunctoriality
isomorphism**, split as the comparison factor followed by the inverse image of the product along
the composite. This is the naturality of the pseudofunctoriality isomorphism at the product, with
the leading comparison factor pulled out. -/
public theorem pullbackComp_hom_split (k : W ⟶ Z) (h : Z ⟶ Y) {Pm Pn Pmn : Y.Modules}
    (mul : (((DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u}
      ⟨((Y.toRingedSpace)).presheaf, ((Y.toRingedSpace)).IsSheaf⟩).obj (Pm)).obj (Pn)) ⟶ Pmn) :
    (Scheme.Modules.pullback k).map (pbMul h mul) ≫
        (Scheme.Modules.pullbackComp k h).hom.app Pmn =
      ((Scheme.Modules.pullback k).map
            ((DCAG.PullbackTensorIso.pullbackTensorIso
              h.toLRSHom.toShHom).inv.app (Pm, Pn)) ≫
          (Scheme.Modules.pullbackComp k h).hom.app
            (((Functor.uncurry.obj (DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u}
              ⟨((Y.toRingedSpace)).presheaf, ((Y.toRingedSpace)).IsSheaf⟩))).obj (Pm, Pn))) ≫
        (Scheme.Modules.pullback (k ≫ h)).map mul :=
  (congrArg
      (fun z => (Scheme.Modules.pullback k).map z ≫
        (Scheme.Modules.pullbackComp k h).hom.app Pmn)
      (pbMul_eq h mul)).trans
    ((congrArg (fun z => z ≫ (Scheme.Modules.pullbackComp k h).hom.app Pmn)
          ((Scheme.Modules.pullback k).map_comp _ _)).trans
      ((Category.assoc _ _ _).trans
        ((congrArg
            (fun z => (Scheme.Modules.pullback k).map
              ((DCAG.PullbackTensorIso.pullbackTensorIso
                h.toLRSHom.toShHom).inv.app (Pm, Pn)) ≫ z)
            ((Scheme.Modules.pullbackComp k h).hom.naturality mul)).trans
          (Category.assoc _ _ _).symm)))

/-- **The pseudofunctoriality isomorphism is multiplicative**: it carries the twice-iterated
inverse image of a product to the inverse image of the product along the composite. -/
public theorem mul_pullbackComp (k : W ⟶ Z) (h : Z ⟶ Y) {Pm Pn Pmn : Y.Modules}
    (mul : (((DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u}
      ⟨((Y.toRingedSpace)).presheaf, ((Y.toRingedSpace)).IsSheaf⟩).obj (Pm)).obj (Pn)) ⟶ Pmn) :
    pbMul k (pbMul h mul) ≫ (Scheme.Modules.pullbackComp k h).hom.app Pmn =
      ((Functor.uncurry.obj (DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u}
        ⟨((W.toRingedSpace)).presheaf, ((W.toRingedSpace)).IsSheaf⟩)).map
        ((((Scheme.Modules.pullbackComp k h).hom.app Pm), ((Scheme.Modules.pullbackComp k h).hom.app
        Pn)) : (_, _) ⟶ (_, _))) ≫ pbMul (k ≫ h) mul :=
  mul_of_split_gen (pbMul_eq k (pbMul h mul)) (pbMul_eq (k ≫ h) mul)
    (conj_comparison_pullbackComp k h Pm Pn) (pullbackComp_hom_split k h mul)

end DCAG.AlgebraicGeometry.TwistMulLeg

end
