/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/TwistDataConstruction/Absolute.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import SchemeTheory.ConstructionsOfSchemes.ThetaMultiplicative.Basic
public import SchemeTheory.MoreOnMorphisms.Constructions.ProjConeTwistPresentation

/-!
# The product of local sections of the twisting sheaves

For a graded ring `𝒜`, the product `𝒪(i) × 𝒪(j) ⟶ 𝒪(i + j)` of local sections on `Proj 𝒜` is
computed at each point. It is associative and has the section `1` of `𝒪(0)` as unit [Stacks, Tag
01MN].

## Main definitions

* `twistProd`: the product of two local sections of the twists, over an object of the opposite
  category of opens.
* `twistUnit`: the unit section of `𝒪(0)`, over an object of the opposite category of opens.

## Main results

* `twistProd_heq_assoc`: the product of local sections of the twists is associative.
* `twistProd_heq_one_mul`: the unit section is a left unit for the product.
* `twistProd_heq_mul_one`: the unit section is a right unit for the product.

## References

* [Stacks Project, Tag 01MN](https://stacks.math.columbia.edu/tag/01MN)
* [Stacks Project, Tag 01MO](https://stacks.math.columbia.edu/tag/01MO)
* [Stacks Project, Tag 01NR](https://stacks.math.columbia.edu/tag/01NR)
* [Stacks Project, Tag 0FQW](https://stacks.math.columbia.edu/tag/0FQW)
-/

@[expose] public noncomputable section

open CategoryTheory TopologicalSpace Opposite
open AlgebraicGeometry
open AlgebraicGeometry.ProjectiveSpectrum.Proj
open DCAG.AlgebraicGeometry.ProjTwistSections
open DCAG.AlgebraicGeometry.RelativeProjTwists

namespace DCAG.AlgebraicGeometry.TwistDataConstruction

universe u

attribute [local implicit_reducible] TopCat.Sheaf sheafCompose
  DCAG.SheafOfModules.TensorSheafification.structureSheaf
attribute [local instance_reducible] ProjectiveSpectrum.top

variable {R : Type u} {σ : Type u} [CommRing R] [SetLike σ R] [AddSubgroupClass σ R]
  (𝒜 : ℕ → σ) [GradedRing 𝒜]

/-! ### Sections of a twist -/

/-- Two sections of a twist which agree at every point are equal. -/
theorem twist_ext {n : ℤ} {X : ((AlgebraicGeometry.Proj 𝒜).Opens)ᵒᵖ}
    {a b : (twistingSheaf 𝒜 n).val.obj X} (h : ∀ x : X.unop, a.1 x = b.1 x) : a = b :=
  Subtype.ext (funext h)

/-! ### The product and the unit -/

/-- The product of two local sections of the twists, over an object of the opposite category of
opens. -/
def twistProd (i j : ℤ) {X : ((AlgebraicGeometry.Proj 𝒜).Opens)ᵒᵖ}
    (a : (twistingSheaf 𝒜 i).val.obj X) (b : (twistingSheaf 𝒜 j).val.obj X) :
    (twistingSheaf 𝒜 (i + j)).val.obj X :=
  absoluteTwistProduct 𝒜 i j X.unop a b

/-- The unit section of `𝒪(0)`, over an object of the opposite category of opens. -/
def twistUnit {X : ((AlgebraicGeometry.Proj 𝒜).Opens)ᵒᵖ} :
    (twistingSheaf 𝒜 0).val.obj X :=
  absoluteTwistUnit 𝒜 X.unop

/-- The value of the product at a point is the product of the values. -/
theorem twistProd_val (i j : ℤ) {X : ((AlgebraicGeometry.Proj 𝒜).Opens)ᵒᵖ}
    (a : (twistingSheaf 𝒜 i).val.obj X) (b : (twistingSheaf 𝒜 j).val.obj X) (x : X.unop) :
    (twistProd 𝒜 i j a b).1 x = a.1 x * b.1 x :=
  TwistRigidity.absoluteTwistProduct_apply 𝒜 i j X.unop a b x

/-- The unit section has the value `1` at every point. -/
theorem twistUnit_val {X : ((AlgebraicGeometry.Proj 𝒜).Opens)ᵒᵖ} (x : X.unop) :
    (twistUnit 𝒜 (X := X)).1 x = 1 :=
  ThetaMultiplicative.absoluteTwistUnit_apply 𝒜 X.unop x

/-! ### Compatibility with restriction -/

/-- The product commutes with restriction. -/
theorem twistProd_naturality (i j : ℤ)
    {X Y : ((AlgebraicGeometry.Proj 𝒜).Opens)ᵒᵖ} (f : X ⟶ Y)
    (a : (twistingSheaf 𝒜 i).val.obj X) (b : (twistingSheaf 𝒜 j).val.obj X) :
    (twistingSheaf 𝒜 (i + j)).val.map f (twistProd 𝒜 i j a b) =
      twistProd 𝒜 i j ((twistingSheaf 𝒜 i).val.map f a)
        ((twistingSheaf 𝒜 j).val.map f b) :=
  twist_ext 𝒜 fun x ↦
    (twistProd_val 𝒜 i j a b (f.unop x)).trans
      (twistProd_val 𝒜 i j ((twistingSheaf 𝒜 i).val.map f a)
        ((twistingSheaf 𝒜 j).val.map f b) x).symm

/-! ### Associativity and units -/

/-- Sections of twists of equal degrees are heterogeneously equal if they agree at every point. -/
private theorem heq_of_val_eq {k l : ℤ} (e : k = l) {X : ((AlgebraicGeometry.Proj 𝒜).Opens)ᵒᵖ}
    {x : (twistingSheaf 𝒜 k).val.obj X} {y : (twistingSheaf 𝒜 l).val.obj X}
    (h : ∀ p : X.unop, x.1 p = y.1 p) : HEq x y := by
  subst e
  exact heq_of_eq (twist_ext 𝒜 h)

/-- The product of local sections of the twists is associative. -/
theorem twistProd_heq_assoc (i j k : ℤ)
    {X : ((AlgebraicGeometry.Proj 𝒜).Opens)ᵒᵖ} (a : (twistingSheaf 𝒜 i).val.obj X)
    (b : (twistingSheaf 𝒜 j).val.obj X) (c : (twistingSheaf 𝒜 k).val.obj X) :
    HEq (twistProd 𝒜 (i + j) k (twistProd 𝒜 i j a b) c)
      (twistProd 𝒜 i (j + k) a (twistProd 𝒜 j k b c)) := by
  refine heq_of_val_eq 𝒜 (add_assoc i j k) fun x ↦ ?_
  simp only [twistProd_val, mul_assoc]

/-- The unit section is a left unit for the product. -/
theorem twistProd_heq_one_mul (i : ℤ)
    {X : ((AlgebraicGeometry.Proj 𝒜).Opens)ᵒᵖ} (a : (twistingSheaf 𝒜 i).val.obj X) :
    HEq (twistProd 𝒜 0 i (twistUnit 𝒜) a) a := by
  refine heq_of_val_eq 𝒜 (zero_add i) fun x ↦ ?_
  simp only [twistProd_val, twistUnit_val, one_mul]

/-- The unit section is a right unit for the product. -/
theorem twistProd_heq_mul_one (i : ℤ)
    {X : ((AlgebraicGeometry.Proj 𝒜).Opens)ᵒᵖ} (a : (twistingSheaf 𝒜 i).val.obj X) :
    HEq (twistProd 𝒜 i 0 a (twistUnit 𝒜)) a := by
  refine heq_of_val_eq 𝒜 (add_zero i) fun x ↦ ?_
  simp only [twistProd_val, twistUnit_val, mul_one]

/-! ### The graded algebra -/

/-- The product of local sections of the twists as an `𝒪`-bilinear map of sheaves of modules. -/
def twistMul (i j : ℤ) :
    SheafOfModules.BilinearMap (twistingSheaf 𝒜 i) (twistingSheaf 𝒜 j)
      (twistingSheaf 𝒜 (i + j)) :=
  ProjConeTwist.twistMul 𝒜 i j

/-- The unit section of `𝒪(0)` as a compatible family of sections over all opens. -/
def twistOne : (twistingSheaf 𝒜 0).sections :=
  ProjConeTwist.twistOne 𝒜

end DCAG.AlgebraicGeometry.TwistDataConstruction

end
