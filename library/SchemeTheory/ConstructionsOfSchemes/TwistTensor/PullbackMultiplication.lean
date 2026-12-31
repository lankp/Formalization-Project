/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/TwistTensor/PullbackMultiplication.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs.
-/
module

public import Preliminaries.CommutativeAlgebra.GradedAlgebra.VeroneseGrading
public import SchemeTheory.ConstructionsOfSchemes.Constructions.ProjTwistTensorPow
public import SchemeTheory.ConstructionsOfSchemes.Constructions.ProjTwistTensorPowDegreeOpen
public import SchemeTheory.ConstructionsOfSchemes.ProjRepresentsF1.Basic
public import SchemeTheory.ConstructionsOfSchemes.RelativeProj.Twist.Comparison
public import SchemeTheory.ConstructionsOfSchemes.TwistMapsInvertible.Basic
public import SchemeTheory.ConstructionsOfSchemes.TwistTensor.MultiplicationCommutativity

/-!
# The pullback of the multiplication of the twists on `Proj S`

Let `S` be a graded ring and `f : X ⟶ Proj S` a morphism of ringed spaces.  Pullback
commutes with tensor products, so the multiplication maps of the twists give maps
`f^*𝒪(a) ⊗ f^*𝒪(b) ⟶ f^*𝒪(a + b)`.  They are associative and unital.  On the open `U_d`, the union
of the `D₊(f)` with `f` of degree `d`, they are the isomorphisms
`DCAG.AlgebraicGeometry.ProjTwistTensorPowDegreeOpen.twistMulIso`.

## Main definitions

* `DCAG.AlgebraicGeometry.TwistTensor.pullbackTwist`,
  `DCAG.AlgebraicGeometry.TwistTensor.pullbackTwistMul` and
  `DCAG.AlgebraicGeometry.TwistTensor.pullbackTwistUnit`: the pullback of the twists, of their
  multiplication and of its unit.
* `DCAG.AlgebraicGeometry.TwistTensor.twistRS`, `DCAG.AlgebraicGeometry.TwistTensor.twistUnitRS` and
  `DCAG.AlgebraicGeometry.TwistTensor.twistMulRS`: the twists, their unit and their multiplication
  over the structure sheaf of the ringed space `Proj S`.
* `DCAG.AlgebraicGeometry.TwistTensor.degreeOpenHom`: the open immersion `U_d ⟶ Proj S`.
* `DCAG.AlgebraicGeometry.TwistTensor.twistMulHom`: the multiplication on `U_d`.

## Main results

* `DCAG.AlgebraicGeometry.TwistTensor.pullbackTwistMul_tmul`: the multiplication on pure tensors of
  pullbacks of sections.
* `DCAG.AlgebraicGeometry.TwistTensor.pullbackTwistMul_assoc`,
  `DCAG.AlgebraicGeometry.TwistTensor.pullbackTwistMul_one_left` and
  `DCAG.AlgebraicGeometry.TwistTensor.pullbackTwistMul_one_right`: associativity and the unit laws.
* `DCAG.AlgebraicGeometry.TwistTensor.twistMulHom_eq_pullbackTwistMul`: the comparison on `U_d`,
  with the laws `DCAG.AlgebraicGeometry.TwistTensor.twistMulHom_assoc`,
  `DCAG.AlgebraicGeometry.TwistTensor.twistMulHom_one_left` and
  `DCAG.AlgebraicGeometry.TwistTensor.twistMulHom_one_right`.

## Implementation notes

The structure sheaf of `Proj S` as a sheaf of rings has two forms, `projStructureRing` and
`DCAG.RingedSpace.structureRingSheaf`, which are equal by definition.  The declarations with `RS` in
their names use the second, over which pullback is defined.

## References

* [Stacks Project, Tag 01MO](https://stacks.math.columbia.edu/tag/01MO)
* [Stacks Project, Tag 01CA](https://stacks.math.columbia.edu/tag/01CA)
* [Stacks Project, Tag 01CD](https://stacks.math.columbia.edu/tag/01CD)
* [Stacks Project, Tag 01N5](https://stacks.math.columbia.edu/tag/01N5)
* [Stacks Project, Tag 01MU](https://stacks.math.columbia.edu/tag/01MU)
-/

@[expose] public noncomputable section

open CategoryTheory MonoidalCategory TopologicalSpace Opposite
open AlgebraicGeometry RingedSpaceModuleAdjunction PresheafOfModules
open AlgebraicGeometry.ProjectiveSpectrum.Proj
open DCAG.AlgebraicGeometry.CommonDegreeTwist
open DCAG.AlgebraicGeometry.ProjInvertibleLocus
open DCAG.PullbackTensorCoherence
open DCAG.RelativeVeryAmple
open DCAG.RingedSpace
open scoped TensorProduct

namespace DCAG.AlgebraicGeometry.TwistTensor

universe u w

variable {S : Type u} {σ : Type w} [CommRing S] [SetLike σ S] [AddSubgroupClass σ S]
  (𝒮 : ℕ → σ) [GradedRing 𝒮]

attribute [local instance_reducible] ProjectiveSpectrum.top

attribute [local instance] DCAG.PullbackGradedAlgebra.monoidalCategory

variable {X : RingedSpace.{u, u}} (f : X ⟶ (AlgebraicGeometry.Proj 𝒮).toRingedSpace)

/-- The pullback `f^*𝒪(a)`. -/
abbrev pullbackTwist (a : ℤ) : SheafOfModules.{u} (structureRingSheaf X) :=
  (pullbackFunctor f).obj (twist 𝒮 a)

/-- The comparison `f^*(𝒪(a) ⊗ 𝒪(b)) ⟶ f^*𝒪(a) ⊗ f^*𝒪(b)` is an isomorphism. -/
instance isIso_pullbackTensorComparison_twist (a b : ℤ) :
    IsIso (pullbackTensorComparison f (twist 𝒮 a) (twist 𝒮 b)) :=
  DCAG.PullbackTensorCoherence.isIso_pullbackTensorComparison f (twist 𝒮 a) (twist 𝒮 b)

/-- The comparison `f^*((𝒪(a) ⊗ 𝒪(b)) ⊗ 𝒪(c)) ⟶ f^*(𝒪(a) ⊗ 𝒪(b)) ⊗ f^*𝒪(c)` is an isomorphism. -/
instance isIso_pullbackTensorComparison_twist₂ (a b c : ℤ) :
    IsIso (pullbackTensorComparison f (twist 𝒮 a ⊗ twist 𝒮 b) (twist 𝒮 c)) :=
  DCAG.PullbackTensorCoherence.isIso_pullbackTensorComparison f
    (twist 𝒮 a ⊗ twist 𝒮 b) (twist 𝒮 c)

/-- The multiplication `f^*𝒪(a) ⊗ f^*𝒪(b) ⟶ f^*𝒪(a + b)`: the pullback of that of the twists. -/
def pullbackTwistMul (a b : ℤ) :
    pullbackTwist 𝒮 f a ⊗ pullbackTwist 𝒮 f b ⟶ pullbackTwist 𝒮 f (a + b) :=
  inv (pullbackTensorComparison f (twist 𝒮 a) (twist 𝒮 b)) ≫
    (pullbackFunctor f).map (twistMul 𝒮 a b)

/-- The multiplication sends the pure tensor of the pullbacks of two sections to the pullback of
their product. -/
theorem pullbackTwistMul_tmul (a b : ℤ) (U : (Opens (ProjectiveSpectrum.top 𝒮))ᵒᵖ)
    (s : (twist 𝒮 a).val.obj U) (t : (twist 𝒮 b).val.obj U) :
    (pullbackTwistMul 𝒮 f a b).val.app ((opensMap f).op.obj U)
        (tmul X (pullbackTwist 𝒮 f a) (pullbackTwist 𝒮 f b) ((opensMap f).op.obj U)
          (pullbackUnit f (twist 𝒮 a) U s) (pullbackUnit f (twist 𝒮 b) U t)) =
      pullbackUnit f (twist 𝒮 (a + b)) U (mulSection 𝒮 a b U s t) := by
  rw [pullbackTwistMul, SheafOfModules.comp_val_app_apply,
    ← pullbackTensorComparison_pullbackUnit f (twist 𝒮 a) (twist 𝒮 b) U s t,
    inv_val_app_apply]
  exact pullbackUnit_naturality f (twistMul 𝒮 a b) U
    (tmul (AlgebraicGeometry.Proj 𝒮).toRingedSpace (twist 𝒮 a) (twist 𝒮 b) U s t)

/-- The isomorphism `f^*((𝒪(a) ⊗ 𝒪(b)) ⊗ 𝒪(c)) ≅ (f^*𝒪(a) ⊗ f^*𝒪(b)) ⊗ f^*𝒪(c)`. -/
def pullbackTwistComparison₂ (a b c : ℤ) :
    (pullbackFunctor f).obj ((twist 𝒮 a ⊗ twist 𝒮 b) ⊗ twist 𝒮 c) ≅
      (pullbackTwist 𝒮 f a ⊗ pullbackTwist 𝒮 f b) ⊗ pullbackTwist 𝒮 f c :=
  asIso (pullbackTensorComparison f (twist 𝒮 a ⊗ twist 𝒮 b) (twist 𝒮 c)) ≪≫
    whiskerRightIso (asIso (pullbackTensorComparison f (twist 𝒮 a) (twist 𝒮 b)))
      (pullbackTwist 𝒮 f c)

/-- If `φ` sends the section `x` to `y`, then `φ ≫ ψ` sends `x` to `ψ y`. -/
private theorem comp_val_app_eq_of_eq {A B C : SheafOfModules.{u} (structureRingSheaf X)}
    (φ : A ⟶ B) (ψ : B ⟶ C) (V : (Opens X.carrier)ᵒᵖ) {x : A.val.obj V} {y : B.val.obj V}
    (h : φ.val.app V x = y) : (φ ≫ ψ).val.app V x = ψ.val.app V y :=
  (SheafOfModules.comp_val_app_apply _ _ _ _).trans (congrArg _ h)

/-- If `u` sends the section `a` to `a'`, then `u ▷ B` sends `a ⊗ b` to `a' ⊗ b`. -/
private theorem whiskerRight_tmul_of_eq {A A' B : SheafOfModules.{u} (structureRingSheaf X)}
    (u : A ⟶ A') (V : (Opens X.carrier)ᵒᵖ) {a : A.val.obj V} {a' : A'.val.obj V}
    (b : B.val.obj V) (h : u.val.app V a = a') :
    (u ▷ B).val.app V (tmul X A B V a b) = tmul X A' B V a' b :=
  (whiskerRight_tmul u V a b).trans (congrArg (fun z ↦ tmul X A' B V z b) h)

/-- If `v` sends the section `b` to `b'`, then `A ◁ v` sends `a ⊗ b` to `a ⊗ b'`. -/
private theorem whiskerLeft_tmul_of_eq {A B B' : SheafOfModules.{u} (structureRingSheaf X)}
    (v : B ⟶ B') (V : (Opens X.carrier)ᵒᵖ) (a : A.val.obj V) {b : B.val.obj V}
    {b' : B'.val.obj V} (h : v.val.app V b = b') :
    (A ◁ v).val.app V (tmul X A B V a b) = tmul X A B' V a b' :=
  (whiskerLeft_tmul v V a b).trans (congrArg (fun z ↦ tmul X A B' V a z) h)

/-- The isomorphism `pullbackTwistComparison₂` sends the pullback of a pure tensor of three sections
to the pure tensor of their pullbacks. -/
theorem pullbackTwistComparison₂_hom_pullbackUnit (a b c : ℤ)
    (U : (Opens (ProjectiveSpectrum.top 𝒮))ᵒᵖ) (p : (twist 𝒮 a).val.obj U)
    (q : (twist 𝒮 b).val.obj U) (r : (twist 𝒮 c).val.obj U) :
    (pullbackTwistComparison₂ 𝒮 f a b c).hom.val.app ((opensMap f).op.obj U)
        (pullbackUnit f ((twist 𝒮 a ⊗ twist 𝒮 b) ⊗ twist 𝒮 c) U
          (tmul (AlgebraicGeometry.Proj 𝒮).toRingedSpace (twist 𝒮 a ⊗ twist 𝒮 b) (twist 𝒮 c) U
            (tmul (AlgebraicGeometry.Proj 𝒮).toRingedSpace (twist 𝒮 a) (twist 𝒮 b) U p q) r)) =
      tmul X (pullbackTwist 𝒮 f a ⊗ pullbackTwist 𝒮 f b) (pullbackTwist 𝒮 f c)
        ((opensMap f).op.obj U)
        (tmul X (pullbackTwist 𝒮 f a) (pullbackTwist 𝒮 f b) ((opensMap f).op.obj U)
          (pullbackUnit f (twist 𝒮 a) U p) (pullbackUnit f (twist 𝒮 b) U q))
        (pullbackUnit f (twist 𝒮 c) U r) :=
  (comp_val_app_eq_of_eq _ _ _
    (pullbackTensorComparison_pullbackUnit f (twist 𝒮 a ⊗ twist 𝒮 b) (twist 𝒮 c) U
      (tmul (AlgebraicGeometry.Proj 𝒮).toRingedSpace (twist 𝒮 a) (twist 𝒮 b) U p q) r)).trans
    (whiskerRight_tmul_of_eq _ _ _
      (pullbackTensorComparison_pullbackUnit f (twist 𝒮 a) (twist 𝒮 b) U p q))

/-- The product `(p q) r` of the pullbacks of three sections is the pullback of their product. -/
private theorem pullbackTwistMul_whiskerRight_comp_tmul
    (a b c : ℤ) (U : (Opens (ProjectiveSpectrum.top 𝒮))ᵒᵖ) (p : (twist 𝒮 a).val.obj U)
    (q : (twist 𝒮 b).val.obj U) (r : (twist 𝒮 c).val.obj U) :
    (pullbackTwistMul 𝒮 f a b ▷ pullbackTwist 𝒮 f c ≫
        pullbackTwistMul 𝒮 f (a + b) c).val.app ((opensMap f).op.obj U)
        (tmul X (pullbackTwist 𝒮 f a ⊗ pullbackTwist 𝒮 f b) (pullbackTwist 𝒮 f c)
          ((opensMap f).op.obj U)
          (tmul X (pullbackTwist 𝒮 f a) (pullbackTwist 𝒮 f b) ((opensMap f).op.obj U)
            (pullbackUnit f (twist 𝒮 a) U p) (pullbackUnit f (twist 𝒮 b) U q))
          (pullbackUnit f (twist 𝒮 c) U r)) =
      pullbackUnit f (twist 𝒮 (a + b + c)) U
        (mulSection 𝒮 (a + b) c U (mulSection 𝒮 a b U p q) r) :=
  (comp_val_app_eq_of_eq _ _ _ (whiskerRight_tmul_of_eq _ _ _
    (pullbackTwistMul_tmul 𝒮 f a b U p q))).trans
    (pullbackTwistMul_tmul 𝒮 f (a + b) c U (mulSection 𝒮 a b U p q) r)

/-- The product `p (q r)` of the pullbacks of three sections is the pullback of their product. -/
private theorem whiskerLeft_pullbackTwistMul_comp_tmul
    (a b c : ℤ) (U : (Opens (ProjectiveSpectrum.top 𝒮))ᵒᵖ) (p : (twist 𝒮 a).val.obj U)
    (q : (twist 𝒮 b).val.obj U) (r : (twist 𝒮 c).val.obj U) :
    ((α_ (pullbackTwist 𝒮 f a) (pullbackTwist 𝒮 f b) (pullbackTwist 𝒮 f c)).hom ≫
        pullbackTwist 𝒮 f a ◁ pullbackTwistMul 𝒮 f b c ≫
          pullbackTwistMul 𝒮 f a (b + c) ≫
            (pullbackFunctor f).map
              (eqToHom (congrArg (twist 𝒮) (add_assoc a b c).symm))).val.app
        ((opensMap f).op.obj U)
        (tmul X (pullbackTwist 𝒮 f a ⊗ pullbackTwist 𝒮 f b) (pullbackTwist 𝒮 f c)
          ((opensMap f).op.obj U)
          (tmul X (pullbackTwist 𝒮 f a) (pullbackTwist 𝒮 f b) ((opensMap f).op.obj U)
            (pullbackUnit f (twist 𝒮 a) U p) (pullbackUnit f (twist 𝒮 b) U q))
          (pullbackUnit f (twist 𝒮 c) U r)) =
      pullbackUnit f (twist 𝒮 (a + b + c)) U
        ((eqToHom (congrArg (twist 𝒮) (add_assoc a b c).symm)).val.app U
          (mulSection 𝒮 a (b + c) U p (mulSection 𝒮 b c U q r))) := by
  refine (comp_val_app_eq_of_eq _ _ _ (associator_hom_tmul _ _ _ _)).trans ?_
  refine (comp_val_app_eq_of_eq _ _ _ (whiskerLeft_tmul_of_eq _ _ _
    (pullbackTwistMul_tmul 𝒮 f b c U q r))).trans ?_
  refine (comp_val_app_eq_of_eq _ _ _ (pullbackTwistMul_tmul 𝒮 f a (b + c) U p
    (mulSection 𝒮 b c U q r))).trans ?_
  exact pullbackUnit_naturality f (eqToHom (congrArg (twist 𝒮) (add_assoc a b c).symm)) U
    (mulSection 𝒮 a (b + c) U p (mulSection 𝒮 b c U q r))

/-- The multiplication of the sheaves `f^*𝒪(a)` is associative, up to the isomorphism
`f^*𝒪(a + (b + c)) ≅ f^*𝒪(a + b + c)`. -/
theorem pullbackTwistMul_assoc (a b c : ℤ) :
    pullbackTwistMul 𝒮 f a b ▷ pullbackTwist 𝒮 f c ≫ pullbackTwistMul 𝒮 f (a + b) c =
      (α_ (pullbackTwist 𝒮 f a) (pullbackTwist 𝒮 f b) (pullbackTwist 𝒮 f c)).hom ≫
        pullbackTwist 𝒮 f a ◁ pullbackTwistMul 𝒮 f b c ≫
          pullbackTwistMul 𝒮 f a (b + c) ≫
            (pullbackFunctor f).map
              (eqToHom (congrArg (twist 𝒮) (add_assoc a b c).symm)) := by
  refine (Iso.cancel_iso_hom_left (pullbackTwistComparison₂ 𝒮 f a b c) _ _).mp ?_
  refine pullback_tensor_hom_ext₂ f fun U p q r ↦ ?_
  have he := pullbackTwistComparison₂_hom_pullbackUnit 𝒮 f a b c U p q r
  refine Eq.trans (SheafOfModules.comp_val_app_apply _ _ _ _)
    (Eq.trans ?_ (SheafOfModules.comp_val_app_apply _ _ _ _).symm)
  rw [he]
  exact Eq.trans (pullbackTwistMul_whiskerRight_comp_tmul 𝒮 f a b c U p q r)
    (Eq.trans (congrArg (pullbackUnit f (twist 𝒮 (a + b + c)) U) (mulSection_assoc 𝒮 a b c U p q r))
      (whiskerLeft_pullbackTwistMul_comp_tmul 𝒮 f a b c U p q r).symm)

/-- The form of `pullbackTwistMul_assoc` in which the degrees `a + b`, `b + c` and `a + b + c` are
replaced by equal ones. -/
private theorem pullbackTwistMul_assoc_transport {a b c a' b' e : ℤ} (ha : a + b = a')
    (hb : b + c = b') (h₁ : a' + c = e) (h₂ : a + b' = e) :
    (pullbackTwistMul 𝒮 f a b ≫ eqToHom (congrArg (pullbackTwist 𝒮 f) ha)) ▷
          pullbackTwist 𝒮 f c ≫
        (pullbackTwistMul 𝒮 f a' c ≫ eqToHom (congrArg (pullbackTwist 𝒮 f) h₁)) =
      (α_ (pullbackTwist 𝒮 f a) (pullbackTwist 𝒮 f b) (pullbackTwist 𝒮 f c)).hom ≫
        pullbackTwist 𝒮 f a ◁
            (pullbackTwistMul 𝒮 f b c ≫ eqToHom (congrArg (pullbackTwist 𝒮 f) hb)) ≫
          (pullbackTwistMul 𝒮 f a b' ≫ eqToHom (congrArg (pullbackTwist 𝒮 f) h₂)) := by
  subst ha
  subst hb
  subst h₁
  simp only [eqToHom_refl, Category.comp_id]
  refine Eq.trans (pullbackTwistMul_assoc 𝒮 f a b c) ?_
  refine congrArg (fun φ ↦
    (α_ (pullbackTwist 𝒮 f a) (pullbackTwist 𝒮 f b) (pullbackTwist 𝒮 f c)).hom ≫
      pullbackTwist 𝒮 f a ◁ pullbackTwistMul 𝒮 f b c ≫
        pullbackTwistMul 𝒮 f a (b + c) ≫ φ) ?_
  exact eqToHom_map (pullbackFunctor f) (congrArg (twist 𝒮) (add_assoc a b c).symm)

section Unit

/-- The twist `𝒪(a)`, over the structure sheaf of the ringed space `Proj S`. -/
def twistRS (a : ℤ) :
    SheafOfModules.{u} (structureRingSheaf (AlgebraicGeometry.Proj 𝒮).toRingedSpace) :=
  twist 𝒮 a

/-- The unit `𝒪 ⟶ 𝒪(0)` of the twists, over the structure sheaf of the ringed space `Proj S`. -/
def twistUnitRS :
    𝟙_ (SheafOfModules.{u} (structureRingSheaf (AlgebraicGeometry.Proj 𝒮).toRingedSpace)) ⟶
      twistRS 𝒮 0 :=
  twistUnit 𝒮

/-- The multiplication `𝒪(a) ⊗ 𝒪(b) ⟶ 𝒪(a + b)`, over the structure sheaf of the ringed space
`Proj S`. -/
def twistMulRS (a b : ℤ) : twistRS 𝒮 a ⊗ twistRS 𝒮 b ⟶ twistRS 𝒮 (a + b) :=
  twistMul 𝒮 a b

/-- The left unit law of the multiplication of the twists. -/
theorem twistUnitRS_twistMulRS (b : ℤ) :
    twistUnitRS 𝒮 ▷ twistRS 𝒮 b ≫ twistMulRS 𝒮 0 b =
      (λ_ (twistRS 𝒮 b)).hom ≫ eqToHom (congrArg (twistRS 𝒮) (zero_add b).symm) :=
  one_twistMul 𝒮 b

/-- The right unit law of the multiplication of the twists. -/
theorem twistMulRS_twistUnitRS (a : ℤ) :
    twistRS 𝒮 a ◁ twistUnitRS 𝒮 ≫ twistMulRS 𝒮 a 0 =
      (ρ_ (twistRS 𝒮 a)).hom ≫ eqToHom (congrArg (twistRS 𝒮) (add_zero a).symm) :=
  twistMul_one 𝒮 a

/-- The pullback `f^*𝒪(a)`, for `𝒪(a)` over the structure sheaf of the ringed space `Proj S`. -/
abbrev pullbackTwistRS (a : ℤ) : SheafOfModules.{u} (structureRingSheaf X) :=
  (pullbackFunctor f).obj (twistRS 𝒮 a)

/-- The comparison `f^*(𝒪(a) ⊗ 𝒪(b)) ⟶ f^*𝒪(a) ⊗ f^*𝒪(b)` is an isomorphism. -/
instance isIso_pullbackTensorComparison_twistRS (a b : ℤ) :
    IsIso (pullbackTensorComparison f (twistRS 𝒮 a) (twistRS 𝒮 b)) :=
  DCAG.PullbackTensorCoherence.isIso_pullbackTensorComparison f (twistRS 𝒮 a) (twistRS 𝒮 b)

/-- The comparison `f^*(𝒪 ⊗ 𝒪(b)) ⟶ f^*𝒪 ⊗ f^*𝒪(b)` is an isomorphism. -/
instance isIso_pullbackTensorComparison_unit_twistRS (b : ℤ) :
    IsIso (pullbackTensorComparison f
      (𝟙_ (SheafOfModules.{u}
        (structureRingSheaf (AlgebraicGeometry.Proj 𝒮).toRingedSpace))) (twistRS 𝒮 b)) :=
  DCAG.PullbackTensorCoherence.isIso_pullbackTensorComparison f _ (twistRS 𝒮 b)

/-- The comparison `f^*(𝒪(a) ⊗ 𝒪) ⟶ f^*𝒪(a) ⊗ f^*𝒪` is an isomorphism. -/
instance isIso_pullbackTensorComparison_twistRS_unit (a : ℤ) :
    IsIso (pullbackTensorComparison f (twistRS 𝒮 a)
      (𝟙_ (SheafOfModules.{u}
        (structureRingSheaf (AlgebraicGeometry.Proj 𝒮).toRingedSpace)))) :=
  DCAG.PullbackTensorCoherence.isIso_pullbackTensorComparison f (twistRS 𝒮 a) _

/-- The unit `𝒪_X ⟶ f^*𝒪(0)` of the multiplication: the pullback of that of the twists. -/
def pullbackTwistUnit : 𝟙_ (SheafOfModules.{u} (structureRingSheaf X)) ⟶ pullbackTwistRS 𝒮 f 0 :=
  inv (pullbackUnitComparison f) ≫ (pullbackFunctor f).map (twistUnitRS 𝒮)

/-- The multiplication `f^*𝒪(a) ⊗ f^*𝒪(b) ⟶ f^*𝒪(a + b)`, between the sheaves `pullbackTwistRS`. -/
def pullbackTwistMulRS (a b : ℤ) :
    pullbackTwistRS 𝒮 f a ⊗ pullbackTwistRS 𝒮 f b ⟶ pullbackTwistRS 𝒮 f (a + b) :=
  pullbackTwistMul 𝒮 f a b

/-- The multiplication is the inverse of the comparison followed by the pullback of that of the
twists. -/
private theorem pullbackTwistMulRS_eq_inv_comp (a b : ℤ) :
    pullbackTwistMulRS 𝒮 f a b =
      inv (pullbackTensorComparison f (twistRS 𝒮 a) (twistRS 𝒮 b)) ≫
        (pullbackFunctor f).map (twistMulRS 𝒮 a b) := rfl

/-- The comparison `f^*𝒪 ⟶ 𝒪_X` followed by the unit is the pullback of the unit of the twists. -/
private theorem pullbackUnitComparison_comp_pullbackTwistUnit :
    pullbackUnitComparison f ≫ pullbackTwistUnit 𝒮 f =
      (pullbackFunctor f).map (twistUnitRS 𝒮) :=
  IsIso.hom_inv_id_assoc (pullbackUnitComparison f) ((pullbackFunctor f).map (twistUnitRS 𝒮))

/-- The comparison for `𝒪 ⊗ 𝒪(b)` and `𝒪(0) ⊗ 𝒪(b)` is compatible with the unit. -/
private theorem map_twistUnitRS_whiskerRight_comp_inv (b : ℤ) :
    (pullbackFunctor f).map (twistUnitRS 𝒮) ▷ pullbackTwistRS 𝒮 f b ≫
        inv (pullbackTensorComparison f (twistRS 𝒮 0) (twistRS 𝒮 b)) =
      inv (pullbackTensorComparison f
          (𝟙_ (SheafOfModules.{u}
            (structureRingSheaf (AlgebraicGeometry.Proj 𝒮).toRingedSpace))) (twistRS 𝒮 b)) ≫
        (pullbackFunctor f).map (twistUnitRS 𝒮 ▷ twistRS 𝒮 b) := by
  rw [IsIso.comp_inv_eq, Category.assoc, IsIso.eq_inv_comp]
  exact (pullbackTensorComparison_naturality_left f (B := twistRS 𝒮 b) (twistUnitRS 𝒮)).symm

/-- The left unit law: on `𝒪_X ⊗ f^*𝒪(b)`, the unit followed by the multiplication is the left
unitor followed by `f^*𝒪(b) ≅ f^*𝒪(0 + b)`. -/
theorem pullbackTwistMul_one_left (b : ℤ) :
    pullbackTwistUnit 𝒮 f ▷ pullbackTwistRS 𝒮 f b ≫ pullbackTwistMulRS 𝒮 f 0 b =
      (λ_ (pullbackTwistRS 𝒮 f b)).hom ≫
        (pullbackFunctor f).map (eqToHom (congrArg (twistRS 𝒮) (zero_add b).symm)) := by
  have hlu := (congrArg (fun z ↦ inv (pullbackTensorComparison f
        (𝟙_ (SheafOfModules.{u}
          (structureRingSheaf (AlgebraicGeometry.Proj 𝒮).toRingedSpace))) (twistRS 𝒮 b)) ≫ z)
      (pullbackTensorComparison_leftUnitor f (twistRS 𝒮 b))).trans
    (IsIso.inv_hom_id_assoc _ _)
  rw [← cancel_epi (pullbackUnitComparison f ▷ pullbackTwistRS 𝒮 f b), ← Category.assoc,
    ← MonoidalCategory.comp_whiskerRight, pullbackUnitComparison_comp_pullbackTwistUnit,
    pullbackTwistMulRS_eq_inv_comp, ← Category.assoc, map_twistUnitRS_whiskerRight_comp_inv,
    Category.assoc, ← (pullbackFunctor f).map_comp, twistUnitRS_twistMulRS,
    (pullbackFunctor f).map_comp, ← Category.assoc, hlu, Category.assoc]

/-- The form of `pullbackTwistMul_one_left` in which the degrees `0` and `0 + b` are replaced by
equal ones. -/
private theorem pullbackTwistMul_one_left_transport {a b e : ℤ} (ha : (0 : ℤ) = a) (h₁ : a + b = e)
    (h₂ : b = e) :
    (pullbackTwistUnit 𝒮 f ≫ eqToHom (congrArg (pullbackTwistRS 𝒮 f) ha)) ▷
          pullbackTwistRS 𝒮 f b ≫
        (pullbackTwistMulRS 𝒮 f a b ≫ eqToHom (congrArg (pullbackTwistRS 𝒮 f) h₁)) =
      (λ_ (pullbackTwistRS 𝒮 f b)).hom ≫ eqToHom (congrArg (pullbackTwistRS 𝒮 f) h₂) := by
  subst ha
  subst h₂
  simp only [eqToHom_refl, Category.comp_id]
  rw [← Category.assoc, pullbackTwistMul_one_left, eqToHom_map, Category.assoc, eqToHom_trans,
    eqToHom_refl, Category.comp_id]

/-- The comparison for `𝒪(a) ⊗ 𝒪` and `𝒪(a) ⊗ 𝒪(0)` is compatible with the unit. -/
private theorem whiskerLeft_map_twistUnitRS_comp_inv (a : ℤ) :
    pullbackTwistRS 𝒮 f a ◁ (pullbackFunctor f).map (twistUnitRS 𝒮) ≫
        inv (pullbackTensorComparison f (twistRS 𝒮 a) (twistRS 𝒮 0)) =
      inv (pullbackTensorComparison f (twistRS 𝒮 a)
          (𝟙_ (SheafOfModules.{u}
            (structureRingSheaf (AlgebraicGeometry.Proj 𝒮).toRingedSpace)))) ≫
        (pullbackFunctor f).map (twistRS 𝒮 a ◁ twistUnitRS 𝒮) := by
  rw [IsIso.comp_inv_eq, Category.assoc, IsIso.eq_inv_comp]
  exact (pullbackTensorComparison_naturality_right f (A := twistRS 𝒮 a) (twistUnitRS 𝒮)).symm

/-- The right unit law: on `f^*𝒪(a) ⊗ 𝒪_X`, the unit followed by the multiplication is the right
unitor followed by `f^*𝒪(a) ≅ f^*𝒪(a + 0)`. -/
theorem pullbackTwistMul_one_right (a : ℤ) :
    pullbackTwistRS 𝒮 f a ◁ pullbackTwistUnit 𝒮 f ≫ pullbackTwistMulRS 𝒮 f a 0 =
      (ρ_ (pullbackTwistRS 𝒮 f a)).hom ≫
        (pullbackFunctor f).map (eqToHom (congrArg (twistRS 𝒮) (add_zero a).symm)) := by
  have hru := (congrArg (fun z ↦ inv (pullbackTensorComparison f (twistRS 𝒮 a)
        (𝟙_ (SheafOfModules.{u}
          (structureRingSheaf (AlgebraicGeometry.Proj 𝒮).toRingedSpace)))) ≫ z)
      (pullbackTensorComparison_rightUnitor f (twistRS 𝒮 a))).trans
    (IsIso.inv_hom_id_assoc _ _)
  rw [← cancel_epi (pullbackTwistRS 𝒮 f a ◁ pullbackUnitComparison f), ← Category.assoc,
    ← MonoidalCategory.whiskerLeft_comp, pullbackUnitComparison_comp_pullbackTwistUnit,
    pullbackTwistMulRS_eq_inv_comp, ← Category.assoc, whiskerLeft_map_twistUnitRS_comp_inv,
    Category.assoc, ← (pullbackFunctor f).map_comp, twistMulRS_twistUnitRS,
    (pullbackFunctor f).map_comp, ← Category.assoc, hru, Category.assoc]

/-- The form of `pullbackTwistMul_one_right` in which the degrees `0` and `a + 0` are replaced by
equal ones. -/
private theorem pullbackTwistMul_one_right_transport {a b e : ℤ} (hb : (0 : ℤ) = b) (h₁ : a + b = e)
    (h₂ : a = e) :
    pullbackTwistRS 𝒮 f a ◁
          (pullbackTwistUnit 𝒮 f ≫ eqToHom (congrArg (pullbackTwistRS 𝒮 f) hb)) ≫
        (pullbackTwistMulRS 𝒮 f a b ≫ eqToHom (congrArg (pullbackTwistRS 𝒮 f) h₁)) =
      (ρ_ (pullbackTwistRS 𝒮 f a)).hom ≫ eqToHom (congrArg (pullbackTwistRS 𝒮 f) h₂) := by
  subst hb
  subst h₂
  simp only [eqToHom_refl, Category.comp_id]
  rw [← Category.assoc, pullbackTwistMul_one_right, eqToHom_map, Category.assoc, eqToHom_trans,
    eqToHom_refl, Category.comp_id]

end Unit

section DegreeOpen

variable (d : ℕ)

/-- The open immersion `U_d ⟶ Proj S`, as a morphism of ringed spaces. -/
abbrev degreeOpenHom : (AlgebraicGeometry.Proj.degreeOpen 𝒮 d).toScheme.toRingedSpace ⟶
    (AlgebraicGeometry.Proj 𝒮).toRingedSpace :=
  (AlgebraicGeometry.Proj.degreeOpen 𝒮 d).ι.toLRSHom.toShHom

/-- The multiplication `𝒪_{U_d}(dn) ⊗ 𝒪_{U_d}(dm) ⟶ 𝒪_{U_d}(d(n + m))`: the isomorphism
`DCAG.AlgebraicGeometry.ProjTwistTensorPowDegreeOpen.twistMulIso`, between pullbacks of twists. -/
def twistMulHom (n m : ℤ) :
    pullbackTwist 𝒮 (degreeOpenHom 𝒮 d) ((d : ℤ) * n) ⊗
        pullbackTwist 𝒮 (degreeOpenHom 𝒮 d) ((d : ℤ) * m) ⟶
      pullbackTwist 𝒮 (degreeOpenHom 𝒮 d) ((d : ℤ) * (n + m)) :=
  (ProjTwistTensorPowDegreeOpen.twistMulIso 𝒮 d n m).hom

/-- The multiplication on `U_d` in terms of the inverse of `pullbackTensorModulesIso`. -/
private theorem twistMulHom_eq_inv_comp (n m : ℤ) :
    twistMulHom 𝒮 d n m =
      ((pullbackTensorModulesIso (AlgebraicGeometry.Proj.degreeOpen 𝒮 d).ι
          (twistingSheaf 𝒮 ((d : ℤ) * n)) (twistingSheaf 𝒮 ((d : ℤ) * m))).inv ≫
        (pullbackFunctor (degreeOpenHom 𝒮 d)).map
          (twistMul 𝒮 ((d : ℤ) * n) ((d : ℤ) * m))) ≫
        eqToHom (congrArg (pullbackTwist 𝒮 (degreeOpenHom 𝒮 d))
          (show (d : ℤ) * n + (d : ℤ) * m = (d : ℤ) * (n + m) from by ring)) :=
  rfl

/-- The multiplication on `U_d` is the pullback of that of the twists, followed by
`𝒪(dn + dm) ≅ 𝒪(d(n + m))`. -/
theorem twistMulHom_eq_pullbackTwistMul (n m : ℤ) :
    twistMulHom 𝒮 d n m =
      pullbackTwistMul 𝒮 (degreeOpenHom 𝒮 d) ((d : ℤ) * n) ((d : ℤ) * m) ≫
        eqToHom (congrArg (pullbackTwist 𝒮 (degreeOpenHom 𝒮 d))
          (show (d : ℤ) * n + (d : ℤ) * m = (d : ℤ) * (n + m) from by ring)) := by
  have hinv : inv (pullbackTensorComparison (degreeOpenHom 𝒮 d)
        (twist 𝒮 ((d : ℤ) * n)) (twist 𝒮 ((d : ℤ) * m))) =
      (pullbackTensorModulesIso (AlgebraicGeometry.Proj.degreeOpen 𝒮 d).ι
        (twistingSheaf 𝒮 ((d : ℤ) * n)) (twistingSheaf 𝒮 ((d : ℤ) * m))).inv :=
    IsIso.inv_eq_of_hom_inv_id (pullbackTensorModulesIso
      (AlgebraicGeometry.Proj.degreeOpen 𝒮 d).ι
      (twistingSheaf 𝒮 ((d : ℤ) * n)) (twistingSheaf 𝒮 ((d : ℤ) * m))).hom_inv_id
  rw [pullbackTwistMul, hinv]
  exact twistMulHom_eq_inv_comp 𝒮 d n m

/-- The multiplication on `U_d` is associative, up to the isomorphism
`𝒪(d(n + (m + k))) ≅ 𝒪(d(n + m + k))`. -/
theorem twistMulHom_assoc (n m k : ℤ) :
    twistMulHom 𝒮 d n m ▷ pullbackTwist 𝒮 (degreeOpenHom 𝒮 d) ((d : ℤ) * k) ≫
        twistMulHom 𝒮 d (n + m) k =
      (α_ (pullbackTwist 𝒮 (degreeOpenHom 𝒮 d) ((d : ℤ) * n))
          (pullbackTwist 𝒮 (degreeOpenHom 𝒮 d) ((d : ℤ) * m))
          (pullbackTwist 𝒮 (degreeOpenHom 𝒮 d) ((d : ℤ) * k))).hom ≫
        pullbackTwist 𝒮 (degreeOpenHom 𝒮 d) ((d : ℤ) * n) ◁ twistMulHom 𝒮 d m k ≫
          twistMulHom 𝒮 d n (m + k) ≫
            eqToHom (congrArg (pullbackTwist 𝒮 (degreeOpenHom 𝒮 d))
              (show (d : ℤ) * (n + (m + k)) = (d : ℤ) * (n + m + k) from by ring)) := by
  rw [twistMulHom_eq_pullbackTwistMul, twistMulHom_eq_pullbackTwistMul,
    twistMulHom_eq_pullbackTwistMul, twistMulHom_eq_pullbackTwistMul, Category.assoc,
    eqToHom_trans]
  exact pullbackTwistMul_assoc_transport 𝒮 (degreeOpenHom 𝒮 d)
    (show (d : ℤ) * n + (d : ℤ) * m = (d : ℤ) * (n + m) from by ring)
    (show (d : ℤ) * m + (d : ℤ) * k = (d : ℤ) * (m + k) from by ring)
    (show (d : ℤ) * (n + m) + (d : ℤ) * k = (d : ℤ) * (n + m + k) from by ring)
    (show (d : ℤ) * n + (d : ℤ) * (m + k) = (d : ℤ) * (n + m + k) from by ring)

/-- The left unit law of the multiplication on `U_d`. -/
theorem twistMulHom_one_left (m : ℤ) :
    (pullbackTwistUnit 𝒮 (degreeOpenHom 𝒮 d) ≫
          eqToHom (congrArg (pullbackTwistRS 𝒮 (degreeOpenHom 𝒮 d))
            (show (0 : ℤ) = (d : ℤ) * 0 from by ring))) ▷
          pullbackTwistRS 𝒮 (degreeOpenHom 𝒮 d) ((d : ℤ) * m) ≫
        twistMulHom 𝒮 d 0 m =
      (λ_ (pullbackTwistRS 𝒮 (degreeOpenHom 𝒮 d) ((d : ℤ) * m))).hom ≫
        eqToHom (congrArg (pullbackTwistRS 𝒮 (degreeOpenHom 𝒮 d))
          (show (d : ℤ) * m = (d : ℤ) * (0 + m) from by ring)) :=
  (congrArg (fun z ↦
      (pullbackTwistUnit 𝒮 (degreeOpenHom 𝒮 d) ≫
          eqToHom (congrArg (pullbackTwistRS 𝒮 (degreeOpenHom 𝒮 d))
            (show (0 : ℤ) = (d : ℤ) * 0 from by ring))) ▷
        pullbackTwistRS 𝒮 (degreeOpenHom 𝒮 d) ((d : ℤ) * m) ≫ z)
    (twistMulHom_eq_pullbackTwistMul 𝒮 d 0 m)).trans
    (pullbackTwistMul_one_left_transport 𝒮 (degreeOpenHom 𝒮 d)
      (show (0 : ℤ) = (d : ℤ) * 0 from by ring)
      (show (d : ℤ) * 0 + (d : ℤ) * m = (d : ℤ) * (0 + m) from by ring)
      (show (d : ℤ) * m = (d : ℤ) * (0 + m) from by ring))

/-- The right unit law of the multiplication on `U_d`. -/
theorem twistMulHom_one_right (n : ℤ) :
    pullbackTwistRS 𝒮 (degreeOpenHom 𝒮 d) ((d : ℤ) * n) ◁
          (pullbackTwistUnit 𝒮 (degreeOpenHom 𝒮 d) ≫
            eqToHom (congrArg (pullbackTwistRS 𝒮 (degreeOpenHom 𝒮 d))
              (show (0 : ℤ) = (d : ℤ) * 0 from by ring))) ≫
        twistMulHom 𝒮 d n 0 =
      (ρ_ (pullbackTwistRS 𝒮 (degreeOpenHom 𝒮 d) ((d : ℤ) * n))).hom ≫
        eqToHom (congrArg (pullbackTwistRS 𝒮 (degreeOpenHom 𝒮 d))
          (show (d : ℤ) * n = (d : ℤ) * (n + 0) from by ring)) :=
  (congrArg (fun z ↦
      pullbackTwistRS 𝒮 (degreeOpenHom 𝒮 d) ((d : ℤ) * n) ◁
          (pullbackTwistUnit 𝒮 (degreeOpenHom 𝒮 d) ≫
            eqToHom (congrArg (pullbackTwistRS 𝒮 (degreeOpenHom 𝒮 d))
              (show (0 : ℤ) = (d : ℤ) * 0 from by ring))) ≫ z)
    (twistMulHom_eq_pullbackTwistMul 𝒮 d n 0)).trans
    (pullbackTwistMul_one_right_transport 𝒮 (degreeOpenHom 𝒮 d)
      (show (0 : ℤ) = (d : ℤ) * 0 from by ring)
      (show (d : ℤ) * n + (d : ℤ) * 0 = (d : ℤ) * (n + 0) from by ring)
      (show (d : ℤ) * n = (d : ℤ) * (n + 0) from by ring))

end DegreeOpen

end DCAG.AlgebraicGeometry.TwistTensor
