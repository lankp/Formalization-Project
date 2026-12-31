/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/TwistTensor/PullbackSectionRing.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs.
-/
module

public import Preliminaries.ModulesOnSites.Sheaf.PullbackTensorComparisonBraided
public import SchemeTheory.ConstructionsOfSchemes.TwistTensor.PullbackMultiplication

/-!
# The product of sections of the sheaves `f^*𝒪(nd)`

Let `S` be a graded ring, `f : X ⟶ Proj S` a morphism of ringed spaces and `d` a natural
number.  The multiplication of the twists gives maps `f^*𝒪(nd) ⊗ f^*𝒪(md) ⟶ f^*𝒪((n + m)d)`, and so
a product of the sections of these sheaves over an open.

## Main definitions

* `DCAG.AlgebraicGeometry.TwistTensor.veroneseTwist`: the sheaf `f^*𝒪(nd)`.
* `DCAG.AlgebraicGeometry.TwistTensor.veroneseMulHom`: the multiplication of these sheaves.
* `DCAG.AlgebraicGeometry.TwistTensor.veroneseSections` and
  `DCAG.AlgebraicGeometry.TwistTensor.veroneseSectionMul`: their sections over an open, and the
  product.

## Main results

* `DCAG.AlgebraicGeometry.TwistTensor.veroneseSectionMul_pullbackUnit`: the product of the pullbacks
  of two sections is the pullback of their product.

## References

* [Stacks Project, Tag 01MO](https://stacks.math.columbia.edu/tag/01MO)
* [Stacks Project, Tag 01CA](https://stacks.math.columbia.edu/tag/01CA)
* [Stacks Project, Tag 01CD](https://stacks.math.columbia.edu/tag/01CD)
* [Stacks Project, Tag 01CV](https://stacks.math.columbia.edu/tag/01CV)
* [Stacks Project, Tag 01N5](https://stacks.math.columbia.edu/tag/01N5)
-/

@[expose] public noncomputable section

open CategoryTheory MonoidalCategory TopologicalSpace Opposite
open AlgebraicGeometry RingedSpaceModuleAdjunction PresheafOfModules
open AlgebraicGeometry.ProjectiveSpectrum.Proj
open DCAG.AlgebraicGeometry.ProjInvertibleLocus
open DCAG.PullbackTensorCoherence
open DCAG.RingedSpace
open scoped DirectSum

namespace DCAG.AlgebraicGeometry.TwistTensor

universe u w

variable {S : Type u} {σ : Type w} [CommRing S] [SetLike σ S] [AddSubgroupClass σ S]
  (𝒮 : ℕ → σ) [GradedRing 𝒮]

attribute [local instance_reducible] ProjectiveSpectrum.top

attribute [local instance] DCAG.PullbackGradedAlgebra.monoidalCategory
  DCAG.PullbackTensorCoherence.braidedCategory

variable {X : RingedSpace.{u, u}} (f : X ⟶ (AlgebraicGeometry.Proj 𝒮).toRingedSpace) (d : ℕ)

/-- The sheaf `f^*𝒪(nd)`. -/
abbrev veroneseTwist (n : ℕ) : SheafOfModules.{u} (structureRingSheaf X) :=
  pullbackTwist 𝒮 f ((n * d : ℕ) : ℤ)

/-- The multiplication `f^*𝒪(nd) ⊗ f^*𝒪(md) ⟶ f^*𝒪((n + m)d)`. -/
def veroneseMulHom (n m : ℕ) :
    veroneseTwist 𝒮 f d n ⊗ veroneseTwist 𝒮 f d m ⟶ veroneseTwist 𝒮 f d (n + m) :=
  pullbackTwistMul 𝒮 f ((n * d : ℕ) : ℤ) ((m * d : ℕ) : ℤ) ≫
    eqToHom (congrArg (pullbackTwist 𝒮 f)
      (show ((n * d : ℕ) : ℤ) + ((m * d : ℕ) : ℤ) = (((n + m) * d : ℕ) : ℤ) from by
        push_cast; ring))

variable (V : (Opens X.carrier)ᵒᵖ)

/-- The sections of `f^*𝒪(nd)` over `V`. -/
abbrev veroneseSections (n : ℕ) : Type u := (veroneseTwist 𝒮 f d n).val.obj V

/-- The product of a section of `f^*𝒪(nd)` and a section of `f^*𝒪(md)`: the image of their pure
tensor in `f^*𝒪((n + m)d)`. -/
def veroneseSectionMul (n m : ℕ) (s : veroneseSections 𝒮 f d V n)
    (t : veroneseSections 𝒮 f d V m) : veroneseSections 𝒮 f d V (n + m) :=
  (veroneseMulHom 𝒮 f d n m).val.app V
    (tmul X (veroneseTwist 𝒮 f d n) (veroneseTwist 𝒮 f d m) V s t)

/-- For `a = b`, the isomorphisms `𝒪(a) ≅ 𝒪(b)` and `f^*𝒪(a) ≅ f^*𝒪(b)` are compatible with the
pullback of sections. -/
private theorem eqToHom_pullbackTwist_pullbackUnit {a b : ℤ} (h : a = b)
    (U : (Opens (ProjectiveSpectrum.top 𝒮))ᵒᵖ) (s : (twist 𝒮 a).val.obj U) :
    (eqToHom (congrArg (pullbackTwist 𝒮 f) h)).val.app ((opensMap f).op.obj U)
        (pullbackUnit f (twist 𝒮 a) U s) =
      pullbackUnit f (twist 𝒮 b) U ((eqToHom (congrArg (twist 𝒮) h)).val.app U s) := by
  subst h
  rfl

/-- The product of the pullbacks of two sections `s` and `t` is the pullback of `mulSection s t`,
read in degree `(n + m)d`. -/
theorem veroneseSectionMul_pullbackUnit (n m : ℕ)
    (U : (Opens (ProjectiveSpectrum.top 𝒮))ᵒᵖ)
    (s : (twist 𝒮 ((n * d : ℕ) : ℤ)).val.obj U)
    (t : (twist 𝒮 ((m * d : ℕ) : ℤ)).val.obj U) :
    veroneseSectionMul 𝒮 f d ((opensMap f).op.obj U) n m
        (pullbackUnit f (twist 𝒮 ((n * d : ℕ) : ℤ)) U s)
        (pullbackUnit f (twist 𝒮 ((m * d : ℕ) : ℤ)) U t) =
      pullbackUnit f (twist 𝒮 (((n + m) * d : ℕ) : ℤ)) U
        ((eqToHom (congrArg (twist 𝒮)
              (show ((n * d : ℕ) : ℤ) + ((m * d : ℕ) : ℤ) = (((n + m) * d : ℕ) : ℤ) from by
                push_cast; ring))).val.app U
          (mulSection 𝒮 ((n * d : ℕ) : ℤ) ((m * d : ℕ) : ℤ) U s t)) := by
  rw [veroneseSectionMul, veroneseMulHom, SheafOfModules.comp_val_app_apply,
    pullbackTwistMul_tmul]
  exact eqToHom_pullbackTwist_pullbackUnit 𝒮 f (by push_cast; ring) U _

end DCAG.AlgebraicGeometry.TwistTensor
