/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
import StacksFrontier.AlgebraicGeometry.Spaces.ProperExtFinite
import StacksFrontier.AlgebraicGeometry.Spaces.ProperSupportHomFinite

/-!
# The linear structure on the modules of an algebraic space over a ring

Let `P` be a scheme over `Spec k`, for a commutative ring `k`, and `h : X ⟶ P` a morphism from an
algebraic space. Then `k` acts on the `𝒪_X`-modules by multiplication by the functions pulled back
from `Spec k`.

## Main definitions

* `AlgebraicGeometry.Space.scalarsOver`: the ring homomorphism `k →+* Γ(X, 𝒪_X)`.
* `AlgebraicGeometry.Space.modulesLinearOver`: the `k`-linear structure on the `𝒪_X`-modules.

## Main results

* `AlgebraicGeometry.Space.scalarsOver_apply`: the function of a scalar on an étale chart.
* `AlgebraicGeometry.Space.modulesLinearOver_eq_modulesLinear`: when the base scheme `S` is `Spec k`
  and `P` is an `S`-scheme, the linear structure is AxiomMath's
  `AlgebraicGeometry.Space.modulesLinear`; it does not depend on `P`.
-/

noncomputable section

open CategoryTheory Opposite

namespace AlgebraicGeometry.Space

universe u

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

section Scalars

variable (k : Type u) [CommRing k] {P : BigFppfOver B S hS}
  (p : (BigFppfOver.toScheme B S hS).obj P ⟶ Spec (.of k)) {X : AlgebraicSpaces B S hS}

/-- The ring homomorphism `k →+* Γ(X, 𝒪_X)` of a morphism `h : X ⟶ P` to a scheme `P` over
`Spec k`. -/
def scalarsOver (h : X ⟶ schemeSpace P) :
    k →+* Stacks.Cohomology.SiteModules.GlobalSectionRing
      (Stacks.SheafOfModules.Tensor.ringSheaf (smallEtaleRingedSite B S hS X.1 X.2).O) :=
  (objectRingHom P h).comp ((Scheme.ΓSpecIso (.of k)).inv ≫ p.appTop).hom

/-- On an étale chart `V` of `X` the function of a scalar `r` is the pullback of `r` along
`V ⟶ X ⟶ P ⟶ Spec k`. -/
theorem scalarsOver_apply (h : X ⟶ schemeSpace P) (r : k) (V : SmallEtale B S hS X.1) :
    (scalarsOver k p h r).1 (op V) =
      ((BigFppfOver.toScheme B S hS).map (yoneda.preimage (V.1.hom ≫ h.hom))).appTop.hom
        (((Scheme.ΓSpecIso (.of k)).inv ≫ p.appTop).hom r) :=
  pullbackToGlobalFunctions_apply_chart B S hS X P h V _

/-- The `k`-linear structure on the `𝒪_X`-modules of an algebraic space `X` with a morphism
`h : X ⟶ P` to a scheme `P` over `Spec k`: a scalar acts by multiplication by the function it
pulls back to. -/
@[instance_reducible]
def modulesLinearOver (h : X ⟶ schemeSpace P) :
    Linear k (SheafOfModules.{u} (ringedToposStructureRingSheaf B S hS X)) :=
  Stacks.SheafOfModules.linearOver _ (scalarsOver k p h)

end Scalars

section Base

variable (k : Type u) [CommRing k] {hk : B.Contains (Spec (.of k))}
  {P : BigFppfOver B (Spec (.of k)) hk} {X : AlgebraicSpaces B (Spec (.of k)) hk}

/-- Over the base scheme `Spec k`, the scalars `k →+* Γ(X, 𝒪_X)` taken through an object `P` of the
site are AxiomMath's `AlgebraicGeometry.Space.baseRingHom`. -/
theorem scalarsOver_eq_baseRingHom (h : X ⟶ schemeSpace P) :
    scalarsOver k (B.inclusion.map P.hom) h = baseRingHom k B hk X.1 X.2 := by
  refine RingHom.ext fun a ↦ Subtype.ext (funext fun V ↦ ?_)
  let v := (SmallEtale.toOver B (Spec (.of k)) hk X.1).obj V.unop
  let w : v ⟶ P := yoneda.preimage (V.unop.1.hom ≫ h.hom)
  have hw : B.inclusion.map w.left ≫ B.inclusion.map P.hom = B.inclusion.map v.hom := by
    rw [← Functor.map_comp, Over.w w]
  refine (scalarsOver_apply k (B.inclusion.map P.hom) h a V.unop).trans ?_
  change ((Scheme.ΓSpecIso (.of k)).inv ≫ (B.inclusion.map P.hom).appTop ≫
      (B.inclusion.map w.left).appTop).hom a =
    ((Scheme.ΓSpecIso (.of k)).inv ≫ (B.inclusion.map v.hom).appTop).hom a
  rw [← Scheme.Hom.comp_appTop, hw]

/-- **Over the base scheme `Spec k` the linear structure is AxiomMath's
`AlgebraicGeometry.Space.modulesLinear`**, whatever the object `P` of the site and the morphism
`X ⟶ P` it is taken through; for instance for `P = Spec k`. -/
theorem modulesLinearOver_eq_modulesLinear (h : X ⟶ schemeSpace P) :
    modulesLinearOver k (B.inclusion.map P.hom) h = modulesLinear k B hk X.1 X.2 :=
  congrArg (Stacks.SheafOfModules.linearOver _) (scalarsOver_eq_baseRingHom k h)

end Base

end AlgebraicGeometry.Space
