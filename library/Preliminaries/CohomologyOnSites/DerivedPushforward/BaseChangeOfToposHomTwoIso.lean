/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/Cohomology/DerivedPushforward/BaseChangeOfToposHomTwoIso.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.CohomologyOnSites.DerivedPushforward.BaseChangeOfToposHom
public import Preliminaries.DerivedCategories.HomotopyCategory.ExactFunctorHomology
public import Preliminaries.ModulesOnSites.Sheaf.RingedToposTwoMorphismModules

/-!
# The derived base change map of a 2-commutative square of morphisms of ringed topoi

A diagram of ringed topoi commutes when its two composites are 2-isomorphic, not only when they
are equal. This file constructs the derived base change map for a square

```
                g'
  (Sh(C'), 𝒪_{C'}) --→ (Sh(C), 𝒪_C)
        |  f'                |  f
        v                    v
  (Sh(D'), 𝒪_{D'}) --→ (Sh(D), 𝒪_D)
                g
```

of morphisms of ringed topoi together with a 2-isomorphism `s : g ∘ f' ≅ f ∘ g'`, and shows that
it is the base change map of `DCAG.Cohomology.DerivedBaseChangeOfToposHom.derivedBaseChangeMap`
when `s` comes from an equality of the two composites.

## Main definitions

* `AlgebraicGeometry.RingedToposHom.TwoIso.ofEq`: the 2-isomorphism of equal morphisms of
  ringed topoi.
* `derivedPullbackIsoOfTwoIso`: 2-isomorphic morphisms of ringed topoi have isomorphic derived
  pullbacks.

## Main results

* `derivedPullbackIsoOfTwoIso_refl`, `derivedPullbackIsoOfTwoIso_ofEq`: the derived pullback
  isomorphism of an identity 2-isomorphism is the identity, and that of an equality is
  `derivedPullbackCongr`.

## References

* [Stacks Project, Tag 07A7](https://stacks.math.columbia.edu/tag/07A7)
* [Stacks Project, Tag 04IC](https://stacks.math.columbia.edu/tag/04IC)
* [Stacks Project, Tag 0D6D](https://stacks.math.columbia.edu/tag/0D6D)
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open DCAG.Cohomology.DerivedPushforward
open DCAG.Cohomology.DerivedPullbackOfToposHom
open DCAG.Cohomology.DerivedPullbackCompositionOfToposHom

namespace AlgebraicGeometry.RingedToposHom.TwoIso

universe v₁ u₁ w₁ v₂ u₂ w₂

variable {A : RingedTopos.{v₁, u₁, w₁}} {B : RingedTopos.{v₂, u₂, w₂}}
  [A.J.HasSheafCompose (forget RingCat.{w₁})]
  [B.J.HasSheafCompose (forget RingCat.{w₂})]
  [A.J.HasSheafCompose (forget₂ CommRingCat.{w₁} RingCat.{w₁})]
  [B.J.HasSheafCompose (forget₂ CommRingCat.{w₂} RingCat.{w₂})]

/-- The 2-isomorphism between equal morphisms of ringed topoi: the identity, after substituting
the equality. -/
def ofEq {f g : RingedToposHom A B} (h : f = g) : TwoIso f g := by
  subst h
  exact refl f

/-- The 2-isomorphism of a reflexivity proof is the identity 2-isomorphism. -/
@[simp]
theorem ofEq_rfl (f : RingedToposHom A B) : ofEq (rfl : f = f) = refl f := rfl

variable [A.J.HasSheafCompose (forget AddCommGrpCat.{w₁})]
  [B.J.HasSheafCompose (forget AddCommGrpCat.{w₂})]

/-- The identity 2-isomorphism induces the identity of the direct images of sheaves of
modules. -/
@[simp]
theorem pushforwardModulesIso_refl (f : RingedToposHom A B) :
    (refl f).pushforwardModulesIso = Iso.refl (pushforwardModules f) := by
  refine Iso.ext (NatTrans.ext (funext fun F ↦ ?_))
  apply DCAG.Sheaves.RingedToposModules.hom_ext_moduleSheafFunctor
  rw [Iso.refl_hom, NatTrans.id_app, CategoryTheory.Functor.map_id]
  rfl

variable [HasWeakSheafify A.J AddCommGrpCat.{w₁}]
  [A.J.WEqualsLocallyBijective AddCommGrpCat.{w₁}]

/-- The identity 2-isomorphism induces the identity of the pullbacks of sheaves of modules. -/
@[simp]
theorem pullbackModulesIso_refl (f : RingedToposHom A B) :
    (refl f).pullbackModulesIso = Iso.refl f.toModulesHom.pullbackModules := by
  ext1
  rw [pullbackModulesIso, pushforwardModulesIso_refl]
  have : (pullbackAdjPushforwardModules f).ofNatIsoRight (Iso.refl _) =
      pullbackAdjPushforwardModules f := by
    ext M
    simp [Adjunction.ofNatIsoRight]
  rw [this, Adjunction.leftAdjointUniq_refl]
  rfl

end AlgebraicGeometry.RingedToposHom.TwoIso

namespace DCAG.Cohomology.DerivedBaseChangeOfToposHom

universe vC' uC' wC' vC uC wC vD' uD' wD' vD uD wD

attribute [local instance 10000] HasDerivedCategory.standard

attribute [local instance]
  DCAG.Cohomology.DerivedPullbackOfToposHom.hasLeftDerivedFunctor_pullbackOnHomotopy

noncomputable section

section TwoIsoCongr

variable {X' : RingedTopos.{vC', uC', wC'}} {Y : RingedTopos.{vD, uD, wD}}
  [X'.J.HasSheafCompose (forget RingCat.{wC'})] [Y.J.HasSheafCompose (forget RingCat.{wD})]
  [X'.J.HasSheafCompose (forget₂ CommRingCat.{wC'} RingCat.{wC'})]
  [Y.J.HasSheafCompose (forget₂ CommRingCat.{wD} RingCat.{wD})]
  [X'.J.HasSheafCompose (forget AddCommGrpCat.{wC'})]
  [Y.J.HasSheafCompose (forget AddCommGrpCat.{wD})]
  [HasSheafify X'.J AddCommGrpCat.{wC'}] [X'.J.WEqualsLocallyBijective AddCommGrpCat.{wC'}]
  [HasSheafify Y.J AddCommGrpCat.{wD}] [Y.J.WEqualsLocallyBijective AddCommGrpCat.{wD}]
  [HasSheafify X'.J (Type wC')] [HasSheafify Y.J (Type wD)]

/-- **2-isomorphic morphisms of ringed topoi have isomorphic derived pullbacks.** The isomorphism
is induced, on total left derived functors, by the isomorphism of the two pullbacks of sheaves of
modules (`AlgebraicGeometry.RingedToposHom.TwoIso.pullbackModulesIso`) carried to the homotopy
category and followed by localization. -/
def derivedPullbackIsoOfTwoIso {m₁ m₂ : RingedToposHom X' Y} (s : RingedToposHom.TwoIso m₁ m₂) :
    derivedPullback m₁ ≅ derivedPullback m₂ :=
  Functor.leftDerivedNatIso (derivedPullback m₁) (derivedPullback m₂)
    (derivedPullbackComparison m₁) (derivedPullbackComparison m₂) (quasiIsoTarget (Y := Y))
    (Functor.isoWhiskerRight
      (DCAG.Homology.mapHomotopyCategoryIso s.pullbackModulesIso (ComplexShape.up ℤ))
      DerivedCategory.Qh)

/-- The derived pullback isomorphism of the identity 2-isomorphism is the identity. -/
@[simp]
theorem derivedPullbackIsoOfTwoIso_refl (m : RingedToposHom X' Y) :
    derivedPullbackIsoOfTwoIso (RingedToposHom.TwoIso.refl m) = Iso.refl (derivedPullback m) := by
  have hτ : Functor.whiskerRight (NatTrans.mapHomotopyCategory
      (RingedToposHom.TwoIso.refl m).pullbackModulesIso.hom (ComplexShape.up ℤ))
      DerivedCategory.Qh = 𝟙 _ := by
    rw [RingedToposHom.TwoIso.pullbackModulesIso_refl, Iso.refl_hom,
      NatTrans.mapHomotopyCategory_id, Functor.whiskerRight_id']
  ext1
  exact (congrArg _ hτ).trans (Functor.leftDerivedNatTrans_id (derivedPullback m)
    (derivedPullbackComparison m) (quasiIsoTarget (Y := Y)))

/-- The derived pullback isomorphism of the 2-isomorphism of an equality of morphisms of ringed
topoi is `derivedPullbackCongr`. -/
theorem derivedPullbackIsoOfTwoIso_ofEq {m₁ m₂ : RingedToposHom X' Y} (h : m₁ = m₂) :
    derivedPullbackIsoOfTwoIso (RingedToposHom.TwoIso.ofEq h) = derivedPullbackCongr h := by
  subst h
  exact derivedPullbackIsoOfTwoIso_refl m₁

end TwoIsoCongr

end

end DCAG.Cohomology.DerivedBaseChangeOfToposHom

end
