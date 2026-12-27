/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import FourierMukai.Mates.Qcqs
public import FourierMukai.Mates.ShiftLemmas
public import StacksFrontier.AlgebraicGeometry.Spaces.Morphisms.PseudoCoherent.DerivedPullbackTriangulated
public import StacksFrontier.AlgebraicGeometry.Spaces.Morphisms.PseudoCoherent.DerivedPullbackCompositionCanonical

/-!
# Lemma 2.13, `Δ`: `d_{f,g}` and `c_{f,g}` are isomorphisms of `Δ`-functors

Guisado Villalgordo–Lank, *Relative Fourier–Mukai theory for algebraic spaces* (GL26), **Lemma
2.13** (`lem:spacey_Lipman_Hashimoto`): `(^*, _*)` is an adjoint pair of monoidal
`Δ`-pseudofunctors.  `FourierMukai/Mates/Qcqs.lean` proves the pseudofunctor and adjunction part
and, for `Δ`, that `Lf^*`, `Rf_*` are triangulated and that the adjunction `Lf^* ⊣ Rf_*` is
compatible with the shifts.  This file proves the rest of `Δ`: the structure isomorphisms of the two
pseudofunctors are morphisms of `Δ`-functors, on `D(𝒪)`.

## Main results

For morphisms `f : X ⟶ Y`, `g : Y ⟶ Z` of algebraic spaces, with the commutation isomorphisms
that `Lf^*` (a total left derived functor; AxiomMath's `commShift_smallEtaleDerivedModulePullback`)
and `Rf_*` (`instCommShiftPush`) carry:

* `delta_pullComp f g`: `d_{f,g} : L(f ≫ g)^* ≅ Lf^* Lg^*` (Stacks 0D6D; `pullComp`) commutes
  with the shifts;
* `delta_pullId X`: `L(𝟙)^* ≅ 𝟭` commutes with the shifts;
* `delta_pushComp f g`: `c_{f,g} : R(f ≫ g)_* ≅ Rg_* Rf_*` (Stacks 0D6E; the conjugate of
  `d_{f,g}`) commutes with the shifts;
* `delta_pushId X`: `R(𝟙)_* ≅ 𝟭` commutes with the shifts.

"Commutes with the shifts" is Mathlib's `NatTrans.CommShift _ ℤ`: the natural transformation is
compatible with the isomorphisms `F(E[n]) ≅ F(E)[n]` of the two functors, which is the condition
for a morphism of `Δ`-functors (a natural transformation of triangulated functors that commutes
with the translation isomorphisms).

## Implementation notes

### Proof

AxiomMath's canonical isomorphism `Lg^* ⋙ Lf^* ≅ L(f ≫ g)^*`
(`smallEtaleDerivedPullbackCompIsoOfTwoIso`) is the composite of

1. the comparison `Lg^* ⋙ Lf^* ⟶ L(g ∘ f)^*` of morphisms of ringed topoi
   (`derivedPullbackCompComparison`), obtained from the universal property of the left derived
   functor `L(g ∘ f)^*`, and
2. the isomorphism `L(g ∘ f)^* ≅ L(f ≫ g)^*` induced by the 2-isomorphism of Stacks 03G8
   (`derivedPullbackIsoOfTwoIso`), again obtained from the universal property.

Both are natural transformations into a left derived functor lying over a natural transformation
of the underived functors that commutes with the shifts (the identity, resp. the transformation
induced on homotopy categories by an isomorphism of additive functors), and the counits commute
with the shifts (AxiomMath's `leftDerivedCommShift_compatibility`).  So they commute with the
shifts by `commShift_of_isLeftDerivedFunctor` (`FourierMukai/Mates/ShiftLemmas.lean`), the dual of
Mathlib's `NatTrans.CommShift.of_isRightDerivedFunctor`.  The unit isomorphism is treated in the
same way (AxiomMath's `smallEtaleDerivedModulePullbackIdIso` is a comparison of two left derived
functors of the localization functor, then normalised against `d_{𝟙,𝟙}`).  The isomorphisms of
`R(-)_*` are the conjugates of those of `L(-)^*` (`PullPseudofunctor.pushComp`, `pushId`), and the
conjugate of a transformation commuting with the shifts, for adjunctions compatible with the
shifts (`delta_adj`), commutes with the shifts (`commShift_conjugateEquiv`).

### Non-vacuity

The four theorems carry no hypothesis: they hold for all morphisms of AxiomMath's category
`AlgebraicSpaces B S hS` (inhabited, e.g. by the base, `FourierMukai/Mates/NonVacuity.lean`).

### AxiomMath

The definitions are AxiomMath's (`…/PseudoCoherent/DerivedPullbackCompositionCanonical`,
`…/DerivedPullbackTriangulated`); the theorems used are
`StacksDraft.PseudoCoherence.leftDerivedCommShift_compatibility`,
`derivedPullbackCompComparison_comp_derivedPullbackComparison` and
`RingedToposHom.pullbackModules_additive`.

## References

* [GL26] Lemma 2.13.
* [Stacks Project](https://stacks.math.columbia.edu), Tags 03G8, 0D6D, 0D6E.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Functor AlgebraicGeometry
  AlgebraicGeometry.Space
open Stacks.Cohomology.DerivedPullbackOfToposHom
open Stacks.Cohomology.DerivedPullbackCompositionOfToposHom
open Stacks.Cohomology.DerivedBaseChangeOfToposHom

namespace FourierMukai.Mates

open FourierMukai.AlgebraicSpace

open FourierMukai.BaseChange

universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

/-! ### The functors of `pullPseudofunctor` commute with the shifts -/

section PullPseudofunctor

variable {X Y : AlgebraicSpaces B S hS}

instance (f : X ⟶ Y) : ((pullPseudofunctor B S hS).pull f).CommShift ℤ :=
  inferInstanceAs ((pull f).CommShift ℤ)

instance (f : X ⟶ Y) : ((pullPseudofunctor B S hS).push f).CommShift ℤ :=
  inferInstanceAs ((push f).CommShift ℤ)

end PullPseudofunctor

namespace Delta

open FourierMukai.AlgebraicSpace

/-- Presheaves of abelian groups on the small étale site of an algebraic space can be sheafified. -/
local instance hasSheafify_smallEtaleRingedTopos
    (X : AlgebraicSpaces B S hS) :
    HasSheafify (smallEtaleRingedTopos B S hS X).J AddCommGrpCat.{u} :=
  inferInstance

/-- On the small étale site of an algebraic space, the underlying presheaf of sets of a sheaf of
abelian groups is a sheaf. -/
local instance (priority := high) hasSheafCompose_forget_smallEtaleRingedTopos
    (X : AlgebraicSpaces B S hS) :
    (smallEtaleRingedTopos B S hS X).J.HasSheafCompose (forget AddCommGrpCat.{u}) :=
  inferInstance

/-- On the small étale site of an algebraic space, the underlying presheaf of rings of a sheaf of
commutative rings is a sheaf. -/
local instance (priority := high) hasSheafCompose_forget₂_smallEtaleRingedTopos
    (X : AlgebraicSpaces B S hS) :
    (smallEtaleRingedTopos B S hS X).J.HasSheafCompose (forget₂ CommRingCat.{u} RingCat.{u}) :=
  inferInstance

variable {X Y Z : AlgebraicSpaces B S hS} (f : X ⟶ Y) (g : Y ⟶ Z)

variable (B S hS) in
/-- The composite of the morphisms of small étale ringed topoi of `f` and `g` (AxiomMath's
`RingedToposHom.comp`; it is 2-isomorphic, not equal, to the morphism of `f ≫ g`).  An abbreviation,
so that the instances of AxiomMath for a composite of morphisms of ringed topoi apply. -/
abbrev tpComp {X Y Z : AlgebraicSpaces B S hS} (f : X ⟶ Y) (g : Y ⟶ Z) :
    RingedToposHom (smallEtaleRingedTopos B S hS X) (smallEtaleRingedTopos B S hS Z) :=
  RingedToposHom.comp.{u, u + 1, u, u, u + 1, u, u, u + 1, u}
    (X := smallEtaleRingedTopos B S hS X) (Y := smallEtaleRingedTopos B S hS Y)
    (Z := smallEtaleRingedTopos B S hS Z)
    (smallEtaleRingedToposHom B S hS g) (smallEtaleRingedToposHom B S hS f)

/-- The derived pullback along the composite of two morphisms of small étale ringed topoi
commutes with the shifts, as a total left derived functor (AxiomMath's
`derivedPullback_commShift`). -/
instance instCommShiftDerivedPullbackComp :
    (derivedPullback (tpComp B S hS f g)).CommShift ℤ :=
  derivedPullback_commShift (X := smallEtaleRingedTopos B S hS X)
    (Y := smallEtaleRingedTopos B S hS Z) (tpComp B S hS f g)

/-- Pullback of modules along the morphism of small étale ringed topoi of a morphism of algebraic
spaces is additive (AxiomMath's `RingedToposHom.pullbackModules_additive`, with the two ringed
topoi given explicitly: instance search does not find it for the small étale topoi). -/
theorem additive_pullbackModules :
    (smallEtaleRingedToposHom B S hS f).toModulesHom.pullbackModules.Additive :=
  RingedToposHom.pullbackModules_additive (X := smallEtaleRingedTopos B S hS X)
    (Y := smallEtaleRingedTopos B S hS Y) (smallEtaleRingedToposHom B S hS f)

/-- The same for the composite of two morphisms of small étale ringed topoi. -/
theorem additive_tpComp : (tpComp B S hS f g).toModulesHom.pullbackModules.Additive :=
  RingedToposHom.pullbackModules_additive (X := smallEtaleRingedTopos B S hS X)
    (Y := smallEtaleRingedTopos B S hS Z) (tpComp B S hS f g)

/-- The counit `Qh ⋙ Lf^* ⟶ f^*` of the derived pullback commutes with the shifts (AxiomMath's
`leftDerivedCommShift_compatibility`). -/
theorem commShift_comparison :
    NatTrans.CommShift (derivedPullbackComparison (smallEtaleRingedToposHom B S hS f)) ℤ :=
  StacksDraft.PseudoCoherence.leftDerivedCommShift_compatibility _ _ _ ℤ

/-- The same for the composite of two morphisms of small étale ringed topoi. -/
theorem commShift_comparison_comp :
    NatTrans.CommShift (derivedPullbackComparison (tpComp B S hS f g)) ℤ :=
  StacksDraft.PseudoCoherence.leftDerivedCommShift_compatibility _ _ _ ℤ

/-- The underived compositor `g^* ⋙ f^* ≅ (g ∘ f)^*` on homotopy categories commutes with the
shifts. -/
theorem commShift_pullbackMapHomotopyCompIso :
    NatTrans.CommShift (pullbackMapHomotopyCompIso (smallEtaleRingedToposHom B S hS f)
      (smallEtaleRingedToposHom B S hS g)).hom ℤ :=
  commShift_mapHomotopyCategoryCompIso _

/-- AxiomMath's `derivedPullbackCompCounit` commutes with the shifts. -/
theorem commShift_compCounit :
    NatTrans.CommShift (derivedPullbackCompCounit (smallEtaleRingedToposHom B S hS f)
      (smallEtaleRingedToposHom B S hS g)) ℤ := by
  have := commShift_comparison f
  have := commShift_comparison g
  have := commShift_pullbackMapHomotopyCompIso f g
  exact commShift_whiskerRight_comp_whiskerLeft_comp_whiskerRight
    (derivedPullbackComparison (smallEtaleRingedToposHom B S hS g))
    (derivedPullbackComparison (smallEtaleRingedToposHom B S hS f))
    (pullbackMapHomotopyCompIso (smallEtaleRingedToposHom B S hS f)
      (smallEtaleRingedToposHom B S hS g)).hom

/-- **Stacks 0D6D commutes with the shifts**: the canonical comparison
`Lg^* ⋙ Lf^* ⟶ L(g ∘ f)^*` of morphisms of ringed topoi (AxiomMath's
`derivedPullbackCompComparison`), for the morphisms of small étale ringed topoi of two morphisms
of algebraic spaces, is a morphism of `Δ`-functors. -/
theorem commShift_compComparison :
    NatTrans.CommShift (derivedPullbackCompComparison (smallEtaleRingedToposHom B S hS f)
      (smallEtaleRingedToposHom B S hS g)) ℤ := by
  have := commShift_compCounit f g
  have := commShift_comparison_comp f g
  exact commShift_of_isLeftDerivedFunctor
    (derivedPullbackCompCounit (smallEtaleRingedToposHom B S hS f)
      (smallEtaleRingedToposHom B S hS g))
    (derivedPullbackComparison (tpComp B S hS f g))
    (𝟙 _) (quasiIsoTarget (Y := smallEtaleRingedTopos B S hS Z))
    ((derivedPullbackCompComparison_comp_derivedPullbackComparison
      (smallEtaleRingedToposHom B S hS f)
      (smallEtaleRingedToposHom B S hS g)).trans (Category.comp_id _).symm)

/-- AxiomMath's `Stacks.Homology.mapHomotopyCategoryIso` commutes with the shifts. -/
theorem commShift_mapHomotopyCategoryIso {V W : Type*} [Category V] [Preadditive V] [Category W]
    [Preadditive W] {F G : V ⥤ W} [F.Additive] [G.Additive] (e : F ≅ G) :
    NatTrans.CommShift (Stacks.Homology.mapHomotopyCategoryIso e (ComplexShape.up ℤ)).hom ℤ :=
  commShift_mapHomotopyCategory e.hom

attribute [local instance] commShift_mapHomotopyCategoryIso

/-- The isomorphism `L(g ∘ f)^* ≅ L(f ≫ g)^*` induced by the 2-isomorphism of Stacks 03G8
between the composite of the morphisms of ringed topoi and the morphism of ringed topoi of the
composite commutes with the shifts. -/
theorem commShift_compTwoIso :
    NatTrans.CommShift (derivedPullbackIsoOfTwoIso (X' := smallEtaleRingedTopos B S hS X)
      (Y := smallEtaleRingedTopos B S hS Z) (smallEtaleRingedToposHom_compTwoIso B S hS f g)).hom
      ℤ := by
  have := commShift_comparison_comp f g
  have := commShift_comparison (f ≫ g)
  have := additive_tpComp f g
  have := additive_pullbackModules (f ≫ g)
  refine commShift_of_isLeftDerivedFunctor_of_commShift
    (derivedPullbackComparison (tpComp B S hS f g))
    (derivedPullbackComparison (smallEtaleRingedToposHom B S hS (f ≫ g)))
    (quasiIsoTarget (Y := smallEtaleRingedTopos B S hS Z))
    (Functor.leftDerivedNatTrans_fac _ _ (derivedPullbackComparison (tpComp B S hS f g))
      (derivedPullbackComparison (smallEtaleRingedToposHom B S hS (f ≫ g)))
      (quasiIsoTarget (Y := smallEtaleRingedTopos B S hS Z)) _) ?_
  simp only [Functor.isoWhiskerRight_hom]
  infer_instance

/-- **Stacks 0D6D for algebraic spaces commutes with the shifts**: AxiomMath's
`smallEtaleDerivedPullbackCompIsoOfTwoIso f g : Lg^* ⋙ Lf^* ≅ L(f ≫ g)^*`. -/
theorem commShift_compIso :
    NatTrans.CommShift (smallEtaleDerivedPullbackCompIsoOfTwoIso B S hS f g).hom ℤ := by
  have := commShift_compComparison f g
  have := commShift_compTwoIso f g
  exact inferInstanceAs (NatTrans.CommShift
    (derivedPullbackCompComparison (smallEtaleRingedToposHom B S hS f)
      (smallEtaleRingedToposHom B S hS g) ≫
      (derivedPullbackIsoOfTwoIso (X' := smallEtaleRingedTopos B S hS X)
        (Y := smallEtaleRingedTopos B S hS Z)
        (smallEtaleRingedToposHom_compTwoIso B S hS f g)).hom) ℤ)

/-- AxiomMath's canonical identification `Lg^* ⋙ Lf^* ≅ Lk^*` of a factorisation `f ≫ g = k`
(`DerivedPullbackComposition.canonical`, Stacks 0D6D) commutes with the shifts. -/
theorem commShift_canonical_iso (k : X ⟶ Z) (h : f ≫ g = k) :
    NatTrans.CommShift ((DerivedPullbackComposition.canonical B S hS).iso f g k h).hom ℤ := by
  subst h
  have := commShift_compIso f g
  rw [BaseChange.canonical_iso_eq_compIso, eqToIso_refl, Iso.trans_refl]
  infer_instance

/-! ### The unit isomorphism `L(𝟙)^* ≅ 𝟭` -/

/-- AxiomMath's identification `K(𝟭) ≅ 𝟭` of homotopy categories (its components are
identities) commutes with the shifts. -/
theorem commShift_mapHomotopyCategoryIdIso (V : Type*) [Category V] [Preadditive V] :
    NatTrans.CommShift (Stacks.Cohomology.DerivedPushforwardAssociativity.mapHomotopyCategoryIdIso
      V (ComplexShape.up ℤ)).hom ℤ :=
  commShift_mapHomotopyCategoryId _ fun _ ↦ rfl

attribute [local instance] commShift_mapHomotopyCategoryIdIso

/-- AxiomMath's `L(𝟙 X)^* ≅ 𝟭` (`smallEtaleDerivedModulePullbackIdIso`, the comparison of two
left derived functors of the localization functor) commutes with the shifts. -/
theorem commShift_modulePullbackIdIso (X : AlgebraicSpaces B S hS) :
    NatTrans.CommShift (smallEtaleDerivedModulePullbackIdIso B S hS X).hom ℤ := by
  have := commShift_comparison (𝟙 X)
  have := additive_pullbackModules (𝟙 X)
  have := Functor.isLeftDerivedFunctor_of_inverts (smallEtaleModuleQuasiIso B S hS X)
    (𝟭 (D B S hS X)) (Functor.rightUnitor DerivedCategory.Qh)
  refine commShift_of_isLeftDerivedFunctor_of_commShift
    (derivedPullbackComparison (smallEtaleRingedToposHom B S hS (𝟙 X)))
    (Functor.rightUnitor DerivedCategory.Qh).hom (smallEtaleModuleQuasiIso B S hS X)
    (Functor.leftDerivedNatTrans_fac _ _
      (derivedPullbackComparison (smallEtaleRingedToposHom B S hS (𝟙 X)))
      (Functor.rightUnitor DerivedCategory.Qh).hom (smallEtaleModuleQuasiIso B S hS X) _) ?_
  simp only [Iso.trans_hom, Functor.isoWhiskerRight_hom]
  infer_instance

/-- AxiomMath's normalised `L(𝟙 X)^* ≅ 𝟭` (`DerivedPullbackComposition.canonical.idIso`)
commutes with the shifts. -/
theorem commShift_canonical_idIso (X : AlgebraicSpaces B S hS) :
    NatTrans.CommShift ((DerivedPullbackComposition.canonical B S hS).idIso X).hom ℤ := by
  have := commShift_modulePullbackIdIso X
  have := commShift_canonical_iso (𝟙 X) (𝟙 X) (𝟙 X) (Category.id_comp _)
  change NatTrans.CommShift ((Functor.leftUnitor (pull (𝟙 X))).inv ≫
    whiskerRight (smallEtaleDerivedModulePullbackIdIso B S hS X).inv (pull (𝟙 X)) ≫
    ((DerivedPullbackComposition.canonical B S hS).iso (𝟙 X) (𝟙 X) (𝟙 X) (Category.id_comp _)).hom ≫
    (smallEtaleDerivedModulePullbackIdIso B S hS X).hom) ℤ
  infer_instance

end Delta

/-! ### Lemma 2.13, `Δ`: the structure isomorphisms -/

section Statements

variable {X Y Z : AlgebraicSpaces B S hS} (f : X ⟶ Y) (g : Y ⟶ Z)

/-- **Lemma 2.13** (`lem:spacey_Lipman_Hashimoto`), `Δ`: the composition isomorphism
`d_{f,g} : L(f ≫ g)^* ≅ Lf^* Lg^*` of Stacks 0D6D (`pullComp`, the inverse of AxiomMath's
canonical identification) is an isomorphism of `Δ`-functors: it commutes with the shifts. -/
theorem delta_pullComp : NatTrans.CommShift (pullComp B S hS f g).hom ℤ := by
  have := Delta.commShift_canonical_iso f g (f ≫ g) rfl
  exact inferInstanceAs (NatTrans.CommShift
    ((DerivedPullbackComposition.canonical B S hS).iso f g (f ≫ g) rfl).inv ℤ)

/-- **Lemma 2.13** (`lem:spacey_Lipman_Hashimoto`), `Δ`: the unit isomorphism `L(𝟙)^* ≅ 𝟭` of
the pseudofunctor `L(-)^*` commutes with the shifts. -/
theorem delta_pullId (X : AlgebraicSpaces B S hS) :
    NatTrans.CommShift ((DerivedPullbackComposition.canonical B S hS).idIso X).hom ℤ :=
  Delta.commShift_canonical_idIso X

/-- **Lemma 2.13** (`lem:spacey_Lipman_Hashimoto`), `Δ`: the composition isomorphism
`c_{f,g} : R(f ≫ g)_* ≅ Rg_* Rf_*` of Stacks 0D6E (the conjugate of `d_{f,g}`,
`PullPseudofunctor.pushComp`) is an isomorphism of `Δ`-functors: it commutes with the shifts. -/
theorem delta_pushComp :
    NatTrans.CommShift (((pullPseudofunctor B S hS).pushComp f g).hom :
      push (f ≫ g) ⟶ push f ⋙ push g) ℤ := by
  have := delta_adj f
  have := delta_adj g
  have := delta_adj (f ≫ g)
  have := delta_pullComp f g
  have h := commShift_conjugateEquiv (A := ℤ) (pullPushAdj (f ≫ g))
    ((pullPushAdj g).comp (pullPushAdj f)) (pullComp B S hS f g).inv
  rwa [CategoricalPreliminaries.PullPseudofunctor.pushComp_hom]

/-- **Lemma 2.13** (`lem:spacey_Lipman_Hashimoto`), `Δ`: the unit isomorphism `R(𝟙)_* ≅ 𝟭` of
the pseudofunctor `R(-)_*` (the conjugate of `L(𝟙)^* ≅ 𝟭`) commutes with the shifts. -/
theorem delta_pushId (X : AlgebraicSpaces B S hS) :
    NatTrans.CommShift (((pullPseudofunctor B S hS).pushId X).hom :
      push (𝟙 X) ⟶ 𝟭 (D B S hS X)) ℤ := by
  have := delta_adj (𝟙 X)
  have := delta_pullId X
  have h := commShift_conjugateEquiv (A := ℤ) (pullPushAdj (𝟙 X)) Adjunction.id
    ((DerivedPullbackComposition.canonical B S hS).idIso X).inv
  rwa [CategoricalPreliminaries.PullPseudofunctor.pushId_hom]

end Statements

end FourierMukai.Mates
