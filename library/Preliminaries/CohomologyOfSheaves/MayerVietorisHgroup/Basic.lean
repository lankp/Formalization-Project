/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/MayerVietorisHgroup/Basic.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.DerivedCategories.DerivedFunctorLongExact
public import Preliminaries.DerivedCategories.RightDerivedBiprod
public import Preliminaries.CohomologyOfSheaves.Locality.CohomologyVanishesLocally
public import Preliminaries.CohomologyOfSheaves.MayerVietoris.RestrictionCoverShortExact
public import Preliminaries.CohomologyOnSites.HigherDirectImage.CompositeRightDerivedFunctors

/-!
# Mayer--Vietoris for the right-derived model of sheaf cohomology

Let `X` be a topological space, `O` a sheaf of rings on `X`, and `U`, `V` two opens with
`U ⊔ V = ⊤`.  For every sheaf of `O`-modules `F` this file produces the long exact sequence

`0 ⟶ H⁰(X,F) ⟶ H⁰(U,F) ⊞ H⁰(V,F) ⟶ H⁰(U ⊓ V,F) ⟶ H¹(X,F) ⟶ H¹(U,F) ⊞ H¹(V,F) ⟶ ⋯`

in the cohomology **`Hgroup`**, i.e. `H^n(W,F) = ((secF O W).rightDerived n).obj F` of
`DCAG.Ch20.Sec7.Tag01E3`, with all three maps natural in `F` and with the two
non-connecting maps *identified with the restriction maps* `Hrestrict` of that same file.

`DCAG.Cohomology.MayerVietoris.mayerVietorisInitialSequence_exact` already has Tag 01EB for
an abelian sheaf on a site, but in Mathlib's `Ext`-based `Sheaf.H'`; the only bridge to
`Hgroup` is an `IsZero` *iff* with no coherence in the open, across which a diagram chase
cannot be transported.  This file is the same theorem stated inside `Hgroup`.

## Main definitions

* `DCAG.Cohomology.AbsoluteMayerVietoris.restrictedSections`: restriction of a module to an
  open subset followed by an additive functor `P`.
* `DCAG.Cohomology.AbsoluteMayerVietoris.toCover` and
  `DCAG.Cohomology.AbsoluteMayerVietoris.toIntersection`: the two maps of the
  Mayer--Vietoris short complex of functors, for an arbitrary additive `P`.
* `DCAG.Cohomology.AbsoluteMayerVietoris.mvFirst`,
  `DCAG.Cohomology.AbsoluteMayerVietoris.mvSecond` and
  `DCAG.Cohomology.AbsoluteMayerVietoris.mvDelta`: the three maps of the long exact sequence,
  as natural transformations between the cohomology functors `Hfunctor`.

## Main results

* `DCAG.Cohomology.AbsoluteMayerVietoris.restrictedSections_secF_top`: sections over the
  whole space of the restriction to `U` **are** sections over `U`, as an equality of functors.
* `DCAG.Cohomology.AbsoluteMayerVietoris.mvFirst_eq` and
  `DCAG.Cohomology.AbsoluteMayerVietoris.mvSecond_eq`: the first map is the pair of
  restrictions `H^n(X,-) ⟶ H^n(U,-) ⊞ H^n(V,-)` and the second is the difference of the two
  restrictions to `U ⊓ V`, both spelled with `HrestrictNT`.

## Implementation notes

The input is the Mayer--Vietoris short complex of *endofunctors* of `Mod(O)`,
`DCAG.Cohomology.RestrictionCover.restrictionCoverShortExact_object`, which is short exact at
every injective sheaf of modules.  `shortExact_on_injectives` pushes that statement through an
arbitrary additive `P` by the splitting trick of
`DCAG.Cohomology.RelativeMayerVietoris.pushforward_shortExact_on_injectives`: the sequence on
`X` has an *injective* first term, hence splits, and a split short exact sequence survives any
additive functor.  Consequently **no exactness and no preservation of injectives by
`restrictPush` is needed anywhere**, and in particular the sections-level short exactness
proved inside `RestrictionCoverShortExact` is not used.

The long exact sequence is then
`CategoryTheory.longExact_rightDerived_of_shortExact_on_injectives`, taken in the
`exact_rightDerived_composableArrows₅` form so that the connecting map is the named natural
transformation `CategoryTheory.rightDerivedDelta` rather than an existential witness.

What identifies the resulting sequence as *Mayer--Vietoris in `Hgroup`* is
`restrictedSections_secF_top`: `restrictPush O U ⋙ secF O W` is `secF O ((openIntersection U).obj
W)` **by `rfl`**, and `(openIntersection U).obj ⊤ = U`, so the `U`-term of the derived sequence
is `Hfunctor O U n` after `DCAG.Cohomology.CompositeRightDerived.rightDerivedNatIso` applied to
  `eqToIso` of an
equality of functors.  The middle term is split by
`CategoryTheory.Functor.rightDerivedBiprodIso`.

The equality `(openIntersection U).obj ⊤ = U` is not definitional, so the identification of the
maps with `HrestrictNT` has to move an `eqToHom` past the unit of restriction.  It is done by
generalising the open and substituting the equality (`coverUnit_comp_eqToHom` and
`coverTransition_conj`), after which both sides are the presheaf acting on a morphism of
`(Opens X)ᵒᵖ` and the homs there are subsingletons.

## References

* [Stacks Project, Tag 01EB](https://stacks.math.columbia.edu/tag/01EB)
* [Stacks Project, Tag 01EA](https://stacks.math.columbia.edu/tag/01EA)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open ExtensionByZeroModules
open DCAG.Cohomology.RestrictionCover

universe v₁ v₂ u₁ u₂ u

namespace DCAG.Cohomology.AbsoluteMayerVietoris

attribute [local instance 2000] CategoryTheory.Abelian.hasBinaryBiproducts
attribute [local instance]
  CategoryTheory.Limits.preservesBinaryBiproducts_of_preservesBinaryProducts

variable {X : TopCat.{u}} (O : Sheaf (Opens.grothendieckTopology X) RingCat.{u})

/-! ### Biproducts of functors are pointwise -/

/-- The biproduct of two functors, evaluated at an object, is the biproduct of the values:
biproducts in a functor category are pointwise, so the evaluation functors preserve them. -/
public def evalBiprodIso {A B : Type*} [Category A] [Category B] [Abelian B]
    (R S : A ⥤ B) (M : A) : (R ⊞ S).obj M ≅ R.obj M ⊞ S.obj M :=
  ((evaluation A B).obj M).mapBiprod R S

/-- Evaluating a lift into a biproduct of functors. -/
public theorem evalBiprodIso_hom_lift {A B : Type*} [Category A] [Category B] [Abelian B]
    {Q R S : A ⥤ B} (a : Q ⟶ R) (b : Q ⟶ S) (M : A) :
    (biprod.lift a b).app M ≫ (evalBiprodIso R S M).hom =
      biprod.lift (a.app M) (b.app M) :=
  biprod.map_lift_mapBiprod ((evaluation A B).obj M) R S a b

/-- Evaluating a descent out of a biproduct of functors. -/
public theorem evalBiprodIso_inv_desc {A B : Type*} [Category A] [Category B] [Abelian B]
    {R S Q : A ⥤ B} (a : R ⟶ Q) (b : S ⟶ Q) (M : A) :
    (evalBiprodIso R S M).inv ≫ (biprod.desc a b).app M =
      biprod.desc (a.app M) (b.app M) :=
  biprod.mapBiprod_inv_map_desc ((evaluation A B).obj M) R S a b

/-! ### Right derivation of natural transformations is additive -/

/-- Right derivation of natural transformations commutes with negation.  Companion to
`CategoryTheory.NatTrans.rightDerived_zero` and
`CategoryTheory.NatTrans.rightDerived_add`. -/
public theorem natTrans_rightDerived_neg {C : Type u₁} [Category.{v₁} C] {D : Type u₂}
    [Category.{v₂} D] [Abelian C] [HasInjectiveResolutions C] [Abelian D] {F G : C ⥤ D}
    [F.Additive] [G.Additive] (α : F ⟶ G) (n : ℕ) :
    NatTrans.rightDerived (-α) n = -NatTrans.rightDerived α n := by
  have h : NatTrans.rightDerived (-α) n + NatTrans.rightDerived α n = 0 := by
    rw [← NatTrans.rightDerived_add, neg_add_cancel, NatTrans.rightDerived_zero]
  exact eq_neg_of_add_eq_zero_left h

/-! ### The Mayer--Vietoris short complex of functors -/

section General

variable {B : Type*} [Category B] [Abelian B] (P : SheafOfModules.{u} O ⥤ B) [P.Additive]

/-- Restriction of a module to an open subset `U`, followed by `P`.  Its value at `M` is `P`
applied to the sheaf whose sections over `W` are the sections of `M` over `W ⊓ U`. -/
public abbrev restrictedSections (U : Opens X) : SheafOfModules.{u} O ⥤ B :=
  restrictPush O U ⋙ P

/-- `P` applied to the further restriction from an open subset `U` to a smaller one `T`. -/
public def coverTransition (T U : Opens X) (hTU : T ≤ U) :
    restrictedSections O P U ⟶ restrictedSections O P T where
  app M := P.map ((restrictPushTransition O T U hTU).app M)
  naturality A C g := by
    dsimp only [Functor.comp_map]
    rw [← Functor.map_comp, ← Functor.map_comp]
    exact congrArg P.map ((restrictPushTransition O T U hTU).naturality g)

variable (U V : Opens X)

/-- The second map of the Mayer--Vietoris short complex of functors: the difference of the two
further restrictions to the intersection. -/
public def toIntersection :
    restrictedSections O P U ⊞ restrictedSections O P V ⟶ restrictedSections O P (U ⊓ V) :=
  biprod.desc (coverTransition O P (U ⊓ V) U inf_le_left)
    (-coverTransition O P (U ⊓ V) V inf_le_right)

end General

/-! ### Sections over the whole space of a restricted module -/

/-- Intersecting an open `U` with the whole space gives back `U`.  This equality is *not*
definitional, which is the only reason the identifications below need an `eqToHom`. -/
public theorem openIntersection_obj_top (U : Opens X) : (openIntersection U).obj ⊤ = U := by
  simp [openIntersection]

/-- **Sections over the whole space of the restriction to `U` are sections over `U`**, as an
equality of functors.  `restrictPush O U ⋙ secF O W` is `secF O ((openIntersection U).obj W)`
by `rfl`, and `(openIntersection U).obj ⊤ = U`. -/
public theorem restrictedSections_secF_top (U : Opens X) :
    restrictedSections O (secF O ⊤) U = secF O U :=
  congrArg (secF O) (openIntersection_obj_top U)

/-- The further restriction from `U` to `T ≤ U`, read on sections over the whole space, is the
restriction map `Γ(U,-) ⟶ Γ(T,-)`.  Both are the presheaf acting on the unique morphism
`T ⊓ ⊤ ⟶ U ⊓ ⊤`. -/
public theorem coverTransition_app_eq (T U : Opens X) (hTU : T ≤ U)
    (hW : (openIntersection T).obj ⊤ ≤ (openIntersection U).obj ⊤)
    (M : SheafOfModules.{u} O) :
    (secF O ⊤).map ((restrictPushTransition O T U hTU).app M) = (secRestrict O hW).app M := by
  ext x
  have h1 := restrictPushTransition_app_val_app O T U hTU M (op (⊤ : Opens X)) x
  have h2 : (openIntersectionToOpenIntersection T U hTU).app (⊤ : Opens X) = homOfLE hW :=
    Subsingleton.elim _ _
  rwa [h2] at h1

/-- `coverTransition` conjugated by the identifications of its source and target with sections
over the two opens.  Stated with both opens and both equalities generalised, so that
substituting them clears the two `eqToHom`s. -/
public theorem coverTransition_conj (T U W₁ W₂ : Opens X) (hTU : T ≤ U)
    (h₁ : (openIntersection U).obj ⊤ = W₁) (h₂ : (openIntersection T).obj ⊤ = W₂)
    (hW : W₂ ≤ W₁) :
    eqToHom (congrArg (secF O) h₁).symm ≫ coverTransition O (secF O ⊤) T U hTU ≫
        eqToHom (congrArg (secF O) h₂) = secRestrict O hW := by
  subst h₁ h₂
  refine NatTrans.ext (funext fun M => ?_)
  exact (Category.id_comp _).trans
    ((Category.comp_id _).trans (coverTransition_app_eq O T U hTU hW M))

/-- `coverTransition` conjugated by the identifications of `restrictedSections_secF_top`: the
spelling in which the identification is used below. -/
public theorem coverTransition_secF_top (T U : Opens X) (hTU : T ≤ U) :
    eqToHom (restrictedSections_secF_top O U).symm ≫ coverTransition O (secF O ⊤) T U hTU ≫
        eqToHom (restrictedSections_secF_top O T) = secRestrict O hTU :=
  coverTransition_conj O T U U T hTU (openIntersection_obj_top U)
    (openIntersection_obj_top T) hTU

/-! ### The Mayer--Vietoris long exact sequence of `Hgroup` -/

section Hgroup

variable [HasSheafify (Opens.grothendieckTopology X) AddCommGrpCat.{u}]
  [(Opens.grothendieckTopology X).WEqualsLocallyBijective AddCommGrpCat.{u}]
  [EnoughInjectives (SheafOfModules.{u} O)]

/-- **The `U`-term of the derived sequence is `H^n(U, -)`.** -/
public def termIso (U : Opens X) (n : ℕ) :
    (restrictedSections O (secF O ⊤) U).rightDerived n ≅ Hfunctor O U n :=
  DCAG.Cohomology.CompositeRightDerived.rightDerivedNatIso (eqToIso (restrictedSections_secF_top O
    U)) n

/-- `termIso` is the right derivation of the identification of its source with `secF O U`. -/
public theorem termIso_hom (U : Opens X) (n : ℕ) :
    (termIso O U n).hom =
      NatTrans.rightDerived (eqToHom (restrictedSections_secF_top O U)) n := rfl

/-- The inverse of `termIso`, likewise. -/
public theorem termIso_inv (U : Opens X) (n : ℕ) :
    (termIso O U n).inv =
      NatTrans.rightDerived (eqToHom (restrictedSections_secF_top O U).symm) n := rfl

variable (U V : Opens X)

/-- **The middle term of the derived sequence is `H^n(U, -) ⊞ H^n(V, -)`**: right derivation
commutes with binary biproducts of functors. -/
public def midIso (n : ℕ) :
    (restrictedSections O (secF O ⊤) U ⊞ restrictedSections O (secF O ⊤) V).rightDerived n ≅
      Hfunctor O U n ⊞ Hfunctor O V n :=
  Functor.rightDerivedBiprodIso (restrictedSections O (secF O ⊤) U)
      (restrictedSections O (secF O ⊤) V) n ≪≫
    biprod.mapIso (termIso O U n) (termIso O V n)

/-- **The second map of the Mayer--Vietoris sequence**,
`H^n(U,-) ⊞ H^n(V,-) ⟶ H^n(U ⊓ V,-)`. -/
public def mvSecond (n : ℕ) : Hfunctor O U n ⊞ Hfunctor O V n ⟶ Hfunctor O (U ⊓ V) n :=
  (midIso O U V n).inv ≫ NatTrans.rightDerived (toIntersection O (secF O ⊤) U V) n ≫
    (termIso O (U ⊓ V) n).hom

/-! ### The two outer maps are the restriction maps -/

/-- The first inclusion before `midIso.inv` is `termIso.inv` followed by the derived inclusion. -/
private theorem inl_comp_midIso_inv (n : ℕ) :
    (biprod.inl : Hfunctor O U n ⟶ Hfunctor O U n ⊞ Hfunctor O V n) ≫ (midIso O U V n).inv =
      (termIso O U n).inv ≫ NatTrans.rightDerived (biprod.inl :
        restrictedSections O (secF O ⊤) U ⟶ restrictedSections O (secF O ⊤) U ⊞
          restrictedSections O (secF O ⊤) V) n := by
  rw [midIso, Iso.trans_inv, biprod.mapIso_inv, ← Category.assoc, biprod.inl_map,
    Category.assoc, Functor.rightDerivedBiprodIso_inv, biprod.inl_desc]

/-- The second inclusion before `midIso.inv` is `termIso.inv` followed by the derived inclusion. -/
private theorem inr_comp_midIso_inv (n : ℕ) :
    (biprod.inr : Hfunctor O V n ⟶ Hfunctor O U n ⊞ Hfunctor O V n) ≫ (midIso O U V n).inv =
      (termIso O V n).inv ≫ NatTrans.rightDerived (biprod.inr :
        restrictedSections O (secF O ⊤) V ⟶ restrictedSections O (secF O ⊤) U ⊞
          restrictedSections O (secF O ⊤) V) n := by
  rw [midIso, Iso.trans_inv, biprod.mapIso_inv, ← Category.assoc, biprod.inr_map,
    Category.assoc, Functor.rightDerivedBiprodIso_inv, biprod.inr_desc]

/-- The restriction of `mvSecond` to the `U`-summand is the restriction map
`H^n(U,-) ⟶ H^n(U ⊓ V,-)`. -/
public theorem inl_comp_mvSecond (n : ℕ) :
    (biprod.inl : Hfunctor O U n ⟶ Hfunctor O U n ⊞ Hfunctor O V n) ≫ mvSecond O U V n =
      HrestrictNT O (inf_le_left : U ⊓ V ≤ U) n := by
  rw [mvSecond, ← Category.assoc, inl_comp_midIso_inv, Category.assoc,
    ← Category.assoc (NatTrans.rightDerived _ n), ← NatTrans.rightDerived_comp,
    toIntersection, biprod.inl_desc, termIso_inv, termIso_hom, ← NatTrans.rightDerived_comp,
    ← NatTrans.rightDerived_comp, coverTransition_secF_top O (U ⊓ V) U inf_le_left]
  rfl

/-- The restriction of `mvSecond` to the `V`-summand is minus the restriction map
`H^n(V,-) ⟶ H^n(U ⊓ V,-)`. -/
public theorem inr_comp_mvSecond (n : ℕ) :
    (biprod.inr : Hfunctor O V n ⟶ Hfunctor O U n ⊞ Hfunctor O V n) ≫ mvSecond O U V n =
      -HrestrictNT O (inf_le_right : U ⊓ V ≤ V) n := by
  rw [mvSecond, ← Category.assoc, inr_comp_midIso_inv, Category.assoc,
    ← Category.assoc (NatTrans.rightDerived _ n), ← NatTrans.rightDerived_comp,
    toIntersection, biprod.inr_desc, termIso_inv, termIso_hom, natTrans_rightDerived_neg,
    Preadditive.neg_comp, Preadditive.comp_neg, ← NatTrans.rightDerived_comp,
    ← NatTrans.rightDerived_comp, coverTransition_secF_top O (U ⊓ V) V inf_le_right]
  rfl

/-- **The second map of the Mayer--Vietoris sequence is the difference of the two restriction
maps to the intersection.** -/
public theorem mvSecond_eq (n : ℕ) :
    mvSecond O U V n =
      biprod.desc (HrestrictNT O (inf_le_left : U ⊓ V ≤ U) n)
        (-HrestrictNT O (inf_le_right : U ⊓ V ≤ V) n) := by
  refine biprod.hom_ext' _ _ ?_ ?_
  · rw [biprod.inl_desc]; exact inl_comp_mvSecond O U V n
  · rw [biprod.inr_desc]; exact inr_comp_mvSecond O U V n

end Hgroup

end DCAG.Cohomology.AbsoluteMayerVietoris

end
