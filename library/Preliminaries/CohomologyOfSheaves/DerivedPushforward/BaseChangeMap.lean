/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Topology/Sheaves/Cohomology/DerivedPushforward/BaseChangeMap.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to what this library needs;
revised to the conventions of this library; names of modules.
-/
module

public import Preliminaries.CohomologyOfSheaves.DerivedPullback.CompositionUnconditional

/-!
# The derived base change map

Let `g' ≫ f = f' ≫ g` be a commutative square of ringed spaces, with `f : X ⟶ Y`, `f' : X' ⟶ Y'`,
`g : Y' ⟶ Y` and `g' : X' ⟶ X`. There is a canonical morphism `Lg^*(Rf_* K) ⟶ Rf'_*(Lg'^* K)`,
natural in `K` in `D(O_X)`. It corresponds under the adjunction `Lf'^* ⊣ Rf'_*` to the pullback
along `g'` of the counit `Lf^* Rf_* K ⟶ K`.

## Main definitions

* `DCAG.Cohomology.DerivedBaseChange.derivedPullbackSquare`: the isomorphism of the two iterated
  derived pullbacks.
* `DCAG.Cohomology.DerivedBaseChange.derivedBaseChangeMap`: the base change map.

## Main results

* `DCAG.Cohomology.DerivedBaseChange.derivedBaseChangeMap_adjoint`: its characterization by the
  adjunction.
* `DCAG.Cohomology.DerivedBaseChange.derivedBaseChangeMap_naturality`: its naturality.

## References

* [Stacks Project, Tag 08HY](https://stacks.math.columbia.edu/tag/08HY)
* [Stacks Project, Tag 0D5S](https://stacks.math.columbia.edu/tag/0D5S)
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory
open RingedSpaceModuleAdjunction DCAG.DerivedPullback.Composition

namespace DCAG.DerivedBaseChangeSplit

variable {C D : Type*} [CategoryTheory.Category C] [CategoryTheory.Category D]

/-- **A transport of functors, read at an object.**  The component of `CategoryTheory.eqToIso`
is a transport of *objects*, and may be presented as one with the object equality chosen freely.

This is what lets the two spellings of a derived pullback along the diagonal of a commutative
square meet.  Comparing the two *functors* exhausts the kernel, because
`DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces.derivedPullback` is reducible over a large
definition; comparing the two *objects* obtained by applying them to one complex does not.
Writing both transports as `CategoryTheory.eqToHom` of an object equality replaces the first
comparison by the second. -/
theorem eqToIso_hom_app_eq {F G : C ⥤ D} (h : F = G) (Y : C) (e : F.obj Y = G.obj Y) :
    (CategoryTheory.eqToIso h).hom.app Y = CategoryTheory.eqToHom e := by
  subst h
  simp

end DCAG.DerivedBaseChangeSplit

namespace DCAG.Cohomology.DerivedBaseChange

universe u

attribute [local instance] HasDerivedCategory.standard

noncomputable section

namespace Mate

variable {X' X S' S : RingedSpace.{u, u}}
  {Lf : DerivedCategory (SheafOfModules.{u} (structureSheafRing S)) ⥤
    DerivedCategory (SheafOfModules.{u} (structureSheafRing X))}
  {Lg : DerivedCategory (SheafOfModules.{u} (structureSheafRing S)) ⥤
    DerivedCategory (SheafOfModules.{u} (structureSheafRing S'))}
  {Lf' : DerivedCategory (SheafOfModules.{u} (structureSheafRing S')) ⥤
    DerivedCategory (SheafOfModules.{u} (structureSheafRing X'))}
  {Lg' : DerivedCategory (SheafOfModules.{u} (structureSheafRing X)) ⥤
    DerivedCategory (SheafOfModules.{u} (structureSheafRing X'))}
  {Lc : DerivedCategory (SheafOfModules.{u} (structureSheafRing S)) ⥤
    DerivedCategory (SheafOfModules.{u} (structureSheafRing X'))}
  {Rf : DerivedCategory (SheafOfModules.{u} (structureSheafRing X)) ⥤
    DerivedCategory (SheafOfModules.{u} (structureSheafRing S))}
  {Rf' : DerivedCategory (SheafOfModules.{u} (structureSheafRing X')) ⥤
    DerivedCategory (SheafOfModules.{u} (structureSheafRing S'))}
  (adjf : Lf ⊣ Rf) (adjf' : Lf' ⊣ Rf')
  (eg : Lg ⋙ Lf' ≅ Lc) (ef : Lf ⋙ Lg' ≅ Lc)

/-- The comparison `Lg^* ⋙ Lf'^* ⟶ Lf^* ⋙ Lg'^*` of the two iterated derived pullbacks around
the square, read as a two-square.  Both composites are derived pullback along the common
composite of the square, and the comparison is the resulting isomorphism. -/
def derivedPullbackSquare : TwoSquare Lg Lf Lf' Lg' :=
  TwoSquare.mk _ _ _ _ (eg.hom ≫ ef.inv)

/-- The canonical derived base change morphism of functors
`Rf_* ⋙ Lg^* ⟶ Lg'^* ⋙ Rf'_*`: the mate of the comparison of the two iterated derived
pullbacks. -/
def derivedBaseChangeSquare : TwoSquare Rf Lg' Lg Rf' :=
  mateEquiv adjf adjf' (derivedPullbackSquare eg ef)

/-- The canonical derived base change map `Lg^* (Rf_* K) ⟶ Rf'_* (Lg'^* K)` at an object of the
unbounded derived category. -/
def derivedBaseChangeMap (K : DerivedCategory (SheafOfModules.{u} (structureSheafRing X))) :
    Lg.obj (Rf.obj K) ⟶ Rf'.obj (Lg'.obj K) :=
  (derivedBaseChangeSquare adjf adjf' eg ef).app K

/-- Under the adjunction `Lf'^* ⊣ Rf'_*`, the base change map is the derived pullback of the
counit, transported across the two composition isomorphisms.  This is
`CategoryTheory.mateEquiv_counit`, the defining property of the mate at a component. -/
@[simp]
theorem derivedBaseChangeMap_adjoint
    (K : DerivedCategory (SheafOfModules.{u} (structureSheafRing X))) :
    (adjf'.homEquiv (Lg.obj (Rf.obj K)) (Lg'.obj K)).symm
        (derivedBaseChangeMap adjf adjf' eg ef K) =
      eg.hom.app (Rf.obj K) ≫ ef.inv.app (Rf.obj K) ≫ Lg'.map (adjf.counit.app K) := by
  simp only [derivedBaseChangeMap, derivedBaseChangeSquare]
  rw [Adjunction.homEquiv_counit, mateEquiv_counit]
  simp only [derivedPullbackSquare, NatTrans.comp_app, Category.assoc]

/-- The derived base change map is natural in the complex. -/
theorem derivedBaseChangeMap_naturality
    {K L : DerivedCategory (SheafOfModules.{u} (structureSheafRing X))} (u : K ⟶ L) :
    Lg.map (Rf.map u) ≫ derivedBaseChangeMap adjf adjf' eg ef L =
      derivedBaseChangeMap adjf adjf' eg ef K ≫ Rf'.map (Lg'.map u) :=
  (derivedBaseChangeSquare adjf adjf' eg ef).naturality u

end Mate

section Canonical

variable {X' X S' S : RingedSpace.{u, u}}
  (g' : X' ⟶ X) (f' : X' ⟶ S') (f : X ⟶ S) (g : S' ⟶ S) (sq : g' ≫ f = f' ≫ g)

/-- The iterated derived pullback `Lg^* ⋙ Lf'^*`, down the left and along the bottom of the
square, identified with the derived pullback along the common composite `g' ≫ f = f' ≫ g`.

This is the composition formula of Tag 0D5S at `(f', g)`, transported along the commutativity of
the square. -/
def derivedPullbackCompIsoLeft :
    DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces.derivedPullback g ⋙
      DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces.derivedPullback f' ≅
      DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces.derivedPullback (g' ≫ f) :=
  derivedPullbackCompIsoCanonical f' g ≪≫
    eqToIso (congrArg (fun h : X' ⟶ S ↦
      DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces.derivedPullback h) sq.symm)

/-- The comparison `Lg^* ⋙ Lf'^* ⟶ Lf^* ⋙ Lg'^*` of the two iterated derived pullbacks around
a commutative square of ringed spaces, read as a two-square. -/
def derivedPullbackSquare :
    TwoSquare (DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces.derivedPullback g)
      (DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces.derivedPullback f)
      (DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces.derivedPullback f')
        (DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces.derivedPullback g') :=
  Mate.derivedPullbackSquare (derivedPullbackCompIsoLeft g' f' f g sq)
    (derivedPullbackCompIsoCanonical g' f)

/-- The canonical derived base change morphism of functors
`Rf_* ⋙ Lg^* ⟶ Lg'^* ⋙ Rf'_*` attached to a commutative square of ringed spaces: the mate,
under the derived adjunctions of Tag 079W, of the comparison of the two iterated derived
pullbacks. -/
def derivedBaseChangeSquare :
    TwoSquare (DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces.derivedPushforward f)
      (DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces.derivedPullback g')
      (DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces.derivedPullback g)
        (DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces.derivedPushforward f') :=
  Mate.derivedBaseChangeSquare (DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces.derivedAdjunction
    f)
    (DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces.derivedAdjunction f')
      (derivedPullbackCompIsoLeft g' f' f g sq)
    (derivedPullbackCompIsoCanonical g' f)

/-- The transformation `derivedBaseChangeSquare` is the mate of `derivedPullbackSquare` under the
two derived adjunctions. -/
theorem derivedBaseChangeSquare_eq_mateEquiv :
    derivedBaseChangeSquare g' f' f g sq =
      mateEquiv (DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces.derivedAdjunction f)
        (DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces.derivedAdjunction f')
        (derivedPullbackSquare g' f' f g sq) :=
  rfl

/-- The derived base change map `Lg^*(Rf_* K) ⟶ Rf'_*(Lg'^* K)` of a commutative square of ringed
spaces, for `K` in `D(O_X)`. See [Stacks, Tag 08HY]. -/
@[stacks 08HY "the definition",
  sga "4 XVII 4.1.5" "ringed spaces",
  sga "4 XVII 4.1.4" "ringed spaces case"]
def derivedBaseChangeMap (K : DerivedCategory (SheafOfModules.{u} (structureSheafRing X))) :
    (DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces.derivedPullback g).obj
      ((DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces.derivedPushforward f).obj K) ⟶
      (DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces.derivedPushforward f').obj
        ((DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces.derivedPullback g').obj K) :=
  Mate.derivedBaseChangeMap (DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces.derivedAdjunction f)
    (DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces.derivedAdjunction f')
      (derivedPullbackCompIsoLeft g' f' f g sq)
    (derivedPullbackCompIsoCanonical g' f) K

/-- Under the adjunction `Lf'^* ⊣ Rf'_*`, the base change map corresponds to the pullback along `g'`
of the counit `Lf^* Rf_* K ⟶ K`, after the identification of the two iterated derived pullbacks. -/
@[simp, stacks 08HY "the adjoint morphism"]
theorem derivedBaseChangeMap_adjoint
    (K : DerivedCategory (SheafOfModules.{u} (structureSheafRing X))) :
    ((DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces.derivedAdjunction f').homEquiv
        ((DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces.derivedPullback g).obj
          ((DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces.derivedPushforward f).obj K))
        ((DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces.derivedPullback g').obj K)).symm
        (derivedBaseChangeMap g' f' f g sq K) =
      (derivedPullbackCompIsoLeft g' f' f g sq).hom.app
          ((DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces.derivedPushforward f).obj K) ≫
        (derivedPullbackCompIsoCanonical g' f).inv.app
          ((DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces.derivedPushforward f).obj K) ≫
        (DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces.derivedPullback g').map
          ((DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces.derivedAdjunction f).counit.app K) :=
  Mate.derivedBaseChangeMap_adjoint
    (DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces.derivedAdjunction f)
    (DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces.derivedAdjunction f')
      (derivedPullbackCompIsoLeft g' f' f g sq)
    (derivedPullbackCompIsoCanonical g' f) K

include sq in
/-- The derived pullbacks along the two composites of a commutative square are equal functors. -/
theorem derivedPullback_diagonal_eq :
    DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces.derivedPullback (f' ≫ g) =
      DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces.derivedPullback (g' ≫ f) :=
  congrArg (fun q : X' ⟶ S ↦
    DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces.derivedPullback q) sq.symm

/-- The isomorphism `derivedPullbackCompIsoLeft` is the composition isomorphism of derived pullbacks
followed by the equality given by the square. -/
theorem derivedPullbackCompIsoLeft_eq_trans :
    derivedPullbackCompIsoLeft g' f' f g sq =
      derivedPullbackCompIsoCanonical f' g ≪≫
        eqToIso (derivedPullback_diagonal_eq g' f' f g sq) :=
  rfl

/-- `derivedPullbackCompIsoLeft_eq_trans` read on the underlying transformation. -/
theorem derivedPullbackCompIsoLeft_hom_eq :
    (derivedPullbackCompIsoLeft g' f' f g sq).hom =
      (derivedPullbackCompIsoCanonical f' g).hom ≫
        (eqToIso (derivedPullback_diagonal_eq g' f' f g sq)).hom := by
  rw [derivedPullbackCompIsoLeft_eq_trans, Iso.trans_hom]

/-- `derivedPullbackCompIsoLeft_hom_eq` at an object.

*Why this is not proved by `rfl`.*  It is true by definition, but the kernel cannot check it that
way: unfolding `derivedPullbackCompIsoLeft` at a component reaches
`DCAG.DerivedPullback.Composition.derivedPullbackCompIsoCanonical`, which is
`derivedPullbackCompIso` at a dozen large arguments, and the check runs out of fuel.  The descent
has to be made one level at a time — the isomorphism, then the transformation, then the component
— with `Iso.trans_hom` and `CategoryTheory.NatTrans.comp_app` doing the last two steps
propositionally. -/
theorem derivedPullbackCompIsoLeft_hom_app
    (N : DerivedCategory (SheafOfModules.{u} (structureSheafRing S))) :
    (derivedPullbackCompIsoLeft g' f' f g sq).hom.app N =
      (derivedPullbackCompIsoCanonical f' g).hom.app N ≫
        (eqToIso (derivedPullback_diagonal_eq g' f' f g sq)).hom.app N := by
  rw [derivedPullbackCompIsoLeft_hom_eq]
  exact NatTrans.comp_app _ _ N

/-- **`derivedPullbackCompIsoLeft` at an object, with the transport read as a transport of
objects.**  The last factor of `derivedPullbackCompIsoLeft_hom_app` is the component of
`CategoryTheory.eqToIso` at `N`, and `DCAG.DerivedBaseChangeSplit.eqToIso_hom_app_eq`
presents it as `CategoryTheory.eqToHom` of any equation of the two objects.

The composition is assembled by `Eq.trans` and `congrArg` rather than by `rw`: the rewrite builds
a motive over the whole component and the kernel runs out of fuel on it, while this term costs
under a second. -/
theorem derivedPullbackCompIsoLeft_hom_app_eqToHom
    (N : DerivedCategory (SheafOfModules.{u} (structureSheafRing S)))
    (e : (DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces.derivedPullback (f' ≫ g)).obj N =
      (DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces.derivedPullback (g' ≫ f)).obj N) :
    (derivedPullbackCompIsoLeft g' f' f g sq).hom.app N =
      (derivedPullbackCompIsoCanonical f' g).hom.app N ≫ eqToHom e :=
  (derivedPullbackCompIsoLeft_hom_app g' f' f g sq N).trans
    (congrArg (fun m => (derivedPullbackCompIsoCanonical f' g).hom.app N ≫ m)
      (DCAG.DerivedBaseChangeSplit.eqToIso_hom_app_eq
        (derivedPullback_diagonal_eq g' f' f g sq) N e))

/-- **The adjoint characterization of the derived base change map, with the transport along the
commutativity of the square split off.**  `derivedBaseChangeMap_adjoint` with
`derivedPullbackCompIsoLeft` replaced, through `derivedPullbackCompIsoLeft_hom_app_eqToHom`, by
the composition isomorphism of Tag 0D5S followed by a transport of *objects*.

*Why a consumer needs this and cannot do the replacement itself.*  The kernel cannot convert the
`derivedPullbackCompIsoLeft` factor of `derivedBaseChangeMap_adjoint`'s right-hand side — as this
module elaborated it — into a copy of the same text elaborated in another module.  A
declaration whose statement is that composite equated to *itself*, at abstract ringed spaces and
an abstract complex, exceeds 200000 heartbeats when its proof is
`(derivedBaseChangeMap_adjoint …).symm.trans (derivedBaseChangeMap_adjoint …)`, and still does
when the equation is taken from `Mate.derivedBaseChangeMap_adjoint` instantiated at the use site;
the same statement proved by `rfl` costs nothing, and the composite's other two factors convert in
seconds.  Replacing the factor here, in the module that owns the definition, is free, and what
comes out does convert: the same self-equation stated with this composite and proved from this
lemma is checked in seconds. -/
theorem derivedBaseChangeMap_adjoint_split
    (K : DerivedCategory (SheafOfModules.{u} (structureSheafRing X)))
    (e : (DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces.derivedPullback (f' ≫ g)).obj
        ((DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces.derivedPushforward f).obj K) =
      (DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces.derivedPullback (g' ≫ f)).obj
        ((DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces.derivedPushforward f).obj K)) :
    ((DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces.derivedAdjunction f').homEquiv
          ((DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces.derivedPullback g).obj
            ((DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces.derivedPushforward f).obj K))
          ((DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces.derivedPullback g').obj K)).symm
        (derivedBaseChangeMap g' f' f g sq K) =
      ((derivedPullbackCompIsoCanonical f' g).hom.app
            ((DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces.derivedPushforward f).obj K) ≫
          eqToHom e) ≫
        (derivedPullbackCompIsoCanonical g' f).inv.app
            ((DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces.derivedPushforward f).obj K) ≫
          (DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces.derivedPullback g').map
            ((DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces.derivedAdjunction
              f).counit.app K) :=
  (derivedBaseChangeMap_adjoint g' f' f g sq K).trans
    (congrArg (fun m =>
        m ≫
          (derivedPullbackCompIsoCanonical g' f).inv.app
              ((DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces.derivedPushforward f).obj K) ≫
            (DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces.derivedPullback g').map
              ((DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces.derivedAdjunction
                f).counit.app K))
      (derivedPullbackCompIsoLeft_hom_app_eqToHom g' f' f g sq
        ((DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces.derivedPushforward f).obj K) e))

/-- **The derived base change map as an adjoint transpose, with the transport along the
commutativity of the square split off.**  `derivedBaseChangeMap_eq` in the form a consumer can
use: the right-hand side mentions only
`DCAG.DerivedPullback.Composition.derivedPullbackCompIsoCanonical` and a
`CategoryTheory.eqToHom`, and so can be matched against terms written elsewhere.  See
`derivedBaseChangeMap_adjoint_split` for why `derivedBaseChangeMap_eq` itself cannot. -/
theorem derivedBaseChangeMap_eq_split
    (K : DerivedCategory (SheafOfModules.{u} (structureSheafRing X)))
    (e : (DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces.derivedPullback (f' ≫ g)).obj
        ((DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces.derivedPushforward f).obj K) =
      (DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces.derivedPullback (g' ≫ f)).obj
        ((DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces.derivedPushforward f).obj K)) :
    derivedBaseChangeMap g' f' f g sq K =
      (DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces.derivedAdjunction f').homEquiv
        ((DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces.derivedPullback g).obj
          ((DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces.derivedPushforward f).obj K))
        ((DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces.derivedPullback g').obj K)
        (((derivedPullbackCompIsoCanonical f' g).hom.app
              ((DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces.derivedPushforward f).obj K) ≫
            eqToHom e) ≫
          (derivedPullbackCompIsoCanonical g' f).inv.app
              ((DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces.derivedPushforward f).obj K) ≫
            (DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces.derivedPullback g').map
              ((DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces.derivedAdjunction
                f).counit.app K)) :=
  (Equiv.symm_apply_eq _).1 (derivedBaseChangeMap_adjoint_split g' f' f g sq K e)

/-- The derived base change map is natural in the complex. -/
theorem derivedBaseChangeMap_naturality
    {K L : DerivedCategory (SheafOfModules.{u} (structureSheafRing X))} (u : K ⟶ L) :
    (DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces.derivedPullback g).map
      ((DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces.derivedPushforward f).map u) ≫
        derivedBaseChangeMap g' f' f g sq L =
      derivedBaseChangeMap g' f' f g sq K ≫
        (DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces.derivedPushforward f').map
          ((DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces.derivedPullback g').map u) :=
  Mate.derivedBaseChangeMap_naturality
    (DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces.derivedAdjunction f)
    (DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces.derivedAdjunction f')
      (derivedPullbackCompIsoLeft g' f' f g sq)
    (derivedPullbackCompIsoCanonical g' f) u

end Canonical

end

end DCAG.Cohomology.DerivedBaseChange

end
