/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Topology/Sheaves/Cohomology/DerivedPullback/CompositionUnitCoherence.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.CohomologyOfSheaves.DerivedQCoh.StructureSheafAsADerivedUnit
public import Preliminaries.CohomologyOfSheaves.DerivedPullback.CompositionOnComplexes
public import Preliminaries.SheavesOnSpaces.RingedSpace.Thickening
public import Preliminaries.CohomologyOfSheaves.DerivedPullback.PullbackTensorAlongAComposite
public import Preliminaries.CohomologyOfSheaves.DerivedPullback.Triangulated
public import Preliminaries.MoreOnAlgebra.TensorComplex.SingleBifunctorTensorDegrees
public import Preliminaries.MoreOnAlgebra.TotalComplexTransport
public import Preliminaries.ModulesOnSites.TensorUnit
public import Preliminaries.CohomologyOfSheaves.DerivedPushforward.BaseChangeMap
public import Preliminaries.Categories.Shift.DetectingCommShift

/-!
# The structure-sheaf comparison in a shifted degree is pseudofunctorial

Let `f : (X, 𝒪_X) ⟶ (Y, 𝒪_Y)` and `g : (Y, 𝒪_Y) ⟶ (W, 𝒪_W)` be morphisms of ringed spaces.
`DCAG.RingedSpace.derivedPullbackShiftedUnitIso h p` is the identification
`ν_h : Lh^*(𝒪[-p]) ≅ 𝒪[-p]`, the comparison `Lh^*(𝒪[0]) ≅ 𝒪[0]` of [Stacks, Tag 01CD]
conjugated by the commutation of `Lh^*` with the shift of [Stacks, Tag 06YJ]. This file proves
that the family `ν` is compatible with the composition isomorphism
`DCAG.DerivedPullback.Composition.derivedPullbackCompIsoCanonical` of [Stacks, Tag 0D5S],

`c_{f,g} ≫ ν_{f ≫ g} = Lf^*(ν_g) ≫ ν_f`,

and then that the four such comparisons attached to a commutative square of ringed spaces agree
across it. That last statement was the hypothesis `hcompat` of [Stacks, Tag 0G79], the last
thing that tag was waiting on; `shiftedUnitIso_square_left` is it in the spelling the tag
consumes, so [Stacks, Tag 0G79] is now unconditional.

## Main results

* `DCAG.UnitPullbackComposition.commShift_derivedPullbackCompComparisonCanonical`:
  **the comparison of [Stacks, Tag 0D5S] commutes with the shift.** Nothing in the development
  had a `CategoryTheory.NatTrans.CommShift` for it before.

## Implementation notes

*Why the comparison's commutation with the shift needs the K-flat complexes.* The comparison of
Tag 0D5S is `CategoryTheory.Functor.leftDerivedLift` of
`DCAG.DerivedPullback.Composition.derivedPullbackCompCounit`, and the equation characterising
it has `derivedPullbackComparison (f ≫ g)` on the right, which is not monic. So the equation
determines the comparison only where that map is invertible — which is at the K-flat complexes,
by [Stacks, Tag 06YJ]. `commShift_of_isIso_comp` is the detection principle in that shape: the
condition is tested on a class of objects where the comparison is invertible, and the class is
asked to reach every object of the derived category only after localization. The K-flat objects
enter only as an index set for `CategoryTheory.NatTrans.ext_of_essSurj`, so no shift on them is
needed.

*Associators are not optional.* `derivedPullbackCompCounit` is a three-fold composite of
whiskerings written without associators; the two bracketings are definitionally equal functors
but `CategoryTheory.Functor.CommShift.comp` gives them *different* commutations with the shift,
so an instance for one is not an instance for the other.
`derivedPullbackCompCounitComposite` is the same transformation with the three associators
inserted, and its commutation with the shift is then found by synthesis.

*Why so many one-line lemmas with every object a variable.* The terms here are large enough
that the **kernel's** budget — per declaration, and not raisable without `set_option` — is
spent by about two identifications of this size. In this file, the identification
`(e₁ ≪≫ e₂).hom.app A = e₁.hom.app A ≫ e₂.hom.app A`
at `e₁ = derivedPullbackCompIsoCanonical i' f` exceeds the kernel's budget *on its own*, for
every proof of it tried — `rfl`, `simp`, a `rw` chain, and an application of an abstract lemma
alike — while the same identification performed first at the level of natural transformations,
where no object occurs (`derivedPullbackCompIsoLeft_hom`), and then evaluated at an object with
`CategoryTheory.NatTrans.comp_app`, is cheap. (It is the `Iso.trans` projection that is dear,
not the evaluation: with the composite already written as `e₁.hom ≫ e₂.hom`, the same
identification at `shiftedUnitObject X p` checks by `rfl`.) Every step below is accordingly an
application of a lemma in which each category, functor, object and morphism is a variable, never
a `rw` on a goal of the full size, and no declaration consumes more than two concrete facts.

*A conversion that is affordable only in one shape.* The last step is the fold between the two
spellings of the composition isomorphism down the left: `shiftedUnitIso_square` writes it as
`derivedPullbackCompIsoCanonical i' f ≪≫ eqToIso (congrArg (derivedPullback ·) sq.symm)`, while
[Stacks, Tag 0G79] writes it as
`DCAG.Cohomology.DerivedBaseChange.derivedPullbackCompIsoLeft gr i' i f sq`. The two are
definitionally equal (`derivedPullbackCompIsoLeft_eq`, by `rfl`), so the step is a conversion
and no mathematics — but it is *not* obtainable by substituting `shiftedUnitObject X p` into a
lemma whose object is a variable. Concretely:

* `derivedPullbackCompIsoLeft_hom_app f i i' gr sq (shiftedUnitObject X p)`, alone in its own
  declaration with the resulting statement written out, is **over the kernel's budget** —
  although the statement it proves checks with `rfl` on either side on its own, and the lemma it
  instantiates checks at a variable object. Substituting `square_of_facts` at the same object
  fails the same way, with the two composition laws supplied, with one of them, and with
  neither.
* `derivedPullbackCompIsoLeft_hom_app_shiftedUnit`, **the very same statement**, proved instead
  by `CategoryTheory.NatTrans.congr_app` of the *transformation-level*
  `derivedPullbackCompIsoLeft_hom` at that object, **is cheap** — under a second, where the
  substitution exhausts the budget.

The two differ in what the kernel is left to reconcile. `congr_app` of a transformation-level
equation leaves it comparing a composite of transformations evaluated at an object with the
composite of their evaluations: a projection and a beta step. Substituting into the
object-variable lemma leaves it reconciling a *substituted* statement with the freshly
elaborated one written here, and those agree only after the terms underneath are unfolded. So
the rule this file follows for the *argument* — state it where every object is a variable —
inverts for the *conversion*: state the conversion where no object occurs at all, and read it
at the object once.

## References

* [Stacks Project, Tag 0G79](https://stacks.math.columbia.edu/tag/0G79)
* [Stacks Project, Tag 0D5S](https://stacks.math.columbia.edu/tag/0D5S)
* [Stacks Project, Tag 06YJ](https://stacks.math.columbia.edu/tag/06YJ)
* [Stacks Project, Tag 01CD](https://stacks.math.columbia.edu/tag/01CD)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory TopologicalSpace
open RingedSpaceModuleAdjunction
open DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces
open DCAG.DerivedPullback.Composition (derivedPullbackCompIsoCanonical
  derivedPullbackCompComparisonCanonical pullbackOnHomotopyCompIso)
open DCAG.RingedSpace (derivedPullbackSingleUnitIso)

universe u

namespace DCAG.UnitPullbackComposition

attribute [local instance] HasDerivedCategory.standard

/-! ### Detecting the shift compatibility behind a comparison invertible on a resolving class -/

section Detect

universe v₁ u₁ v₂ u₂ v₃ u₃ v₄ u₄

variable {V : Type u₁} [Category.{v₁} V] {C : Type u₂} [Category.{v₂} C] {H : Type u₃}
  [Category.{v₃} H] {E : Type u₄} [Category.{v₄} E] {M : Type*} [AddMonoid M]
  [HasShift C M] [HasShift H M] [HasShift E M]

/-- **Commutation with the shift passes from a comparison to a transformation it determines.**
Let `η : F ⟶ G` be a transformation of functors on `H`, let `r : C ⥤ H` commute with the shift,
and suppose `η` is characterised by `η_{r(K)} ≫ β_K = γ_K` for two transformations `β` and `γ`
out of `r ⋙ G` and `r ⋙ F` which commute with the shift.  If `β` is invertible at every object
in the image of some `p : V ⥤ C` whose composite with `r` is essentially surjective, then `η`
commutes with the shift.

`CategoryTheory.NatTrans.commShift_of_whiskerLeft` is not enough here, because `β` need not be
monic: what the characterising equation determines is `η` only where `β` *is* invertible.

The equation for `η` at `r(p(Z))` is obtained by cancelling the invertible `β_{p(Z)}⟦a⟧` on the
right and the invertible `F(r_a)` on the left, where `r_a` is the component of the commutation
of `r` with the shift; what is left is the equation for `γ` on one side and, by naturality of
`η` at `r_a` followed by the equation for `β`, the equation for `γ` again on the other. -/
theorem commShift_of_isIso_comp (p : V ⥤ C) (r : C ⥤ H) [r.CommShift M] [(p ⋙ r).EssSurj]
    {F G : H ⥤ E} [F.CommShift M] [G.CommShift M] (η : F ⟶ G) {P : C ⥤ E} [P.CommShift M]
    (β : r ⋙ G ⟶ P) (γ : r ⋙ F ⟶ P)
    (hβc : NatTrans.CommShift β M) (hγc : NatTrans.CommShift γ M)
    (hc : ∀ K : C, η.app (r.obj K) ≫ β.app K = γ.app K)
    (hβ : ∀ Z : V, IsIso (β.app (p.obj Z))) :
    NatTrans.CommShift η M := by
  have := hβc
  have := hγc
  apply NatTrans.CommShift.of_core
  intro a
  constructor
  refine NatTrans.ext_of_essSurj (p ⋙ r) fun Z ↦ ?_
  have hβZ : IsIso (β.app (p.obj Z)) := hβ Z
  have hγ := NatTrans.shift_app_comm γ a (p.obj Z)
  have hβ' := NatTrans.shift_app_comm β a (p.obj Z)
  have hn := η.naturality ((r.commShiftIso a).hom.app (p.obj Z))
  rw [Functor.commShiftIso_comp_hom_app] at hγ hβ'
  simp only [Category.assoc] at hγ hβ'
  dsimp at hn ⊢
  rw [← cancel_mono ((shiftFunctor E a).map (β.app (p.obj Z))), Category.assoc, Category.assoc,
    ← Functor.map_comp, hc (p.obj Z),
    ← cancel_epi (F.map ((r.commShiftIso a).hom.app (p.obj Z))), hγ,
    ← Category.assoc (F.map ((r.commShiftIso a).hom.app (p.obj Z))), hn, Category.assoc, hβ',
    ← Category.assoc, hc ((shiftFunctor C a).obj (p.obj Z))]

end Detect

/-! ### The comparison of Tag 0D5S commutes with the shift -/

open DCAG.Cohomology.KFlatDerivedPullback (IsKFlat hasResolutions_isKFlat
  isIso_derivedPullbackComparison_app_of_isKFlat)

section CommShift

variable {X Y W : RingedSpace.{u, u}} (f : X ⟶ Y) (g : Y ⟶ W)

/-- **The K-flat complexes, localized, reach every object of `D(𝒪_W)`.**  Every object of the
derived category is isomorphic to the image of a complex, by essential surjectivity of `Qh`,
and that complex receives a quasi-isomorphism from a K-flat one, which `Qh` inverts. -/
theorem essSurj_kFlat_comp_Qh (W : RingedSpace.{u, u}) :
    ((IsKFlat W).ι ⋙ DerivedCategory.Qh).EssSurj where
  mem_essImage Z := by
    obtain ⟨N, ⟨e⟩⟩ := Functor.EssSurj.mem_essImage (F := DerivedCategory.Qh) Z
    obtain ⟨K, hK, s, hs⟩ := hasResolutions_isKFlat W N
    have : IsIso (DerivedCategory.Qh.map s) :=
      Localization.inverts DerivedCategory.Qh
        (HomotopyCategory.quasiIso (SheafOfModules.{u} (structureSheafRing W))
          (ComplexShape.up ℤ)) s hs
    exact ⟨⟨K, hK⟩, ⟨asIso (DerivedCategory.Qh.map s) ≪≫ e⟩⟩

/-- The comparison `Qh ⋙ (Lg^* ⋙ Lf^*) ⟶ K((f ≫ g)^*)` of
`DCAG.DerivedPullback.Composition.derivedPullbackCompCounit`, written as a composite of
whiskerings and associators.

The associators are what `derivedPullbackCompCounit` leaves implicit: the two bracketings of a
triple composite are definitionally equal functors but carry *different* commutations with the
shift, so an instance for one is not an instance for the other, and
`CategoryTheory.NatTrans.CommShift.associator` is the transformation that identifies them. -/
abbrev derivedPullbackCompCounitComposite :
    DerivedCategory.Qh ⋙ (derivedPullback g ⋙ derivedPullback f) ⟶
      pullbackOnHomotopy (f ≫ g) :=
  (Functor.associator DerivedCategory.Qh (derivedPullback g) (derivedPullback f)).inv ≫
    Functor.whiskerRight (derivedPullbackComparison g) (derivedPullback f) ≫
    (Functor.associator ((modulePullback g).mapHomotopyCategory (ComplexShape.up ℤ))
      DerivedCategory.Qh (derivedPullback f)).hom ≫
    Functor.whiskerLeft ((modulePullback g).mapHomotopyCategory (ComplexShape.up ℤ))
      (derivedPullbackComparison f) ≫
    (Functor.associator ((modulePullback g).mapHomotopyCategory (ComplexShape.up ℤ))
      ((modulePullback f).mapHomotopyCategory (ComplexShape.up ℤ)) DerivedCategory.Qh).inv ≫
    Functor.whiskerRight (pullbackOnHomotopyCompIso f g).hom DerivedCategory.Qh

/-- **The characterising equation of the comparison of Tag 0D5S**, with its right-hand side read
as the composite transformation above.  This is
`DerivedPushforwardComposition.derivedPullbackCompIsoCanonical_hom_app_comp_comparison`; the
associators contribute identities at every object. -/
theorem comparison_comp_eq_compCounitComposite
    (K : HomotopyCategory (SheafOfModules.{u} (structureSheafRing W)) (ComplexShape.up ℤ)) :
    (derivedPullbackCompComparisonCanonical f g).app (DerivedCategory.Qh.obj K) ≫
        (derivedPullbackComparison (f ≫ g)).app K =
      (derivedPullbackCompCounitComposite f g).app K :=
  (open DCAG.Cohomology.DerivedPushforwardComposition in
    derivedPullbackCompIsoCanonical_hom_app_comp_comparison f g K).trans (by simp)

/-- **The comparison `Lg^* ⋙ Lf^* ⟶ L(f ≫ g)^*` of [Stacks, Tag 0D5S] commutes with the
shift.**

It is characterised by `comparison_comp_eq_compCounitComposite`, whose two other terms commute
with the shift; the comparison for `L(f ≫ g)^*` appearing there need not be monic, but it *is*
invertible at every K-flat complex, and the K-flat complexes reach every object of `D(𝒪_W)`
after localization.  That is the input of `commShift_of_isIso_comp`. -/
instance commShift_derivedPullbackCompComparisonCanonical :
    NatTrans.CommShift (derivedPullbackCompComparisonCanonical f g) ℤ := by
  have := essSurj_kFlat_comp_Qh W
  exact commShift_of_isIso_comp (IsKFlat W).ι DerivedCategory.Qh
    (derivedPullbackCompComparisonCanonical f g) (derivedPullbackComparison (f ≫ g))
    (derivedPullbackCompCounitComposite f g) inferInstance inferInstance
    (comparison_comp_eq_compCounitComposite f g)
    fun Z => isIso_derivedPullbackComparison_app_of_isKFlat (f ≫ g) Z.obj Z.property

/-- The composition isomorphism of [Stacks, Tag 0D5S] commutes with the shift. -/
instance commShift_derivedPullbackCompIsoCanonical_hom :
    NatTrans.CommShift (derivedPullbackCompIsoCanonical f g).hom ℤ :=
  commShift_derivedPullbackCompComparisonCanonical f g

end CommShift

/-! ### Pure category theory, with every object a variable

The lemmas of this section mention no ringed space.  They are stated with every category,
functor, object and morphism a variable so that a consumer pays one conversion check per
argument; see the implementation notes for why that matters here. -/

end DCAG.UnitPullbackComposition

end
