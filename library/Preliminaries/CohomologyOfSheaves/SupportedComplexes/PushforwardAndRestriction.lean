/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Topology/Sheaves/Cohomology/SupportedComplexes/PushforwardAndRestriction.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence
public import Mathlib.Algebra.Homology.DerivedCategory.ShortExact
public import Preliminaries.CohomologyOfSheaves.ExtensionByZero.DerivedAdjunction
public import Preliminaries.CohomologyOfSheaves.MayerVietoris.RestrictionCoverShortExact
public import Preliminaries.DerivedCategories.DerivedCategory.KInjective.AdjointAndProducts
public import Preliminaries.DerivedCategories.DerivedCategory.KInjective.InverseLimit
public import Preliminaries.DerivedCategories.DerivedCategory.KInjective.Locality
public import Preliminaries.Injectives.KInjective.FunctorialResolution
-- Not a `public import`: this module needs `exactFunctorHomologyIso` and
-- `exactFunctorDerivedHomologyIso` only inside private proofs, and re-exporting
-- `ClosedSubsetPushforward` would make `AlgebraicGeometry.CohomologySupportedOn` visible
-- alongside this module's own `CohomologySupportedOn` in every importer.
import Mathlib.Algebra.Homology.DerivedCategory.ExactFunctor
import Mathlib.Algebra.Homology.ShortComplex.ExactFunctor
import Preliminaries.CohomologyOfSheaves.DerivedPushforward.Composition
import Preliminaries.CohomologyOfSheaves.Perfect.SupportedCohomology
import Preliminaries.CohomologyOfSheaves.SupportedComplexes.ExactFunctorDerivedHomology
import Preliminaries.SheavesOfModules.ClosedImmersion.DerivedPushforwardComparison
import Preliminaries.SheavesOfModules.Sheaves.ClosedImmersion.SupportedSectionsOnClosed
import Preliminaries.SheavesOnSpaces.ClosedImmersion.AbelianPushforwardExact
public import Preliminaries.SheavesOnSpaces.OpenImmersion.ModuleExtensionByZero
import Preliminaries.SheavesOnSpaces.Topologies.InverseImageRingedSpace

/-!
# Pushforward and restriction for complexes with closed support

Let `U` be an open subspace of a ringed space and let `T` be a closed subset contained in
`U`. An object of the derived category whose cohomology sheaves are supported on `T` is
canonically isomorphic to the derived pushforward of its restriction to `U`. Likewise,
extension by zero and derived pushforward agree on objects over `U` whose cohomology is
supported on `T`.

## Main definitions

* `CohomologySupportedOn` says that every cohomology sheaf of a derived object has vanishing
  stalks away from a specified subset.
* `derivedOpenPushforward` is the derived pushforward `Rj_*` along the open subspace, the total
  right derived functor of `j_*`, with comparison map `derivedOpenPushforwardUnit`.

## Main results

* `isIso_derivedPushforwardRestriction_unit_of_supported` and
  `isIso_extensionByZeroToDerivedPushforward_app_of_supported` are the same two assertions for
  an arbitrary right derived functor of `j_*`.
* `isZero_Q_restrictPush_of_supported` is the vanishing of `j_*(K|_A)` on an open `A` disjoint
  from the support, at a K-injective representative of `K`.

## Implementation notes

Additivity and exactness of `j^*`, `j_!` and `j_*` are **not** hypotheses of anything below.
They are unconditional global instances, proved once in
`library/Preliminaries/SheavesOnSpaces/OpenImmersion/ModuleExtensionByZeroExact.lean` —
`ExtensionByZeroModules.jStar_additive`, `jStar_preservesFiniteLimits`,
`jStar_preservesFiniteColimits`, `jShriek_additive`, `jShriek_preservesFiniteLimits`,
`jShriek_preservesColimitsOfSize` and `jPush_additive` — and are synthesized at each use here.
`j_*` is additive and left exact only, and nothing below asks more of it than additivity.

The two derived categories are **instance arguments**: every statement below takes
`[HasDerivedCategory (SheafOfModules O)]` and, where the open subspace appears,
`[HasDerivedCategory (SheafOfModules (resRing U O))]`, rather than fixing a model with a
file-level `attribute [local instance] HasDerivedCategory.standard`. Nothing in the argument
needs the standard model, and no input to it mentions one. Keeping
the model free is what makes these results usable at the locally small model of
`library/Preliminaries/MoreOnAlgebra/DerivedCategory/LocallySmall.lean`, which is the only model at
which the
compact-generation statements of [Stacks, Tag 09IS] and [Stacks, Tag 0A9A] have content; a
statement proved for the standard model says nothing about that one. The derived category of the
complement `X \ T` is a different matter — it occurs only inside the proof of part (2), as the
second half of a cover on which an isomorphism is detected, so there the standard model is
chosen locally and no binder is spent on it.

A ringed space is presented by a topological space and a sheaf of possibly noncommutative
rings; this harmlessly generalizes the source. Support is stated stalkwise, in the module-sheaf
category used by the derived functors. The two main results state parts (1) and (2),
respectively. Their natural transformations are constructed using the fully faithful
precomposition functor associated to localization. For part (1), the transformation on
the homotopy category is the unit of `j^* ⊣ j_*` followed by the right-derived comparison;
for part (2), it is the canonical `j_! ⟶ j_*` transformation of the underived adjoint
triple followed by that comparison. Thus neither map depends on an independently chosen
derived adjunction, and both are natural in the derived object.

The route to part (1) is the one the Stacks text takes, by way of the cover `X = U ∪ (X \ T)`.
Concretely the input is the *sheaf-level* Mayer--Vietoris short exact sequence of Tag 08BV,
`DCAG.Cohomology.RestrictionCover.restrictionCoverShortExact`, applied to a K-injective
resolution with injective terms; it is turned into a distinguished triangle by
`DerivedCategory.triangleOfSES`. The functorial unbounded Mayer--Vietoris triangle in the
derived category is *not* used: the triangle is needed only at a K-injective representative,
where the short exact sequence of complexes already provides it, and the two terms that must
vanish do so because an acyclic K-injective complex is null-homotopic and additive functors
preserve null-homotopy. See `isZero_Q_restrictPush_of_supported`.

## References

* [The Stacks Project, Tag 08DF](https://stacks.math.columbia.edu/tag/08DF)
* [The Stacks Project, Tag 08BV](https://stacks.math.columbia.edu/tag/08BV)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Functor TopologicalSpace
open CategoryTheory.Pretriangulated
open AlgebraicGeometry
open ZeroObject
open ExtensionByZeroModules
open DCAG.Cohomology.RestrictionCover

universe u

namespace DCAG.Cohomology.PushforwardRestriction

open DCAG.Cohomology.SupportedComplexes (exactFunctorHomologyIso exactFunctorDerivedHomologyIso)

/-- An acyclic K-injective complex is already zero in the homotopy category. -/
lemma isZero_homotopyCategory_of_acyclic_isKInjective
    {A : Type*} [Category* A] [Abelian A]
    (I : CochainComplex A ℤ) [I.IsKInjective] (hI : I.Acyclic) :
    IsZero ((HomotopyCategory.quotient A (ComplexShape.up ℤ)).obj I) := by
  have hid : (𝟙 ((HomotopyCategory.quotient A (ComplexShape.up ℤ)).obj I)) = 0 := by
    calc
      _ = (HomotopyCategory.quotient A (ComplexShape.up ℤ)).map (𝟙 I) :=
        (CategoryTheory.Functor.map_id (HomotopyCategory.quotient A (ComplexShape.up ℤ)) I).symm
      _ = 0 := (HomotopyCategory.quotient_map_eq_zero_iff (𝟙 I)).2
        (CochainComplex.IsKInjective.nonempty_homotopy_zero (𝟙 I) hI)
  exact (IsZero.iff_id_eq_zero _).2 hid

/-- Every cohomology sheaf of `E` has support contained in `T`, expressed equivalently by
vanishing of all stalks at points outside `T`. -/
noncomputable abbrev CohomologySupportedOn {X : TopCat.{u}}
    (O : Sheaf (Opens.grothendieckTopology X) RingCat.{u})
    [HasDerivedCategory (SheafOfModules.{u} O)] (T : Set X)
    (E : DerivedCategory (SheafOfModules.{u} O)) : Prop :=
  ∀ (i : ℤ) (x : X), x ∉ T →
    IsZero (TopCat.Presheaf.stalk (X := X)
      (((DerivedCategory.homologyFunctor (SheafOfModules.{u} O) i).obj E).val.presheaf) x)

/-- Cohomological support is invariant under isomorphism in the derived category. -/
lemma cohomologySupportedOn_of_iso
    {X : TopCat.{u}} (O : Sheaf (Opens.grothendieckTopology X) RingCat.{u})
    [HasDerivedCategory (SheafOfModules.{u} O)]
    (T : Set X) {E F : DerivedCategory (SheafOfModules.{u} O)}
    (e : E ≅ F) (hE : CohomologySupportedOn O T E) :
    CohomologySupportedOn O T F := by
  intro i x hx
  exact (hE i x hx).of_iso
    (((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).mapIso
      ((toAb O).mapIso ((DerivedCategory.homologyFunctor _ i).mapIso e))).symm)

/-- A module sheaf is zero when all its underlying additive stalks are zero. -/
lemma isZero_sheafOfModules_of_stalk_isZero
    {X : TopCat.{u}} (O : Sheaf (Opens.grothendieckTopology X) RingCat.{u})
    (M : SheafOfModules.{u} O)
    (hM : ∀ x : X, IsZero (TopCat.Presheaf.stalk (X := X) M.val.presheaf x)) :
    IsZero M := by
  let f : M ⟶ (0 : SheafOfModules.{u} O) := 0
  have hf : IsIso f := isIso_of_stalk_isIso O f fun x => by
    let : HasZeroMorphisms (TopCat.Presheaf AddCommGrpCat.{u} X) :=
      inferInstanceAs (HasZeroMorphisms ((Opens X)ᵒᵖ ⥤ AddCommGrpCat.{u}))
    have hpres : (toAb O).PreservesZeroMorphisms := by
      change (SheafOfModules.forget O ⋙ PresheafOfModules.toPresheaf O.obj).PreservesZeroMorphisms
      infer_instance
    let := hpres
    apply (hM x).isIso
    exact Functor.map_isZero _ (Functor.map_isZero (toAb O) (isZero_zero _))
  exact (isZero_zero _).of_iso (asIso f)

/-- Restriction to an open is zero when all stalks on that open vanish. -/
lemma isZero_jStar_obj_of_stalk_isZero
    {X : TopCat.{u}} (O : Sheaf (Opens.grothendieckTopology X) RingCat.{u})
    (V : Opens X) (M : SheafOfModules.{u} O)
    (hM : ∀ x : X, x ∈ V →
      IsZero (TopCat.Presheaf.stalk (X := X) M.val.presheaf x)) :
    IsZero ((jStar V O).obj M) := by
  apply isZero_sheafOfModules_of_stalk_isZero (resRing V O)
  intro x
  exact (hM x.1 x.2).of_iso
    (TopCat.Presheaf.stalkRestrictIso V M.val.presheaf x)

-- NO `exactFunctorHomologyIso` / `exactFunctorDerivedHomologyIso` HERE. The two private
-- definitions that stood here were byte-identical to
-- `DCAG.Cohomology.SupportedComplexes.exactFunctorHomologyIso` and
-- `...exactFunctorDerivedHomologyIso`
-- (`StacksFrontier/Topology/Sheaves/Cohomology/SupportedComplexes/ClosedSubsetPushforward.lean`
-- :115, :130), which this module now imports and whose names the uses below resolve to.

/-- An object of a derived category is zero if all of its cohomology objects are zero. -/
lemma isZero_derived_of_homology_isZero
    {C : Type*} [Category* C] [Abelian C] [HasDerivedCategory C]
    (E : DerivedCategory C)
    (hE : ∀ n : ℤ, IsZero ((DerivedCategory.homologyFunctor C n).obj E)) :
    IsZero E := by
  have hzero : IsIso (0 : E ⟶ E) := by
    rw [DerivedCategory.isIso_iff]
    intro n
    exact (hE n).isIso (hE n) _
  exact (IsZero.iff_id_eq_zero E).2 (isIsoZeroSelfEquiv E hzero)

/-- A complex supported on a closed set vanishes on its open complement. -/
lemma isZero_derived_restrict_compl_of_supported
    {X : TopCat.{u}} (O : Sheaf (Opens.grothendieckTopology X) RingCat.{u})
    (T : Set X) (hT : IsClosed T)
    [HasDerivedCategory (SheafOfModules.{u} O)]
    [HasDerivedCategory (SheafOfModules.{u} (resRing ⟨Tᶜ, hT.isOpen_compl⟩ O))]
    (E : DerivedCategory (SheafOfModules.{u} O))
    (hE : CohomologySupportedOn O T E) :
    IsZero ((jStar ⟨Tᶜ, hT.isOpen_compl⟩ O).mapDerivedCategory.obj E) := by
  let V : Opens X := ⟨Tᶜ, hT.isOpen_compl⟩
  apply isZero_derived_of_homology_isZero
  intro i
  have hzero : IsZero ((jStar V O).obj
      ((DerivedCategory.homologyFunctor (SheafOfModules.{u} O) i).obj E)) := by
    apply isZero_jStar_obj_of_stalk_isZero O V
    intro x hx
    exact hE i x hx
  exact hzero.of_iso ((exactFunctorDerivedHomologyIso (jStar V O) i).app E)

/-! ### The vanishing terms of the Mayer--Vietoris sequence

On an open `A` disjoint from the support, the restriction of a K-injective representative is
null-homotopic, and `jPush A O` is additive, so `restrictPush O A` applied to that
representative is null-homotopic too, hence zero in the derived category. This is the step
that replaces any appeal to a derived base-change formula. -/

end DCAG.Cohomology.PushforwardRestriction

end
