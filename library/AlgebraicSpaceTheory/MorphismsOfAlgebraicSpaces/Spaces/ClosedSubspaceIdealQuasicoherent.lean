/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/ClosedSubspaceIdealQuasicoherent.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.IdealSheafDataFromCartesian
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.ClosedSubspaceIdealCartesian
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.CartesianRelations
public import Preliminaries.Tags.StacksAttribute

/-!
# Stacks 03MB reduced to the surjectivity half of Descent 03DX(2) for sheaves of ideals

Let `X` be an algebraic space over a scheme `S` contained in a big fppf site `B`.  Stacks 03MB
asserts that `Z ↦ 𝓘_Z` is an inclusion-reversing bijection between the closed subspaces of `X`
and the **quasi-coherent** sheaves of ideals `𝓘 ⊆ 𝒪_X` on the small étale site of `X`.
`AlgebraicGeometry.Space.closedSubspaceIdealOrderIso` assembles that statement, together with
the kernel formula that pins the bijection down to the canonical rule, from two hypotheses:

* `hq`, that the defining ideal sheaf of a closed subspace is quasi-coherent;
* `hr`, that every quasi-coherent sheaf of ideals is a defining ideal sheaf.

**Both are discharged here, and what is left is a single implication.**  Each of `hq` and `hr`
was previously reached only through the two-way bridge

`∀ G, G.IsQuasicoherentOnSite ↔ IsCartesianOnAffineCharts G`

which this tree carries as the hypothesis `h03DX` of Descent, Proposition 03DX(2).  The
implication `←` of that bridge is now the unconditional
`AlgebraicGeometry.Space.isQuasicoherentOnSite_of_isCartesianOnAffineCharts`, and the chartwise
construction of the surjectivity half is the unconditional
`AlgebraicGeometry.Space.exists_idealSheafData_of_isCartesianOnAffineCharts`.  Combining them:

* `hq` becomes unconditional, because `𝓘_Z` is cartesian on affine charts unconditionally
  (`AlgebraicGeometry.Space.definingIdealSheaf_isCartesianOnAffineCharts`) and `←` turns that
  into quasi-coherence;
* `hr` becomes unconditional **for a sheaf of ideals that is cartesian on affine charts**, by
  running the chartwise construction on an atlas supplied by `X` itself and feeding it to
  `AlgebraicGeometry.Space.exists_definingIdealSheaf_eq_of_isInvariantSubscheme`.

So the only input Stacks 03MB still needs *in this file* is the *forward* implication of Descent
03DX(2): that a quasi-coherent `𝒪_X`-module is cartesian on affine charts, and only for sheaves
of ideals at that.  **For a sheaf of ideals that implication splits, and one of its two halves is
proved here.**  Being cartesian over a morphism of affine charts is injectivity *and*
surjectivity of the base change comparison, and for a sheaf submodule of `𝒪_X` injectivity is
unconditional:
`𝒪_X` is itself cartesian over every chart morphism
(`AlgebraicGeometry.Space.bijective_sectionsBaseChange_unit`), the inclusion of a submodule is
injective on sections, and the restriction map between affine charts is flat
(`AlgebraicGeometry.Space.flat_chartRestrict_of_isAffine`), so tensoring the inclusion keeps it
injective.  That is `AlgebraicGeometry.Space.injective_sectionsBaseChange_submodule_unit`, and
with it `AlgebraicGeometry.Space.isCartesianOnAffineCharts_submodule_unit_of_surjective` reduces
the cartesian condition on a sheaf of ideals to the surjectivity condition alone.

What remains in this file is therefore **surjectivity**: that for a quasi-coherent sheaf of
ideals the sections over an affine étale chart generate, over the smaller chart's ring of
functions, the sections over every smaller affine étale chart.  It is carried here as the
explicit named hypothesis `hsurj` of
`AlgebraicGeometry.Space.closedSubspaceIdealOrderIso_of_surjective_sectionsBaseChange`.

**That hypothesis, and Stacks 03MB itself, are proved elsewhere in this tree; nothing below is
blocked for want of them.**

* Surjectivity for a quasi-coherent sheaf of ideals is
  `AlgebraicGeometry.Space.surjective_sectionsBaseChange_submodule_unit_of_isQuasicoherentOnSite`
  (`MorphismsOfAlgebraicSpaces/Spaces/ClosedSubspaceFromQuasicoherentIdeal.lean:251`), proved
  by faithfully flat descent for a pair of nested ideals of the smaller chart's ring along a
  refinement of the covering that quasi-coherence supplies.  That file then reaches Stacks 03MB:
  the bijection is `AlgebraicGeometry.Space.toDual_definingIdealSheaf_bijective'` (line 340) and
  the order isomorphism with its kernel formula is
  `AlgebraicGeometry.Space.closedSubspaceQuasicoherentIdealOrderIso` (line 358).
* The *whole* forward implication of the chart criterion (quasi-coherent ⟹ cartesian on affine
  charts), for an arbitrary `𝒪_X`-module, is
  `AlgebraicGeometry.Space.isCartesianOnAffineCharts_of_isQuasicoherentOnSite`
  (`DescentAndAlgebraicSpaces/Spaces/QuasicoherentCartesianOnAffineCharts.lean`), by the
  descent argument of Stacks 0H04 on the affine étale site.  It is
  restated in the `h03DX` spelling the two order isomorphisms below use, so that it can be
  supplied with no adapter, as
  `AlgebraicGeometry.Space.SmallEtale.isCartesianOnAffineCharts_of_isQuasicoherentOnSite`
  (`PropertiesOfAlgebraicSpaces/Spaces/QuasicoherentImpliesCartesian.lean:233`).

Why the remaining half is not obtained *in this file*.
`CategoryTheory.SheafOfModules.IsQuasicoherentOnSite` provides a global presentation only on the
members of *some* covering of each object of the site, never over the object itself, so passing
from it to a statement about the sections over an affine chart is a localization argument.  Even
granted a presentation over the chart,
`AlgebraicGeometry.Space.isCartesianOnAffineCharts_of_presentation` still asks for surjectivity
and exactness of the presentation *on sections* over every affine chart, which its own
documentation identifies as the content of Descent 03DX(2).  The injectivity half proved here is
exactly the part of the comparison that needs none of that, and it is the part a sheaf of ideals
gets for free from the inclusion into `𝒪_X`.  Neither of the two proofs that do supply the
missing half takes this route: the one for sheaves of ideals descends an equality of ideals along
a faithfully flat refinement, and the one for an arbitrary module runs Stacks 0H04 on the affine
étale site.

Two further reductions of Descent, Proposition 03DX(2) live in this tree; both are superseded by
those proofs.  Its fullness input, Descent, Lemma 0GN7, is available on the slice at an affine
chart as `AlgebraicGeometry.Space.SmallEtale.bijective_associatedModuleMap_slice`, subject to the
sheaf condition of Stacks 03DT, and unconditionally as
`AlgebraicGeometry.Space.SmallEtale.bijective_associatedModuleMap_slice_unconditional`
(`PropertiesOfAlgebraicSpaces/Spaces/SliceAssociatedModuleSheafCondition.lean:121`); fullness
is, however, a different clause of the equivalence from the *essential surjectivity* of `(-)ᵃ`,
which is the hypothesis `hEss` of
`AlgebraicGeometry.Space.SmallEtale.isCartesianOnAffineCharts_of_essSurj` and is the one
statement that reduction still leaves open.  Descent, Proposition 03DW is available in its
uniform form as `AlgebraicGeometry.Space.surjective_val_app_of_epi_of_kernel_isCartesian`,
subject to degree-one Čech vanishing; it produces surjectivity of a morphism on affine-chart
sections only for a morphism whose *kernel* is already cartesian on affine charts, and
`CategoryTheory.SheafOfModules.IsQuasicoherentOnSite` exhibits a sheaf of ideals as a quotient of
a coproduct of copies of `𝒪_X` only on the members of a covering, so no such morphism onto `I`
is in hand.

## Main definitions

* `AlgebraicGeometry.Space.closedSubspaceIdealOrderIso_of_h03DX` is the same conclusion from the
  whole forward implication of Descent 03DX(2), which is the spelling the tree's other carriers
  of `h03DX` use.

## Main results

* `AlgebraicGeometry.Space.injective_sectionsBaseChange_of_injective_app`: the base change
  comparison of a module mapping injectively into a module cartesian over a chart morphism with
  flat restriction map is injective.
* `AlgebraicGeometry.Space.injective_sectionsBaseChange_submodule_unit`: **the injectivity half
  of Descent 03DX(2) for a sheaf of ideals of `𝒪_X`, unconditionally.**
* `AlgebraicGeometry.Space.isCartesianOnAffineCharts_submodule_unit_of_surjective`: **for a
  sheaf of ideals, surjectivity of the base change comparison on affine charts already gives
  the cartesian condition.**
* `AlgebraicGeometry.Space.isQuasicoherentOnSite_definingIdealSheaf`: **the defining ideal sheaf
  of a closed subspace is quasi-coherent on the small étale site, unconditionally.**  This is
  the hypothesis `hq` of `AlgebraicGeometry.Space.closedSubspaceIdealOrderIso`.
* `AlgebraicGeometry.Space.exists_definingIdealSheaf_eq_of_isCartesianOnAffineCharts`: **a sheaf
  of ideals of `𝒪_X` which is cartesian on affine charts is the defining ideal sheaf of a closed
  subspace, unconditionally.**  Together with the surjectivity half of Descent 03DX(2) this is
  the hypothesis `hr` of `AlgebraicGeometry.Space.closedSubspaceIdealOrderIso`.

## Implementation notes

The quasi-coherence clause of Stacks 03MB — "the kernel of `i♯` is a quasi-coherent sheaf of
ideals" — is stated in the source for an arbitrary closed immersion `i : Z ⟶ X`, whereas
`AlgebraicGeometry.Space.isQuasicoherentOnSite_definingIdealSheaf` is stated for a closed
*subspace* of `X` and for the submodule of `𝒪_X` rather than for the kernel object; the
identification of the two is `AlgebraicGeometry.Space.definingIdealAt_eq_ker_fSharp`.  The two
order isomorphisms below both carry the surjectivity half of Descent 03DX(2) for sheaves of
ideals as a hypothesis, which is proved downstream — see the module documentation for where —
so neither is blocked.

The atlas used by
`AlgebraicGeometry.Space.exists_definingIdealSheaf_eq_of_isCartesianOnAffineCharts` is the one
`AlgebraicGeometry.IsAlgebraicSpace.exists_atlas` provides, and *which* atlas is irrelevant:
both the chartwise construction and its consumer are stated for an arbitrary surjective étale
chart, and the conclusion names no chart.

## References

* [Stacks Project, Tag 03MB](https://stacks.math.columbia.edu/tag/03MB)
* [Stacks Project, Tag 03DX](https://stacks.math.columbia.edu/tag/03DX)
* [Stacks Project, Tag 03DL](https://stacks.math.columbia.edu/tag/03DL)
* [Stacks Project, Tag 03DV](https://stacks.math.columbia.edu/tag/03DV)
* [Stacks Project, Tag 03DW](https://stacks.math.columbia.edu/tag/03DW)
* [Stacks Project, Tag 023T](https://stacks.math.columbia.edu/tag/023T)
* [Stacks Project, Tag 0GN7](https://stacks.math.columbia.edu/tag/0GN7)
* [Stacks Project, Tag 025Y](https://stacks.math.columbia.edu/tag/025Y)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite

universe u m

namespace AlgebraicGeometry.Space

/-! ### Injectivity of the base change comparison of a submodule -/

section Submodule

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}
    {F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} {hF : IsAlgebraicSpace B S hS F}

/-- **The base change comparison of a module with an injective map into a module cartesian over
`f` is injective**, as soon as the restriction map of regular functions along `f` is flat.

Only injectivity of `φ` on the sections over the *larger* chart `U` is used: flatness turns it
into injectivity of `𝒪_F(V) ⊗ φ_U`, and the naturality square
`AlgebraicGeometry.Space.app_sectionsBaseChange` factors the comparison of `G` through that map
and through the comparison of `G'`, which is bijective.  Nothing is assumed over `V`.

This is the companion of `AlgebraicGeometry.Space.bijective_sectionsBaseChange_kernel`: there a
two-sided exactness hypothesis buys bijectivity, here a one-sided injectivity hypothesis buys
injectivity, and the exactness that bijectivity needs is exactly what is not available for a
submodule of the structure sheaf. -/
theorem injective_sectionsBaseChange_of_injective_app
    {G G' : Modules.{u, m} B S hS F hF} (φ : G ⟶ G')
    {U V : SmallEtale B S hS F} (f : V ⟶ U)
    (hflat : RingHom.Flat (chartRestrict (hF := hF) f))
    (hφ : Function.Injective (φ.val.app (op U)))
    (hG' : Function.Bijective (sectionsBaseChange G' f)) :
    Function.Injective (sectionsBaseChange G f) := by
  let _ := chartAlgebra (hF := hF) f
  have _ : Module.Flat (chartRing B S hS F hF U) (chartRing B S hS F hF V) := hflat
  intro z w h
  have h1 : LinearMap.lTensor (chartRing B S hS F hF V) (φ.val.app (op U)).hom z =
      LinearMap.lTensor (chartRing B S hS F hF V) (φ.val.app (op U)).hom w :=
    hG'.1 (by rw [← app_sectionsBaseChange φ f z, ← app_sectionsBaseChange φ f w, h])
  exact Module.Flat.lTensor_preserves_injective_linearMap _ hφ h1

end Submodule

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- **The injectivity half of Descent 03DX(2) for a sheaf of ideals of `𝒪_X`, unconditionally.**
For every morphism of affine étale charts the base change comparison of a sheaf submodule of the
structure sheaf is injective, with no quasi-coherence hypothesis and no cohomological input.

A sheaf of ideals has more structure than a general `𝒪_X`-module — it comes with an injection
into `𝒪_X` — and that is all the argument uses:
`AlgebraicGeometry.Space.bijective_sectionsBaseChange_unit` says `𝒪_X` itself is cartesian over
every chart morphism, the inclusion of a submodule is injective on sections because it is
`Subtype.val`, and `AlgebraicGeometry.Space.flat_chartRestrict_of_isAffine` supplies the
flatness that `AlgebraicGeometry.Space.injective_sectionsBaseChange_of_injective_app` needs.

So for a sheaf of ideals the content of Descent 03DX(2) is confined to *surjectivity* of the
comparison; see
`AlgebraicGeometry.Space.isCartesianOnAffineCharts_submodule_unit_of_surjective`. -/
theorem injective_sectionsBaseChange_submodule_unit (X : AlgebraicSpaces B S hS)
    (I : (SheafOfModules.unit (structureRingSheaf B S hS X)).Submodule)
    {U V : SmallEtale B S hS X.1} (f : V ⟶ U)
    (hU : IsAffine ((SmallEtale.toOver B S hS X.1 ⋙ BigFppfOver.toScheme B S hS).obj U))
    (hV : IsAffine ((SmallEtale.toOver B S hS X.1 ⋙ BigFppfOver.toScheme B S hS).obj V)) :
    Function.Injective (sectionsBaseChange I.toSheafOfModules f) :=
  injective_sectionsBaseChange_of_injective_app I.ι f
    (flat_chartRestrict_of_isAffine f hU hV)
    (fun _ _ hab => Subtype.val_injective hab)
    (bijective_sectionsBaseChange_unit (hF := X.2) f)

/-- **For a sheaf of ideals of `𝒪_X`, surjectivity of the base change comparison on affine
charts already gives `AlgebraicGeometry.Space.IsCartesianOnAffineCharts`.**  The injectivity
half is the unconditional
`AlgebraicGeometry.Space.injective_sectionsBaseChange_submodule_unit`.

Equivalently: for sheaves of ideals the cartesian condition and the surjectivity condition are
the same condition.  That is what lets the residue of Stacks 03MB be stated as a surjectivity
statement, which is where the geometry of Descent 03DX(2) actually sits — surjectivity says that
the sections over the smaller chart are generated by the restrictions of the sections over the
larger one. -/
theorem isCartesianOnAffineCharts_submodule_unit_of_surjective (X : AlgebraicSpaces B S hS)
    (I : (SheafOfModules.unit (structureRingSheaf B S hS X)).Submodule)
    (hsurj : ∀ U V : SmallEtale B S hS X.1,
      IsAffine ((SmallEtale.toOver B S hS X.1 ⋙ BigFppfOver.toScheme B S hS).obj U) →
        IsAffine ((SmallEtale.toOver B S hS X.1 ⋙ BigFppfOver.toScheme B S hS).obj V) →
          ∀ f : V ⟶ U, Function.Surjective (sectionsBaseChange I.toSheafOfModules f)) :
    IsCartesianOnAffineCharts I.toSheafOfModules := fun U V hU hV f =>
  ⟨injective_sectionsBaseChange_submodule_unit B S hS X I f hU hV, hsurj U V hU hV f⟩

/-- **The defining ideal sheaf of a closed subspace of an algebraic space is quasi-coherent on
its small étale site**, unconditionally.

This is the hypothesis `hq` of `AlgebraicGeometry.Space.closedSubspaceIdealOrderIso`.  Only the
implication "cartesian on affine charts ⟹ quasi-coherent" of Descent 03DX(2) is used, and that
implication is the unconditional
`AlgebraicGeometry.Space.isQuasicoherentOnSite_of_isCartesianOnAffineCharts`; the cartesianity is
the unconditional `AlgebraicGeometry.Space.definingIdealSheaf_isCartesianOnAffineCharts`. -/
theorem isQuasicoherentOnSite_definingIdealSheaf (X : AlgebraicSpaces B S hS)
    (Z : ClosedSubspaces B S hS X.1) :
    (definingIdealSheaf B S hS X Z).toSheafOfModules.IsQuasicoherentOnSite :=
  isQuasicoherentOnSite_of_isCartesianOnAffineCharts _
    (definingIdealSheaf_isCartesianOnAffineCharts B S hS X Z)

/-- **The surjectivity half of Stacks 03MB for a sheaf of ideals which is cartesian on affine
charts**, unconditionally: such a sheaf of ideals of `𝒪_X` is the defining ideal sheaf of a
closed subspace of `X`.

This is the hypothesis `hr` of `AlgebraicGeometry.Space.closedSubspaceIdealOrderIso` with its
quasi-coherence antecedent replaced by cartesianity on affine charts, discharged.  An atlas of
`X` is extracted from `AlgebraicGeometry.IsAlgebraicSpace.exists_atlas`;
`AlgebraicGeometry.Space.exists_idealSheafData_of_isCartesianOnAffineCharts` turns the sheaf of
ideals into an invariant sheaf of ideals on the scheme underlying that chart, cutting out the
given sections over every affine chart above it; and
`AlgebraicGeometry.Space.exists_definingIdealSheaf_eq_of_isInvariantSubscheme` descends the
resulting closed subscheme to a closed subspace of `X`. -/
theorem exists_definingIdealSheaf_eq_of_isCartesianOnAffineCharts (X : AlgebraicSpaces B S hS)
    (I : (SheafOfModules.unit (structureRingSheaf B S hS X)).Submodule)
    (hI : IsCartesianOnAffineCharts I.toSheafOfModules) :
    ∃ Z : ClosedSubspaces B S hS X.1, definingIdealSheaf B S hS X Z = I := by
  obtain ⟨U, φ, hs, he⟩ := X.2.exists_atlas
  obtain ⟨J, hinv, hmatch⟩ :=
    exists_idealSheafData_of_isCartesianOnAffineCharts B S hS X hs he I hI
  exact exists_definingIdealSheaf_eq_of_isInvariantSubscheme B S hS X hs he J hinv I hmatch

end AlgebraicGeometry.Space

end
