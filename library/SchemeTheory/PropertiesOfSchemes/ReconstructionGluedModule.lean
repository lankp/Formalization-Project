/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/QuasiCoherent/ReconstructionGluedModule.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import SchemeTheory.PropertiesOfSchemes.PullbackInvertible.Basic
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.TensorPowerCoherence
public import Preliminaries.SheavesOnSpaces.SchemeModuleGlue.Chart

/-!
# Gluing a module from modules on an open cover, and invertibility of the glued module

Let `Y` be a scheme, let `V i` be an open cover of `Y` and let `L i` be a sheaf of
`𝒪_{V i}`-modules for each `i`.  This file assembles the `L i` into a single sheaf of
`𝒪_Y`-modules restricting to each `L i`, and shows that it is invertible when every `L i` is,
under the transition hypotheses that are exactly necessary for that to hold.

The transition hypotheses are the data fields of
`DCAG.AlgebraicGeometry.SchemeModuleGlue.ChartGlueData`: for each pair `i j` and each open
`W` of `Y` inside both `V i` and `V j`, an `𝒪_Y(W)`-linear isomorphism between the sections of
`L i` and of `L j` above `W`, compatible with shrinking `W` and satisfying the cocycle condition
`φ_{jk} ∘ φ_{ij} = φ_{ik}`.  Nothing weaker suffices: the glued module is the sheaf of families
of sections that agree under the `φ_{ij}`, and without the compatibility with restriction such
families are not closed under restriction, while without the cocycle condition the comparison
over a triple overlap is not well defined.

Invertibility of the glued module is then
`DCAG.Modules.isInvertible_of_isInvertible_restrict_isOpenCover` of
`StacksFrontier/AlgebraicGeometry/InvertibleLocal/Basic.lean` — invertibility of a module on a
scheme is local on the base — applied to the chart isomorphisms.

All three transition hypotheses are shown to be *implied* by the conclusion:
`AlgebraicGeometry.transOfRestrictIso`, `AlgebraicGeometry.transOfRestrictIso_resLE` and
`AlgebraicGeometry.transOfRestrictIso_trans` build them, in exactly the form the gluing asks
for, out of a single module restricting to the `L i`.  So nothing stronger than the conclusion
is assumed and no gap is hidden inside a hypothesis.

## Relation to [Stacks, Tag 0GPJ]

The conclusion of [Stacks, Tag 0GPJ] is a *single* isomorphism of schemes together with a
*single* invertible module; what
`AlgebraicGeometry.exists_isOpenCover_schemeIso_invertibleSheaf_of_isAffineOpenCover` proves is
the per-chart form, opens `V i` covering `Y` and for each `i` an isomorphism `f i : V i ≅ U i`
and an invertible module `L i` on `V i`.  The Stacks source dismisses the passage from one to
the other with "We omit the details".

`StacksFrontier/AlgebraicGeometry/QuasiCoherent/ReconstructionGluedIso.lean` supplies the scheme
half of that passage as a reduction.  This file supplies the module half, also **as a
reduction**: the transition isomorphisms are isolated as hypotheses, and the converses above
show that nothing stronger than the conclusion has been assumed.

The transitions are *not* discharged for the reconstruction's own charts, and cannot be with
what this repository has.  The `L i` come out of
`AlgebraicGeometry.exists_eq_compl_supportSet_schemeIso_invertibleSheaf` by independent
existential choices, one per index, and are related only through the single global equivalence
`e : QCoh(𝒪_X) ≌ QCoh(𝒪_Y)`.  Producing a transition isomorphism over `V i ⊓ V j` needs a
rigidity theorem for the matched pair `(f i, L i)` — that the isomorphism of schemes and the
invertible module attached to a quasi-coherent equivalence are determined by the equivalence,
hence compatible with restriction to a smaller open — and this repository contains no such
statement in any form.

## Implementation notes

**Why the sections comparison is only a restriction map.**  The sections of
`(V.ι)_* (M|_V)` over `W` are, by `rfl`, the sections of `M` over `V.ι ''ᵁ (V.ι ⁻¹ᵁ W)`, with
the scalars transported along `V.ι.app W` and `(V.ι.appIso _).inv`.  For `W ≤ V` that open is
`W` again, so `pushforwardRestrictSectionsEquiv` is `M.val.map` along an equality of opens; its
linearity is `Scheme.Hom.app_appIso_inv`, which says the transported scalar is the restriction
of the original one, and `Scheme.Opens.ι_appIso`, which says that for the inclusion of an open
subscheme the comparison of sections is the identity.

**Everything in sight is a restriction map of `M`.**  That is why
`PresheafOfModules.map_map_eq_map_map` closes the compatibility with restriction: both sides are
a composite of two restriction maps of `M` between the same pair of opens, and morphisms between
opens are unique.  The same lemma is needed in the form of
`PresheafOfModules.map_map_eq_self` in
`library/Preliminaries/SheavesOnSpaces/SchemeModuleGlue/Chart.lean`, for the same reason.  It is
stated
for an abstract presheaf of modules on a space rather than for `M.val` because at `M.val` the
rewrite fails: `Scheme.ringCatSheaf` is `TopCat.Sheaf`, which instance search does not see
through, so the composite is not recognised as type-correct.

## References

* [Stacks Project, Proposition 56.6.6 (Tag 0GPJ)](https://stacks.math.columbia.edu/tag/0GPJ)
* [Stacks Project, Tag 00AM](https://stacks.math.columbia.edu/tag/00AM)
-/

@[expose] public noncomputable section

open CategoryTheory Opposite TopologicalSpace
open DCAG.AlgebraicGeometry.SchemeModuleGlue

universe u

namespace AlgebraicGeometry

/-! ### The sections comparison for a restriction -/

/-- Two restrictions of a function between two equal opens compose to the identity.  This is
the statement of `PresheafOfModules.map_map_eq_self` for the structure sheaf, which is what the
scalars of the sections comparison need. -/
theorem ringPresheaf_map_map_self {Y : Scheme.{u}} {A B : Y.Opens}
    (f : (op A : (Opens Y)ᵒᵖ) ⟶ op B) (g : (op B : (Opens Y)ᵒᵖ) ⟶ op A)
    (r : Y.presheaf.obj (op A)) : (Y.presheaf.map g) ((Y.presheaf.map f) r) = r := by
  rw [← CommRingCat.comp_apply, ← Functor.map_comp,
    show f ≫ g = 𝟙 _ from Subsingleton.elim _ _, CategoryTheory.Functor.map_id]
  rfl

end AlgebraicGeometry

end
