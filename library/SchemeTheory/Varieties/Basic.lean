/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/LiftInvertible/Basic.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
public import Mathlib.AlgebraicGeometry.Properties
public import SchemeTheory.Varieties.PicSurjectiveFinite.Basic
public import Preliminaries.CohomologyOfSheaves.StrictlyPerfectRestriction.PullbackOnRingedSpaces
public import Preliminaries.Topology.Dimension.DimensionLEOne

/-!
# Lifting an invertible module across a closed immersion into a curve

Let `i : Z ⟶ X` be a closed immersion of schemes with `X` Noetherian of dimension at most one.
[Stacks, Tag 09NY](https://stacks.math.columbia.edu/tag/09NY) asserts that every invertible
`𝒪_Z`-module is the pullback of an invertible `𝒪_X`-module, equivalently that
`Pic(X) → Pic(Z)` is surjective. The Stacks proof runs the long exact cohomology sequence of
`0 → (1 + ℐ) ∩ 𝒪_X^* → 𝒪_X^* → i_*𝒪_Z^* → 0`, using `H²(X, −) = 0` for a Noetherian space of
dimension at most one (Tag 02UZ) and the comparison `H¹(X, i_*𝒪_Z^*) = H¹(Z, 𝒪_Z^*)` along a
closed immersion (Tag 02UV). Neither of those is available here, and neither is the kernel
sheaf, so the tag itself is **not** proved in this file.

Two families of special cases are. The first is the case in which the closed immersion is
already an isomorphism away from a sufficiently small closed set: there the module descends by
the finite-morphism descent of [Stacks, Tag 0C0T], which is available, and the dimension
hypothesis enters only through the purely topological fact that the complement of such an open
is a finite set of closed points. The second is the case in which `Z` is a discrete space, where
every invertible module is globally trivial and one may take `M = 𝒪_X`; under the hypotheses of
Tag 09NY this covers `dim X ≤ 0`, and `dim X ≤ 1` with `Z` containing no irreducible component
of `X` — that is, `Z` a finite set of (possibly fat) points on a curve.

What is **not** covered is the case the cohomological argument is really for: `Z` a proper
closed subscheme meeting every irreducible component of `X` in a proper closed subset, for
instance the reduction of a nowhere reduced `X`, which is what Tag 09NZ consumes.

## Main results

* `DCAG.LiftInvertible.exists_modulePullback_iso_of_isIso_restrict` and
  `…_of_isIso_restrict_of_dimension_le_one`: **the conclusion of Tag 09NY when `i` is an
  isomorphism over an open `V`** whose complement is discrete, respectively contains no
  irreducible component of `X`.
* `DCAG.SheafOfModules.exists_sections_eval_eq_of_pairwise_disjoint`: a family of sections
  indexed by a pairwise disjoint open cover glues, with no compatibility hypothesis — the
  overlaps are empty. The `Pairwise`-disjoint companion of
  `DCAG.SheafOfModules.exists_sections_eval_eq`.
* `DCAG.SheafOfModules.nonempty_iso_unit_of_discreteTopology`: an invertible module on a
  scheme whose underlying space is discrete is isomorphic to the structure sheaf.
* `DCAG.LiftInvertible.exists_modulePullback_iso_of_nonempty_iso_unit`,
  `…_of_discreteTopology`, `…_of_topologicalKrullDim_le_zero` and
  `…_of_not_irreducibleComponent_subset_range`: the conclusion of Tag 09NY for a trivial `L`,
  for discrete `Z`, and the two instances of that under Tag 09NY's own hypotheses.

## Implementation notes

The two pullback functors `AlgebraicGeometry.Scheme.Modules.pullback f` and
`RingedSpaceModuleAdjunction.modulePullback f.toLRSHom.toShHom` are equal by `rfl`: the ring
sheaf spellings `AlgebraicGeometry.Scheme.ringCatSheaf` and
`structureSheafRing _.toRingedSpace` have the same underlying presheaf and
the sheaf condition is a proposition, and `f.toRingCatSheafHom` is
`RingedSpaceModuleAdjunction.structureSheafHom f.toLRSHom.toShHom`. So no comparison
isomorphism is needed and the statements below are literally in the spelling of Tag 09NY.

Invertibility is read through both of Tag 01CS's two classes: the statements take
`AlgebraicGeometry.SheafOfModules.IsInvertible`, which is what Tag 09NY asks for, and the
trivialization API speaks `DCAG.SheafOfModules.IsInvertible`; the crossing is
`DCAG.SheafOfModules.isInvertible_iff_algebraicGeometry` and happens once, in
`exists_modulePullback_iso_of_discreteTopology`.

No `@[stacks 09NY]` attribute is attached to anything in this file: every statement here
carries a hypothesis that the tag does not have.

## References

* [Stacks Project, Tag 09NY](https://stacks.math.columbia.edu/tag/09NY)
* [Stacks Project, Tag 0C0T](https://stacks.math.columbia.edu/tag/0C0T)
* [Stacks Project, Tag 0B8M](https://stacks.math.columbia.edu/tag/0B8M)
* [Stacks Project, Tag 0055](https://stacks.math.columbia.edu/tag/0055)
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace Set
open RingedSpaceModuleAdjunction

universe u

namespace DCAG.SheafOfModules

variable {X : AlgebraicGeometry.RingedSpace.{u, u}}
  (L : _root_.SheafOfModules.{u} (structureSheafRing X))

/-- **Sections over a pairwise disjoint open cover glue, unconditionally.** Any family of
sections of `L`, one over each member of a pairwise disjoint open cover, is the restriction of a
global section: the compatibility hypothesis of the sheaf condition is vacuous because two
distinct members meet in the empty open, where a sheaf has at most one section.

This is the `Pairwise`-disjoint companion of `DCAG.SheafOfModules.exists_sections_eval_eq`,
which glues two sections over a two-open cover at the price of their agreeing on the overlap. -/
theorem exists_sections_eval_eq_of_pairwise_disjoint {ι : Type*} (U : ι → Opens X.carrier)
    (hcover : IsOpenCover U) (hdisj : Pairwise (Function.onFun Disjoint U))
    (a : ∀ i, L.val.obj (op (U i))) :
    ∃ s : L.val.sections, ∀ i, s.eval (op (U i)) = a i := by
  classical
  let F : TopCat.Sheaf AddCommGrpCat X.carrier :=
    ⟨L.val.presheaf, _root_.SheafOfModules.isSheaf L⟩
  have hc : TopCat.Presheaf.IsCompatible L.val.presheaf U a := by
    intro i j
    rcases eq_or_ne i j with rfl | h
    · rfl
    · refine TopCat.Presheaf.section_ext (C := AddCommGrpCat.{u}) F (U i ⊓ U j) _ _ ?_
      intro y hy
      rw [disjoint_iff.mp (hdisj h)] at hy
      exact absurd hy (by simp)
  obtain ⟨g₀, hg, -⟩ := F.existsUnique_gluing' U ⊤ (fun _ => homOfLE le_top)
    (le_of_eq hcover.iSup_eq_top.symm) a hc
  let g : L.val.obj (op ⊤) := g₀
  have hg' : ∀ i, L.val.map (homOfLE (le_top (a := U i))).op g = a i := hg
  refine ⟨PresheafOfModules.sectionsMk
    (fun A => L.val.map (homOfLE (le_top (a := A.unop))).op g) ?_, hg'⟩
  intro A B f
  rw [← L.val.map_comp_apply]
  exact L.val.congr_map_apply (Subsingleton.elim _ _) g

/-- **An invertible module on a scheme with discrete underlying space is trivial.** Every point
is an open set, so clause 2 of [Stacks, Tag 0B8M] trivializes `L` on each point separately, and
the resulting sections glue over the pairwise disjoint cover by points. In particular the
Picard group of such a scheme vanishes.

No finiteness of the space is needed: the cover is indexed by the points. -/
theorem nonempty_iso_unit_of_discreteTopology (Z : Scheme.{u}) [DiscreteTopology (Z : Type u)]
    (M : _root_.SheafOfModules.{u} (structureSheafRing Z.toRingedSpace))
    [IsInvertible Z.presheaf (structureSheafRing Z.toRingedSpace).property M] :
    Nonempty (M ≅ _root_.SheafOfModules.unit (structureSheafRing Z.toRingedSpace)) := by
  classical
  have (z : Z.toRingedSpace.carrier) :
      IsLocalRing (DCAG.SheafOfModules.TensorStalkRingedSpace.ringStalk Z.toRingedSpace z) :=
    Z.isLocalRing z
  choose W hzW aW haW using fun z : Z.toRingedSpace.carrier =>
    exists_bijective_smul_of_isInvertible (X := Z.toRingedSpace) M z
  set U : Z.toRingedSpace.carrier → Opens Z.toRingedSpace.carrier :=
    fun z => ⟨{z}, isOpen_discrete _⟩ with hU
  have hUW : ∀ z, U z ≤ W z := fun z y (hy : y = z) => hy ▸ hzW z
  have hcover : IsOpenCover U := le_antisymm le_top fun x _ => Opens.mem_iSup.mpr ⟨x, rfl⟩
  have hdisj : Pairwise (Function.onFun Disjoint U) := by
    intro z z' h
    simp only [Function.onFun]
    refine disjoint_iff.mpr ?_
    ext y
    simp only [Opens.coe_inf, Opens.coe_bot, Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false,
      hU, Opens.coe_mk, Set.mem_singleton_iff, not_and]
    rintro rfl
    exact h
  obtain ⟨s, hs⟩ := exists_sections_eval_eq_of_pairwise_disjoint M U hcover hdisj
    (fun z => M.val.map (homOfLE (hUW z)).op (aW z))
  refine nonempty_iso_unit_of_bijective_smul_on_cover M s U hcover fun z V hV => ?_
  have hev : s.eval (op V) = M.val.map (homOfLE hV).op (s.eval (op (U z))) :=
    (PresheafOfModules.sections_property s (homOfLE hV).op).symm
  rw [hev, hs z, map_restrict_comp M hV (hUW z) (aW z)]
  exact haW z V (hV.trans (hUW z))

end DCAG.SheafOfModules

end
