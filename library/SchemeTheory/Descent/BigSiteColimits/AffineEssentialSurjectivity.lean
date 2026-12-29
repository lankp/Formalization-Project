/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Stacks/Quasicoherent/BigSiteColimits/AffineEssentialSurjectivity.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import SchemeTheory.Descent.BigSiteColimits.AffineLocalSpanning

/-!
# Generation by global sections is tested over one covering family

A sheaf of modules on a site with a terminal object is locally spanned by its global sections
when every section lies, after restriction along the arrows of some covering sieve, in the
submodule spanned by the restrictions of the sections over the terminal object.  The condition is
local in a stronger sense than "testable on a covering family of each object": it is testable on
a covering family of the *terminal* object alone, because the sieve of arrows along which a given
section becomes a combination of global sections is a sieve, and a Grothendieck topology is
transitive.

This file records that locality and uses it to confine the condition to the affine objects lying
over one chosen covering family.  On a slice of the fppf site associated with a category fibred in
groupoids, the resulting criterion reads: if a covering family `Y i ⟶ T` of the terminal object is
given and the sections of the module over every *affine* object admitting a morphism to some
`Y i` are spanned by the restrictions of the global sections, then the module is locally spanned
by its global sections.  Compared with
`AlgebraicGeometry.FibredSite.isLocallySpannedBySections_over_of_forall_affine`, which asks for
the span at every affine object of the slice, the affine objects are here restricted to those
sitting over a member of a single covering family — which is what a module known only to be
quasi-coherent provides, since quasi-coherence produces presentations over the members of one
covering of the terminal object and says nothing at the terminal object itself.

The spans compose.  The submodule of sections over `W` spanned by the restrictions of the
sections over `V` along one morphism `W ⟶ V` is `SheafOfModules.sectionSpan`, of which the span of
the global sections is the case of the structural morphism to the terminal object; and if the
sections over `V` are spanned by the restrictions of the sections over `U`, and the sections over
`W` by the restrictions of those over `V`, then the sections over `W` are spanned by the
restrictions of the sections over `U`.  So the criterion splits into two independent inputs: the
span of the global sections at the members of the covering family, and the span of the sections
over a member at the affine objects over that member.  The second is what a global presentation
over a member supplies; the first is the descent statement, and it is the only part that is not
formal.

## Main definitions

* `SheafOfModules.IsLocallySpannedBySectionsAt`: the span condition at a single object.

## Main results

* `SheafOfModules.isLocallySpannedBySectionsAt_of_sieve`: **the span condition at an object
  follows from the span condition at the sources of a covering sieve of that object**, which is
  the locality making the criterion below possible.

## Implementation notes

`SheafOfModules.IsLocallySpannedBySectionsAt` is the body of
`SheafOfModules.IsLocallySpannedBySections` at one object, so that the transitivity of the
topology can be applied object by object; the two are related by
`SheafOfModules.isLocallySpannedBySections_iff_forall_isLocallySpannedBySectionsAt`, which is a
propositional identity.

Memberships are stated for `PresheafOfModules.restrictₛₗ`, the restriction bundled as a semilinear
map, as everywhere in this development: `PresheafOfModules.map` lands in a restriction of scalars
whose additive structure is only definitionally that of the target, so a membership written with
it is not closed by the submodule lemmas.

## References

* [Stacks Project, Tag 03DX](https://stacks.math.columbia.edu/tag/03DX)
* [Stacks Project, Tag 03DW](https://stacks.math.columbia.edu/tag/03DW)
* [Stacks Project, Tag 023M](https://stacks.math.columbia.edu/tag/023M)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite TensorProduct

universe w' w v u r m

namespace SheafOfModules

universe uC vC t

variable {C : Type uC} [Category.{vC} C] {J : GrothendieckTopology C} {R : Sheaf J RingCat.{r}}

/-- Restriction along a composite is the composite of the restrictions. -/
lemma restrictₛₗ_comp_apply (N : SheafOfModules.{m} R) {U V W : C} (h : V ⟶ U) (g : W ⟶ V)
    (n : N.val.obj (op U)) :
    N.val.restrictₛₗ (g ≫ h).op n = N.val.restrictₛₗ g.op (N.val.restrictₛₗ h.op n) := by
  simp only [PresheafOfModules.restrictₛₗ_apply, op_comp]
  exact N.val.map_comp_apply _ _ n

/-- The span condition of `SheafOfModules.IsLocallySpannedBySections` at a single object: every
section over that object is, after restriction along the arrows of some covering sieve, a
combination of the restrictions of the sections over the terminal object. -/
def IsLocallySpannedBySectionsAt {T : C} (hT : IsTerminal T) (N : SheafOfModules.{m} R)
    (V : C) : Prop :=
  ∀ n : N.val.obj (op V), ∃ S : Sieve V, S ∈ J V ∧
    ∀ ⦃W : C⦄ (g : W ⟶ V), S g → N.val.restrictₛₗ g.op n ∈ N.globalSectionSpan hT W

/-- The span condition at an object follows from the span being everything at the members of one
covering family of that object. -/
theorem isLocallySpannedBySectionsAt_of_exists_cover {T : C} (hT : IsTerminal T)
    (N : SheafOfModules.{m} R) {V : C} {I : Type w'} (Y : I → C) (g : ∀ i, Y i ⟶ V)
    (hcov : Sieve.ofArrows Y g ∈ J V) (htop : ∀ i, N.globalSectionSpan hT (Y i) = ⊤) :
    N.IsLocallySpannedBySectionsAt hT V := by
  intro n
  refine ⟨Sieve.ofArrows Y g, hcov, fun {W} a ha => ?_⟩
  rw [Sieve.mem_ofArrows_iff] at ha
  obtain ⟨i, c, rfl⟩ := ha
  rw [N.restrictₛₗ_comp_apply (g i) c n]
  exact N.restrict_mem_globalSectionSpan hT c
    (_root_.Submodule.eq_top_iff'.1 (htop i) (N.val.restrictₛₗ (g i).op n))

/-- **The span condition is local.**  If every source of a covering sieve of an object satisfies
the span condition, so does the object: the arrows along which a given section becomes a
combination of the global sections form a sieve, because restriction carries that span into that
span, and a sieve which is covering after pullback along every arrow of a covering sieve is
itself covering. -/
theorem isLocallySpannedBySectionsAt_of_sieve {T : C} (hT : IsTerminal T)
    (N : SheafOfModules.{m} R) {V : C} (Sv : Sieve V) (hSv : Sv ∈ J V)
    (h : ∀ ⦃Z : C⦄ (f : Z ⟶ V), Sv f → N.IsLocallySpannedBySectionsAt hT Z) :
    N.IsLocallySpannedBySectionsAt hT V := by
  intro n
  refine ⟨{ arrows := fun W g => N.val.restrictₛₗ g.op n ∈ N.globalSectionSpan hT W
            downward_closed := fun {W W'} {g} hg c => ?_ }, ?_, fun {W} g hg => hg⟩
  · rw [N.restrictₛₗ_comp_apply g c n]
    exact N.restrict_mem_globalSectionSpan hT c hg
  · refine J.transitive hSv _ fun {Z} {f} hf => ?_
    obtain ⟨Sz, hSz, hmem⟩ := h f hf (N.val.restrictₛₗ f.op n)
    refine J.superset_covering (fun {W} c hc => ?_) hSz
    change N.val.restrictₛₗ (c ≫ f).op n ∈ N.globalSectionSpan hT W
    rw [N.restrictₛₗ_comp_apply f c n]
    exact hmem c hc

/-- **Being locally spanned by global sections is testable on one covering sieve of each
object.**  This is `SheafOfModules.isLocallySpannedBySectionsAt_of_sieve` at every object. -/
theorem isLocallySpannedBySections_of_forall_sieve {T : C} (hT : IsTerminal T)
    (N : SheafOfModules.{m} R)
    (h : ∀ V : C, ∃ Sv : Sieve V, Sv ∈ J V ∧
      ∀ ⦃Z : C⦄ (f : Z ⟶ V), Sv f → N.IsLocallySpannedBySectionsAt hT Z) :
    N.IsLocallySpannedBySections hT := fun V =>
  let ⟨Sv, hSv, hZ⟩ := h V
  isLocallySpannedBySectionsAt_of_sieve hT N Sv hSv hZ

end SheafOfModules

end
