/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/SchematicLocusRelativeSizeBound.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.AffineHomTfaeComplete

/-!
# Relative Tag 03JH under a size bound instead of a containment hypothesis

The relative form of Tag 03JH proved in
`AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.SchematicLocusRelative` glues a family of
charts over a
test object and asks the caller for the containment of the glued scheme in the size-bounded
site, in the shape of a hypothesis quantified over every family of charts the proof might
build:

```
∀ (W : ι → BigFppfOver B S hS) (Z : Scheme) (k : ∀ i, (toScheme).obj (W i) ⟶ Z),
  (∀ i, IsOpenImmersion (k i)) → (∀ z : Z, ∃ i, z ∈ Set.range (k i)) → B.Contains Z
```

That hypothesis is **unsatisfiable** once `ι` is as large as the cofinality of the cutoff, for
the same reason the cofinality route into
`AlgebraicGeometry.BigFppfSite.contains_of_openCover` runs out: nothing bounds the supremum of
`#ι` many sizes below the cutoff, and the cutoff built by
`Cardinal.exists_isStrongPrelimit_gt_of_aleph0_lt_cof` — the one every big fppf site produced by
`AlgebraicGeometry.exists_common_bigFppfSite` carries — is `ℶ_(mu.ord + ω₁)`, whose cofinality is
exactly `ℵ₁`. So a family of `ℵ₁` objects of cofinally many sizes glues to a scheme of size at
least the cutoff, and the containment fails.

The hypothesis is nevertheless the wrong *shape* rather than a real obstruction, and this file
replaces it by the pair of bounds that
`AlgebraicGeometry.BigFppfSite.contains_of_openCover_of_size_le` consumes, exactly as
`AlgebraicSpaceTheory.AlgebraicSpaces.Descent.ZariskiCoverSizeBound` does for the glueing step of
Stacks 02W8. Two observations do it.

*The index type never needs a bound at all.* A family of open immersions covering a test object
`T` may be replaced by the subfamily picking out one member per distinct open image, and the
opens of `T` number fewer than the cutoff: `#T ≤ 2 ^ size T` by
`AlgebraicGeometry.Scheme.mk_le_two_pow_size` and `#T.Opens ≤ 2 ^ #T`, both below the cutoff by
`AlgebraicGeometry.BigFppfSite.cutoff_isStrongPrelimit`. The conclusion of the glueing mentions
neither the index type nor the charts, so passing to the subfamily costs nothing.

*The uniform bound on the charts is free for an algebraic space.* Every chart of the glueing is
a base change of an open immersion of the site, hence an open subspace of the presheaf being
glued, and `AlgebraicGeometry.Space.size_le_of_isOpenImmersion_of_atlas` bounds every
representable open subspace of a presheaf carrying a surjective étale chart by
`max (2 ^ #U) (2 ^ size U)`, a cardinal mentioning only the chart's source.

Together these discharge the containment outright for a morphism of algebraic spaces, with no
hypothesis on the index type of the covering: see
`AlgebraicGeometry.Space.presheaf_isAffineHom_of_zariskiCover_isAffineHom_of_isAlgebraicSpace`.

## Main definitions

There are no new definitions.

## Main results

* `AlgebraicGeometry.BigFppfSite.mk_opens_lt_cutoff`: the opens of a scheme contained in a big
  fppf site number fewer than the site's cutoff.
* `AlgebraicGeometry.Space.exists_representing_over_of_openCover_of_size_le`: **relative Tag
  03JH from an open covering of the test object, under a uniform size bound on the charts and
  no hypothesis whatever on the index type.** This is
  `AlgebraicGeometry.Space.exists_representing_over_of_openCover` with its containment
  hypothesis replaced.

## Implementation notes

*What this does not supersede.* `AlgebraicGeometry.Space.presheaf_of_zariskiCover_of_lt_cof`
stays: the cofinality bound and the uniform bound are incomparable hypotheses, and the
cofinality form asks nothing of the charts. The statements with containment hypotheses stay too;
they are true, and they are the engines these are proved from.

*Relation to the detour through the affine test objects.*
`AlgebraicGeometry.Space.isAffineHom_of_zariskiCover_isAffineHom` and
`AlgebraicGeometry.Space.presheaf_of_zariskiCover_presheaf_pullback_snd` reach the same
conclusions by gluing over an *affine* test object only, where quasi-compactness cuts the
covering down to a finite subfamily and the cofinality bound of
`AlgebraicGeometry.BigFppfSite.contains_of_openCover` applies to it. That route loses nothing
mathematically — `AlgebraicGeometry.Space.presheaf_of_zariskiCover_of_size_le` composed with
`AlgebraicGeometry.Space.exists_size_bound_of_atlas` proves exactly the statement of
`AlgebraicGeometry.Space.presheaf_of_zariskiCover_presheaf_pullback_snd`, which is therefore
not restated here. What the statements of this file add is that the restriction to affine test
objects is not needed: the index type can be cut down over an arbitrary test object, and the
charts are bounded by the atlas.

## References

* [Stacks Project, Tag 03JH](https://stacks.math.columbia.edu/tag/03JH)
* [Stacks Project, Tag 03WF](https://stacks.math.columbia.edu/tag/03WF)
* [Stacks Project, Tag 03WG](https://stacks.math.columbia.edu/tag/03WG)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Cardinal

universe u

namespace AlgebraicGeometry

/-- **A scheme contained in a big fppf site has fewer opens than the cutoff.** The opens inject
into the subsets of the carrier, of which there are `2 ^ #X`, and `#X ≤ 2 ^ size X` by
`AlgebraicGeometry.Scheme.mk_le_two_pow_size`; two applications of
`AlgebraicGeometry.BigFppfSite.cutoff_isStrongPrelimit` bring `2 ^ 2 ^ size X` below the cutoff.

This is what makes the index type of an open covering of an object of the site harmless: the
covering may be replaced by the subfamily of its distinct open images, whose index type is a set
of opens of the object. -/
theorem BigFppfSite.mk_opens_lt_cutoff (B : BigFppfSite.{u}) {X : Scheme.{u}}
    (hX : B.Contains X) : #X.Opens < B.cutoff :=
  ((Cardinal.mk_le_of_injective (SetLike.coe_injective (A := X.Opens))).trans
      Cardinal.mk_set.le).trans_lt
    (B.cutoff_isStrongPrelimit ((Scheme.mk_le_two_pow_size X).trans_lt
      (B.cutoff_isStrongPrelimit hX)))

namespace Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-! ### Relative Tag 03JH under a uniform size bound -/

/-- **Tag 03JH in relative form over a test object, under a uniform size bound on the charts.**

This is `AlgebraicGeometry.Space.exists_representing_over_of_openCover` with the containment
hypothesis `hcontains` replaced by one cardinal `μ` below the cutoff bounding the sizes of all
the charts — and with **no hypothesis at all on the index type** `ι`.

That `ι` needs no bound is the point. The covering of the test object is replaced by the
subfamily choosing one member for each distinct open image, which still covers and whose index
type is a set of opens of the test object, of cardinality below the cutoff by
`AlgebraicGeometry.BigFppfSite.mk_opens_lt_cutoff`; the glued object is then contained in the
site by `AlgebraicGeometry.BigFppfSite.contains_of_openCover_of_size_le`, or by
`AlgebraicGeometry.BigFppfSite.contains_of_isEmpty` when no open image occurs and the test
object therefore has no points. Since the conclusion mentions neither the index type nor the
charts, passing to the subfamily costs nothing.

The containment hypothesis it replaces is unsatisfiable for an index type as large as the
cofinality of the cutoff, which `AlgebraicGeometry.BigFppfSite.cutoff_isStrongPrelimit` and
`AlgebraicGeometry.BigFppfSite.aleph0_lt_cutoff_cof` together leave possible at `ℵ₁`; this pair
of hypotheses is the one a geometric construction can meet. -/
theorem exists_representing_over_of_openCover_of_size_le
    {Q : MorphismProperty Scheme.{u}} (hQ : IsZariskiLocalAtTarget Q)
    {T : BigFppfOver B S hS} {F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    (hF : Presheaf.IsSheaf (BigFppfOver.topology B S hS) F) (π : F ⟶ yoneda.obj T)
    {ι : Type u} {V W : ι → BigFppfOver B S hS}
    {u : ∀ i, V i ⟶ T} {p : ∀ i, W i ⟶ V i} {q : ∀ i, yoneda.obj (W i) ⟶ F}
    (hu : ∀ i, _root_.AlgebraicGeometry.IsOpenImmersion
      ((BigFppfOver.toScheme B S hS).map (u i)))
    (hucov : ∀ y : (BigFppfOver.toScheme B S hS).obj T,
      ∃ i, y ∈ Set.range ((BigFppfOver.toScheme B S hS).map (u i)))
    (hpb : ∀ i, IsPullback (q i) (yoneda.map (p i)) π (yoneda.map (u i)))
    (hQp : ∀ i, Q ((BigFppfOver.toScheme B S hS).map (p i)))
    {μ : Cardinal.{u}} (hμ : μ < B.cutoff)
    (hW : ∀ i, ((BigFppfOver.toScheme B S hS).obj (W i)).size ≤ μ) :
    ∃ (Y : BigFppfOver B S hS) (e : F ≅ yoneda.obj Y) (P : Y ⟶ T),
      e.inv ≫ π = yoneda.map P ∧ Q ((BigFppfOver.toScheme B S hS).map P) := by
  classical
  set o : ι → ((BigFppfOver.toScheme B S hS).obj T).Opens :=
    fun i => ((BigFppfOver.toScheme B S hS).map (u i)).opensRange with ho
  set s : Set.range o → ι := Set.rangeSplitting o with hsdef
  have hs : ∀ a : Set.range o, o (s a) = (a : _) := Set.apply_rangeSplitting o
  refine exists_representing_over_of_openCover B S hS hQ hF π
    (V := fun a : Set.range o => V (s a)) (W := fun a : Set.range o => W (s a))
    (u := fun a : Set.range o => u (s a)) (p := fun a : Set.range o => p (s a))
    (q := fun a : Set.range o => q (s a)) (fun a => hu (s a)) ?_
    (fun a => hpb (s a)) (fun a => hQp (s a)) ?_
  · intro y
    obtain ⟨i, hi⟩ := hucov y
    refine ⟨⟨o i, ⟨i, rfl⟩⟩, ?_⟩
    change y ∈ o (s ⟨o i, ⟨i, rfl⟩⟩)
    rw [hs ⟨o i, ⟨i, rfl⟩⟩]
    exact hi
  · intro Z k hk hkcov
    rcases isEmpty_or_nonempty (Set.range o) with hemp | hne
    · exact B.contains_of_isEmpty ⟨fun z => hemp.false (hkcov z).choose⟩
    · have := hk
      exact B.contains_of_openCover_of_size_le
        (μ := max #((BigFppfOver.toScheme B S hS).obj T).Opens μ)
        (max_lt (B.mk_opens_lt_cutoff T.left.property) hμ)
        (le_max_of_le_left (Cardinal.mk_set_le _)) k hkcov
        fun a => le_max_of_le_right (hW (s a))

end Space

end AlgebraicGeometry

end
