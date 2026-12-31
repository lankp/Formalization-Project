/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/SchematicLocusRelativeSizeBound.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import Preliminaries.Topology.Dimension.CatenaryOfDimensionFunction
public import Preliminaries.CommutativeAlgebra.Flat.Nilpotent
public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.Spaces.LimitClosedImmersion
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.AffineHomTfaeComplete

/-!
# Gluing the schemes which represent a sheaf over an open covering

A sheaf over a scheme $T$ which is representable over the members of an open covering of $T$ is
representable, if the sizes of the representing schemes are bounded by a cardinal below the cutoff
of the site.

## Main results

* `AlgebraicGeometry.Space.exists_representing_over_of_openCover_of_size_le`: this statement, with a
  property of the structure morphism which is Zariski local on the target.

## References

* [Stacks Project, Tag 02W8](https://stacks.math.columbia.edu/tag/02W8)
* [Stacks Project, Tag 03JH](https://stacks.math.columbia.edu/tag/03JH)
* [Stacks Project, Tag 03WF](https://stacks.math.columbia.edu/tag/03WF)
* [Stacks Project, Tag 03WG](https://stacks.math.columbia.edu/tag/03WG)
-/

public section

open CategoryTheory CategoryTheory.Limits Cardinal

universe u

namespace AlgebraicGeometry

/-- A scheme contained in a big fppf site has fewer open subsets than the cutoff of the site. -/
theorem BigFppfSite.mk_opens_lt_cutoff (B : BigFppfSite.{u}) {X : Scheme.{u}}
    (hX : B.Contains X) : #X.Opens < B.cutoff :=
  ((Cardinal.mk_le_of_injective (SetLike.coe_injective (A := X.Opens))).trans
      Cardinal.mk_set.le).trans_lt
    (B.cutoff_isStrongPrelimit ((Scheme.mk_le_two_pow_size X).trans_lt
      (B.cutoff_isStrongPrelimit hX)))

namespace Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- Let $\pi \colon F \to T$ be a morphism from an fppf sheaf to a scheme with an open covering
$(V_i)$, such that $F \times_T V_i$ is represented by schemes $W_i$ of size at most $\mu$, less than
the cutoff, and $W_i \to V_i$ has a property $Q$ which is Zariski local on the target. Then $F$ is
represented by a scheme $Y$ and $Y \to T$ has the property $Q$ ([Stacks, Tag 03JH]). -/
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
    fun i ↦ ((BigFppfOver.toScheme B S hS).map (u i)).opensRange with ho
  set s : Set.range o → ι := Set.rangeSplitting o with hsdef
  have hs : ∀ a : Set.range o, o (s a) = (a : _) := Set.apply_rangeSplitting o
  refine exists_representing_over_of_openCover B S hS hQ hF π
    (V := fun a : Set.range o ↦ V (s a)) (W := fun a : Set.range o ↦ W (s a))
    (u := fun a : Set.range o ↦ u (s a)) (p := fun a : Set.range o ↦ p (s a))
    (q := fun a : Set.range o ↦ q (s a)) (fun a ↦ hu (s a)) ?_
    (fun a ↦ hpb (s a)) (fun a ↦ hQp (s a)) ?_
  · intro y
    obtain ⟨i, hi⟩ := hucov y
    refine ⟨⟨o i, ⟨i, rfl⟩⟩, ?_⟩
    change y ∈ o (s ⟨o i, ⟨i, rfl⟩⟩)
    rw [hs ⟨o i, ⟨i, rfl⟩⟩]
    exact hi
  · intro Z k hk hkcov
    rcases isEmpty_or_nonempty (Set.range o) with hemp | hne
    · exact B.contains_of_isEmpty ⟨fun z ↦ hemp.false (hkcov z).choose⟩
    · have := hk
      exact B.contains_of_openCover_of_size_le
        (μ := max #((BigFppfOver.toScheme B S hS).obj T).Opens μ)
        (max_lt (B.mk_opens_lt_cutoff T.left.property) hμ)
        (le_max_of_le_left (Cardinal.mk_set_le _)) k hkcov
        fun a ↦ le_max_of_le_right (hW (s a))

end Space

end AlgebraicGeometry
