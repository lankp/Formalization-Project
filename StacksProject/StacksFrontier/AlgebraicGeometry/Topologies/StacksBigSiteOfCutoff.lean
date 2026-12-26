/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank

This file is not part of AxiomMath/Stacks (https://github.com/AxiomMath/Stacks); it was added to this
copy of commit f56a316 in 2026.  results/AXIOMMATH_EDITS.md lists the changes.
-/
module

public import StacksFrontier.AlgebraicGeometry.Size.CutoffLimits
public import StacksFrontier.CategoryTheory.Sites.Pretopology.CombinatorialEquivalence
public import StacksFrontier.CategoryTheory.Sites.Pretopology.CoveringClosure
public import StacksFrontier.CategoryTheory.Sites.Pretopology.SitePretopology

/-!
# The big sites of Stacks on the schemes below a cutoff

The big sites of the Stacks Project (Stacks 020R, 021A, 021R, …) are built in three steps: a set
of schemes `S₀`, a category `Sch_α` as in Stacks 000J starting with `S₀`, and a set of coverings
as in Stacks 000X. This file carries out the last two steps on the schemes of size below a cutoff
`κ` satisfying the conditions of Stacks 000J (`AlgebraicGeometry.IsBigSchemeCutoff`), for the
coverings of any precoverage `Q` of the category of schemes containing the isomorphisms and
stable under composition and base change.

* The category `Sch_α` is the full subcategory on a set of schemes of size below `κ` containing
  `S₀` and meeting every isomorphism class of such schemes
  (`AlgebraicGeometry.cutoffRepresentatives`). It satisfies the conditions of Stacks 000J
  (`AlgebraicGeometry.isBigSchemeCategory_cutoffRepresentatives`), and its inclusion into the
  schemes of size below `κ` is an equivalence
  (`AlgebraicGeometry.cutoffRepresentativesEquivalence`).
* The set of coverings is the closure, under the operations in the axioms of a site, of the
  coverings indexed by the sets of arrows of the `Q`-coverings of `Sch_α`
  (`AlgebraicGeometry.cutoffCoverings`), as in the proof of Stacks 000X.

A family of `Sch_α` is combinatorially equivalent to a member of that set exactly when it is a
`Q`-covering, exactly when its image in the schemes of size below `κ` is a `Q`-covering
(`AlgebraicGeometry.exists_mem_cutoffCoverings_combEquiv_iff`,
`AlgebraicGeometry.isCoveringIn_liftCovering_iff`).

## Main definitions

* `AlgebraicGeometry.IsCoveringIn`: a family of a full subcategory of schemes whose image is a
  covering of a precoverage of schemes.
* `AlgebraicGeometry.cutoffRepresentatives`: a set of representatives of the schemes below a
  cutoff, containing a prescribed set, with the equivalence
  `AlgebraicGeometry.cutoffRepresentativesEquivalence`.
* `AlgebraicGeometry.cutoffCoverings`: the set of coverings of Stacks 000X on it.
* `AlgebraicGeometry.liftCovering`: the image of a family in the schemes below the cutoff.

## Main results

* `AlgebraicGeometry.isSite_isCoveringIn`: the coverings of a full subcategory of schemes for a
  precoverage of schemes satisfy the axioms of a site.
* `AlgebraicGeometry.isBigSchemeCategory_cutoffRepresentatives`: the representatives of the
  schemes below a cutoff satisfy the conditions of Stacks 000J.
* `AlgebraicGeometry.exists_mem_cutoffCoverings_combEquiv_iff`: a family is combinatorially
  equivalent to a covering of Stacks 000X exactly when it is a covering for the precoverage.
* `AlgebraicGeometry.isCoveringIn_liftCovering_iff`: a family of the representatives is a covering
  exactly when its image in the schemes below the cutoff is.

## References

* [Stacks Project, Tag 000J](https://stacks.math.columbia.edu/tag/000J)
* [Stacks Project, Tag 000X](https://stacks.math.columbia.edu/tag/000X)
* [Stacks Project, Tag 00VH](https://stacks.math.columbia.edu/tag/00VH)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Cardinal

universe w u

namespace AlgebraicGeometry

/-! ### Coverings of a full subcategory of schemes -/

section IsCoveringIn

variable (Q : Precoverage Scheme.{u}) (P : ObjectProperty Scheme.{u})

/-- A family of morphisms with fixed target in a full subcategory `P` of schemes is a covering for
a precoverage `Q` of the category of schemes if its image in the category of schemes is. -/
public abbrev IsCoveringIn (𝒰 : Covering.{u + 1, u, w} P.FullSubcategory) : Prop :=
  (𝒰.2.map P.ι).presieve₀ ∈ Q (P.ι.obj 𝒰.1)

variable {Q P}

/-- Being a covering of a full subcategory for a precoverage of schemes is being a covering of
the precoverage pulled back to the full subcategory. -/
public theorem isCoveringIn_iff_mem_comap (𝒰 : Covering.{u + 1, u, w} P.FullSubcategory) :
    IsCoveringIn Q P 𝒰 ↔ 𝒰.2.presieve₀ ∈ Q.comap P.ι 𝒰.1 := by
  rw [Precoverage.mem_comap_iff, ← PreZeroHypercover.presieve₀_map]

/-- A family combinatorially equivalent (Stacks 00VU (1)) to a covering is a covering. -/
public theorem IsCoveringIn.of_combEquiv {𝒰 𝒱 : Covering.{u + 1, u, w} P.FullSubcategory}
    (h : Covering.CombEquiv 𝒰 𝒱) (h𝒰 : IsCoveringIn Q P 𝒰) : IsCoveringIn Q P 𝒱 := by
  obtain ⟨U, E⟩ := 𝒰
  obtain ⟨W, F⟩ := 𝒱
  obtain ⟨hUW, hc⟩ := h
  change U = W at hUW
  cases hUW
  change PreZeroHypercover.CombinatoriallyEquivalent E F at hc
  rw [isCoveringIn_iff_mem_comap] at h𝒰 ⊢
  rwa [← PreZeroHypercover.presieve₀_eq_of_combinatoriallyEquivalent hc]

variable [Q.HasIsos] [Q.IsStableUnderComposition] [Q.IsStableUnderBaseChange]
  [HasPullbacks P.FullSubcategory] [PreservesLimitsOfShape WalkingCospan P.ι]

/-- The coverings of a full subcategory of schemes with fibre products computed as in the category
of schemes, for a precoverage of schemes containing the isomorphisms and stable under composition
and base change, satisfy the axioms of a site (Stacks 00VH). -/
public theorem isSite_isCoveringIn :
    IsSite (fun 𝒰 : Covering.{u + 1, u, w} P.FullSubcategory => IsCoveringIn Q P 𝒰) := by
  have : (Q.comap P.ι).HasPullbacks := ⟨fun _ _ => ⟨fun _ => inferInstance⟩⟩
  simp_rw [isCoveringIn_iff_mem_comap]
  exact (Q.comap P.ι).isSite_presieve₀_mem

/-- The closure step of Stacks 000X preserves the property of consisting of coverings. -/
public theorem isCoveringIn_of_closureStep (T : Covering.{u + 1, u, w} P.FullSubcategory → Prop)
    (hT : ∀ 𝒰, T 𝒰 → IsCoveringIn Q P 𝒰) (𝒰 : Covering.{u + 1, u, w} P.FullSubcategory)
    (h : Covering.closureStep T 𝒰) : IsCoveringIn Q P 𝒰 := by
  have hsite : IsSite (fun 𝒰 : Covering.{u + 1, u, w} P.FullSubcategory => IsCoveringIn Q P 𝒰) :=
    isSite_isCoveringIn
  obtain ⟨hiso, hcomp, -⟩ := hsite
  cases h with
  | of_mem h => exact hT _ h
  | singleton f => exact hiso f
  | bind h𝒰 𝒱 h𝒱 h => exact hcomp _ (hT _ h𝒰) 𝒱 (fun i => hT _ (h𝒱 i)) h
  | @baseChange 𝒰 h𝒰 V g =>
    have h𝒰 := hT _ h𝒰
    rw [isCoveringIn_iff_mem_comap] at h𝒰 ⊢
    exact Precoverage.mem_coverings_of_isPullback 𝒰.2.f h𝒰 g _ _
      fun i => (IsPullback.of_hasPullback (𝒰.2.f i) g).flip

end IsCoveringIn

/-! ### A set of representatives of the schemes below a cutoff -/

section Representatives

variable {κ : Cardinal.{u}} (S₀ : Set Scheme.{u}) [Small.{u} S₀] (hS₀ : ∀ X ∈ S₀, X.size < κ)

/-- A set of schemes of size below `κ`, containing the schemes of `S₀` and meeting every
isomorphism class of schemes of size below `κ`. -/
public noncomputable def cutoffRepresentatives : ObjectProperty Scheme.{u} :=
  (exists_schemeBelow_representatives S₀ hS₀).choose

/-- The representatives of the schemes below a cutoff form a set. -/
public instance small_cutoffRepresentatives :
    ObjectProperty.Small.{u} (cutoffRepresentatives S₀ hS₀) :=
  (exists_schemeBelow_representatives S₀ hS₀).choose_spec.1

/-- The representatives of the schemes below a cutoff have size below it. -/
public theorem cutoffRepresentatives_le :
    cutoffRepresentatives S₀ hS₀ ≤ schemeSizeBelow κ :=
  (exists_schemeBelow_representatives S₀ hS₀).choose_spec.2.1

/-- The schemes of `S₀` are among the representatives of the schemes below a cutoff. -/
public theorem cutoffRepresentatives_of_mem {X : Scheme.{u}} (hX : X ∈ S₀) :
    cutoffRepresentatives S₀ hS₀ X :=
  (exists_schemeBelow_representatives S₀ hS₀).choose_spec.2.2.1 X hX

/-- Every scheme of size below a cutoff is isomorphic to one of the representatives. -/
public theorem le_isoClosure_cutoffRepresentatives :
    schemeSizeBelow κ ≤ (cutoffRepresentatives S₀ hS₀).isoClosure :=
  (exists_schemeBelow_representatives S₀ hS₀).choose_spec.2.2.2

/-- **The inclusion of the representatives into the schemes below a cutoff.** It is an
equivalence of categories, `AlgebraicGeometry.cutoffRepresentativesEquivalence`. It is an
abbreviation of `CategoryTheory.ObjectProperty.ιOfLE`, whose API applies to it. -/
public abbrev cutoffRepresentativesInclusion :
    (cutoffRepresentatives S₀ hS₀).FullSubcategory ⥤ SchemeBelow κ :=
  ObjectProperty.ιOfLE (cutoffRepresentatives_le S₀ hS₀)

/-- The inclusion of the representatives into the schemes below a cutoff is an equivalence. -/
public instance isEquivalence_cutoffRepresentativesInclusion :
    (cutoffRepresentativesInclusion S₀ hS₀).IsEquivalence :=
  (ObjectProperty.isEquivalence_ιOfLE_iff _).2 (le_isoClosure_cutoffRepresentatives S₀ hS₀)

/-- **The full subcategory on the representatives of the schemes below a cutoff is equivalent to
the full subcategory of all schemes below the cutoff**, by the inclusion. It is an abbreviation
of `CategoryTheory.Functor.asEquivalence`, whose API applies to it. -/
public noncomputable abbrev cutoffRepresentativesEquivalence :
    (cutoffRepresentatives S₀ hS₀).FullSubcategory ≌ SchemeBelow κ :=
  (cutoffRepresentativesInclusion S₀ hS₀).asEquivalence

/-- **Stacks 000J.** If `κ` satisfies the conditions of Stacks 000J, the full subcategory on the
representatives of the schemes below `κ` satisfies the conditions (1)–(4) of Stacks 000J starting
with `S₀`. -/
public theorem isBigSchemeCategory_cutoffRepresentatives (hκ : IsBigSchemeCutoff κ) :
    IsBigSchemeCategory S₀ (cutoffRepresentatives S₀ hS₀) :=
  hκ.isBigSchemeCategory (cutoffRepresentatives_le S₀ hS₀)
    (fun _ hX => cutoffRepresentatives_of_mem S₀ hS₀ hX)
    (le_isoClosure_cutoffRepresentatives S₀ hS₀)

/-- The image in the schemes below a cutoff of a family of the representatives, its index set
lifted to the universe of the families of the schemes below the cutoff. -/
public noncomputable def liftCovering
    (𝒰 : Covering.{u + 1, u, u} (cutoffRepresentatives S₀ hS₀).FullSubcategory) :
    Covering.{u + 1, u, u + 1} (SchemeBelow κ) :=
  ⟨(cutoffRepresentativesInclusion S₀ hS₀).obj 𝒰.1,
    (𝒰.2.map (cutoffRepresentativesInclusion S₀ hS₀)).reindex Equiv.ulift.{u + 1}⟩

/-- A family of the representatives of the schemes below a cutoff is a covering for a
precoverage of schemes exactly when its image in the schemes below the cutoff is. -/
public theorem isCoveringIn_liftCovering_iff (Q : Precoverage Scheme.{u})
    (𝒰 : Covering.{u + 1, u, u} (cutoffRepresentatives S₀ hS₀).FullSubcategory) :
    IsCoveringIn Q (schemeSizeBelow κ) (liftCovering S₀ hS₀ 𝒰) ↔
      IsCoveringIn Q (cutoffRepresentatives S₀ hS₀) 𝒰 := by
  change ((𝒰.2.map (cutoffRepresentatives S₀ hS₀).ι).reindex Equiv.ulift.{u + 1}).presieve₀ ∈
      Q ((cutoffRepresentatives S₀ hS₀).ι.obj 𝒰.1) ↔ _
  rw [PreZeroHypercover.presieve₀_reindex]

end Representatives

/-! ### The set of coverings of Stacks 000X -/

section Coverings

variable (Q : Precoverage Scheme.{u}) (Sch : ObjectProperty Scheme.{u})
  [Small.{u} Sch.FullSubcategory] [HasPullbacks Sch.FullSubcategory]

/-- The coverings generating the coverings of Stacks 000X on a set `Sch` of schemes: for each
`Q`-covering of the full subcategory on `Sch`, the covering indexed by its set of arrows. -/
public def cutoffCoveringGenerators : Set (Covering.{u + 1, u, u} Sch.FullSubcategory) :=
  {𝒰 | ∃ 𝒱 : Covering.{u + 1, u, u} Sch.FullSubcategory, IsCoveringIn Q Sch 𝒱 ∧
    𝒰 = Covering.ofArrows 𝒱.1 𝒱.arrows}

/-- The generating coverings form a set. -/
public instance small_cutoffCoveringGenerators :
    Small.{u} (Subtype (· ∈ cutoffCoveringGenerators Q Sch)) := by
  let f : (Σ U : Sch.FullSubcategory, Set (Σ V : Sch.FullSubcategory, V ⟶ U)) →
      Covering.{u + 1, u, u} Sch.FullSubcategory := fun p => Covering.ofArrows p.1 p.2
  have hsub : cutoffCoveringGenerators Q Sch ⊆ Set.range f := by
    rintro 𝒰 ⟨𝒱, -, rfl⟩
    exact ⟨⟨𝒱.1, 𝒱.arrows⟩, rfl⟩
  exact small_subset hsub

/-- **Stacks 000X.** The set of coverings on a set `Sch` of schemes for a precoverage `Q`: the
closure of the generating coverings under the operations in the axioms of a site. -/
public def cutoffCoverings : Set (Covering.{u + 1, u, u} Sch.FullSubcategory) :=
  {𝒰 | Covering.closure (· ∈ cutoffCoveringGenerators Q Sch) 𝒰}

/-- The coverings of Stacks 000X form a set. -/
public theorem small_cutoffCoverings : Small.{u} (cutoffCoverings Q Sch) :=
  Covering.small_closure (small_cutoffCoveringGenerators Q Sch)

/-- **Stacks 000X (2).** The coverings of Stacks 000X satisfy the axioms of a site. -/
public theorem isSite_cutoffCoverings : IsSite (· ∈ cutoffCoverings Q Sch) :=
  Covering.isSite_closure

variable {Q Sch}

/-- **Stacks 000X (3).** Every `Q`-covering is combinatorially equivalent (Stacks 00VU (1)) to a
covering of Stacks 000X. -/
public theorem exists_mem_cutoffCoverings_combEquiv
    {𝒰 : Covering.{u + 1, u, u} Sch.FullSubcategory} (h : IsCoveringIn Q Sch 𝒰) :
    ∃ 𝒱 ∈ cutoffCoverings Q Sch, Covering.CombEquiv 𝒰 𝒱 :=
  ⟨_, Covering.le_closure _ ⟨𝒰, h, rfl⟩, Covering.combEquiv_ofArrows 𝒰⟩

variable [PreservesLimitsOfShape WalkingCospan Sch.ι] [Q.HasIsos] [Q.IsStableUnderComposition]
  [Q.IsStableUnderBaseChange]

/-- Every covering of Stacks 000X is a `Q`-covering. -/
public theorem isCoveringIn_of_mem_cutoffCoverings
    {𝒰 : Covering.{u + 1, u, u} Sch.FullSubcategory} (h : 𝒰 ∈ cutoffCoverings Q Sch) :
    IsCoveringIn Q Sch 𝒰 := by
  refine Covering.closure_induction _ ?_ isCoveringIn_of_closureStep h
  rintro 𝒰 ⟨𝒱, h𝒱, rfl⟩
  exact h𝒱.of_combEquiv (Covering.combEquiv_ofArrows 𝒱)

/-- A family is combinatorially equivalent to a covering of Stacks 000X exactly when it is a
`Q`-covering. -/
public theorem exists_mem_cutoffCoverings_combEquiv_iff
    (𝒰 : Covering.{u + 1, u, u} Sch.FullSubcategory) :
    (∃ 𝒱 ∈ cutoffCoverings Q Sch, Covering.CombEquiv 𝒰 𝒱) ↔ IsCoveringIn Q Sch 𝒰 :=
  ⟨fun ⟨_, h𝒱, h⟩ => (isCoveringIn_of_mem_cutoffCoverings h𝒱).of_combEquiv h.symm,
    exists_mem_cutoffCoverings_combEquiv⟩

end Coverings

end AlgebraicGeometry
