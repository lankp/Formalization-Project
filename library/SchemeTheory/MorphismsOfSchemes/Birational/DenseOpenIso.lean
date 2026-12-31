/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Morphisms/Birational/DenseOpenIso.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import SchemeTheory.MorphismsOfSchemes.Valuative.LocalExtensionFinitePresentation
public import Preliminaries.Tags.StacksAttribute
public import SchemeTheory.MorphismsOfSchemes.AlgebraicGeometry.Morphisms.Birational.Basic
public import SchemeTheory.MorphismsOfSchemes.Birational.StalkIso
public import SchemeTheory.Varieties.Geometric.BirationalIsomorphismLocus

/-!
# Birational morphisms are isomorphisms on dense opens

Let `f : X ⟶ Y` be a birational morphism of schemes with finitely many irreducible components. Let
`f` be locally of finite presentation, or locally of finite type with `Y` reduced.

## Main results

* `AlgebraicGeometry.exists_dense_opens_isIso_resLE_of_isBirational`: `f` restricts to an
  isomorphism of a dense open of `X` with a dense open of `Y`.
* `AlgebraicGeometry.birationalOver_of_isBirational`: if `f` is a morphism over `S`, then `X` and
  `Y` are birational over `S`.
* `AlgebraicGeometry.birationalOver_iff_exists_nonempty_open_iso`: irreducible schemes are
  birational over `S` if and only if they have nonempty opens that are isomorphic over `S`.

## References

* [Stacks Project, Tag 0A20](https://stacks.math.columbia.edu/tag/0A20)
* [Stacks Project, Tag 0BAC](https://stacks.math.columbia.edu/tag/0BAC)
-/

@[expose] public section

open CategoryTheory TopologicalSpace Topology

universe u

namespace AlgebraicGeometry

/-- The generic points of a space with finitely many irreducible components have pairwise disjoint
open neighbourhoods. -/
private lemma exists_pairwise_disjoint_generic_opens (T : Type*) [TopologicalSpace T]
    [T0Space T] [Finite (irreducibleComponents T)] :
    ∃ V : genericPoints T → Opens T,
      (∀ x, x.1 ∈ V x) ∧ Pairwise (fun x y ↦ Disjoint (V x) (V y)) := by
  classical
  let C := irreducibleComponents T
  have hC : C.Finite := Set.toFinite _
  let V : genericPoints T → Opens T := fun x ↦
    ⟨(⋃₀ (C \ {(genericPoints.component x).1}))ᶜ, by
      rw [Set.sUnion_eq_biUnion]
      exact (hC.sdiff.isClosed_biUnion fun Z hZ ↦
        isClosed_of_mem_irreducibleComponents Z hZ.1).isOpen_compl⟩
  have hclosure (x : genericPoints T) :
      closure (V x : Set T) = (genericPoints.component x).1 :=
    closure_sUnion_irreducibleComponents_sdiff_singleton hC _ (genericPoints.component x).2
  have hV (x : genericPoints T) : (V x : Set T) ⊆ (genericPoints.component x).1 :=
    subset_closure.trans (hclosure x).le
  refine ⟨V, fun x ↦ ?_, fun x y hxy ↦ ?_⟩
  · refine ((genericPoints.isGenericPoint x).mem_open_set_iff (V x).2).mpr ?_
    have hn : (V x : Set T).Nonempty := by
      rw [← closure_nonempty_iff, hclosure]
      exact (genericPoints.component x).2.1.nonempty
    exact hn.mono fun z hz ↦ ⟨hV x hz, hz⟩
  · exact Opens.coe_disjoint.mp <| Set.disjoint_left.mpr fun z hz hz' ↦ hz (Set.mem_sUnion.mpr
      ⟨_, ⟨(genericPoints.component y).2,
        fun e ↦ hxy (genericPoints.component_injective (Subtype.ext e.symm))⟩, hV y hz'⟩)

/-- A morphism that is an open immersion on opens `W i`, with pairwise disjoint images, is an open
immersion on their union. -/
private lemma isOpenImmersion_iSup_ι_comp {X Y : Scheme.{u}} (f : X ⟶ Y) {ι : Type*}
    (W : ι → X.Opens) (hW : ∀ i, IsOpenImmersion ((W i).ι ≫ f))
    (hdisj : ∀ i j, ∀ x ∈ W i, ∀ y ∈ W j, f x = f y → i = j) :
    IsOpenImmersion ((⨆ i, W i).ι ≫ f) := by
  refine IsOpenImmersion.of_forall_source_exists _ (fun a b hab ↦ ?_) fun a ↦ ?_
  · obtain ⟨i, hi⟩ := Opens.mem_iSup.mp a.2
    obtain ⟨k, hk⟩ := Opens.mem_iSup.mp b.2
    obtain rfl := hdisj i k _ hi _ hk hab
    exact Subtype.ext <| congrArg (W i).ι (((W i).ι ≫ f).isOpenEmbedding.injective
      (show ((W i).ι ≫ f) ⟨a.1, hi⟩ = ((W i).ι ≫ f) ⟨b.1, hk⟩ from hab))
  · obtain ⟨i, hi⟩ := Opens.mem_iSup.mp a.2
    exact ⟨(W i).toScheme, X.homOfLE (le_iSup W i), inferInstance,
      ⟨⟨a.1, hi⟩, Subtype.ext (by simp)⟩, by simpa using hW i⟩

/-- Let `f` be a morphism that maps the generic points of `X` bijectively onto those of `Y` and is
an open immersion near each of them. Then `f` restricts to an isomorphism of dense opens. -/
private lemma exists_dense_opens_of_isOpenImmersion_at_genericPoints
    {X Y : Scheme.{u}} (f : X ⟶ Y) [Finite (irreducibleComponents Y)]
    (hf : Set.BijOn f (genericPoints X) (genericPoints Y))
    (hlocal : ∀ x ∈ genericPoints X, ∃ U : X.Opens, x ∈ U ∧ IsOpenImmersion (U.ι ≫ f)) :
    ∃ (U : X.Opens) (V : Y.Opens) (hUV : U ≤ f ⁻¹ᵁ V),
      Dense (U : Set X) ∧ Dense (V : Set Y) ∧ IsIso (f.resLE V U hUV) := by
  obtain ⟨V, hV, hdisj⟩ := exists_pairwise_disjoint_generic_opens Y
  choose A hA hAf using hlocal
  let j (x : genericPoints X) : genericPoints Y := ⟨f x.1, hf.mapsTo x.2⟩
  let W (x : genericPoints X) : X.Opens := A x x.2 ⊓ f ⁻¹ᵁ V (j x)
  have hW (x : X) (hx : x ∈ genericPoints X) : x ∈ ⨆ x, W x :=
    Opens.mem_iSup.mpr ⟨⟨x, hx⟩, hA x hx, hV (j ⟨x, hx⟩)⟩
  have hU : IsOpenImmersion ((⨆ x, W x).ι ≫ f) := by
    refine isOpenImmersion_iSup_ι_comp f W (fun x ↦ ?_) fun x x' a ha b hb hab ↦ ?_
    · have := hAf x x.2
      rw [← X.homOfLE_ι (inf_le_left : W x ≤ A x x.2), Category.assoc]
      infer_instance
    · refine Subtype.ext (hf.injOn x.2 x'.2 (congrArg Subtype.val (?_ : j x = j x')))
      by_contra hne
      exact Set.disjoint_left.mp (Opens.coe_disjoint.mpr (hdisj hne)) ha.2
        (show f a ∈ V (j x') from hab ▸ hb.2)
  refine ⟨⨆ x, W x, ((⨆ x, W x).ι ≫ f).opensRange, fun x hx ↦ ⟨⟨x, hx⟩, rfl⟩,
    (dense_iff_closure_eq.mpr genericPoints.closure).mono hW,
    (dense_iff_closure_eq.mpr genericPoints.closure).mono fun y hy ↦ ?_, ?_⟩
  · obtain ⟨x, hx, rfl⟩ := hf.surjOn hy
    exact ⟨⟨x, hW x hx⟩, rfl⟩
  · convert (inferInstance : IsIso ((⨆ x, W x).ι ≫ f).isoOpensRange.hom)
    rw [← cancel_mono (Scheme.Opens.ι _)]
    exact (Scheme.Hom.resLE_comp_ι _ _).trans (Scheme.Hom.isoOpensRange_hom_ι _).symm

/-- Let `f : X ⟶ Y` be a birational morphism of schemes with finitely many irreducible components.
If `f` is locally of finite presentation, or locally of finite type with `Y` reduced, then `f`
restricts to an isomorphism of a dense open of `X` with a dense open of `Y` ([Stacks, Tag 0BAC]). -/
@[stacks 0BAC "dense open isomorphism"]
theorem exists_dense_opens_isIso_resLE_of_isBirational
    {X Y : Scheme.{u}} (f : X ⟶ Y)
    [Finite (irreducibleComponents X)] [Finite (irreducibleComponents Y)]
    (hf : IsBirational f)
    (hfin : (LocallyOfFiniteType f ∧ IsReduced Y) ∨ LocallyOfFinitePresentation f) :
    ∃ (U : X.Opens) (V : Y.Opens) (hUV : U ≤ f ⁻¹ᵁ V),
      Dense (U : Set X) ∧ Dense (V : Set Y) ∧ IsIso (f.resLE V U hUV) := by
  refine exists_dense_opens_of_isOpenImmersion_at_genericPoints f hf.bijOn fun x hx ↦ ?_
  have := hf.isIso_stalkMap x hx
  refine exists_isOpenImmersion_of_isIso_stalkMap f x (hfin.imp_left fun ⟨h, hY⟩ ↦ ⟨h, ?_⟩)
  exact Y.isGermInjective_of_isReduced_of_finite_irreducibleComponents (Set.toFinite _) (f x)

/-- Let `f : X ⟶ Y` be a birational morphism over `S` of schemes with finitely many irreducible
components. If `f` is locally of finite presentation, or locally of finite type with `Y` reduced,
then `X` and `Y` are birational over `S`. -/
theorem birationalOver_of_isBirational
    {S X Y : Scheme.{u}} (sX : X ⟶ S) (sY : Y ⟶ S) (f : X ⟶ Y)
    [Finite (irreducibleComponents X)] [Finite (irreducibleComponents Y)]
    (hf : IsBirational f) (hfS : f ≫ sY = sX)
    (hfin : (LocallyOfFiniteType f ∧ IsReduced Y) ∨ LocallyOfFinitePresentation f) :
    Scheme.BirationalOver sX sY := by
  obtain ⟨U, V, hUV, hU, hV, hiso⟩ :=
    exists_dense_opens_isIso_resLE_of_isBirational f hf hfin
  refine ⟨⟨U, hU, V, hV, asIso (f.resLE V U hUV)⟩, ?_⟩
  rw [Scheme.PartialIso.IsOver, asIso_hom, ← Category.assoc, Scheme.Hom.resLE_comp_ι,
    Category.assoc, hfS]

/-- Irreducible schemes over `S` are birational over `S` if and only if they have nonempty opens
that are isomorphic over `S`. -/
theorem birationalOver_iff_exists_nonempty_open_iso
    {S X Y : Scheme.{u}} (sX : X ⟶ S) (sY : Y ⟶ S)
    [IrreducibleSpace X] [IrreducibleSpace Y] :
    Scheme.BirationalOver sX sY ↔
      ∃ (U : X.Opens) (V : Y.Opens),
        (U : Set X).Nonempty ∧ (V : Set Y).Nonempty ∧
          ∃ e : U.toScheme ≅ V.toScheme, e.hom ≫ V.ι ≫ sY = U.ι ≫ sX := by
  constructor
  · rintro ⟨f, hf⟩
    exact ⟨f.source, f.target, f.dense_source.nonempty, f.dense_target.nonempty, ⟨f.iso, hf⟩⟩
  · rintro ⟨U, V, hU, hV, e, he⟩
    exact ⟨⟨U, U.2.dense hU, V, V.2.dense hV, e⟩, he⟩

end AlgebraicGeometry

end
