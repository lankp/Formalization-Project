/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Variety/FindingAffineOpens/LocalIsomorphism.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; proofs; names of modules.
-/
module

public import Preliminaries.Tags.StacksAttribute
public import SchemeTheory.MorphismsOfSchemes.Etale.Basic
public import SchemeTheory.PropertiesOfSchemes.GermInjective

/-!
# Isomorphisms of local rings and open immersions

Let `f : X ⟶ S` be locally of finite type, and let `S` be reduced with finitely many irreducible
components. If `f` induces an isomorphism of the local rings at `f x` and `x`, then `f` is an open
immersion on a neighborhood of `x`.

## Main results

* `AlgebraicGeometry.exists_isOpenImmersion_res_of_isIso_stalkMap`: the neighborhood.

## References

* [Stacks, Tag 09NH]
-/

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry

/-- If the composition of `t` with a formally unramified morphism locally of finite type is an open
immersion, then `t` is an open immersion. -/
private theorem isOpenImmersion_of_comp_of_formallyUnramified {X Y Z : Scheme.{u}} (t : X ⟶ Y)
    (f : Y ⟶ Z) [FormallyUnramified f] [LocallyOfFiniteType f] [IsOpenImmersion (t ≫ f)] :
    IsOpenImmersion t := by
  let Q : MorphismProperty Scheme.{u} := @FormallyUnramified ⊓ @LocallyOfFiniteType
  have : Q.IsStableUnderBaseChange := .inf
  have : MorphismProperty.HasOfPostcompProperty @IsOpenImmersion Q :=
    MorphismProperty.hasOfPostcompProperty_iff_le_diagonal.mpr fun _ _ f ⟨_, _⟩ ↦
      inferInstanceAs (IsOpenImmersion (pullback.diagonal f))
  exact MorphismProperty.of_postcomp (W := @IsOpenImmersion) (W' := Q) t f ⟨‹_›, ‹_›⟩ ‹_›

/-- A morphism locally of finite type that is formally unramified on the local rings at `x` is
formally unramified on a neighborhood of `x`. -/
private theorem exists_formallyUnramified_ι_comp {X S : Scheme.{u}} (f : X ⟶ S)
    [LocallyOfFiniteType f] (x : X) (h : (f.stalkMap x).hom.FormallyUnramified) :
    ∃ V : X.Opens, x ∈ V ∧ FormallyUnramified (V.ι ≫ f) := by
  obtain ⟨_, ⟨W, hW, rfl⟩, hxW, -⟩ :=
    S.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ (f x)) isOpen_univ
  obtain ⟨_, ⟨V, hV, rfl⟩, hxV, hVW⟩ :=
    X.isBasis_affineOpens.exists_subset_of_mem_open hxW (f ⁻¹ᵁ W).2
  let := (f.appLE W V hVW).hom.toAlgebra
  have : Algebra.FiniteType Γ(S, W) Γ(X, V) := f.finiteType_appLE hW hV hVW
  have : Algebra.IsUnramifiedAt Γ(S, W) (hV.primeIdealOf ⟨x, hxV⟩).asIdeal :=
    (formallyUnramified_stalkMap_iff W hW V hV hVW hxV).mp h
  obtain ⟨d, hd, hd'⟩ := Algebra.exists_unramified_of_isUnramifiedAt (R := Γ(S, W))
    (hV.primeIdealOf ⟨x, hxV⟩).asIdeal
  have e : X.basicOpen d ≤ f ⁻¹ᵁ W := (X.basicOpen_le d).trans hVW
  have := hV.isLocalization_basicOpen d
  let := (f.appLE W (X.basicOpen d) e).hom.toAlgebra
  have : IsScalarTower Γ(S, W) Γ(X, V) Γ(X, X.basicOpen d) := .of_algebraMap_eq'
    (congrArg CommRingCat.Hom.hom (f.appLE_map hVW (homOfLE (X.basicOpen_le d)).op).symm)
  have : Algebra.FormallyUnramified Γ(S, W) Γ(X, X.basicOpen d) :=
    have := hd'.formallyUnramified
    .of_equiv ((IsLocalization.algEquiv (.powers d) (Localization.Away d)
      Γ(X, X.basicOpen d)).restrictScalars Γ(S, W))
  have : FormallyUnramified (Spec.map (f.appLE W (X.basicOpen d) e)) :=
    (HasRingHomProperty.Spec_iff (P := @FormallyUnramified)).mpr
      (RingHom.formallyUnramified_algebraMap.mpr this)
  refine ⟨X.basicOpen d, ?_, ?_⟩
  · rw [← hV.fromSpec_image_basicOpen]
    exact ⟨hV.primeIdealOf ⟨x, hxV⟩, hd, hV.fromSpec_primeIdealOf ⟨x, hxV⟩⟩
  · rw [← (hV.basicOpen d).isoSpec_hom_fromSpec, Category.assoc,
      ← IsAffineOpen.SpecMap_appLE_fromSpec f hW (hV.basicOpen d) e]
    have := hW.isOpenImmersion_fromSpec
    exact MorphismProperty.comp_mem @FormallyUnramified _ _ inferInstance
      (MorphismProperty.comp_mem @FormallyUnramified _ _ ‹_› inferInstance)

/-- Let `f : X ⟶ S` be locally of finite type and induce an isomorphism of local rings at `x`, and
let some affine open neighborhood of `f x` have an injective map to the local ring at `f x`. Then
`f` has a section through `x` over an open neighborhood of `f x`. -/
private theorem exists_section_of_isIso_stalkMap {X S : Scheme.{u}} (f : X ⟶ S) (x : X)
    [LocallyOfFiniteType f] [S.IsGermInjectiveAt (f x)] [IsIso (f.stalkMap x)] :
    ∃ (W : S.Opens) (h : f x ∈ W) (g : W.toScheme ⟶ X), g ≫ f = W.ι ∧ g ⟨f x, h⟩ = x := by
  obtain ⟨W, hW, g, hg, hgf⟩ := spread_out_of_isGermInjective (𝟙 S) f (x := f x) (y := x) rfl
    (inv (f.stalkMap x)) (by simp)
  refine ⟨W, hW, g, hgf.trans (Category.comp_id _), ?_⟩
  let c := IsLocalRing.closedPoint (S.presheaf.stalk (f x))
  have hc : W.fromSpecStalkOfMem (f x) hW c = ⟨f x, hW⟩ := Subtype.ext
    ((congrArg (fun k : Spec (S.presheaf.stalk (f x)) ⟶ S ↦ k c)
      (W.fromSpecStalkOfMem_ι (f x) hW)).trans S.fromSpecStalk_closedPoint)
  rw [← hc]
  refine (congrArg (fun k : Spec (S.presheaf.stalk (f x)) ⟶ X ↦ k c) hg).symm.trans ?_
  exact (congrArg (X.fromSpecStalk x) (Spec_closedPoint (f := inv (f.stalkMap x)))).trans
    X.fromSpecStalk_closedPoint

/-- **[Stacks, Tag 09NH]** Let `f : X ⟶ S` be locally of finite type, and let `S` be reduced with
finitely many irreducible components. If `f` induces an isomorphism of local rings at `x`, then `f`
is an open immersion on an open neighborhood of `x`. -/
@[stacks 09NH]
theorem exists_isOpenImmersion_res_of_isIso_stalkMap
    {X S : Scheme.{u}} (f : X ⟶ S) (x : X)
    [IsReduced S] [LocallyOfFiniteType f]
    (hcomponents : (irreducibleComponents S).Finite)
    (hstalk : IsIso (f.stalkMap x)) :
    ∃ U : X.Opens, x ∈ U ∧ IsOpenImmersion (U.ι ≫ f) := by
  have : S.IsGermInjectiveAt (f x) :=
    ⟨exists_affineOpen_germ_injective_of_isReduced S (f x) hcomponents⟩
  obtain ⟨W, hW, g, hg, hgx⟩ := exists_section_of_isIso_stalkMap f x
  obtain ⟨V, hV, _⟩ := exists_formallyUnramified_ι_comp f x
    (.of_surjective (ConcreteCategory.bijective_of_isIso (f.stalkMap x)).2)
  let H := g ⁻¹ᵁ V
  have hj : (g ∣_ V ≫ V.ι) ≫ f = H.ι ≫ W.ι := by
    rw [morphismRestrict_ι, Category.assoc, hg]
  have : IsOpenImmersion (g ∣_ V ≫ V.ι ≫ f) := by
    rw [← Category.assoc, hj]
    infer_instance
  have := isOpenImmersion_of_comp_of_formallyUnramified (g ∣_ V) (V.ι ≫ f)
  let j := g ∣_ V ≫ V.ι
  refine ⟨j.opensRange, ⟨⟨⟨f x, hW⟩, by rwa [← hgx] at hV⟩, ?_⟩, ?_⟩
  · exact (congrArg (fun k : H.toScheme ⟶ X ↦ k _) (morphismRestrict_ι g V)).trans hgx
  · rw [← j.isoOpensRange_inv_comp, Category.assoc, hj]
    infer_instance

end AlgebraicGeometry
