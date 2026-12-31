/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Decent/FiniteSchemeFiltration/ActionRelationDescent.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import SchemeTheory.Descent.FiniteLocallyFree.FpqcLocalAtTarget
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.FiniteSchemeFiltration.ActionGroupoid
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Groupoids.FiniteFlatQuotient.FppfQuotient
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.Glueing.FppfCovering
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.OpenSiteObject
import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.UnramifiedDiagonal

/-!
# The quotient of a scheme by a free action of a finite group

Let a finite group `G` act freely on a scheme `V` of the big fppf site of `S`, and let every finite
subset of `V` lie in an affine open subscheme. The quotient `V / G` is a scheme, the morphism
`V ⟶ V / G` is finite, étale and surjective, and every `G`-invariant morphism from `V` to a sheaf on
the site descends to `V / G`.

## Main results

* `AlgebraicGeometry.Space.exists_finite_etale_quotient`: existence and universal property of the
  quotient

## References

* [Stacks Project, Tag 07S7](https://stacks.math.columbia.edu/tag/07S7)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits DCAG.Morphisms DCAG.Groupoids

universe u v

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- A section of a sheaf over the source of a surjective flat morphism `q` locally of finite
presentation descends to the target if its restrictions along any two morphisms with the same
composite with `q` agree. -/
private theorem exists_map_comp_eq_of_isSheaf {X : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    (hX : Presheaf.IsSheaf (BigFppfOver.topology B S hS) X) {V M : BigFppfOver B S hS} (q : V ⟶ M)
    (hs : Surjective ((BigFppfOver.toScheme B S hS).map q))
    (hf : Flat ((BigFppfOver.toScheme B S hS).map q))
    (hp : LocallyOfFinitePresentation ((BigFppfOver.toScheme B S hS).map q)) (w : yoneda.obj V ⟶ X)
    (hw : ∀ {Z : BigFppfOver B S hS} (p₁ p₂ : Z ⟶ V), p₁ ≫ q = p₂ ≫ q →
      X.map p₁.op (yonedaEquiv w) = X.map p₂.op (yonedaEquiv w)) :
    ∃ m : yoneda.obj M ⟶ X, yoneda.map q ≫ m = w := by
  have h := ((isSheaf_iff_isSheaf_of_type _ _).1 hX).isSheafFor (Presieve.singleton q)
    (sieve_generate_singleton_mem_topology_over_of_flat B S hS q hs hf hp)
  obtain ⟨y, hy, -⟩ := Presieve.isSheafFor_singleton.1 h (yonedaEquiv w) hw
  exact ⟨yonedaEquiv.symm y, by rw [yonedaEquiv_symm_naturality_left, hy, Equiv.symm_apply_apply]⟩

variable {B S hS} in
/-- Let `r : Z ⟶ ∐_G V` be a morphism to the action relation with components `p₁, p₂ : Z ⟶ V`. Every
point of `Z` has an open neighbourhood on which `p₁` is the composite of `p₂` and an element of `G`.
-/
private theorem exists_isOpenImmersion_comp_eq {V Z : BigFppfOver B S hS} {G : Type v} [Group G]
    [Small.{u} G]
    (a : G →* Aut V) (p₁ p₂ : Z ⟶ V)
    (r : (Over.post (X := B.obj hS) B.inclusion).obj Z ⟶
      actionRelationScheme ((Over.post B.inclusion).obj V) G)
    (h₁ : r ≫ actionRelationTarget _ G (((Over.post B.inclusion).mapAut V).comp a) =
      (Over.post B.inclusion).map p₁)
    (h₂ : r ≫ actionRelationSource _ G = (Over.post B.inclusion).map p₂)
    (z : (BigFppfOver.toScheme B S hS).obj Z) :
    ∃ (W : BigFppfOver B S hS) (j : W ⟶ Z),
      _root_.AlgebraicGeometry.IsOpenImmersion ((BigFppfOver.toScheme B S hS).map j) ∧
      z ∈ Set.range ((BigFppfOver.toScheme B S hS).map j) ∧ ∃ g, j ≫ p₁ = j ≫ p₂ ≫
        (a g).asIso.hom := by
  obtain ⟨g, y, hy⟩ := exists_ι_actionRelationScheme_eq _ G (r.left z)
  have := isOpenImmersion_ι_actionRelationScheme ((Over.post (X := B.obj hS) B.inclusion).obj V) G g
  let i := (Sigma.ι (fun _ : G ↦ (Over.post (X := B.obj hS) B.inclusion).obj V) g).left
  let O : ((BigFppfOver.toScheme B S hS).obj Z).Opens := r.left ⁻¹ᵁ i.opensRange
  let l := IsOpenImmersion.lift i (O.ι ≫ r.left) (by
    rintro _ ⟨x, rfl⟩
    exact x.2)
  have hl : l ≫ i = O.ι ≫ r.left := IsOpenImmersion.lift_fac _ _ _
  have hs : O.ι ≫ (BigFppfOver.toScheme B S hS).map p₂ = l := by
    have := congrArg (fun k ↦ O.ι ≫ k.left) h₂
    refine this.symm.trans ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) hl.symm).trans
      ((Category.assoc _ _ _).trans ?_)))
    exact (congrArg (l ≫ ·) (congrArg Over.Hom.left (ι_comp_actionRelationSource _ G g))).trans
      (Category.comp_id l)
  have ht : O.ι ≫ (BigFppfOver.toScheme B S hS).map p₁ =
      l ≫ (BigFppfOver.toScheme B S hS).map (a g).asIso.hom := by
    have := congrArg (fun k ↦ O.ι ≫ k.left) h₁
    refine this.symm.trans ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) hl.symm).trans
      ((Category.assoc _ _ _).trans ?_)))
    exact congrArg (l ≫ ·) (congrArg Over.Hom.left (ι_comp_actionRelationTarget _ G _ g))
  refine ⟨openSiteObject B S hS Z O, openSiteObjectHom B S hS Z O,
    inferInstanceAs (_root_.AlgebraicGeometry.IsOpenImmersion O.ι), ⟨⟨z, y, hy⟩, rfl⟩, g,
    (BigFppfOver.toScheme B S hS).map_injective ?_⟩
  rw [Functor.map_comp, Functor.map_comp, Functor.map_comp, ← Category.assoc]
  exact ht.trans (congrArg (· ≫ _) hs.symm)

/-- The action relation of an action with free fixed residue fields is an equivalence relation with
étale second projection. -/
private theorem isEquivalenceRelation_and_etale_target {S : Scheme.{u}} (U : Over S) {G : Type v}
    [Group G] [Small.{u} G] (a : G →* Aut U)
    (ha : ActsNontriviallyOnFixedResidueFields U G a) :
    IsEquivalenceRelation (actionRelationTarget U G a) (actionRelationSource U G) ∧
      Etale (actionRelationTarget U G a).left := by
  have h := actionRelation_isEtaleEquivalenceRelation U G a ha
  have hs : (actionRelation U G a).source = actionRelationSource U G := by
    simp [actionRelation, PreRelation.source]
  have ht : (actionRelation U G a).target = actionRelationTarget U G a := by
    simp [actionRelation, PreRelation.target]
  exact ⟨ht ▸ hs ▸ h.isEquivalenceRelation, ht ▸ h.etale_target⟩

variable {B S hS} in
/-- Let `w` be a `G`-invariant morphism from `V` to a sheaf. Two morphisms `p₁, p₂ : Z ⟶ V` that are
the components of a morphism to the action relation have the same composite with `w`. -/
private theorem map_comp_eq_of_isInvariant {V Z : BigFppfOver B S hS} {G : Type v} [Group G]
    [Small.{u} G] (a : G →* Aut V) {X : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    (hX : Presheaf.IsSheaf (BigFppfOver.topology B S hS) X) (w : yoneda.obj V ⟶ X)
    (hw : ∀ g, yoneda.map (a g).asIso.hom ≫ w = w) (p₁ p₂ : Z ⟶ V)
    (r : (Over.post (X := B.obj hS) B.inclusion).obj Z ⟶
      actionRelationScheme ((Over.post B.inclusion).obj V) G)
    (h₁ : r ≫ actionRelationTarget _ G (((Over.post B.inclusion).mapAut V).comp a) =
      (Over.post B.inclusion).map p₁)
    (h₂ : r ≫ actionRelationSource _ G = (Over.post B.inclusion).map p₂) :
    yoneda.map p₁ ≫ w = yoneda.map p₂ ≫ w := by
  choose W j hj hz g hg using exists_isOpenImmersion_comp_eq a p₁ p₂ r h₁ h₂
  refine yonedaEquiv.injective ?_
  refine (((isSheaf_iff_isSheaf_of_type _ _).1 hX).isSheafFor (Presieve.ofArrows W j)
    (generate_ofArrows_mem_topology_of_openCover B S hS W j hj fun z ↦
      ⟨z, hz z⟩)).isSeparatedFor.ext ?_
  rintro _ _ ⟨z⟩
  rw [yonedaEquiv_naturality, yonedaEquiv_naturality, ← Category.assoc, ← Category.assoc,
    ← Functor.map_comp, ← Functor.map_comp, hg, ← Category.assoc, Functor.map_comp, Category.assoc,
    hw]

/-- Let a finite group `G` act on a scheme `V` of the site, freely on the morphisms from nonempty
schemes to `V`, and let every finite subset of `V` lie in an affine open subscheme. There is a
finite étale surjective morphism `π : V ⟶ M` of schemes over `S` whose kernel pair is the action
relation. -/
private theorem exists_isPullback_actionRelation {V : BigFppfOver B S hS} {G : Type v} [Group G]
    [Finite G]
    (a : G →* Aut V)
    (hfree : ∀ (T : BigFppfOver B S hS) (g : T ⟶ V),
      Nonempty ((BigFppfOver.toScheme B S hS).obj T) →
        Function.Injective fun σ ↦ g ≫ (a σ).asIso.hom)
    (haff : ∀ E : Set ((BigFppfOver.toScheme B S hS).obj V), E.Finite →
      ∃ O : ((BigFppfOver.toScheme B S hS).obj V).Opens, IsAffineOpen O ∧ E ⊆ O) :
    ∃ (M : Over S) (π : (Over.post (X := B.obj hS) B.inclusion).obj V ⟶ M),
      B.Contains M.left ∧ _root_.AlgebraicGeometry.IsFinite π.left ∧ Etale π.left ∧
      Surjective π.left ∧ LocallyOfFinitePresentation π.left ∧
      IsPullback (actionRelationTarget.{u, v} _ G (((Over.post B.inclusion).mapAut V).comp a))
        (actionRelationSource.{u, v} _ G) π π := by
  obtain ⟨heq, het⟩ := isEquivalenceRelation_and_etale_target.{u, v}
    ((Over.post (X := B.obj hS) B.inclusion).obj V) (((Over.post B.inclusion).mapAut V).comp a)
    (actsNontriviallyOnFixedResidueFields_of_injective B S hS V G a hfree)
  obtain ⟨M, π, hsize, hπ, hπs, hpb⟩ :=
    GroupoidScheme.exists_schemeQuotient_of_isFiniteLocallyFree_relation B S hS _ _
      (isFiniteLocallyFree_actionRelationTarget.{u, v} _ G _)
      (isFiniteLocallyFree_actionRelationSource.{u, v} _ G) heq V.left.2 haff
  obtain ⟨hfin, hflat, hfp⟩ :=
    (isFiniteLocallyFree_iff_isFinite_flat_locallyOfFinitePresentation π.left).1 hπ
  exact ⟨M, π, hsize.trans_lt V.left.2, hfin, MorphismProperty.of_isPullback_of_descendsAlong
    (hpb.map (Over.forget S)) (show (@Surjective.{u} ⊓ @Flat.{u} ⊓ @QuasiCompact.{u} :
      MorphismProperty Scheme.{u}) π.left from ⟨⟨hπs, hflat⟩, inferInstance⟩) het, hπs, hfp, hpb⟩

/-- Let a finite group `G` act on a scheme `V` of the big fppf site of `S`, freely on the morphisms
from nonempty schemes to `V`, and let every finite subset of `V` lie in an affine open subscheme.
There is a finite étale surjective `G`-invariant morphism `q : V ⟶ M` through which every
`G`-invariant morphism from `V` to a sheaf factors. -/
@[stacks 07S7 "for a free action"]
theorem exists_finite_etale_quotient {V : BigFppfOver B S hS} {G : Type v} [Group G] [Finite G]
    (a : G →* Aut V)
    (hfree : ∀ (T : BigFppfOver B S hS) (g : T ⟶ V),
      Nonempty ((BigFppfOver.toScheme B S hS).obj T) →
        Function.Injective fun σ ↦ g ≫ (a σ).asIso.hom)
    (haff : ∀ E : Set ((BigFppfOver.toScheme B S hS).obj V), E.Finite →
      ∃ O : ((BigFppfOver.toScheme B S hS).obj V).Opens, IsAffineOpen O ∧ E ⊆ O) :
    ∃ (M : BigFppfOver B S hS) (q : V ⟶ M),
      _root_.AlgebraicGeometry.IsFinite ((BigFppfOver.toScheme B S hS).map q) ∧
      Etale ((BigFppfOver.toScheme B S hS).map q) ∧
      Surjective ((BigFppfOver.toScheme B S hS).map q) ∧
      (∀ g, (a g).asIso.hom ≫ q = q) ∧
      ∀ X : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u, Presheaf.IsSheaf (BigFppfOver.topology B S hS) X →
        ∀ w : yoneda.obj V ⟶ X, (∀ g, yoneda.map (a g).asIso.hom ≫ w = w) →
          ∃ m : yoneda.obj M ⟶ X, yoneda.map q ≫ m = w := by
  let H : BigFppfOver B S hS ⥤ Over S := Over.post (X := B.obj hS) B.inclusion
  have : H.Full := inferInstanceAs (Over.post (X := B.obj hS) B.inclusion).Full
  have : H.Faithful := inferInstanceAs (Over.post (X := B.obj hS) B.inclusion).Faithful
  obtain ⟨M, π, hM, hfin, hetale, hπs, hfp, hpb⟩ :=
    exists_isPullback_actionRelation B S hS a hfree haff
  let M' : BigFppfOver B S hS := Over.mk (⟨M.hom⟩ : B.obj hM ⟶ B.obj hS)
  let q : V ⟶ M' := H.preimage (Y := M') π
  have hq : H.map q = π := H.map_preimage (Y := M') π
  have hq' : (BigFppfOver.toScheme B S hS).map q = π.left := congrArg (·.left) hq
  refine ⟨M', q, hq' ▸ hfin, hq' ▸ hetale, hq' ▸ hπs, fun g ↦ H.map_injective ?_,
    fun X hX w hw ↦ ?_⟩
  · have h := congrArg
      (Sigma.ι (fun _ : G ↦ (Over.post (X := B.obj hS) B.inclusion).obj V) g ≫ ·) hpb.w
    simp only [← Category.assoc, ι_comp_actionRelationTarget, ι_comp_actionRelationSource,
      Category.id_comp] at h
    rw [Functor.map_comp, hq]
    exact h
  · refine exists_map_comp_eq_of_isSheaf B S hS hX q (hq' ▸ hπs) (hq' ▸ inferInstance)
      (hq' ▸ hfp) w fun {Z} p₁ p₂ hp ↦ ?_
    have hp' : H.map p₁ ≫ π = H.map p₂ ≫ π := by rw [← hq, ← H.map_comp, ← H.map_comp, hp]
    rw [yonedaEquiv_naturality, yonedaEquiv_naturality, map_comp_eq_of_isInvariant a hX w hw p₁ p₂
      (hpb.lift _ _ hp') (hpb.lift_fst _ _ hp') (hpb.lift_snd _ _ hp')]

end AlgebraicGeometry.Space

end
