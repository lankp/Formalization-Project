/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Morphisms/EtaleNeighbourhood/Henselization.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to what this library needs;
names of modules, docstrings and proofs.
-/
module

public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import Preliminaries.CommutativeAlgebra.Etale.FinitelyPresentable
public import Preliminaries.CommutativeAlgebra.Etale.IndEtaleUniverse
public import Preliminaries.CommutativeAlgebra.Henselian.Henselization.Basic
public import Preliminaries.CommutativeAlgebra.Henselian.HenselizationUniversalProperty
public import SchemeTheory.MoreOnMorphisms.Refinement
public import SchemeTheory.Schemes.ResidueFieldMapPullback
import SchemeTheory.MoreOnMorphisms.Flatness.FiniteNeighborhood
import SchemeTheory.MoreOnMorphisms.Thickenings

/-!
# The category of elementary étale neighbourhoods

## Main definitions

* `AlgebraicGeometry.ElementaryEtaleNeighborhood`: the category of elementary étale neighbourhoods
  of `(S, s)`.

## Main results

* `AlgebraicGeometry.instIsFilteredOppositeElementaryEtaleNeighborhood`: its opposite category is
  filtered.

## References

* [Stacks Project, Tag 05KS](05KS)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite

universe u v w

namespace AlgebraicGeometry

/-- The structure morphism of an elementary étale neighbourhood induces an isomorphism of the
residue fields at the distinguished point. -/
lemma toBase_residueFieldMap_isIso_of_elementary
    {S : Scheme.{u}} {s : S} (U : EtaleNeighborhood S s)
    (hU : U.IsElementary) : IsIso (U.toBase.residueFieldMap U.point) :=
  U.isElementary_iff.mp hU

/-- A point of the fibre product of two elementary étale neighbourhoods over the distinguished
points makes it an elementary étale neighbourhood. -/
private lemma elementary_pullback {S : Scheme.{u}} {s : S}
    (U V : EtaleNeighborhood S s)
    (hU : U.IsElementary) (hV : V.IsElementary)
    (z : (Limits.pullback U.toBase V.toBase : Scheme).carrier)
    (hzU : (Limits.pullback.fst U.toBase V.toBase) z = U.point)
    (hzV : (Limits.pullback.snd U.toBase V.toBase) z = V.point) :
    (⟨Limits.pullback U.toBase V.toBase, z,
      Limits.pullback.fst U.toBase V.toBase ≫ U.toBase,
      by simpa only [Scheme.Hom.comp_apply, hzU] using U.map_point⟩ :
      EtaleNeighborhood S s).IsElementary := by
  have hfst : IsIso ((Limits.pullback.fst U.toBase V.toBase).residueFieldMap z) :=
    DCAG.Flatness.pullback_fst_residueFieldMap_isIso_of_elementary U.toBase s V hV z hzV
  have hbase : IsIso (U.toBase.residueFieldMap ((Limits.pullback.fst U.toBase V.toBase) z)) := by
    rw [hzU]
    exact U.isElementary_iff.mp hU
  rw [EtaleNeighborhood.isElementary_iff, Scheme.residueFieldMap_comp]
  exact IsIso.comp_isIso' hbase hfst

/-- A morphism of étale neighbourhoods is compatible with the maps of residue fields. -/
private lemma residueFieldMap_naturality {S : Scheme.{u}} {s : S}
    (U V : EtaleNeighborhood S s) (h : U ⟶ V) :
    U.residueFieldMap = V.residueFieldMap ≫
      (V.scheme.residueFieldCongr h.map_point).inv ≫
        h.hom.residueFieldMap U.point := by
  apply Spec.map_injective
  rw [← cancel_mono (S.fromSpecResidueField s), Spec.map_comp, Category.assoc]
  exact (specMap_residueFieldCongr_inv_residueFieldMap U.toBase U.map_point).trans
    ((congrArg (U.scheme.fromSpecResidueField U.point ≫ ·) h.over.symm).trans
      ((Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ V.toBase)
          (specMap_residueFieldCongr_inv_residueFieldMap h.hom h.map_point).symm).trans
          ((Category.assoc _ _ _).trans (congrArg (Spec.map _ ≫ ·)
            (specMap_residueFieldCongr_inv_residueFieldMap V.toBase V.map_point).symm)))))

/-- The category of elementary étale neighbourhoods of `(S, s)`. -/
abbrev ElementaryEtaleNeighborhood (S : Scheme.{u}) (s : S) :=
  CategoryTheory.ObjectProperty.FullSubcategory
    (fun U : EtaleNeighborhood S s ↦
      EtaleNeighborhood.IsElementary U)

/-- Two elementary étale neighbourhoods have a common refinement. -/
private lemma exists_elementary_common_refinement {S : Scheme.{u}} {s : S}
    (U V : ElementaryEtaleNeighborhood S s) :
    ∃ W : ElementaryEtaleNeighborhood S s, Nonempty ((W ⟶ U) × (W ⟶ V)) := by
  obtain ⟨z, hzU, hzV⟩ := Scheme.Pullback.exists_preimage_pullback
    (f := U.obj.toBase) (g := V.obj.toBase) U.obj.point V.obj.point
      (U.obj.map_point.trans V.obj.map_point.symm)
  exact ⟨⟨_, elementary_pullback U.obj V.obj U.property V.property z hzU hzV⟩,
    ⟨⟨Limits.pullback.fst U.obj.toBase V.obj.toBase, rfl, hzU⟩⟩,
    ⟨⟨Limits.pullback.snd U.obj.toBase V.obj.toBase,
      (Limits.pullback.condition (f := U.obj.toBase) (g := V.obj.toBase)).symm, hzV⟩⟩⟩

/-- Let `f, g : U ⟶ V` over `S`, with `V` étale over `S`, agree on `Spec κ(x)`.  Then they agree on
an open neighbourhood of `x`. -/
private lemma exists_isOpenImmersion_comp_eq {U V S : Scheme.{u}} (f g : U ⟶ V) (v : V ⟶ S)
    [Etale v] (h : f ≫ v = g ≫ v) (x : U)
    (hx : U.fromSpecResidueField x ≫ f = U.fromSpecResidueField x ≫ g) :
    ∃ (P : Scheme.{u}) (j : P ⟶ U) (z : P), IsOpenImmersion j ∧ j z = x ∧ j ≫ f = j ≫ g := by
  let q := Limits.pullback.lift f g h
  let δ := Limits.pullback.diagonal v
  have hq : q x = δ (f x) := by
    have hδ : U.fromSpecResidueField x ≫ q = (U.fromSpecResidueField x ≫ f) ≫ δ := by
      apply Limits.pullback.hom_ext <;> simp [q, δ, hx]
    simpa [Scheme.Hom.comp_apply] using
      congrArg (fun k : Spec (U.residueField x) ⟶ _ ↦ k default) hδ
  obtain ⟨z, hz, -⟩ := Scheme.Pullback.exists_preimage_pullback (f := q) (g := δ) x (f x) hq
  have h₁ : Limits.pullback.fst q δ ≫ f = Limits.pullback.snd q δ := by
    simpa [q, δ] using Limits.pullback.condition (f := q) (g := δ) =≫ Limits.pullback.fst v v
  have h₂ : Limits.pullback.fst q δ ≫ g = Limits.pullback.snd q δ := by
    simpa [q, δ] using Limits.pullback.condition (f := q) (g := δ) =≫ Limits.pullback.snd v v
  exact ⟨_, Limits.pullback.fst q δ, z, inferInstance, hz, h₁.trans h₂.symm⟩

/-- Two morphisms of étale neighbourhoods with the same map of residue fields are equalized by an
elementary refinement of the source, if the source is elementary. -/
private lemma exists_elementary_equalizing_refinement {S : Scheme.{u}} {s : S}
    {U V : EtaleNeighborhood S s} (hU : U.IsElementary)
    (f g : U ⟶ V)
    (hκ : (V.scheme.residueFieldCongr f.map_point).inv ≫
        f.hom.residueFieldMap U.point =
      (V.scheme.residueFieldCongr g.map_point).inv ≫
        g.hom.residueFieldMap U.point) :
    ∃ W : EtaleNeighborhood S s, ∃ h : W ⟶ U,
      h ≫ f = h ≫ g ∧ W.IsElementary := by
  obtain ⟨P, j, z, _, hz, hj⟩ := exists_isOpenImmersion_comp_eq f.hom g.hom V.toBase
    (f.over.trans g.over.symm) U.point (fromSpecResidueField_comp_eq f g hκ)
  let W : EtaleNeighborhood S s := ⟨P, z, j ≫ U.toBase, by simp [hz, U.map_point]⟩
  have : IsIso (U.toBase.residueFieldMap (j z)) := by
    rw [hz]
    exact U.isElementary_iff.mp hU
  refine ⟨W, ⟨j, rfl, hz⟩, EtaleNeighborhood.Hom.ext hj, W.isElementary_iff.mpr ?_⟩
  change IsIso ((j ≫ U.toBase).residueFieldMap z)
  rw [Scheme.residueFieldMap_comp]
  exact IsIso.comp_isIso' this inferInstance

attribute [local instance] Cardinal.fact_isRegular_aleph0

/-- The opposite of the category of elementary étale neighbourhoods of `(S, s)` is filtered.  See
also [EGA IV, 18.6.3]. -/
@[stacks 05KS "the indexing category is filtered",
  stacks 04HY "the henselization is the colimit of O(U) over the étale neighbourhoods with κ(s)"]
instance instIsFilteredOppositeElementaryEtaleNeighborhood
    (S : Scheme.{u}) (s : S) :
    IsFiltered (ElementaryEtaleNeighborhood S s)ᵒᵖ := by
  let C := ElementaryEtaleNeighborhood S s
  have : IsCofiltered C := {
    nonempty := ⟨⟨EtaleNeighborhood.self S s, EtaleNeighborhood.isElementary_self S s⟩⟩
    cone_objs U V := by
      obtain ⟨W, ⟨f, g⟩⟩ := exists_elementary_common_refinement U V
      exact ⟨W, f, g, trivial⟩
    cone_maps U V f g := by
      have : IsIso V.obj.residueFieldMap := V.property
      let f₀ : EtaleNeighborhood.Hom U.obj V.obj := f.hom
      let g₀ : EtaleNeighborhood.Hom U.obj V.obj := g.hom
      have hf := residueFieldMap_naturality U.obj V.obj f₀
      have hg := residueFieldMap_naturality U.obj V.obj g₀
      have hκ : (V.obj.scheme.residueFieldCongr f₀.map_point).inv ≫
          f₀.hom.residueFieldMap U.obj.point =
        (V.obj.scheme.residueFieldCongr g₀.map_point).inv ≫
          g₀.hom.residueFieldMap U.obj.point :=
        (cancel_epi V.obj.residueFieldMap).1 (hf.symm.trans hg)
      obtain ⟨W, h, hfg, hW⟩ :=
        exists_elementary_equalizing_refinement U.property f₀ g₀ hκ
      refine ⟨⟨W, hW⟩, ⟨h⟩, ?_⟩
      apply InducedCategory.hom_ext
      change h ≫ f.hom = h ≫ g.hom
      exact hfg
  }
  exact (isFiltered_op_iff_isCofiltered C).2 inferInstance

end AlgebraicGeometry
