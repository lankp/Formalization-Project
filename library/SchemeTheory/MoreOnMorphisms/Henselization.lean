/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Morphisms/EtaleNeighbourhood/Henselization.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Category.Ring.FinitePresentation
public import SchemeTheory.MoreOnMorphisms.Flatness.EtaleNeighborhood
public import SchemeTheory.MoreOnMorphisms.Refinement
public import SchemeTheory.Schemes.BaseChange.Points
public import Preliminaries.CommutativeAlgebra.Etale.IndEtaleUniverse
public import Preliminaries.Tags.StacksAttribute
public import Preliminaries.CommutativeAlgebra.Henselian.HenselizationUniversalProperty
public import Preliminaries.CommutativeAlgebra.Henselian.Henselization.Defs
public import Preliminaries.CommutativeAlgebra.Etale.FinitelyPresentable
public import Preliminaries.CommutativeAlgebra.Henselian.Henselization.Basic
public import SchemeTheory.Schemes.ResidueFieldMapFromSpec
public import SchemeTheory.Schemes.ResidueFieldMapPullback
import SchemeTheory.MoreOnMorphisms.Flatness.FiniteNeighborhood

/-!
# Henselizations as colimits of elementary étale neighbourhoods

For a point `s` of a scheme `S`, the henselization of the local ring at `s` is the filtered
colimit of the rings of global sections of the elementary étale neighbourhoods of `(S, s)`. The
indexing category is the opposite of the category of elementary étale neighbourhoods, which is
cofiltered because two neighbourhoods are dominated by their fibre product and two morphisms of
neighbourhoods inducing the same map of residue fields are equalized after a refinement.

## Main definitions

* `AlgebraicGeometry.ElementaryEtaleNeighborhood` is the full subcategory of elementary étale
  neighbourhoods.
* `AlgebraicGeometry.IsOverStalk` says that a map out of the global sections of a neighbourhood
  factors through its local ring at the distinguished point by a local homomorphism over the
  local ring of `S`.

## Main results

* `AlgebraicGeometry.instIsFilteredOppositeElementaryEtaleNeighborhood`: the opposite category of
  elementary étale neighbourhoods is filtered.

## Implementation notes

The colimit is expressed by its canonical cocone with vertex an arbitrary model `Rh` of the
henselization. Each leg factors through the local ring at the distinguished point by a local
homomorphism over the local ring of `S`. The residue-field condition specifies the distinguished
point and its residue-field identification. Requiring the local-ring factorization, rather than
the residue condition alone, pins the maps relative to `S`: a residue condition on maps of bare
rings would also allow automorphisms of `Rh` fixing its residue field. The indexing category is
explicitly the opposite of the category of étale neighbourhoods of Tag 02LE.

## References

* [Stacks Project, Tag 05KS](https://stacks.math.columbia.edu/tag/05KS)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite

universe u v w

namespace AlgebraicGeometry

/-- For an elementary étale neighbourhood the residue field map of the structure morphism at the
distinguished point is an isomorphism. -/
lemma toBase_residueFieldMap_isIso_of_elementary
    {S : Scheme.{u}} {s : S} (U : EtaleNeighborhood S s)
    (hU : U.IsElementary) : IsIso (U.toBase.residueFieldMap U.point) := by
  have : IsIso ((S.residueFieldCongr U.map_point).inv ≫
      U.toBase.residueFieldMap U.point) := hU
  exact IsIso.of_isIso_comp_left ((S.residueFieldCongr U.map_point).inv)
    (U.toBase.residueFieldMap U.point)

private lemma elementary_of_toBase_residueFieldMap_isIso
    {S : Scheme.{u}} {s : S} (U : EtaleNeighborhood S s)
    (hU : IsIso (U.toBase.residueFieldMap U.point)) : U.IsElementary := by
  dsimp [EtaleNeighborhood.IsElementary,
    EtaleNeighborhood.residueFieldMap]
  let : IsIso (U.toBase.residueFieldMap U.point) := hU
  infer_instance

private alias pullback_fst_residueFieldMap_isIso_of_elementary :=
  DCAG.Flatness.pullback_fst_residueFieldMap_isIso_of_elementary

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
    pullback_fst_residueFieldMap_isIso_of_elementary U.toBase s V hV z hzV
  have hbase' : IsIso (U.toBase.residueFieldMap
      ((Limits.pullback.fst U.toBase V.toBase) z)) := by
    rw [hzU]
    exact toBase_residueFieldMap_isIso_of_elementary U hU
  have hcomp : IsIso ((Limits.pullback.fst U.toBase V.toBase ≫ U.toBase).residueFieldMap z) := by
    rw [Scheme.residueFieldMap_comp]
    exact IsIso.comp_isIso' hbase' hfst
  exact elementary_of_toBase_residueFieldMap_isIso
    ⟨Limits.pullback U.toBase V.toBase, z, Limits.pullback.fst U.toBase V.toBase ≫ U.toBase,
      by simpa only [Scheme.Hom.comp_apply, hzU] using U.map_point⟩ hcomp

private lemma residueFieldMap_naturality {S : Scheme.{u}} {s : S}
    (U V : EtaleNeighborhood S s) (h : U ⟶ V) :
    U.residueFieldMap = V.residueFieldMap ≫
      (V.scheme.residueFieldCongr h.map_point).inv ≫
        h.hom.residueFieldMap U.point := by
  let eS := congrArg V.toBase h.map_point
  let c := S.residueFieldCongr eS
  let d := V.scheme.residueFieldCongr h.map_point
  have hpoint : V.toBase (h.hom U.point) = U.toBase U.point := by
    have hp := congrArg (fun k : U.scheme ⟶ S => k U.point) h.over
    simpa only [Scheme.Hom.comp_apply] using hp
  have he : eS.trans V.map_point = hpoint.trans U.map_point :=
    Subsingleton.elim _ _
  have htransport : V.toBase.residueFieldMap V.point ≫ d.inv =
      c.inv ≫ V.toBase.residueFieldMap (h.hom U.point) := by
    have hcd : V.toBase.residueFieldMap (h.hom U.point) ≫ d.hom =
        c.hom ≫ V.toBase.residueFieldMap V.point :=
      Scheme.Hom.residueFieldMap_congr' h.map_point
    calc
      _ = c.inv ≫ (c.hom ≫ V.toBase.residueFieldMap V.point) ≫ d.inv := by
        simp [Category.assoc]
      _ = c.inv ≫ (V.toBase.residueFieldMap (h.hom U.point) ≫ d.hom) ≫ d.inv := by
        rw [← hcd]
      _ = _ := by simp [Category.assoc]
  have hprefix : (S.residueFieldCongr V.map_point).inv ≫ c.inv =
      (S.residueFieldCongr U.map_point).inv ≫
        (S.residueFieldCongr hpoint).inv := by
    calc
      _ = (c ≪≫ S.residueFieldCongr V.map_point).inv := by simp [c]
      _ = (S.residueFieldCongr (eS.trans V.map_point)).inv := by
        rw [Scheme.residueFieldCongr_trans]
      _ = (S.residueFieldCongr (hpoint.trans U.map_point)).inv := by rw [he]
      _ = _ := by simp
  have hcomp : (h.hom ≫ V.toBase).residueFieldMap U.point =
      (S.residueFieldCongr hpoint).hom ≫ U.toBase.residueFieldMap U.point :=
    Scheme.Hom.residueFieldMap_congr h.over U.point
  dsimp [EtaleNeighborhood.residueFieldMap]
  calc
    _ = (S.residueFieldCongr U.map_point).inv ≫ (S.residueFieldCongr hpoint).inv ≫
        (h.hom ≫ V.toBase).residueFieldMap U.point := by
      rw [hcomp]
      simp
    _ = (S.residueFieldCongr U.map_point).inv ≫ (S.residueFieldCongr hpoint).inv ≫
        V.toBase.residueFieldMap (h.hom U.point) ≫ h.hom.residueFieldMap U.point := by
      rw [Scheme.residueFieldMap_comp]
    _ = (S.residueFieldCongr V.map_point).inv ≫ V.toBase.residueFieldMap V.point ≫
        d.inv ≫ h.hom.residueFieldMap U.point := by
      calc
        _ = ((S.residueFieldCongr U.map_point).inv ≫
            (S.residueFieldCongr hpoint).inv) ≫
              (V.toBase.residueFieldMap (h.hom U.point) ≫ h.hom.residueFieldMap U.point) := by
          simp
        _ = ((S.residueFieldCongr V.map_point).inv ≫ c.inv) ≫
              (V.toBase.residueFieldMap (h.hom U.point) ≫ h.hom.residueFieldMap U.point) := by
          rw [hprefix.symm]
        _ = ((S.residueFieldCongr V.map_point).inv ≫
              (V.toBase.residueFieldMap V.point ≫ d.inv)) ≫
                h.hom.residueFieldMap U.point := by
          calc
            _ = (S.residueFieldCongr V.map_point).inv ≫
                (c.inv ≫ V.toBase.residueFieldMap (h.hom U.point)) ≫
                  h.hom.residueFieldMap U.point := by simp [Category.assoc]
            _ = (S.residueFieldCongr V.map_point).inv ≫
                (V.toBase.residueFieldMap V.point ≫ d.inv) ≫
                  h.hom.residueFieldMap U.point := by rw [htransport.symm]
        _ = _ := by simp [Category.assoc]

/-- The category of elementary étale neighborhoods of a pointed scheme. -/
abbrev ElementaryEtaleNeighborhood (S : Scheme.{u}) (s : S) :=
  CategoryTheory.ObjectProperty.FullSubcategory
    (fun U : EtaleNeighborhood S s ↦
      EtaleNeighborhood.IsElementary U)

private lemma exists_elementary_common_refinement {S : Scheme.{u}} {s : S}
    (U V : ElementaryEtaleNeighborhood S s) :
    ∃ W : ElementaryEtaleNeighborhood S s, Nonempty ((W ⟶ U) × (W ⟶ V)) := by
  obtain ⟨z, hzU, hzV⟩ := Scheme.Pullback.exists_preimage_pullback
    (f := U.obj.toBase) (g := V.obj.toBase) U.obj.point V.obj.point
      (U.obj.map_point.trans V.obj.map_point.symm)
  let W₀ : EtaleNeighborhood S s :=
    ⟨Limits.pullback U.obj.toBase V.obj.toBase, z,
      Limits.pullback.fst U.obj.toBase V.obj.toBase ≫ U.obj.toBase,
      by simpa only [Scheme.Hom.comp_apply, hzU] using U.obj.map_point⟩
  have hW₀ : W₀.IsElementary :=
    elementary_pullback U.obj V.obj U.property V.property z hzU hzV
  let W : ElementaryEtaleNeighborhood S s := ⟨W₀, hW₀⟩
  refine ⟨W, ⟨?_, ?_⟩⟩
  · exact ⟨⟨Limits.pullback.fst U.obj.toBase V.obj.toBase, rfl, hzU⟩⟩
  · exact ⟨⟨Limits.pullback.snd U.obj.toBase V.obj.toBase,
      (Limits.pullback.condition (f := U.obj.toBase) (g := V.obj.toBase)).symm, hzV⟩⟩

-- The pointwise residue-field comparison uses a large dependent Spec equivalence.
private lemma exists_elementary_equalizing_refinement {S : Scheme.{u}} {s : S}
    {U V : EtaleNeighborhood S s} (hU : U.IsElementary)
    (f g : U ⟶ V)
    (hκ : (V.scheme.residueFieldCongr f.map_point).inv ≫
        f.hom.residueFieldMap U.point =
      (V.scheme.residueFieldCongr g.map_point).inv ≫
        g.hom.residueFieldMap U.point) :
    ∃ W : EtaleNeighborhood S s, ∃ h : W ⟶ U,
      h ≫ f = h ≫ g ∧ W.IsElementary := by
  let i : Spec (.of (↑(U.scheme.residueField U.point))) ⟶ U.scheme :=
    U.scheme.fromSpecResidueField U.point
  let p₀ : Spec (U.scheme.residueField U.point) := default
  have hipoint : i p₀ = U.point := Scheme.fromSpecResidueField_apply U.point p₀
  have hfg : i ≫ f.hom = i ≫ g.hom := fromSpecResidueField_comp_eq f g hκ
  let D := Limits.pullback V.toBase V.toBase
  let q : U.scheme ⟶ D := Limits.pullback.lift (f := V.toBase) (g := V.toBase)
    f.hom g.hom (f.over.trans g.over.symm)
  have hqfst : q ≫ Limits.pullback.fst V.toBase V.toBase = f.hom :=
    Limits.pullback.lift_fst _ _ _
  have hqsnd : q ≫ Limits.pullback.snd V.toBase V.toBase = g.hom :=
    Limits.pullback.lift_snd _ _ _
  have hfac : i ≫ q = (i ≫ f.hom) ≫ Limits.pullback.diagonal V.toBase := by
    apply Limits.pullback.hom_ext <;> cat_disch
  have hqpoint : q U.point = Limits.pullback.diagonal V.toBase V.point := by
    have hp := congrArg (fun k : Spec (.of (U.scheme.residueField U.point)) ⟶ D => k p₀) hfac
    simpa only [Scheme.Hom.comp_apply, hipoint, f.map_point] using hp
  let : Etale q := by
    apply MorphismProperty.of_postcomp (W := @Etale) (W' := @Etale)
      q (Limits.pullback.fst V.toBase V.toBase ≫ V.toBase)
    · infer_instance
    · simpa only [← Category.assoc, hqfst, f.over] using
        (inferInstance : Etale U.toBase)
  have : Etale (Limits.pullback.diagonal V.toBase) := by infer_instance
  have : IsOpenImmersion (Limits.pullback.diagonal V.toBase) := by infer_instance
  let P := Limits.pullback q (Limits.pullback.diagonal V.toBase)
  obtain ⟨z, hzU, hzV⟩ := Scheme.Pullback.exists_preimage_pullback
    (f := q) (g := Limits.pullback.diagonal V.toBase) U.point V.point hqpoint
  let W : EtaleNeighborhood S s :=
    ⟨P, z, Limits.pullback.fst q (Limits.pullback.diagonal V.toBase) ≫ U.toBase,
      by
        change U.toBase ((Limits.pullback.fst q (Limits.pullback.diagonal V.toBase)) z) = s
        rw [hzU]
        exact U.map_point⟩
  let h : W ⟶ U := ⟨Limits.pullback.fst q (Limits.pullback.diagonal V.toBase), rfl, hzU⟩
  have hfg' : h ≫ f = h ≫ g := by
    apply EtaleNeighborhood.Hom.ext
    change Limits.pullback.fst q (Limits.pullback.diagonal V.toBase) ≫ f.hom =
      Limits.pullback.fst q (Limits.pullback.diagonal V.toBase) ≫ g.hom
    simp only [← hqfst, ← hqsnd, ← Category.assoc]
    rw [Limits.pullback.condition]
    simp
  have : IsOpenImmersion h.hom := by
    dsimp [h]
    infer_instance
  have hbase : IsIso (U.toBase.residueFieldMap (h.hom W.point)) := by
    rw [h.map_point]
    exact toBase_residueFieldMap_isIso_of_elementary U hU
  have hres : IsIso ((h.hom ≫ U.toBase).residueFieldMap W.point) := by
    rw [Scheme.residueFieldMap_comp]
    exact IsIso.comp_isIso' hbase (by infer_instance)
  have hres' : IsIso (W.toBase.residueFieldMap W.point) := by
    rw [← h.over]
    exact hres
  exact ⟨W, h, hfg', elementary_of_toBase_residueFieldMap_isIso W hres'⟩

attribute [local instance] Cardinal.fact_isRegular_aleph0

/-- **Stacks Project, Tag 05KS.** The opposite of the category of elementary
étale neighborhoods of a point is filtered. -/
@[stacks 05KS "the indexing category is filtered",
  stacks 04HY "the henselization is the colimit of O(U) over the étale neighbourhoods with κ(s)",
  ega "IV 18.6.3" "more general"]
instance instIsFilteredOppositeElementaryEtaleNeighborhood
    (S : Scheme.{u}) (s : S) :
    IsFiltered (ElementaryEtaleNeighborhood S s)ᵒᵖ := by
  let C := ElementaryEtaleNeighborhood S s
  let : IsCofiltered C := {
    nonempty := by
      let U : EtaleNeighborhood S s := ⟨S, s, 𝟙 S, rfl⟩
      have hU : U.IsElementary := by
        change IsIso ((S.residueFieldCongr rfl).inv ≫
          Scheme.Hom.residueFieldMap (𝟙 S) s)
        rw [Scheme.residueFieldMap_id]
        simpa using (inferInstance : IsIso (𝟙 (S.residueField s)))
      exact ⟨⟨U, hU⟩⟩
    cone_objs U V := by
      obtain ⟨W, ⟨f, g⟩⟩ := exists_elementary_common_refinement U V
      exact ⟨W, f, g, trivial⟩
    cone_maps U V f g := by
      let : IsIso V.obj.residueFieldMap := V.property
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
