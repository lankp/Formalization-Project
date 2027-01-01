/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/ChartBaseChangeAlmostCocontinuous.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import AlgebraicSpaceTheory.MoreOnMorphismsOfSpaces.SmallEtaleCoveringSieves
public import AlgebraicSpaceTheory.MoreOnMorphismsOfSpaces.Thickening
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.ComplexesWithSupport
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SiteObjectOver
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.Topologies.SpacesEtaleStructureMorphism
public import Mathlib.CategoryTheory.Sites.PseudofunctorSheafOver
public import SchemeTheory.EtaleCohomology.Descent.PropertyC

/-!
# Base change of charts along a representable morphism is almost cocontinuous

Let `f : Z ⟶ X` be a representable morphism of algebraic spaces.

## Main definitions

* `AlgebraicGeometry.Space.chartOfEtaleSchemeHom`: the étale chart that an étale morphism of schemes
  to a chart defines.

## Main results

*
  `Space.smallBaseChange_isAlmostCocontinuous_of_isIntegralHom_of_universallyInjective`:
  if the projections `U ×_X Z ⟶ U` are integral and universally injective for all étale charts `U`
  of `X`, then the functor `U ↦ U ×_X Z` of small étale sites is almost cocontinuous.
* `AlgebraicGeometry.Space.smallBaseChange_isAlmostCocontinuous_of_isClosedImmersion`: this holds
  for a closed immersion `f`.

## References

* [Stacks Project, Tag 03G2](https://stacks.math.columbia.edu/tag/03G2)
* [Stacks Project, Tag 04B7](https://stacks.math.columbia.edu/tag/04B7)
* [Stacks Project, Tag 04DV](https://stacks.math.columbia.edu/tag/04DV)
* [Stacks Project, Tag 04DW](https://stacks.math.columbia.edu/tag/04DW)
* [Stacks Project, Tag 04DX](https://stacks.math.columbia.edu/tag/04DX)
* [Stacks Project, Tag 04T7](https://stacks.math.columbia.edu/tag/04T7)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

section ChartOfEtale

variable {F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (U : SmallEtale B S hS F)
    {T : Scheme.{u}} (hT : B.Contains T) (m : T ⟶ chartScheme U) (hm : Etale m)

/-- The étale chart of `F` that an étale morphism `T ⟶ U` of schemes to an étale chart `U`
defines. -/
def chartOfEtaleSchemeHom : SmallEtale B S hS F :=
  ⟨CostructuredArrow.mk
      (yoneda.map (BigFppfOver.siteMapOver B S hS
        ((SmallEtale.toOver B S hS F).obj U) hT m) ≫ U.1.hom),
    etale_comp_of_scheme B S hS _ U.1.hom hm U.property⟩

/-- The morphism of charts from `chartOfEtaleSchemeHom` to `U`. -/
def chartOfEtaleSchemeHomMap : chartOfEtaleSchemeHom B S hS U hT m hm ⟶ U :=
  ObjectProperty.homMk (CostructuredArrow.homMk
    (BigFppfOver.siteMapOver B S hS ((SmallEtale.toOver B S hS F).obj U) hT m) rfl)

/-- An affine open of a scheme that is étale over an étale chart belongs to the site. -/
theorem contains_of_isOpenImmersion_of_etale {V Y : Scheme.{u}} (w : V ⟶ chartScheme U)
    [Etale w] (e : Y ⟶ V) [AlgebraicGeometry.IsOpenImmersion e] [IsAffine Y] : B.Contains Y :=
  (Scheme.size_le_of_locallyOfFiniteType (e ≫ w)).trans_lt
    ((SmallEtale.toOver B S hS F).obj U).left.property

end ChartOfEtale

section Steps

variable {Z X : AlgebraicSpaces B S hS}

/-- Let `a : A ⟶ C` and `b : D ⟶ C` be morphisms of étale charts. A morphism of schemes `D ⟶ A`
over `C` is a morphism of charts over `C`. -/
private theorem exists_eq_comp_of_scheme_comp_eq {F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    {A C D : SmallEtale B S hS F} (a : A ⟶ C) (b : D ⟶ C) (n : chartScheme D ⟶ chartScheme A)
    (hn : n ≫ (BigFppfOver.toScheme B S hS).map ((SmallEtale.toOver B S hS F).map a) =
      (BigFppfOver.toScheme B S hS).map ((SmallEtale.toOver B S hS F).map b)) :
    ∃ d : D ⟶ A, b = d ≫ a := by
  have hover : n ≫ B.inclusion.map ((SmallEtale.toOver B S hS F).obj A).hom =
      B.inclusion.map ((SmallEtale.toOver B S hS F).obj D).hom := by
    rw [← BigFppfOver.toScheme_map_comp_hom ((SmallEtale.toOver B S hS F).map a),
      ← Category.assoc, hn]
    exact BigFppfOver.toScheme_map_comp_hom _
  obtain ⟨p, hp⟩ := BigFppfOver.exists_hom_of_comp_eq B S hS n hover
  have hpa : p ≫ (SmallEtale.toOver B S hS F).map a = (SmallEtale.toOver B S hS F).map b := by
    apply (BigFppfOver.toScheme B S hS).map_injective
    rwa [Functor.map_comp, hp]
  have ha : yoneda.map ((SmallEtale.toOver B S hS F).map a) ≫ C.1.hom = A.1.hom :=
    CostructuredArrow.w a.hom
  have hw : yoneda.map p ≫ A.1.hom = D.1.hom := by
    rw [← ha, ← Category.assoc, ← yoneda.map_comp, hpa]
    exact CostructuredArrow.w b.hom
  exact ⟨ObjectProperty.homMk (CostructuredArrow.homMk p hw),
    ObjectProperty.hom_ext _ (CostructuredArrow.hom_ext _ _ hpa.symm)⟩

/-- Let `a : A ⟶ U ×_X Z` be a morphism of étale charts, `w : V ⟶ U` a morphism of schemes and
`r : (U ×_X Z) ×_U V ⟶ A` a morphism over `U ×_X Z`. For every `T ⟶ V` such that `T ⟶ U` is étale,
the base change `T ×_X Z ⟶ U ×_X Z` factors through `a`. -/
private theorem exists_smallBaseChange_map_factor
    (f : Z ⟶ X) (hf : yoneda.relativelyRepresentable f.hom) (U : SmallEtale B S hS X.1)
    (A : SmallEtale B S hS Z.1) (a : A ⟶ (smallBaseChange B S hS f hf).obj U)
    {V : Scheme.{u}} (w : V ⟶ chartScheme U)
    (r : pullback ((BigFppfOver.toScheme B S hS).map (hf.snd U.1.hom)) w ⟶ chartScheme A)
    (hr : r ≫ (BigFppfOver.toScheme B S hS).map ((SmallEtale.toOver B S hS Z.1).map a) =
      pullback.fst ((BigFppfOver.toScheme B S hS).map (hf.snd U.1.hom)) w)
    {T : Scheme.{u}} (hT : B.Contains T) (mt : T ⟶ V) (hm : Etale (mt ≫ w)) :
    ∃ d : (smallBaseChange B S hS f hf).obj
        (chartOfEtaleSchemeHom B S hS U hT (mt ≫ w) hm) ⟶ A,
      (smallBaseChange B S hS f hf).map
          (chartOfEtaleSchemeHomMap B S hS U hT (mt ≫ w) hm) = d ≫ a := by
  have hcomm := (representablePullbackMap_isPullback_scheme B S hS f hf
    (chartOfEtaleSchemeHomMap B S hS U hT (mt ≫ w) hm)).w.trans (Category.assoc _ _ _).symm
  refine exists_eq_comp_of_scheme_comp_eq B S hS a _ (pullback.lift _ _ hcomm ≫ r) ?_
  rw [Category.assoc, hr]
  exact pullback.lift_fst _ _ _

/-- The image of an open subchart is the open subset. -/
private theorem range_toScheme_map_toOver_map_openChartInclusion
    {F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (U : SmallEtale B S hS F) (O : (chartScheme U).Opens) :
    Set.range ((BigFppfOver.toScheme B S hS).map
      ((SmallEtale.toOver B S hS F).map (openChartInclusion B S hS F U O))).base =
        (O : Set (chartScheme U)) := by
  rw [toScheme_map_toOver_map_openChartInclusion]
  exact O.range_ι

/-- The base change of an open subchart of `U` that does not meet the image of `U ×_X Z` is
empty. -/
private theorem isEmpty_chartScheme_smallBaseChange_openChart
    (f : Z ⟶ X) (hf : yoneda.relativelyRepresentable f.hom) (U : SmallEtale B S hS X.1)
    (O : (chartScheme U).Opens)
    (hO : ∀ y : chartScheme U, y ∈ (O : Set (chartScheme U)) →
      y ∉ Set.range ((BigFppfOver.toScheme B S hS).map (hf.snd U.1.hom)).base) :
    IsEmpty (chartScheme ((smallBaseChange B S hS f hf).obj
      (openChart B S hS X.1 U O))) := by
  refine ⟨fun pt ↦ ?_⟩
  have hval : ((BigFppfOver.toScheme B S hS).map (hf.snd U.1.hom)).base
        (((BigFppfOver.toScheme B S hS).map (representablePullbackMap B S hS f hf
          (openChartInclusion B S hS X.1 U O))).base pt) =
      ((BigFppfOver.toScheme B S hS).map ((SmallEtale.toOver B S hS X.1).map
            (openChartInclusion B S hS X.1 U O))).base
        (((BigFppfOver.toScheme B S hS).map (hf.snd
          (openChart B S hS X.1 U O).1.hom)).base pt) :=
    congrArg (fun k : Scheme.Hom _ _ ↦ k.base pt)
      (representablePullbackMap_isPullback_scheme B S hS f hf
        (openChartInclusion B S hS X.1 U O)).w
  exact hO _ ((Set.ext_iff.1 (range_toScheme_map_toOver_map_openChartInclusion B S hS U O) _).1
    ⟨_, rfl⟩) ⟨_, hval⟩

/-- Let `j : W' ⟶ U'`, `w : V ⟶ U'` and `a' : A' ⟶ W'` be morphisms of schemes and
`r : W' ×_{U'} V ⟶ A'` a surjection over `W'`. Then the image under `j` of a point in the image of
`a'` lies in the image of an affine open of `V`. -/
private theorem exists_affineCover_comp_base_eq {W' U' V A' : Scheme.{u}} (j : W' ⟶ U') (w : V ⟶ U')
    (r : pullback j w ⟶ A') [Surjective r] (a' : A' ⟶ W') (hr : r ≫ a' = pullback.fst j w)
    {p : W'} {x : U'} (hp : p ∈ Set.range a') (hx : j.base p = x) :
    ∃ (b : V.affineCover.I₀) (z : V.affineCover.X b), (V.affineCover.f b ≫ w).base z = x := by
  obtain ⟨y, hy⟩ := hp
  obtain ⟨t, ht⟩ := r.surjective y
  have hfst : (pullback.fst j w).base t = p := by
    have h : a'.base (r.base t) = (pullback.fst j w).base t :=
      congrArg (fun k : Scheme.Hom _ _ ↦ k.base t) hr
    rwa [← h, ht]
  have hsnd : w.base ((pullback.snd j w).base t) = x := by
    have h : j.base ((pullback.fst j w).base t) = w.base ((pullback.snd j w).base t) :=
      congrArg (fun k : Scheme.Hom _ _ ↦ k.base t) (pullback.condition (f := j) (g := w))
    rwa [← h, hfst]
  obtain ⟨b, z, hz⟩ := V.affineCover.exists_eq ((pullback.snd j w).base t)
  exact ⟨b, z, (congrArg w.base hz).trans hsnd⟩

/-- Let `W_k ⟶ U` be a family of charts such that each base change `W_k ×_X Z` is empty or maps to
the sieve `Sv`. Then the base change of every chart in the sieve that the family generates is
covered by the empty sieve or maps to `Sv`. -/
private theorem forall_ofArrows_isEmpty_or_mem (f : Z ⟶ X)
    (hf : yoneda.relativelyRepresentable f.hom)
    {U : SmallEtale B S hS X.1} (Sv : Sieve ((smallBaseChange B S hS f hf).obj U))
    {ι : Type*} (Wc : ι → SmallEtale B S hS X.1) (ar : ∀ k, Wc k ⟶ U)
    (h : ∀ k, IsEmpty (chartScheme ((smallBaseChange B S hS f hf).obj (Wc k))) ∨
      Sv.arrows ((smallBaseChange B S hS f hf).map (ar k))) :
    ∀ ⦃V : SmallEtale B S hS X.1⦄ (g : V ⟶ U), Sieve.ofArrows Wc ar g →
      SheafTheoreticallyEmptySite (SmallEtale.topology B S hS Z.1)
          ((smallBaseChange B S hS f hf).obj V) ∨
        Sv ((smallBaseChange B S hS f hf).map g) := by
  intro V g hg
  obtain ⟨k, c, rfl⟩ := (Sieve.mem_ofArrows_iff Wc ar g).mp hg
  rcases h k with hemp | hin
  · refine Or.inl (SmallEtale.bot_mem_topology B S hS Z.1 _ ⟨fun pt ↦ hemp.false ?_⟩)
    exact ((BigFppfOver.toScheme B S hS).map ((SmallEtale.toOver B S hS Z.1).map
      ((smallBaseChange B S hS f hf).map c))).base pt
  · rw [Functor.map_comp]
    exact Or.inr (Sv.downward_closed hin _)

end Steps

variable {Z X : AlgebraicSpaces B S hS}

/-- Every point of the chart `U` lies in the image of a chart whose base change is empty or maps to
the given covering sieve. -/
private theorem exists_isEmpty_or_mem_of_mem_topology (f : Z ⟶ X)
    (hf : yoneda.relativelyRepresentable f.hom) (U : SmallEtale B S hS X.1)
    (hC : DCAG.EtaleCohomology.HasPropertyC ((BigFppfOver.toScheme B S hS).map (hf.snd U.1.hom)))
    (hcl : IsClosedMap ((BigFppfOver.toScheme B S hS).map (hf.snd U.1.hom)).base)
    (Sv : Sieve ((smallBaseChange B S hS f hf).obj U))
    (hSv : Sv ∈ SmallEtale.topology B S hS Z.1 ((smallBaseChange B S hS f hf).obj U))
    (x : chartScheme U) : ∃ (W : SmallEtale B S hS X.1) (c : W ⟶ U),
      (IsEmpty (chartScheme ((smallBaseChange B S hS f hf).obj W)) ∨
        Sv.arrows ((smallBaseChange B S hS f hf).map c)) ∧
      x ∈ Set.range ((BigFppfOver.toScheme B S hS).map
        ((SmallEtale.toOver B S hS X.1).map c)).base := by
  let O : (chartScheme U).Opens :=
    ⟨(Set.range ((BigFppfOver.toScheme B S hS).map (hf.snd U.1.hom)).base)ᶜ,
      hcl.isClosed_range.isOpen_compl⟩
  by_cases hx : x ∈ Set.range ((BigFppfOver.toScheme B S hS).map (hf.snd U.1.hom)).base
  · obtain ⟨p, hp⟩ := hx
    obtain ⟨A, a, ha, hy⟩ :=
      (SmallEtale.mem_topology_iff_exists_mem_range B S hS Z.1 Sv).1 hSv p
    obtain ⟨V, w, hw, r, hr, hfac⟩ := hC _ (etale_toScheme_toOver_map B S hS Z.1 a)
    obtain ⟨b, z, hz⟩ := exists_affineCover_comp_base_eq _ w r _ hfac hy hp
    have : AlgebraicGeometry.IsOpenImmersion (V.affineCover.f b) := V.affineCover.map_prop b
    have hT := contains_of_isOpenImmersion_of_etale B S hS U w (V.affineCover.f b)
    have hm : Etale (V.affineCover.f b ≫ w) := inferInstance
    obtain ⟨d, hd⟩ := exists_smallBaseChange_map_factor B S hS f hf U A a w r hfac hT _ hm
    exact ⟨_, chartOfEtaleSchemeHomMap B S hS U hT _ hm,
      .inr (hd ▸ Sv.downward_closed ha d), z, hz⟩
  · exact ⟨_, openChartInclusion B S hS X.1 U O,
      .inl (isEmpty_chartScheme_smallBaseChange_openChart B S hS f hf U O fun _ hy ↦ hy),
      (Set.ext_iff.1 (range_toScheme_map_toOver_map_openChartInclusion B S hS U O) x).2 hx⟩

/-- Let `f : Z ⟶ X` be a representable morphism of algebraic spaces. If for every étale chart `U` of
`X` the projection `U ×_X Z ⟶ U` is closed and has property (C), then the functor `U ↦ U ×_X Z` of
small étale sites is almost cocontinuous. -/
@[stacks 04DV "for algebraic spaces"]
theorem smallBaseChange_isAlmostCocontinuous (f : Z ⟶ X)
    (hf : yoneda.relativelyRepresentable f.hom)
    (hC : ∀ U : SmallEtale B S hS X.1, DCAG.EtaleCohomology.HasPropertyC
      ((BigFppfOver.toScheme B S hS).map (hf.snd U.1.hom)))
    (hcl : ∀ U : SmallEtale B S hS X.1, IsClosedMap
      ((BigFppfOver.toScheme B S hS).map (hf.snd U.1.hom)).base) :
    IsAlmostCocontinuous (smallBaseChange B S hS f hf)
      (SmallEtale.topology B S hS X.1) (SmallEtale.topology B S hS Z.1) := by
  intro U Sv hSv
  let I := Σ W : SmallEtale B S hS X.1, {c : W ⟶ U //
    IsEmpty (chartScheme ((smallBaseChange B S hS f hf).obj W)) ∨
      Sv.arrows ((smallBaseChange B S hS f hf).map c)}
  refine ⟨Sieve.ofArrows (fun k : I ↦ k.1) (fun k ↦ k.2.1), ?_,
    forall_ofArrows_isEmpty_or_mem B S hS f hf Sv _ _ fun k ↦ k.2.2⟩
  rw [SmallEtale.mem_topology_iff_exists_mem_range]
  intro x
  obtain ⟨W, c, hc, hx⟩ :=
    exists_isEmpty_or_mem_of_mem_topology B S hS f hf U (hC U) (hcl U) Sv hSv x
  exact ⟨W, c, (Sieve.mem_ofArrows_iff _ _ _).2
    ⟨⟨W, c, hc⟩, 𝟙 _, (Category.id_comp _).symm⟩, hx⟩

/-- Let `f : Z ⟶ X` be a representable morphism of algebraic spaces such that the projection
`U ×_X Z ⟶ U` is integral and universally injective for every étale chart `U` of `X`. Then the
functor `U ↦ U ×_X Z` of small étale sites is almost cocontinuous. -/
@[stacks 04DX "part (7) for algebraic spaces: chart base change is almost cocontinuous"]
theorem smallBaseChange_isAlmostCocontinuous_of_isIntegralHom_of_universallyInjective
    (f : Z ⟶ X) (hf : yoneda.relativelyRepresentable f.hom)
    (hint : ∀ U : SmallEtale B S hS X.1, AlgebraicGeometry.IsIntegralHom
      ((BigFppfOver.toScheme B S hS).map (hf.snd U.1.hom)))
    (huniv : ∀ U : SmallEtale B S hS X.1, AlgebraicGeometry.UniversallyInjective
      ((BigFppfOver.toScheme B S hS).map (hf.snd U.1.hom))) :
    IsAlmostCocontinuous (smallBaseChange B S hS f hf)
      (SmallEtale.topology B S hS X.1) (SmallEtale.topology B S hS Z.1) := by
  refine smallBaseChange_isAlmostCocontinuous B S hS f hf (fun U ↦ ?_) (fun U ↦ ?_)
  · have := hint U
    have := huniv U
    have hemb : Topology.IsClosedEmbedding
        ((BigFppfOver.toScheme B S hS).map (hf.snd U.1.hom)).base :=
      Topology.IsClosedEmbedding.of_continuous_injective_isClosedMap
        ((BigFppfOver.toScheme B S hS).map (hf.snd U.1.hom)).continuous
        ((BigFppfOver.toScheme B S hS).map (hf.snd U.1.hom)).injective
        (Scheme.Hom.isClosedMap ((BigFppfOver.toScheme B S hS).map (hf.snd U.1.hom)))
    intro V0 g hg
    exact DCAG.EtaleCohomology.hasPropertyC_of_isIntegralHom_of_isClosedEmbedding _ hemb g hg
  · have := hint U
    exact Scheme.Hom.isClosedMap ((BigFppfOver.toScheme B S hS).map (hf.snd U.1.hom))

/-- For a closed immersion `Z ⟶ X` of algebraic spaces, the functor `U ↦ U ×_X Z` of small étale
sites is almost cocontinuous. -/
theorem smallBaseChange_isAlmostCocontinuous_of_isClosedImmersion (i : Z ⟶ X)
    (hi : IsClosedImmersion B S hS i.hom) :
    IsAlmostCocontinuous (smallBaseChange B S hS i hi.rep)
      (SmallEtale.topology B S hS X.1) (SmallEtale.topology B S hS Z.1) := by
  have h (U : SmallEtale B S hS X.1) : AlgebraicGeometry.IsClosedImmersion
      ((BigFppfOver.toScheme B S hS).map (hi.rep.snd U.1.hom)) := hi.property_snd U.1.hom
  exact smallBaseChange_isAlmostCocontinuous_of_isIntegralHom_of_universallyInjective B S hS i
    hi.rep (fun U ↦ have := h U; inferInstance) (fun U ↦ have := h U; inferInstance)

end AlgebraicGeometry.Space
