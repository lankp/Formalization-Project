/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/BirationalMorphism/IsBirational.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.BirationalMorphism.OpenCharts

/-!
# Birational morphisms of algebraic spaces

Let `f : X ⟶ Y` be a morphism of decent algebraic spaces with finitely many irreducible
components.  It is birational if it is a bijection on the generic points of the irreducible
components and induces isomorphisms on the local rings at these points.  The local ring at a
generic point is that of the schematic locus.

## Main definitions

* `AlgebraicGeometry.Space.chartStalkIso`: the local ring of an open subscheme at a generic point is
  that of the algebraic space.
* `AlgebraicGeometry.Space.genericLocalRingMap`: the map on local rings at a generic point.
* `AlgebraicGeometry.Space.IsBirational`: birational morphisms (Stacks 0ACV).

## Main results

* `AlgebraicGeometry.Space.exists_coherentChartStalkIso`,
  `AlgebraicGeometry.Space.chartStalkIso_naturality`: the isomorphisms `chartStalkIso` are
  compatible with inclusions of open subschemes.
* `AlgebraicGeometry.Space.exists_genericLocalRingMap`: the map on local rings, by its values on
  open subschemes.
* `AlgebraicGeometry.Space.IsBirational.bijOn`,
  `AlgebraicGeometry.Space.IsBirational.isIso_genericLocalRingMap`,
  `AlgebraicGeometry.Space.IsBirational.isIso_stalkMap`: a birational morphism on generic points and
  local rings.

## References

* [Stacks Project, Tag 086U](https://stacks.math.columbia.edu/tag/086U)
* [Stacks Project, Tag 0ACV](https://stacks.math.columbia.edu/tag/0ACV)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits TopologicalSpace

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- The map of stalks induced by a morphism `f : C ⟶ D` of schemes with `f a = b`. -/
private noncomputable abbrev stalkMapOfEq {C D : Scheme.{u}} (f : C ⟶ D) {a : C} {b : D}
    (h : f a = b) : D.presheaf.stalk b ⟶ C.presheaf.stalk a :=
  eqToHom (congrArg (fun z ↦ D.presheaf.stalk z) h.symm) ≫ f.stalkMap a

/-- The map of stalks induced by a composition. -/
private theorem stalkMapOfEq_comp {C D E : Scheme.{u}} (f : C ⟶ D) (g : D ⟶ E) {a : C} {b : D}
    {z : E} (hf : f a = b) (hg : g b = z) {h : C ⟶ E} (hh : h = f ≫ g) (hz : h a = z) :
    stalkMapOfEq h hz = stalkMapOfEq g hg ≫ stalkMapOfEq f hf := by
  subst hh hf hg
  simp only [stalkMapOfEq, eqToHom_refl, Category.id_comp, Scheme.Hom.stalkMap_comp]
  exact Category.id_comp _

private instance {C D : Scheme.{u}} (f : C ⟶ D) {a : C} {b : D} (h : f a = b)
    [IsIso (f.stalkMap a)] : IsIso (stalkMapOfEq f h) :=
  IsIso.comp_isIso

section Chart

variable {F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (hF : IsAlgebraicSpace B S hS F)
  (hdense : HasDenseRepresentableOpenSubspace B S hS F)
  (hfinite : (letI := pointTopology B S hS F
    (irreducibleComponents (points B S hS F)).Finite))
  {x : points B S hS F}
  (hx : letI := pointTopology B S hS F
    x ∈ genericPoints (points B S hS F))

/-- The map from the local ring at a generic point to the local ring of an open subscheme. -/
private noncomputable def chartFactorStalkMap (c : GenericChart B S hS x) :
    genericLocalRing B S hS hF hdense hfinite x hx ⟶ c.localRing B S hS :=
  stalkMapOfEq ((BigFppfOver.toScheme B S hS).map (chartFactorHom B S hS hF c))
    (chartFactorHom_point_eq B S hS hF hdense hfinite hx c)

private instance (c : GenericChart B S hS x) :
    IsIso (chartFactorStalkMap B S hS hF hdense hfinite hx c) := by
  have := (IsOpenImmersion.iff_isIso_stalkMap.1
    (chartFactorHom_isOpenImmersion_scheme B S hS hF c)).2 (schemePoint B S hS c.U c.point)
  exact inferInstanceAs (IsIso (stalkMapOfEq _
    (chartFactorHom_point_eq B S hS hF hdense hfinite hx c)))

/-- The maps `chartFactorStalkMap` are compatible with inclusions of open subschemes. -/
private theorem chartFactorStalkMap_comp (c d : GenericChart B S hS x) (g : c.U ⟶ d.U)
    (hcomm : c.immersion = yoneda.map g ≫ d.immersion)
    (hpoint : ((BigFppfOver.toScheme B S hS).map g) (schemePoint B S hS c.U c.point) =
      schemePoint B S hS d.U d.point) :
    chartFactorStalkMap B S hS hF hdense hfinite hx d ≫
        stalkMapOfEq ((BigFppfOver.toScheme B S hS).map g) hpoint =
      chartFactorStalkMap B S hS hF hdense hfinite hx c := by
  have : Mono (schematicChart B S hS hF) :=
    mono_of_isOpenImmersion B S hS _ (isOpenImmersion_schematicChart B S hS hF)
  have h : chartFactorHom B S hS hF c = g ≫ chartFactorHom B S hS hF d :=
    yoneda.map_injective ((cancel_mono (schematicChart B S hS hF)).1 (by
      rw [chartFactorHom_fac, Functor.map_comp, Category.assoc, chartFactorHom_fac, hcomm]))
  exact (stalkMapOfEq_comp _ _ hpoint (chartFactorHom_point_eq B S hS hF hdense hfinite hx d)
    (by rw [h, Functor.map_comp]) (chartFactorHom_point_eq B S hS hF hdense hfinite hx c)).symm

end Chart

/-- The local rings of the open subschemes at a generic point are isomorphic to the local ring of
the algebraic space, compatibly with inclusions. -/
theorem exists_coherentChartStalkIso
    {F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    (hF : IsAlgebraicSpace B S hS F)
    (hdense : HasDenseRepresentableOpenSubspace B S hS F)
    (hfinite : (letI := pointTopology B S hS F
      (irreducibleComponents (points B S hS F)).Finite))
    (x : points B S hS F)
    (hx : letI := pointTopology B S hS F
      x ∈ genericPoints (points B S hS F)) :
    ∃ e : ∀ c : GenericChart B S hS x,
        c.localRing B S hS ≅ genericLocalRing B S hS hF hdense hfinite x hx,
      e (schematicGenericChart B S hS hF hdense hfinite x hx) = Iso.refl _ ∧
      ∀ (c d : GenericChart B S hS x) (g : c.U ⟶ d.U)
        (_hcomm : c.immersion = yoneda.map g ≫ d.immersion)
        (hpoint : ((BigFppfOver.toScheme B S hS).map g)
          (schemePoint B S hS c.U c.point) =
          schemePoint B S hS d.U d.point),
        (e d).inv ≫
          eqToHom (congrArg
            (fun z ↦ ((BigFppfOver.toScheme B S hS).obj d.U).presheaf.stalk z)
            hpoint.symm) ≫
          ((BigFppfOver.toScheme B S hS).map g).stalkMap
            (schemePoint B S hS c.U c.point) ≫
          (e c).hom = 𝟙 _ := by
  let c₀ := schematicGenericChart B S hS hF hdense hfinite x hx
  let i := chartFactorStalkMap B S hS hF hdense hfinite hx
  have hi (c) : IsIso (i c) := inferInstanceAs (IsIso (chartFactorStalkMap B S hS hF _ _ hx c))
  let e₀ : genericLocalRing B S hS hF hdense hfinite x hx ≅ c₀.localRing B S hS := asIso (i c₀)
  refine ⟨fun c ↦ (asIso (i c)).symm ≪≫ e₀, ?_, fun c d g hcomm hpoint ↦ ?_⟩
  · exact Iso.symm_self_id e₀
  · have h : i d ≫ stalkMapOfEq _ hpoint = i c :=
      chartFactorStalkMap_comp B S hS hF hdense hfinite hx c d g hcomm hpoint
    calc (e₀.inv ≫ i d) ≫ _ ≫ _ ≫ inv (i c) ≫ e₀.hom
      _ = e₀.inv ≫ (i d ≫ stalkMapOfEq _ hpoint) ≫ inv (i c) ≫ e₀.hom := by
        simp only [stalkMapOfEq, Category.assoc]
      _ = 𝟙 _ := by rw [h, IsIso.hom_inv_id_assoc, Iso.inv_hom_id]

/-- The local ring of an open subscheme at a generic point is isomorphic to the local ring of the
algebraic space. -/
noncomputable def chartStalkIso
    {F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    (hF : IsAlgebraicSpace B S hS F)
    (hdense : HasDenseRepresentableOpenSubspace B S hS F)
    (hfinite : (letI := pointTopology B S hS F
      (irreducibleComponents (points B S hS F)).Finite))
    (x : points B S hS F)
    (hx : letI := pointTopology B S hS F
      x ∈ genericPoints (points B S hS F))
    (c : GenericChart B S hS x) :
    c.localRing B S hS ≅ genericLocalRing B S hS hF hdense hfinite x hx :=
  (exists_coherentChartStalkIso B S hS hF hdense hfinite x hx).choose c

/-- The isomorphisms `chartStalkIso` are compatible with inclusions of open subschemes. -/
theorem chartStalkIso_naturality
    {F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    (hF : IsAlgebraicSpace B S hS F)
    (hdense : HasDenseRepresentableOpenSubspace B S hS F)
    (hfinite : (letI := pointTopology B S hS F
      (irreducibleComponents (points B S hS F)).Finite))
    (x : points B S hS F)
    (hx : letI := pointTopology B S hS F
      x ∈ genericPoints (points B S hS F))
    (c d : GenericChart B S hS x) (g : c.U ⟶ d.U)
    (hcomm : c.immersion = yoneda.map g ≫ d.immersion)
    (hpoint : ((BigFppfOver.toScheme B S hS).map g)
      (schemePoint B S hS c.U c.point) =
      schemePoint B S hS d.U d.point) :
    (chartStalkIso B S hS hF hdense hfinite x hx d).inv ≫
      eqToHom (congrArg
        (fun z ↦ ((BigFppfOver.toScheme B S hS).obj d.U).presheaf.stalk z)
        hpoint.symm) ≫
      ((BigFppfOver.toScheme B S hS).map g).stalkMap
        (schemePoint B S hS c.U c.point) ≫
      (chartStalkIso B S hS hF hdense hfinite x hx c).hom = 𝟙 _ :=
  (exists_coherentChartStalkIso B S hS hF hdense hfinite x hx).choose_spec.2
    c d g hcomm hpoint

/-- The inverse of `chartStalkIso` is the map `chartFactorStalkMap`. -/
private theorem chartStalkIso_inv {F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    (hF : IsAlgebraicSpace B S hS F) (hdense : HasDenseRepresentableOpenSubspace B S hS F)
    (hfinite : (letI := pointTopology B S hS F
      (irreducibleComponents (points B S hS F)).Finite))
    {x : points B S hS F}
    (hx : letI := pointTopology B S hS F
      x ∈ genericPoints (points B S hS F)) (c : GenericChart B S hS x) :
    (chartStalkIso B S hS hF hdense hfinite x hx c).inv =
      chartFactorStalkMap B S hS hF hdense hfinite hx c := by
  let s := schematicGenericChart B S hS hF hdense hfinite x hx
  have hs : chartStalkIso B S hS hF hdense hfinite x hx s = Iso.refl _ :=
    (exists_coherentChartStalkIso B S hS hF hdense hfinite x hx).choose_spec.1
  have h := chartStalkIso_naturality B S hS hF hdense hfinite x hx c s
    (chartFactorHom B S hS hF c) (chartFactorHom_fac B S hS hF c).symm
    (chartFactorHom_point_eq B S hS hF hdense hfinite hx c)
  rw [hs] at h
  refine ((Iso.comp_hom_eq_id _).1 ?_).symm
  exact (Category.assoc _ _ _).trans ((Category.id_comp _).symm.trans h)

/-- Let `f : X ⟶ Y` map open subschemes `e ⊆ c` of `X` to an open subscheme `d` of `Y`.  The map on
stalks given by `c ⟶ d` is that given by the morphism from `e` to the schematic locus of `Y`. -/
private theorem exists_stalkMapOfEq_eq {X Y : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    (hX : IsAlgebraicSpace B S hS X) (hY : IsAlgebraicSpace B S hS Y)
    (hdenseX : HasDenseRepresentableOpenSubspace B S hS X)
    (hdenseY : HasDenseRepresentableOpenSubspace B S hS Y)
    (hfiniteX : (letI := pointTopology B S hS X
      (irreducibleComponents (points B S hS X)).Finite))
    (hfiniteY : (letI := pointTopology B S hS Y
      (irreducibleComponents (points B S hS Y)).Finite))
    {f : X ⟶ Y} {x : points B S hS X}
    (hx : letI := pointTopology B S hS X
      x ∈ genericPoints (points B S hS X))
    (hy : letI := pointTopology B S hS Y
      pointsMap B S hS X f x ∈ genericPoints (points B S hS Y))
    {e c : GenericChart B S hS x} {d : GenericChart B S hS (pointsMap B S hS X f x)}
    {g : c.U ⟶ d.U} (hcomm : c.immersion ≫ f = yoneda.map g ≫ d.immersion)
    (hpoint : ((BigFppfOver.toScheme B S hS).map g) (schemePoint B S hS c.U c.point) =
      schemePoint B S hS d.U d.point) {w : e.U ⟶ c.U}
    (hw : e.immersion = yoneda.map w ≫ c.immersion)
    (hpw : ((BigFppfOver.toScheme B S hS).map w) (schemePoint B S hS e.U e.point) =
      schemePoint B S hS c.U c.point) :
    ∃ (h : e.U ⟶ schematicScheme B S hS hY)
      (hh : ((BigFppfOver.toScheme B S hS).map h) (schemePoint B S hS e.U e.point) =
        schemePoint B S hS _ (schematicRepresentative B S hS hY hdenseY hfiniteY _ hy)),
      yoneda.map h ≫ schematicChart B S hS hY = e.immersion ≫ f ∧
      (chartStalkIso B S hS hY hdenseY hfiniteY _ hy d).inv ≫
        stalkMapOfEq ((BigFppfOver.toScheme B S hS).map g) hpoint ≫
          (chartStalkIso B S hS hX hdenseX hfiniteX x hx c).hom =
        stalkMapOfEq ((BigFppfOver.toScheme B S hS).map h) hh ≫
          (chartStalkIso B S hS hX hdenseX hfiniteX x hx e).hom := by
  have hd := chartFactorHom_point_eq B S hS hY hdenseY hfiniteY hy d
  have hgd : ((BigFppfOver.toScheme B S hS).map (g ≫ chartFactorHom B S hS hY d))
      (schemePoint B S hS c.U c.point) =
        schemePoint B S hS _ (schematicRepresentative B S hS hY hdenseY hfiniteY _ hy) := by
    rw [Functor.map_comp, Scheme.Hom.comp_apply, hpoint, hd]
  have hwgd : ((BigFppfOver.toScheme B S hS).map (w ≫ g ≫ chartFactorHom B S hS hY d))
      (schemePoint B S hS e.U e.point) =
        schemePoint B S hS _ (schematicRepresentative B S hS hY hdenseY hfiniteY _ hy) := by
    rw [Functor.map_comp, Scheme.Hom.comp_apply, hpw, hgd]
  have hc : stalkMapOfEq ((BigFppfOver.toScheme B S hS).map w) hpw ≫
      (chartStalkIso B S hS hX hdenseX hfiniteX x hx e).hom =
        (chartStalkIso B S hS hX hdenseX hfiniteX x hx c).hom := by
    have h := chartStalkIso_naturality B S hS hX hdenseX hfiniteX x hx e c w hw hpw
    exact ((Category.assoc _ _ _).trans ((Iso.inv_comp_eq _).1 h)).trans (Category.comp_id _)
  refine ⟨w ≫ g ≫ chartFactorHom B S hS hY d, hwgd, ?_, ?_⟩
  · rw [Functor.map_comp, Functor.map_comp, Category.assoc, Category.assoc, chartFactorHom_fac,
      ← hcomm, hw, Category.assoc]
  · rw [chartStalkIso_inv, chartFactorStalkMap, ← hc,
      stalkMapOfEq_comp _ _ hpw hgd (Functor.map_comp _ _ _) hwgd,
      stalkMapOfEq_comp _ _ hpoint hd (Functor.map_comp _ _ _) hgd]
    exact ((Category.assoc _ _ _).trans (Category.assoc _ _ _)).symm

/-- A morphism `f : X ⟶ Y` that maps a generic point `x` to a generic point induces a map on the
local rings at these points.  It is determined by its values on open subschemes `c` of `X` and `d`
of `Y` with `f(c) ⊆ d`. -/
theorem exists_genericLocalRingMap
    {X Y : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    (hX : IsAlgebraicSpace B S hS X)
    (hY : IsAlgebraicSpace B S hS Y)
    (hdenseX : HasDenseRepresentableOpenSubspace B S hS X)
    (hdenseY : HasDenseRepresentableOpenSubspace B S hS Y)
    (hfiniteX : (letI := pointTopology B S hS X
      (irreducibleComponents (points B S hS X)).Finite))
    (hfiniteY : (letI := pointTopology B S hS Y
      (irreducibleComponents (points B S hS Y)).Finite))
    (f : X ⟶ Y) (x : points B S hS X)
    (hx : letI := pointTopology B S hS X
      x ∈ genericPoints (points B S hS X))
    (hy : letI := pointTopology B S hS Y
      pointsMap B S hS X f x ∈ genericPoints (points B S hS Y)) :
    ∃ φ : genericLocalRing B S hS hY hdenseY hfiniteY
        (pointsMap B S hS X f x) hy ⟶
        genericLocalRing B S hS hX hdenseX hfiniteX x hx,
      ∀ (c : GenericChart B S hS x)
        (d : GenericChart B S hS (pointsMap B S hS X f x))
        (g : c.U ⟶ d.U)
        (_hcomm : c.immersion ≫ f = yoneda.map g ≫ d.immersion)
        (hpoint : ((BigFppfOver.toScheme B S hS).map g)
          (schemePoint B S hS c.U c.point) =
          schemePoint B S hS d.U d.point),
        φ = (chartStalkIso B S hS hY hdenseY hfiniteY _ hy d).inv ≫
          eqToHom (congrArg
            (fun z ↦ ((BigFppfOver.toScheme B S hS).obj d.U).presheaf.stalk z)
            hpoint.symm) ≫
          ((BigFppfOver.toScheme B S hS).map g).stalkMap
            (schemePoint B S hS c.U c.point) ≫
          (chartStalkIso B S hS hX hdenseX hfiniteX x hx c).hom := by
  have : Mono (schematicChart B S hS hY) :=
    mono_of_isOpenImmersion B S hS _ (isOpenImmersion_schematicChart B S hS hY)
  obtain ⟨c₀, d₀, g₀, hcomm₀, hpoint₀⟩ :=
    exists_genericChart_comp_eq B S hS hX hY hdenseX hdenseY
      hfiniteX hfiniteY f x hx hy
  refine ⟨(chartStalkIso B S hS hY hdenseY hfiniteY _ hy d₀).inv ≫
    stalkMapOfEq ((BigFppfOver.toScheme B S hS).map g₀) hpoint₀ ≫
      (chartStalkIso B S hS hX hdenseX hfiniteX x hx c₀).hom, fun c d g hcomm hpoint ↦ ?_⟩
  obtain ⟨e, u, v, heU, heV, hpu, hpv⟩ := exists_commonGenericChartRefinement B S hS c c₀
  obtain ⟨h, hh, h₁, h₂⟩ := exists_stalkMapOfEq_eq B S hS hX hY
    hdenseX hdenseY hfiniteX hfiniteY hx hy hcomm hpoint heU hpu
  obtain ⟨h', hh', h₁', h₂'⟩ := exists_stalkMapOfEq_eq B S hS hX hY
    hdenseX hdenseY hfiniteX hfiniteY hx hy hcomm₀ hpoint₀ heV hpv
  obtain rfl : h = h' :=
    yoneda.map_injective ((cancel_mono (schematicChart B S hS hY)).1 (h₁.trans h₁'.symm))
  rw [h₂', ← h₂, Category.assoc]

/-- The map on the local rings at generic points that is induced by a morphism `f : X ⟶ Y`. -/
noncomputable def genericLocalRingMap
    {X Y : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    (hX : IsAlgebraicSpace B S hS X)
    (hY : IsAlgebraicSpace B S hS Y)
    (hdenseX : HasDenseRepresentableOpenSubspace B S hS X)
    (hdenseY : HasDenseRepresentableOpenSubspace B S hS Y)
    (hfiniteX : (letI := pointTopology B S hS X
      (irreducibleComponents (points B S hS X)).Finite))
    (hfiniteY : (letI := pointTopology B S hS Y
      (irreducibleComponents (points B S hS Y)).Finite))
    (f : X ⟶ Y) (x : points B S hS X)
    (hx : letI := pointTopology B S hS X
      x ∈ genericPoints (points B S hS X))
    (hy : letI := pointTopology B S hS Y
      pointsMap B S hS X f x ∈ genericPoints (points B S hS Y)) :
    genericLocalRing B S hS hY hdenseY hfiniteY
      (pointsMap B S hS X f x) hy ⟶
      genericLocalRing B S hS hX hdenseX hfiniteX x hx :=
  (exists_genericLocalRingMap B S hS hX hY hdenseX hdenseY
    hfiniteX hfiniteY f x hx hy).choose

/-- A decent algebraic space has a dense open subspace that is a scheme (Stacks 086U). -/
theorem hasDenseRepresentableOpenSubspace_of_isDecentSpace
    {F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (hF : IsAlgebraicSpace B S hS F)
    (hdec : IsDecentSpace B S hS F) :
    HasDenseRepresentableOpenSubspace B S hS F :=
  exists_denseRange_isRepresentable_isOpenSubspace_of_isDecentSpace B S hS hF hdec

/-- **Stacks 0ACV**.  A morphism of decent algebraic spaces with finitely many irreducible
components is *birational* if it is a bijection on the generic points of the irreducible
components and induces isomorphisms on the local rings at these points. -/
@[stacks 0ACV, ega "I 2.2.9" "more general"]
def IsBirational
    {X Y : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    (hX : IsAlgebraicSpace B S hS X)
    (hY : IsAlgebraicSpace B S hS Y)
    (hdecX : IsDecentSpace B S hS X)
    (hdecY : IsDecentSpace B S hS Y)
    (hfiniteX : (letI := pointTopology B S hS X
      (irreducibleComponents (points B S hS X)).Finite))
    (hfiniteY : (letI := pointTopology B S hS Y
      (irreducibleComponents (points B S hS Y)).Finite))
    (f : X ⟶ Y) : Prop :=
  letI : TopologicalSpace (points B S hS X) :=
    pointTopology B S hS X
  letI : TopologicalSpace (points B S hS Y) :=
    pointTopology B S hS Y
  ∃ hbij : Set.BijOn (pointsMap B S hS X f)
      (genericPoints (points B S hS X))
      (genericPoints (points B S hS Y)),
    ∀ (x : points B S hS X)
      (hx : x ∈ genericPoints (points B S hS X)),
      IsIso (genericLocalRingMap B S hS hX hY
        (hasDenseRepresentableOpenSubspace_of_isDecentSpace B S hS hX hdecX)
        (hasDenseRepresentableOpenSubspace_of_isDecentSpace B S hS hY hdecY)
        hfiniteX hfiniteY f x hx (hbij.mapsTo hx))

/-- A birational morphism is a bijection on the generic points of the irreducible components. -/
theorem IsBirational.bijOn
    {X Y : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    (hX : IsAlgebraicSpace B S hS X)
    (hY : IsAlgebraicSpace B S hS Y)
    (hdecX : IsDecentSpace B S hS X)
    (hdecY : IsDecentSpace B S hS Y)
    (hfiniteX : (letI := pointTopology B S hS X
      (irreducibleComponents (points B S hS X)).Finite))
    (hfiniteY : (letI := pointTopology B S hS Y
      (irreducibleComponents (points B S hS Y)).Finite))
    {f : X ⟶ Y}
    (hf : IsBirational B S hS hX hY hdecX hdecY hfiniteX hfiniteY f) :
    letI : TopologicalSpace (points B S hS X) :=
      pointTopology B S hS X
    letI : TopologicalSpace (points B S hS Y) :=
      pointTopology B S hS Y
    Set.BijOn (pointsMap B S hS X f)
      (genericPoints (points B S hS X))
      (genericPoints (points B S hS Y)) :=
  hf.choose

/-- A birational morphism induces an isomorphism on the local rings at a generic point. -/
theorem IsBirational.isIso_genericLocalRingMap
    {X Y : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    (hX : IsAlgebraicSpace B S hS X)
    (hY : IsAlgebraicSpace B S hS Y)
    (hdecX : IsDecentSpace B S hS X)
    (hdecY : IsDecentSpace B S hS Y)
    (hfiniteX : (letI := pointTopology B S hS X
      (irreducibleComponents (points B S hS X)).Finite))
    (hfiniteY : (letI := pointTopology B S hS Y
      (irreducibleComponents (points B S hS Y)).Finite))
    {f : X ⟶ Y}
    (hf : IsBirational B S hS hX hY hdecX hdecY hfiniteX hfiniteY f)
    (x : points B S hS X)
    (hx : letI := pointTopology B S hS X
      x ∈ genericPoints (points B S hS X)) :
    IsIso (genericLocalRingMap B S hS hX hY
      (hasDenseRepresentableOpenSubspace_of_isDecentSpace B S hS hX hdecX)
      (hasDenseRepresentableOpenSubspace_of_isDecentSpace B S hS hY hdecY)
      hfiniteX hfiniteY f x hx
      ((hf.bijOn B S hS hX hY hdecX hdecY hfiniteX hfiniteY).mapsTo hx)) :=
  hf.choose_spec x hx

/-- A birational morphism `f : X ⟶ Y` induces an isomorphism on the stalks at a generic point of
an open subscheme `c` of `X` that maps to an open subscheme `d` of `Y`. -/
theorem IsBirational.isIso_stalkMap {X Y : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    (hX : IsAlgebraicSpace B S hS X) (hY : IsAlgebraicSpace B S hS Y)
    (hdecX : IsDecentSpace B S hS X) (hdecY : IsDecentSpace B S hS Y)
    (hfiniteX : (letI := pointTopology B S hS X
      (irreducibleComponents (points B S hS X)).Finite))
    (hfiniteY : (letI := pointTopology B S hS Y
      (irreducibleComponents (points B S hS Y)).Finite))
    {f : X ⟶ Y} (hf : IsBirational B S hS hX hY hdecX hdecY hfiniteX hfiniteY f)
    {x : points B S hS X}
    (hx : letI := pointTopology B S hS X
      x ∈ genericPoints (points B S hS X))
    (c : GenericChart B S hS x) (d : GenericChart B S hS (pointsMap B S hS X f x))
    (g : c.U ⟶ d.U) (hcomm : c.immersion ≫ f = yoneda.map g ≫ d.immersion)
    (hpoint : ((BigFppfOver.toScheme B S hS).map g) (schemePoint B S hS c.U c.point) =
      schemePoint B S hS d.U d.point) :
    IsIso (((BigFppfOver.toScheme B S hS).map g).stalkMap (schemePoint B S hS c.U c.point)) := by
  have hdX := hasDenseRepresentableOpenSubspace_of_isDecentSpace B S hS hX hdecX
  have hdY := hasDenseRepresentableOpenSubspace_of_isDecentSpace B S hS hY hdecY
  have hy := (hf.bijOn B S hS hX hY hdecX hdecY hfiniteX hfiniteY).mapsTo hx
  have h : IsIso (genericLocalRingMap B S hS hX hY hdX hdY hfiniteX hfiniteY f x hx hy) :=
    hf.isIso_genericLocalRingMap B S hS hX hY hdecX hdecY hfiniteX hfiniteY x hx
  rw [genericLocalRingMap, (exists_genericLocalRingMap B S hS hX hY hdX hdY hfiniteX hfiniteY f x hx
    hy).choose_spec c d g hcomm hpoint] at h
  let i := chartStalkIso B S hS hX hdX hfiniteX x hx c
  let s := ((BigFppfOver.toScheme B S hS).map g).stalkMap (schemePoint B S hS c.U c.point)
  let e := eqToHom (congrArg
    (fun z ↦ ((BigFppfOver.toScheme B S hS).obj d.U).presheaf.stalk z) hpoint.symm)
  have : IsIso (e ≫ s ≫ i.hom) :=
    IsIso.of_isIso_comp_left (chartStalkIso B S hS hY hdY hfiniteY _ hy d).inv _
  have : IsIso (s ≫ i.hom) := IsIso.of_isIso_comp_left e _
  exact IsIso.of_isIso_comp_right s i.hom

end AlgebraicGeometry.Space

end
