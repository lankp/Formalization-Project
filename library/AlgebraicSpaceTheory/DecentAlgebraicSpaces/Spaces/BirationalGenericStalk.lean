/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/BirationalGenericStalk.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules, docstrings and
proofs.
-/
module

public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.Spaces.BirationalMorphism.IsBirational
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.Spaces.GenericPointsFiniteComponents
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.Specializations
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.BirationalMorphism.OpenCharts
public import SchemeTheory.TopologiesOnSchemes.FppfCompletedLocalRing

/-!
# Birational morphisms over the local ring at a generic point

Let `f : X ⟶ Y` be a birational morphism of decent algebraic spaces with finitely many irreducible
components and `y` a generic point of one of the components of `Y`.  Then the base change of `f` to
the spectrum of the local ring of `Y` at `y` is an isomorphism.

## Main definitions

* `AlgebraicGeometry.Space.genericStalkSpec`: the spectrum of the local ring at a generic point.
* `AlgebraicGeometry.Space.genericStalkInclusion`: its morphism to the schematic locus.
* `AlgebraicGeometry.Space.fromGenericStalk`: its morphism to the algebraic space.

## Main results

* `AlgebraicGeometry.Space.IsBirational.eq_of_pointsMap_eq`: a generic point of `X` is the only
  point of its fiber.
* `AlgebraicGeometry.Space.isIso_pullback_snd_fromGenericStalk_of_isBirational`: the statement above
  (Stacks 0BBD).

## Implementation notes

Let `x` be the generic point of `X` over `y`, and `c ⊆ X`, `d ⊆ Y` open subschemes with `x ∈ c`,
`y ∈ d` and `f(c) ⊆ d`.  The morphism `c ⟶ d` induces an isomorphism on the local rings at `x`.  So
the base change of `f` has a section, and `x` is the only point over `y`, since the points over
`y` are specializations of `x` with algebraic residue field extension.  Hence the base change is a
monomorphism.

## References

* [Stacks Project, Tag 0BBD](https://stacks.math.columbia.edu/tag/0BBD)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits TopologicalSpace Cardinal

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
  {Y : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
  (hY : IsAlgebraicSpace B S hS Y)
  (hdenseY : HasDenseRepresentableOpenSubspace B S hS Y)
  (hfiniteY : (letI := pointTopology B S hS Y
    (irreducibleComponents (points B S hS Y)).Finite))
  (y : points B S hS Y)
  (hy : letI := pointTopology B S hS Y
    y ∈ genericPoints (points B S hS Y))

/-- The spectrum of the local ring of an algebraic space at a generic point. -/
noncomputable def genericStalkSpec : BigFppfOver B S hS :=
  let U := schematicScheme B S hS hY
  let z := schemePoint B S hS U (schematicRepresentative B S hS hY hdenseY hfiniteY y hy)
  let q : B.obj (B.contains_spec_stalk_of_contains U.left.property z) ⟶ U.left :=
    B.inclusion.preimage (((BigFppfOver.toScheme B S hS).obj U).fromSpecStalk z)
  Over.mk (q ≫ U.hom)

/-- The morphism from the spectrum of the local ring at a generic point to the schematic locus. -/
noncomputable def genericStalkInclusion :
    genericStalkSpec B S hS hY hdenseY hfiniteY y hy ⟶ schematicScheme B S hS hY :=
  Over.homMk (B.inclusion.preimage
    (((BigFppfOver.toScheme B S hS).obj (schematicScheme B S hS hY)).fromSpecStalk
      (schemePoint B S hS (schematicScheme B S hS hY)
        (schematicRepresentative B S hS hY hdenseY hfiniteY y hy)))) rfl

/-- The morphism of schemes that underlies `genericStalkInclusion`. -/
theorem toScheme_map_genericStalkInclusion :
    (BigFppfOver.toScheme B S hS).map
        (genericStalkInclusion B S hS hY hdenseY hfiniteY y hy) =
      ((BigFppfOver.toScheme B S hS).obj (schematicScheme B S hS hY)).fromSpecStalk
        (schemePoint B S hS (schematicScheme B S hS hY)
          (schematicRepresentative B S hS hY hdenseY hfiniteY y hy)) :=
  B.inclusion.map_preimage _

/-- The morphism from the spectrum of the local ring at a generic point to the algebraic space. -/
noncomputable def fromGenericStalk :
    yoneda.obj (genericStalkSpec B S hS hY hdenseY hfiniteY y hy) ⟶ Y :=
  yoneda.map (genericStalkInclusion B S hS hY hdenseY hfiniteY y hy) ≫ schematicChart B S hS hY

/-! ### Points over a generic point -/

include hY in
/-- Let `y` be a generic point of a decent algebraic space.  Every point over `y` is a
specialization of a generic point over `y`. -/
private theorem exists_genericPoint_specializes {X : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    (hX : IsAlgebraicSpace B S hS X) (hdecentX : IsDecentSpace B S hS X)
    (hdecentY : IsDecentSpace B S hS Y) (f : X ⟶ Y) {x : points B S hS X}
    (hx : letI := pointTopology B S hS Y
      pointsMap B S hS X f x ∈ genericPoints (points B S hS Y)) :
    letI := pointTopology B S hS X
    ∃ η : points B S hS X, η ∈ genericPoints (points B S hS X) ∧
      pointsMap B S hS X f η = pointsMap B S hS X f x ∧ η ⤳ x := by
  let := pointTopology B S hS X
  let := pointTopology B S hS Y
  have : QuasiSober (points B S hS X) := quasiSober_points_of_isDecentSpace B S hS hX hdecentX
  have : T0Space (points B S hS Y) := t0Space_points_of_isDecentSpace B S hS hY hdecentY
  obtain ⟨Z, hZ, hxZ⟩ := exists_mem_irreducibleComponents_subset_of_isIrreducible (closure {x})
    isIrreducible_singleton.closure
  let η := genericPoints.ofComponent ⟨Z, hZ⟩
  have hη : η.1 ⤳ x := by
    rw [specializes_iff_mem_closure, (genericPoints.isGenericPoint_ofComponent ⟨Z, hZ⟩).def]
    exact hxZ (subset_closure (Set.mem_singleton x))
  exact ⟨η.1, η.2, forall_specializes_eq_of_mem_genericPoints hx _
    (hη.map (continuous_pointsMap B S hS f)), hη⟩

/-- A birational morphism `f : X ⟶ Y` maps an open subscheme `c` of `X` that contains a given
generic point into the schematic locus of `Y`. -/
private theorem exists_genericChart_comp_eq_schematicChart {X : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    (hX : IsAlgebraicSpace B S hS X) (hdenseX : HasDenseRepresentableOpenSubspace B S hS X)
    (hfiniteX : (letI := pointTopology B S hS X
      (irreducibleComponents (points B S hS X)).Finite))
    (f : X ⟶ Y) (x : points B S hS X)
    (hx : letI := pointTopology B S hS X
      x ∈ genericPoints (points B S hS X))
    (hfx : letI := pointTopology B S hS Y
      pointsMap B S hS X f x ∈ genericPoints (points B S hS Y)) :
    ∃ (c : GenericChart B S hS x) (g : c.U ⟶ schematicScheme B S hS hY),
      c.immersion ≫ f = yoneda.map g ≫ schematicChart B S hS hY ∧
      ((BigFppfOver.toScheme B S hS).map g) (schemePoint B S hS c.U c.point) =
        schemePoint B S hS (schematicScheme B S hS hY)
          (schematicRepresentative B S hS hY hdenseY hfiniteY _ hfx) := by
  obtain ⟨c, d, g, hg, hp⟩ := exists_genericChart_comp_eq B S hS hX hY hdenseX hdenseY
    hfiniteX hfiniteY f x hx hfx
  refine ⟨c, g ≫ chartFactorHom B S hS hY d, ?_, ?_⟩
  · rw [hg, Functor.map_comp, Category.assoc, chartFactorHom_fac]
  · rw [Functor.map_comp, Scheme.Hom.comp_apply, hp]
    exact chartFactorHom_point_eq B S hS hY hdenseY hfiniteY hfx d

/-! ### The section -/

/-- If `g : U ⟶ V` induces an isomorphism on the stalks at `z`, then `Spec 𝒪_{V, g z} ⟶ V` factors
through `g`. -/
private lemma exists_section_fromSpecStalk
    {U V : Scheme.{u}} (g : U ⟶ V) (z : U) (w : V) (hzw : g z = w)
    [IsIso (g.stalkMap z)] :
    ∃ s : Spec (V.presheaf.stalk w) ⟶ U, s ≫ g = V.fromSpecStalk w := by
  subst w
  refine ⟨Spec.map (inv (g.stalkMap z)) ≫ U.fromSpecStalk z, ?_⟩
  rw [Category.assoc, ← Scheme.SpecMap_stalkMap_fromSpecStalk g (x := z), Spec.map_inv,
    IsIso.inv_hom_id_assoc]

/-- A morphism of schemes over a scheme of the site comes from a morphism of the site. -/
private theorem exists_comp_eq_of_toScheme {A U V : BigFppfOver B S hS} (q : A ⟶ V) (g : U ⟶ V)
    (s : (BigFppfOver.toScheme B S hS).obj A ⟶ (BigFppfOver.toScheme B S hS).obj U)
    (h : s ≫ (BigFppfOver.toScheme B S hS).map g = (BigFppfOver.toScheme B S hS).map q) :
    ∃ t : A ⟶ U, t ≫ g = q := by
  obtain ⟨t, rfl⟩ := B.inclusion.map_surjective (X := A.left) (Y := U.left) s
  have ht : t ≫ g.left = q.left := B.inclusion.map_injective ((B.inclusion.map_comp _ _).trans h)
  exact ⟨Over.homMk _ (by rw [← g.w, ← Category.assoc, ht, q.w]), Over.OverMorphism.ext ht⟩

/-! ### The uniqueness of the point over a generic point -/

/-- The residue field at `x` is algebraic over that at `f x`. -/
private def HasAlgebraicResidueField {X Y : Scheme.{u}} (f : X ⟶ Y) (x : X) : Prop :=
  letI := (f.residueFieldMap x).hom.toAlgebra
  Algebra.IsAlgebraic (Y.residueField (f x)) (X.residueField x)

private theorem HasAlgebraicResidueField.comp {X Y Z : Scheme.{u}} {f : X ⟶ Y} {g : Y ⟶ Z} {x : X}
    (hg : HasAlgebraicResidueField g (f x)) (hf : HasAlgebraicResidueField f x) :
    HasAlgebraicResidueField (f ≫ g) x := by
  let := (g.residueFieldMap (f x)).hom.toAlgebra
  let := (f.residueFieldMap x).hom.toAlgebra
  let : Algebra (Z.residueField (g (f x))) (X.residueField x) :=
    ((f ≫ g).residueFieldMap x).hom.toAlgebra
  have : IsScalarTower (Z.residueField (g (f x))) (Y.residueField (f x)) (X.residueField x) :=
    .of_algebraMap_eq' (congrArg CommRingCat.Hom.hom (Scheme.residueFieldMap_comp f g x))
  have : Algebra.IsAlgebraic (Z.residueField (g (f x))) (Y.residueField (f x)) := hg
  have : Algebra.IsAlgebraic (Y.residueField (f x)) (X.residueField x) := hf
  exact Algebra.IsAlgebraic.trans (Z.residueField (g (f x))) (Y.residueField (f x)) _

private theorem HasAlgebraicResidueField.of_comp {X Y Z : Scheme.{u}} {f : X ⟶ Y} {g : Y ⟶ Z}
    {x : X} (h : HasAlgebraicResidueField (f ≫ g) x) : HasAlgebraicResidueField g (f x) := by
  let := (g.residueFieldMap (f x)).hom.toAlgebra
  let := (f.residueFieldMap x).hom.toAlgebra
  let : Algebra (Z.residueField (g (f x))) (X.residueField x) :=
    ((f ≫ g).residueFieldMap x).hom.toAlgebra
  have : IsScalarTower (Z.residueField (g (f x))) (Y.residueField (f x)) (X.residueField x) :=
    .of_algebraMap_eq' (congrArg CommRingCat.Hom.hom (Scheme.residueFieldMap_comp f g x))
  have : Algebra.IsAlgebraic (Z.residueField (g (f x))) (X.residueField x) := h
  exact Algebra.IsAlgebraic.tower_bot (Z.residueField (g (f x))) (Y.residueField (f x))
    (X.residueField x)

private theorem HasAlgebraicResidueField.of_isIso_stalkMap {X Y : Scheme.{u}} (f : X ⟶ Y) (x : X)
    [IsIso (f.stalkMap x)] : HasAlgebraicResidueField f x := by
  have : IsIso (f.residueFieldMap x) :=
    (IsLocalRing.ResidueField.mapEquiv
      (asIso (f.stalkMap x)).commRingCatIsoToRingEquiv).toCommRingCatIso.isIso_hom
  let := (f.residueFieldMap x).hom.toAlgebra
  refine ⟨fun a ↦ ?_⟩
  obtain ⟨b, rfl⟩ := (ConcreteCategory.bijective_of_isIso (f.residueFieldMap x)).surjective a
  exact isAlgebraic_algebraMap b

private theorem HasAlgebraicResidueField.of_etale {X Y : Scheme.{u}} (f : X ⟶ Y) [Etale f] (x : X) :
    HasAlgebraicResidueField f x := by
  let := (f.residueFieldMap x).hom.toAlgebra
  exact inferInstanceAs (Algebra.IsAlgebraic (Y.residueField (f x)) (X.residueField x))

/-- Let `z ⤳ t` be a specialization in a fiber of `g : U ⟶ V`.  If `κ(z)` is algebraic over `κ(g
z)`, then `t = z`. -/
private theorem eq_of_specializes_of_algebraic_residueField
    {U V : Scheme.{u}} (g : U ⟶ V) {z t : U} (hst : z ⤳ t) (hgt : g t = g z)
    (halg : HasAlgebraicResidueField g z) : t = z := by
  let t' := (g.fiberHomeo (g z)).symm ⟨t, hgt⟩
  have hs : g.asFiber z ⤳ t' := by
    apply (g.fiberι (g z)).isEmbedding.isInducing.specializes_iff.mp
    simpa only [Scheme.Hom.fiberι_asFiber, t', Scheme.Hom.fiberι_fiberHomeo_symm] using hst
  have he : t' = g.asFiber z :=
    (AlgebraicGeometry.isClosed_asFiber_of_isAlgebraic_residueField g z
      halg).closure_subset hs.mem_closure
  simpa only [t', Scheme.Hom.fiberι_fiberHomeo_symm, Scheme.Hom.fiberι_asFiber] using
    congrArg (g.fiberι (g z)) he

private instance {F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} {x : points B S hS F}
    (c : GenericChart B S hS x) : Mono c.immersion :=
  mono_of_isOpenImmersion B S hS _ c.isOpen

section Chart

variable {X Z : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} {f : X ⟶ Z} {x : points B S hS X}
  {c : GenericChart B S hS x} {d : GenericChart B S hS (pointsMap B S hS X f x)}
  {g : c.U ⟶ d.U} (hcomm : c.immersion ≫ f = yoneda.map g ≫ d.immersion)
  (hg : IsIso (((BigFppfOver.toScheme B S hS).map g).stalkMap (schemePoint B S hS c.U c.point)))

include hcomm hg in
/-- Let `f : X ⟶ Z` map an open subscheme `c ∋ x` to an open subscheme `d`, with an isomorphism on
the stalks at `x`, and let `U ⟶ X` be étale with a morphism `v : U ⟶ d` over `Z`.  Then the residue
field of a point of `U` over `x` is algebraic over that of its image in `d`. -/
private theorem hasAlgebraicResidueField_of_etale_chart {U : BigFppfOver B S hS}
    {a : yoneda.obj U ⟶ X}
    (ha : (MorphismProperty.inverseImage (@Etale.{u} : MorphismProperty Scheme.{u})
      (BigFppfOver.toScheme B S hS)).presheaf a)
    {v : U ⟶ d.U} (hv : a ≫ f = yoneda.map v ≫ d.immersion) {q : points B S hS (yoneda.obj U)}
    (hq : pointsMap B S hS _ a q = x) :
    HasAlgebraicResidueField ((BigFppfOver.toScheme B S hS).map v) (pointsToScheme B S hS U q) := by
  let T := BigFppfOver.toScheme B S hS
  let j := c.isOpen.rep.snd a
  let k := c.isOpen.rep.fst' a
  have sq : IsPullback (yoneda.map k) (yoneda.map j) c.immersion a := c.isOpen.rep.isPullback' a
  obtain ⟨w, hwc, rfl⟩ :=
    exists_points_of_isPullback B S hS sq c.point.class q (c.mapsTo.trans hq.symm)
  have hw : T.map k (pointsToScheme B S hS _ w) = schemePoint B S hS c.U c.point :=
    (pointsToScheme_pointsMap_yoneda B S hS k w).symm.trans
      (congrArg (pointsToScheme B S hS c.U) hwc)
  have he : j ≫ v = k ≫ g := yoneda.map_injective ((cancel_mono d.immersion).1 (by
    rw [Functor.map_comp, Functor.map_comp, Category.assoc, Category.assoc, ← hv, ← hcomm,
      ← Category.assoc, ← Category.assoc, sq.w]))
  have : Etale (T.map k) := ha.property c.immersion (yoneda.map j) k sq.flip
  have : IsIso ((T.map g).stalkMap (T.map k (pointsToScheme B S hS _ w))) := hw.symm ▸ hg
  have h := (HasAlgebraicResidueField.of_isIso_stalkMap (T.map g) _).comp
    (.of_etale (T.map k) (pointsToScheme B S hS _ w))
  rw [← T.map_comp, ← he, T.map_comp] at h
  rw [pointsToScheme_pointsMap_yoneda]
  exact h.of_comp

/-- Let `t` be a point of `X` whose image in `Z` lies in an open subscheme `d`.  There is an étale
morphism `U ⟶ X` from a scheme whose image contains `t`, with a morphism `U ⟶ d` over `Z`. -/
private theorem exists_etale_chart_through_chart (hX : IsAlgebraicSpace B S hS X) (f : X ⟶ Z)
    {z : points B S hS Z} (d : GenericChart B S hS z) {t : points B S hS X}
    (ht : pointsMap B S hS X f t = z) :
    ∃ (U : BigFppfOver B S hS) (a : yoneda.obj U ⟶ X) (v : U ⟶ d.U)
      (q : points B S hS (yoneda.obj U)),
      (MorphismProperty.inverseImage (@Etale.{u} : MorphismProperty Scheme.{u})
        (BigFppfOver.toScheme B S hS)).presheaf a ∧
      a ≫ f = yoneda.map v ≫ d.immersion ∧ pointsMap B S hS _ a q = t := by
  obtain ⟨U₀, a₀, hs, ha⟩ := hX.exists_atlas
  obtain ⟨q₀, hq₀⟩ := (presheafSurjective_iff_isSurjective_yoneda B S hS X hX U₀ a₀).1 hs t
  let j := d.isOpen.rep.snd (a₀ ≫ f)
  have sq := d.isOpen.rep.isPullback' (a₀ ≫ f)
  obtain ⟨q, -, hq⟩ := exists_points_of_isPullback B S hS sq d.point.class q₀ (by
    rw [pointsMap_comp_apply, hq₀, d.mapsTo, ht])
  have : AlgebraicGeometry.IsOpenImmersion ((BigFppfOver.toScheme B S hS).map j) :=
    d.isOpen.property _ _ j sq
  exact ⟨_, yoneda.map j ≫ a₀, _, q, etale_comp_of_scheme B S hS j a₀ inferInstance ha,
    (Category.assoc _ _ _).trans sq.w.symm, by rw [pointsMap_comp_apply, hq, hq₀]⟩

include hcomm hg in
/-- Let `f : X ⟶ Z` map an open subscheme `c ∋ x` to an open subscheme `d`, with an isomorphism on
the stalks at `x`.  If `x ⤳ t` is a specialization in the decent algebraic space `X` and `f` maps
`t` and `x` to the same point, then `t = x`. -/
private theorem eq_of_specializes_of_isIso_stalkMap (hX : IsAlgebraicSpace B S hS X)
    (hdecent : IsDecentSpace B S hS X) {t : points B S hS X}
    (hft : pointsMap B S hS X f t = pointsMap B S hS X f x)
    (hst : letI := pointTopology B S hS X; x ⤳ t) : t = x := by
  let := pointTopology B S hS X
  let := pointTopology B S hS (yoneda.obj d.U)
  obtain ⟨U, a, v, q, ha, hv, rfl⟩ := exists_etale_chart_through_chart B S hS hX f d hft
  let := pointTopology B S hS (yoneda.obj U)
  have hvp (p) : pointsMap B S hS _ d.immersion (pointsMap B S hS _ (yoneda.map v) p) =
      pointsMap B S hS X f (pointsMap B S hS _ a p) := by
    rw [← pointsMap_comp_apply, ← hv, pointsMap_comp_apply]
  obtain ⟨q', hq, rfl⟩ := exists_specialization_lift_of_isDecentSpace B S hS X hdecent _ _ hst
    U a ha q rfl
  have hqv : pointsMap B S hS _ (yoneda.map v) q = pointsMap B S hS _ (yoneda.map v) q' :=
    pointsMap_injective_of_mono B S hS d.immersion ((hvp q).trans (hft.trans (hvp q').symm))
  exact congrArg _ (injective_pointsToScheme B S hS U (eq_of_specializes_of_algebraic_residueField
    ((BigFppfOver.toScheme B S hS).map v) (hq.map (schemePointsHomeomorph B S hS U).continuous)
    (by simpa only [pointsToScheme_pointsMap_yoneda] using congrArg (pointsToScheme B S hS d.U) hqv)
    (hasAlgebraicResidueField_of_etale_chart B S hS hcomm hg ha hv rfl)))

end Chart

/-- A generic point of `X` is the only point of its fiber under a birational morphism `X ⟶ Y`. -/
theorem IsBirational.eq_of_pointsMap_eq {X Y : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    (hX : IsAlgebraicSpace B S hS X) (hY : IsAlgebraicSpace B S hS Y)
    (hdecentX : IsDecentSpace B S hS X) (hdecentY : IsDecentSpace B S hS Y)
    (hfiniteX : (letI := pointTopology B S hS X
      (irreducibleComponents (points B S hS X)).Finite))
    (hfiniteY : (letI := pointTopology B S hS Y
      (irreducibleComponents (points B S hS Y)).Finite)) {f : X ⟶ Y}
    (hf : IsBirational B S hS hX hY hdecentX hdecentY hfiniteX hfiniteY f) {x t : points B S hS X}
    (hx : letI := pointTopology B S hS X
      x ∈ genericPoints (points B S hS X))
    (ht : pointsMap B S hS X f t = pointsMap B S hS X f x) : t = x := by
  let := pointTopology B S hS X
  let := pointTopology B S hS Y
  have hdX := hasDenseRepresentableOpenSubspace_of_isDecentSpace B S hS hX hdecentX
  have hdY := hasDenseRepresentableOpenSubspace_of_isDecentSpace B S hS hY hdecentY
  have hbij := hf.bijOn B S hS hX hY hdecentX hdecentY hfiniteX hfiniteY
  have hy := hbij.mapsTo hx
  obtain ⟨c, g, hcomm, hp⟩ :=
    exists_genericChart_comp_eq_schematicChart B S hS hY hdY hfiniteY hX hdX hfiniteX f x hx hy
  let d := schematicGenericChart B S hS hY hdY hfiniteY _ hy
  have hg := hf.isIso_stalkMap B S hS hX hY hdecentX hdecentY hfiniteX hfiniteY hx c d g hcomm hp
  obtain ⟨ξ, hξ, hξt, h⟩ :=
    exists_genericPoint_specializes B S hS hY hX hdecentX hdecentY f (ht ▸ hy)
  obtain rfl := hbij.injOn hξ hx (hξt.trans ht)
  exact eq_of_specializes_of_isIso_stalkMap B S hS (d := d) hcomm hg hX hdecentX ht h

/-! ### The base change is a monomorphism -/

private theorem hom_ext_of_comp_eq_of_isIso_stalkMap
    {Z U V : Scheme.{u}} (a b : Z ⟶ U) (g : U ⟶ V)
    (hab : a ≫ g = b ≫ g) (hpoint : ∀ t, a t = b t)
    (hg : ∀ t, IsIso (g.stalkMap (a t))) : a = b := by
  have hbase : a.base = b.base := by
    ext t
    exact hpoint t
  apply Scheme.Hom.ext'
  apply LocallyRingedSpace.forgetToSheafedSpace.map_injective
  apply SheafedSpace.hom_stalk_ext _ _ hbase
  intro t
  change a.stalkMap t = (U.presheaf.stalkCongr _).hom ≫ b.stalkMap t
  have := hg t
  apply (cancel_epi (g.stalkMap (a t))).mp
  rw [← Category.assoc, g.stalkMap_congr_point (a t) (b t) (hpoint t),
    ← Scheme.Hom.stalkMap_comp a g t, Category.assoc, ← Scheme.Hom.stalkMap_comp b g t]
  exact Scheme.Hom.stalkMap_congr_hom (a ≫ g) (b ≫ g) hab t

/-- The spectrum of the local ring at a generic point `y` maps to `y`. -/
private theorem pointsMap_fromGenericStalk (hdecentY : IsDecentSpace B S hS Y)
    (p : points B S hS (yoneda.obj (genericStalkSpec B S hS hY hdenseY hfiniteY y hy))) :
    pointsMap B S hS _ (fromGenericStalk B S hS hY hdenseY hfiniteY y hy) p = y := by
  let := pointTopology B S hS Y
  have : T0Space (points B S hS Y) := t0Space_points_of_isDecentSpace B S hS hY hdecentY
  let U := schematicScheme B S hS hY
  let := pointTopology B S hS (yoneda.obj U)
  let z := schematicRepresentative B S hS hY hdenseY hfiniteY y hy
  have hz : pointsMap B S hS _ (schematicChart B S hS hY) z.class = y :=
    (schematicGenericChart B S hS hY hdenseY hfiniteY y hy).mapsTo
  let q := genericStalkInclusion B S hS hY hdenseY hfiniteY y hy
  have hs : pointsToScheme B S hS U (pointsMap B S hS _ (yoneda.map q) p) ⤳
      pointsToScheme B S hS U z.class := by
    rw [pointsToScheme_pointsMap_yoneda, toScheme_map_genericStalkInclusion]
    exact Scheme.range_fromSpecStalk.subset ⟨_, rfl⟩
  have h := ((schemePointsHomeomorph B S hS U).isInducing.specializes_iff
    (x := pointsMap B S hS _ (yoneda.map q) p) (y := z.class)).1 hs |>.map
      (continuous_pointsMap B S hS (schematicChart B S hS hY))
  rw [hz, ← pointsMap_comp_apply] at h
  exact forall_specializes_eq_of_mem_genericPoints hy _ h

section Mono

variable {X Z : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} {f : X ⟶ Z} {x : points B S hS X}
  {c : GenericChart B S hS x} {d : GenericChart B S hS (pointsMap B S hS X f x)}
  {g : c.U ⟶ d.U} (hcomm : c.immersion ≫ f = yoneda.map g ≫ d.immersion)
  (hg : IsIso (((BigFppfOver.toScheme B S hS).map g).stalkMap (schemePoint B S hS c.U c.point)))

/-- A morphism `W ⟶ X` whose image is `{x}` factors through each open subscheme `c ∋ x`. -/
private theorem exists_comp_immersion_eq (hX : IsAlgebraicSpace B S hS X) {W : BigFppfOver B S hS}
    {a : yoneda.obj W ⟶ X} (ha : ∀ p, pointsMap B S hS _ a p = x) :
    ∃ b : W ⟶ c.U, yoneda.map b ≫ c.immersion = a ∧
      ∀ t, (BigFppfOver.toScheme B S hS).map b t = schemePoint B S hS c.U c.point := by
  obtain ⟨b, rfl⟩ := exists_yoneda_map_comp_eq B S hS hX c.isOpen a (by
    rintro _ ⟨p, rfl⟩
    exact ⟨c.point.class, c.mapsTo.trans (ha p).symm⟩)
  refine ⟨b, rfl, fun t ↦ ?_⟩
  obtain ⟨p, rfl⟩ := surjective_pointsToScheme B S hS W t
  rw [← pointsToScheme_pointsMap_yoneda]
  exact congrArg (pointsToScheme B S hS c.U) (pointsMap_injective_of_mono B S hS c.immersion
    (a₂ := c.point.class) (by
      rw [← pointsMap_comp_apply, ha p, c.mapsTo]))

include hcomm hg in
/-- Let `f : X ⟶ Z` map an open subscheme `c ∋ x` to an open subscheme `d`, with an isomorphism on
the stalks at `x`.  Then morphisms `W ⟶ X` with image `{x}` are determined by their composition
with `f`. -/
private theorem hom_ext_of_pointsMap_eq (hX : IsAlgebraicSpace B S hS X) {W : BigFppfOver B S hS}
    {a b : yoneda.obj W ⟶ X} (hab : a ≫ f = b ≫ f) (ha : ∀ p, pointsMap B S hS _ a p = x)
    (hb : ∀ p, pointsMap B S hS _ b p = x) : a = b := by
  let T := BigFppfOver.toScheme B S hS
  obtain ⟨a, rfl, ha'⟩ := exists_comp_immersion_eq B S hS (c := c) hX ha
  obtain ⟨b, rfl, hb'⟩ := exists_comp_immersion_eq B S hS (c := c) hX hb
  have he : a ≫ g = b ≫ g := yoneda.map_injective ((cancel_mono d.immersion).1 (by
    rw [Functor.map_comp, Functor.map_comp, Category.assoc, Category.assoc, ← hcomm,
      ← Category.assoc, ← Category.assoc, hab]))
  have h : T.map a = T.map b := hom_ext_of_comp_eq_of_isIso_stalkMap _ _ (T.map g)
    (by rw [← T.map_comp, he, T.map_comp]) (fun t ↦ (ha' t).trans (hb' t).symm)
    fun t ↦ (ha' t).symm ▸ hg
  rw [T.map_injective h]

include hcomm hg in
/-- Let `f : X ⟶ Z` map an open subscheme `c ∋ x` to an open subscheme `d`, with an isomorphism on
the stalks at `x`.  If `x` is the only point of its fiber and the image of `q : A ⟶ Z` is that of
`x`, then `X ×_Z A ⟶ A` is a monomorphism. -/
private theorem mono_pullback_snd_of_pointsMap_eq (hX : IsAlgebraicSpace B S hS X)
    {A : BigFppfOver B S hS} (q : yoneda.obj A ⟶ Z)
    (hfiber : ∀ t, pointsMap B S hS X f t = pointsMap B S hS X f x → t = x)
    (hq : ∀ p, pointsMap B S hS _ q p = pointsMap B S hS X f x) : Mono (pullback.snd f q) := by
  refine (NatTrans.mono_iff_mono_app _).2 fun W ↦ (mono_iff_injective _).2 fun a b hab ↦ ?_
  have h : yonedaEquiv.symm a ≫ pullback.snd f q = yonedaEquiv.symm b ≫ pullback.snd f q :=
    yonedaEquiv.injective (by
      rw [yonedaEquiv_comp, yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
      exact hab)
  have hpt (k : yoneda.obj W.unop ⟶ pullback f q) (p) :
      pointsMap B S hS _ (k ≫ pullback.fst f q) p = x := hfiber _ (by
    rw [← pointsMap_comp_apply, Category.assoc, pullback.condition, ← Category.assoc,
      pointsMap_comp_apply, hq])
  refine yonedaEquiv.symm.injective (pullback.hom_ext ?_ h)
  exact hom_ext_of_pointsMap_eq B S hS hcomm hg hX (by
    rw [Category.assoc, Category.assoc, pullback.condition, ← Category.assoc, h, Category.assoc])
    (hpt _) (hpt _)

end Mono

/-- **Stacks 0BBD**.  Let `f : X ⟶ Y` be a birational morphism of decent algebraic spaces with
finitely many irreducible components and `y` a generic point of a component of `Y`.  The base
change of `f` to the spectrum of the local ring of `Y` at `y` is an isomorphism. -/
@[stacks 0BBD]
theorem isIso_pullback_snd_fromGenericStalk_of_isBirational
    (hdecentY : IsDecentSpace B S hS Y)
    {X : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    (hX : IsAlgebraicSpace B S hS X)
    (hdecentX : IsDecentSpace B S hS X)
    (hfiniteX : (letI := pointTopology B S hS X
      (irreducibleComponents (points B S hS X)).Finite))
    (f : X ⟶ Y)
    (hf : IsBirational B S hS hX hY hdecentX hdecentY hfiniteX hfiniteY f) :
    IsIso (pullback.snd f (fromGenericStalk B S hS hY
      (hasDenseRepresentableOpenSubspace_of_isDecentSpace B S hS hY hdecentY)
      hfiniteY y hy)) := by
  let := pointTopology B S hS X
  have hdX := hasDenseRepresentableOpenSubspace_of_isDecentSpace B S hS hX hdecentX
  have hdY := hasDenseRepresentableOpenSubspace_of_isDecentSpace B S hS hY hdecentY
  have hbij := hf.bijOn B S hS hX hY hdecentX hdecentY hfiniteX hfiniteY
  obtain ⟨x, hx, rfl⟩ := hbij.surjOn hy
  obtain ⟨c, g, hcomm, hp⟩ :=
    exists_genericChart_comp_eq_schematicChart B S hS hY hdY hfiniteY hX hdX hfiniteX f x hx hy
  let d := schematicGenericChart B S hS hY hdY hfiniteY _ hy
  have hg := hf.isIso_stalkMap B S hS hX hY hdecentX hdecentY hfiniteX hfiniteY hx c d g hcomm hp
  have : Mono (pullback.snd f (fromGenericStalk B S hS hY hdY hfiniteY _ hy)) :=
    mono_pullback_snd_of_pointsMap_eq B S hS (d := d) hcomm hg hX _
      (fun _ ↦ hf.eq_of_pointsMap_eq B S hS hX hY hdecentX hdecentY hfiniteX hfiniteY hx)
      (pointsMap_fromGenericStalk B S hS hY hdY hfiniteY _ hy hdecentY)
  have : IsIso (((BigFppfOver.toScheme B S hS).map g).stalkMap (schemePoint B S hS c.U c.point)) :=
    hg
  obtain ⟨s, hs⟩ := exists_section_fromSpecStalk ((BigFppfOver.toScheme B S hS).map g)
    (schemePoint B S hS c.U c.point) _ hp
  obtain ⟨t, ht⟩ := exists_comp_eq_of_toScheme B S hS
    (genericStalkInclusion B S hS hY hdY hfiniteY _ hy) g s
    (hs.trans (toScheme_map_genericStalkInclusion B S hS hY hdY hfiniteY _ hy).symm)
  have : IsSplitEpi (pullback.snd f (fromGenericStalk B S hS hY hdY hfiniteY _ hy)) := .mk' {
    section_ := pullback.lift (yoneda.map t ≫ c.immersion) (𝟙 _) (by
      rw [Category.assoc, hcomm, ← Category.assoc, ← Functor.map_comp, ht]
      exact (Category.id_comp _).symm)
    id := pullback.lift_snd _ _ _ }
  exact isIso_of_mono_of_isSplitEpi _

end AlgebraicGeometry.Space

end
