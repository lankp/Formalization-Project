/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/BirationalMorphism/ChartFactorization.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.Spaces.BirationalMorphism.SchematicLocus
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.Spaces.FiniteOverDenseOpenSubspace
public import AlgebraicSpaceTheory.MoreOnMorphismsOfSpaces.FiniteProperQuasiFinite
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.Affine
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.UniversallyClosedAffineBase
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Stacks.QuasiSeparatedDiagonal
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SpectralPoints
public import AlgebraicSpaceTheory.TopologiesOnAlgebraicSpaces.Spaces.FpqcCoveringBaseChange

/-!
# Open charts of an algebraic space at a point

An open chart of an algebraic space $F$ at a point $x$ is an open immersion of a scheme into $F$
with a point over $x$. It factors through the schematic locus of $F$. Two charts at $x$ have a
common refinement, and a morphism which sends generic points to generic points is given on charts by
morphisms of schemes.

## Main definitions

* `AlgebraicGeometry.Space.chartFactorHom`: the factorization of an open chart through the schematic
  locus.

## Main results

* `AlgebraicGeometry.Space.chartFactorHom_isOpenImmersion_scheme`: it is an open immersion.
* `AlgebraicGeometry.Space.exists_genericChart_comp_eq`: a morphism on charts.
* `AlgebraicGeometry.Space.exists_commonGenericChartRefinement`: the common refinement of two
  charts.

## References

* [Stacks Project, Tag 0ACV](https://stacks.math.columbia.edu/tag/0ACV)
* [Stacks Project, Tag 06NH](https://stacks.math.columbia.edu/tag/06NH)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits TopologicalSpace

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- The morphism of functors of points from an open chart of $F$ at a point $x$ to the scheme which
represents the schematic locus of $F$. -/
noncomputable def chartFactorNatTrans
    {F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    (hF : IsAlgebraicSpace B S hS F)
    {x : points B S hS F} (c : GenericChart B S hS x) :
    yoneda.obj c.U ⟶ yoneda.obj (schematicScheme B S hS hF) := by
  let R := Subfunctor.range c.immersion
  have hRopen := isOpenSubspace_subfunctorRange
    B S hS (isAlgebraicSpace_yoneda B S hS c.U) c.isOpen
  letI : Mono c.immersion :=
    AlgebraicGeometry.Space.mono_of_isOpenImmersion B S hS c.immersion c.isOpen
  letI : IsIso (Subfunctor.toRange c.immersion) := by infer_instance
  have hRrep : R.toFunctor.IsRepresentable :=
    isRepresentable_of_natIso _ (asIso (Subfunctor.toRange c.immersion))
  let Z := schematicLocus B S hS F
  have hZrep : Z.toFunctor.IsRepresentable :=
    (isOpenSubspace_and_isRepresentable_schematicLocus_of_isAlgebraicSpace B S hS hF).2
  letI : Z.toFunctor.IsRepresentable := hZrep
  let j : R.toFunctor ⟶ Z.toFunctor :=
    Subfunctor.homOfLe (le_schematicLocus B S hS F R hRopen hRrep)
  let α : yoneda.obj c.U ⟶ yoneda.obj (schematicScheme B S hS hF) :=
    Subfunctor.toRange c.immersion ≫ j ≫ Z.toFunctor.reprW.inv
  exact α

/-- An open chart of $F$ at a point $x$ factors through the schematic locus of $F$: the morphism of
schemes. -/
noncomputable def chartFactorHom
    {F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    (hF : IsAlgebraicSpace B S hS F)
    {x : points B S hS F} (c : GenericChart B S hS x) :
    c.U ⟶ schematicScheme B S hS hF :=
  yoneda.preimage (chartFactorNatTrans B S hS hF c)

/-- The morphism of functors of points of `chartFactorHom`. -/
private theorem yoneda_map_chartFactorHom
    {F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    (hF : IsAlgebraicSpace B S hS F)
    {x : points B S hS F} (c : GenericChart B S hS x) :
    yoneda.map (chartFactorHom B S hS hF c) =
      chartFactorNatTrans B S hS hF c :=
  yoneda.map_preimage _

/-- An open chart of $F$ is its factorization through the schematic locus followed by the inclusion
of the schematic locus. -/
theorem chartFactorHom_fac
    {F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    (hF : IsAlgebraicSpace B S hS F)
    {x : points B S hS F} (c : GenericChart B S hS x) :
    yoneda.map (chartFactorHom B S hS hF c) ≫ schematicChart B S hS hF =
      c.immersion := by
  rw [yoneda_map_chartFactorHom]
  simp [chartFactorNatTrans, schematicChart, schematicScheme, Category.assoc]

/-- If a morphism of schemes $g \colon W \to V$ sends the point of the represented algebraic space
given by $p$ to that given by $q$, then it sends the point of $W$ under $p$ to the point of $V$
under $q$. -/
private theorem map_schemePoint_eq {W V : BigFppfOver B S hS} (g : W ⟶ V)
    (p : FieldValuedPoint B S hS (yoneda.obj W)) (q : FieldValuedPoint B S hS (yoneda.obj V))
    (h : pointsMap B S hS (yoneda.obj W) (yoneda.map g) (p.class B S hS _) =
      q.class B S hS _) :
    ((BigFppfOver.toScheme B S hS).map g) (schemePoint B S hS W p) = schemePoint B S hS V q :=
  (schemePoint_map_yoneda B S hS g p).symm.trans (schemePoint_eq_of_class_eq B S hS V _ q
    (by simpa only [pointsMap_class] using h))

/-- The factorization of an open chart through the schematic locus is an open immersion of
schemes. -/
theorem chartFactorHom_isOpenImmersion_scheme
    {F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (hF : IsAlgebraicSpace B S hS F)
    {x : points B S hS F} (c : GenericChart B S hS x) :
    AlgebraicGeometry.IsOpenImmersion
      ((BigFppfOver.toScheme B S hS).map (chartFactorHom B S hS hF c)) := by
  have : Mono (schematicChart B S hS hF) :=
    mono_of_isOpenImmersion B S hS _ (isOpenImmersion_schematicChart B S hS hF)
  have := inverseImage_isStableUnderBaseChange B S hS
    (P := @AlgebraicGeometry.IsOpenImmersion.{u}) inferInstance
  refine (MorphismProperty.relative_map_iff (F := yoneda)
    (P := MorphismProperty.inverseImage (@AlgebraicGeometry.IsOpenImmersion.{u} :
      MorphismProperty Scheme.{u}) (BigFppfOver.toScheme B S hS))).1
    (isOpenImmersion_of_comp_mono B S hS _ (schematicChart B S hS hF) ?_)
  rw [chartFactorHom_fac]
  exact c.isOpen

/-- Let $x$ be a generic point of $F$. The factorization of an open chart at $x$ through the
schematic locus sends the point of the chart to the point of the schematic locus. -/
theorem chartFactorHom_point_eq
    {F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    (hF : IsAlgebraicSpace B S hS F)
    (hdense : HasDenseRepresentableOpenSubspace B S hS F)
    (hfinite : (letI := pointTopology B S hS F
      (irreducibleComponents (points B S hS F)).Finite))
    {x : points B S hS F}
    (hx : letI := pointTopology B S hS F
      x ∈ genericPoints (points B S hS F))
    (c : GenericChart B S hS x) :
    ((BigFppfOver.toScheme B S hS).map
      (chartFactorHom B S hS hF c)) (schemePoint B S hS c.U c.point) =
    schemePoint B S hS (schematicScheme B S hS hF)
      (schematicRepresentative B S hS hF hdense hfinite x hx) := by
  let s := schematicGenericChart B S hS hF hdense hfinite x hx
  have : Mono (schematicChart B S hS hF) :=
    AlgebraicGeometry.Space.mono_of_isOpenImmersion B S hS _
      (isOpenImmersion_schematicChart B S hS hF)
  have hpt := map_schemePoint_eq B S hS (chartFactorHom B S hS hF c) c.point s.point
    (pointsMap_injective_of_mono B S hS (schematicChart B S hS hF)
      (by rw [← pointsMap_comp_apply, chartFactorHom_fac, c.mapsTo]; exact s.mapsTo.symm))
  simpa [s, schematicGenericChart] using hpt

/-- Let $g \colon U \to Y$ be a morphism and $d \colon V \to Y$ an open immersion of algebraic
spaces with $U$ and $V$ schemes, and let $p$ and $q$ be points of $U$ and $V$ with the same image in
$|Y|$. Then $W = U \times_Y V$ is an open subscheme of $U$ with a point over $p$ and $q$. -/
private theorem exists_chart_of_pointsMap_eq {Y : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    {U V : BigFppfOver B S hS} (g : yoneda.obj U ⟶ Y) (d : yoneda.obj V ⟶ Y)
    (hd : IsOpenImmersion B S hS d) (p : points B S hS (yoneda.obj U))
    (q : points B S hS (yoneda.obj V))
    (h : pointsMap B S hS _ g p = pointsMap B S hS _ d q) :
    ∃ (W : BigFppfOver B S hS) (u : W ⟶ U) (v : W ⟶ V)
      (r : FieldValuedPoint B S hS (yoneda.obj W)), IsOpenImmersion B S hS (yoneda.map u) ∧
      yoneda.map u ≫ g = yoneda.map v ≫ d ∧
      pointsMap B S hS _ (yoneda.map u) (r.class B S hS _) = p ∧
      pointsMap B S hS _ (yoneda.map v) (r.class B S hS _) = q := by
  have sq := hd.rep.isPullback' g
  obtain ⟨w, hwq, hwp⟩ := exists_points_of_isPullback B S hS sq q p h.symm
  obtain ⟨r, rfl⟩ := Quot.exists_rep w
  exact ⟨_, hd.rep.snd g, hd.rep.fst' g, r,
    isOpenImmersion_yoneda_map B S hS _ (hd.property g _ _ sq), sq.w.symm, hwp, hwq⟩

/-- Let $f \colon X \to Y$ be a morphism of algebraic spaces which sends a generic point $x$ of $X$
to a generic point of $Y$. There are open charts at $x$ and $f(x)$ and a morphism of schemes between
them over $f$, compatible with the chosen points. -/
theorem exists_genericChart_comp_eq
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
    ∃ (c : GenericChart B S hS x)
      (d : GenericChart B S hS (pointsMap B S hS X f x))
      (g : c.U ⟶ d.U),
      c.immersion ≫ f = yoneda.map g ≫ d.immersion ∧
      ((BigFppfOver.toScheme B S hS).map g)
        (schemePoint B S hS c.U c.point) =
          schemePoint B S hS d.U d.point := by
  let s := schematicGenericChart B S hS hX hdenseX hfiniteX x hx
  let d := schematicGenericChart B S hS hY hdenseY hfiniteY (pointsMap B S hS X f x) hy
  obtain ⟨W, u, v, r, hu, huv, hr, hr'⟩ := exists_chart_of_pointsMap_eq B S hS (s.immersion ≫ f)
    d.immersion d.isOpen (s.point.class B S hS _) (d.point.class B S hS _)
    (by rw [pointsMap_comp_apply, s.mapsTo, d.mapsTo])
  exact ⟨⟨W, yoneda.map u ≫ s.immersion, isOpenImmersion_comp B S hS _ _ hu s.isOpen, r,
    by rw [pointsMap_comp_apply, hr, s.mapsTo]⟩, d, v, (Category.assoc _ _ _).trans huv,
    map_schemePoint_eq B S hS v r d.point hr'⟩

/-- Two open charts at a point of an algebraic space have a common refinement, compatible with the
chosen points. -/
theorem exists_commonGenericChartRefinement
    {F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    {x : points B S hS F}
    (c d : GenericChart B S hS x) :
    ∃ (e : GenericChart B S hS x) (u : e.U ⟶ c.U) (v : e.U ⟶ d.U),
      e.immersion = yoneda.map u ≫ c.immersion ∧
      e.immersion = yoneda.map v ≫ d.immersion ∧
      ((BigFppfOver.toScheme B S hS).map u)
        (schemePoint B S hS e.U e.point) =
          schemePoint B S hS c.U c.point ∧
      ((BigFppfOver.toScheme B S hS).map v)
        (schemePoint B S hS e.U e.point) =
          schemePoint B S hS d.U d.point := by
  obtain ⟨W, u, v, r, hu, huv, hr, hr'⟩ := exists_chart_of_pointsMap_eq B S hS c.immersion
    d.immersion d.isOpen (c.point.class B S hS _) (d.point.class B S hS _)
    (c.mapsTo.trans d.mapsTo.symm)
  exact ⟨⟨W, yoneda.map u ≫ c.immersion, isOpenImmersion_comp B S hS _ _ hu c.isOpen, r,
    by rw [pointsMap_comp_apply, hr, c.mapsTo]⟩, u, v, rfl, huv,
    map_schemePoint_eq B S hS u r c.point hr, map_schemePoint_eq B S hS v r d.point hr'⟩

end AlgebraicGeometry.Space
