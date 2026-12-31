/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/BirationalMorphism/SchematicLocus.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.RepresentableOpenSubspace
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.PointsOfFibresBaseChange
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.PointsOfFibresFiniteDecent
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.Spaces.FieldFibreConditions
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.Spaces.GenericPointsFiniteComponents
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.QuasiFiniteLocus
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.DenseSchematicLocusEquivalence
public import SchemeTheory.ConstructionsOfSchemes.RelativeDifferentialStalk.PullbackMono

/-!
# Open subschemes of an algebraic space around a generic point

Let `F` be an algebraic space with finitely many irreducible components and a dense open subspace
that is a scheme.  Then the generic points of the irreducible components lie in the schematic
locus.  The local ring of `F` at such a point is that of the schematic locus.

## Main definitions

* `AlgebraicGeometry.Space.HasDenseRepresentableOpenSubspace`: a dense open subspace is a scheme.
* `AlgebraicGeometry.Space.schematicScheme`, `AlgebraicGeometry.Space.schematicChart`: the schematic
  locus as a scheme, and its open immersion.
* `AlgebraicGeometry.Space.schematicRepresentative`: a generic point as a point of the schematic
  locus.
* `AlgebraicGeometry.Space.genericLocalRing`: the local ring at a generic point.
* `AlgebraicGeometry.Space.GenericChart`: the open subschemes that contain a given point, with their
  local rings `AlgebraicGeometry.Space.GenericChart.localRing`.
* `AlgebraicGeometry.Space.schematicGenericChart`: the schematic locus as such a subscheme.

## Main results

* `AlgebraicGeometry.Space.isOpenImmersion_schematicChart`: the schematic locus is open.
* `AlgebraicGeometry.Space.exists_schematicRepresentative`: it contains the generic points.
* `AlgebraicGeometry.Space.exists_yoneda_map_comp_eq`: morphisms into an open subscheme.

## References

* [Stacks Project, Tag 086U](https://stacks.math.columbia.edu/tag/086U)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits TopologicalSpace

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- The algebraic space `F` has a dense open subspace that is a scheme.  For a decent algebraic
space this is Stacks 086U. -/
abbrev HasDenseRepresentableOpenSubspace (F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u) : Prop :=
  letI := pointTopology B S hS F
  ∃ G : Subfunctor F, IsOpenSubspace B S hS G ∧ G.toFunctor.IsRepresentable ∧
    DenseRange (pointsMap B S hS G.toFunctor G.ι)

/-- A morphism `A ⟶ Y` factors through an open subscheme `v : C ⟶ Y` that contains its image. -/
theorem exists_yoneda_map_comp_eq {Y : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    (hY : IsAlgebraicSpace B S hS Y) {A C : BigFppfOver B S hS} {v : yoneda.obj C ⟶ Y}
    (hv : IsOpenImmersion B S hS v) (w : yoneda.obj A ⟶ Y)
    (hw : Set.range (pointsMap B S hS _ w) ⊆ Set.range (pointsMap B S hS _ v)) :
    ∃ g : A ⟶ C, yoneda.map g ≫ v = w := by
  have : Mono v := mono_of_isOpenImmersion B S hS v hv
  obtain ⟨g, hg⟩ := (factorsThrough_openSubspace_iff_points B S hS hY
    (isAlgebraicSpace_yoneda B S hS A) _ (isOpenSubspace_range_of_isOpenImmersion C v hv) w).2
      (by rwa [range_pointsMap_ι_range])
  refine ⟨yoneda.preimage (g ≫ inv (Subfunctor.toRange v)), ?_⟩
  rw [yoneda.map_preimage, Category.assoc, ← hg]
  exact congrArg (g ≫ ·) ((IsIso.inv_comp_eq _).2 (Subfunctor.toRange_ι v).symm)

/-- The schematic locus of an algebraic space, as a scheme. -/
noncomputable def schematicScheme
    {F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    (hF : IsAlgebraicSpace B S hS F) :
    BigFppfOver B S hS := by
  letI : (schematicLocus B S hS F).toFunctor.IsRepresentable :=
    (isOpenSubspace_and_isRepresentable_schematicLocus_of_isAlgebraicSpace B S hS hF).2
  exact (schematicLocus B S hS F).toFunctor.reprX

/-- The inclusion of the schematic locus. -/
noncomputable def schematicChart
    {F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    (hF : IsAlgebraicSpace B S hS F) :
    yoneda.obj (schematicScheme B S hS hF) ⟶ F := by
  let G := schematicLocus B S hS F
  letI : G.toFunctor.IsRepresentable :=
    (isOpenSubspace_and_isRepresentable_schematicLocus_of_isAlgebraicSpace B S hS hF).2
  exact G.toFunctor.reprW.hom ≫ G.ι

/-- The inclusion of the schematic locus is an open immersion. -/
theorem isOpenImmersion_schematicChart
    {F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    (hF : IsAlgebraicSpace B S hS F) :
    IsOpenImmersion B S hS (schematicChart B S hS hF) := by
  let G := schematicLocus B S hS F
  let : G.toFunctor.IsRepresentable :=
    (isOpenSubspace_and_isRepresentable_schematicLocus_of_isAlgebraicSpace B S hS hF).2
  change IsOpenImmersion B S hS (G.toFunctor.reprW.hom ≫ G.ι)
  exact MorphismProperty.RespectsIso.precomp _ G.toFunctor.reprW.hom G.ι
    ((isOpenSubspace_and_isRepresentable_schematicLocus_of_isAlgebraicSpace B S hS hF).1).2

/-- The generic points of the irreducible components lie in the schematic locus. -/
theorem exists_schematicRepresentative
    {F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    (hF : IsAlgebraicSpace B S hS F)
    (hdense : HasDenseRepresentableOpenSubspace B S hS F)
    (hfinite : (letI := pointTopology B S hS F
      (irreducibleComponents (points B S hS F)).Finite))
    (x : points B S hS F)
    (hx : letI := pointTopology B S hS F
      x ∈ genericPoints (points B S hS F)) :
    ∃ p : FieldValuedPoint B S hS
        (yoneda.obj (schematicScheme B S hS hF)),
      pointsMap B S hS _ (schematicChart B S hS hF)
        (p.class B S hS _) = x := by
  let := pointTopology B S hS F
  obtain ⟨G, hG, hGrep, hG'⟩ := hdense
  obtain ⟨z, rfl⟩ := mem_of_mem_genericPoints_of_dense
    (isOpen_range_pointsMap_of_isOpenImmersion B S hS G.ι hG.2) hG' hfinite hx
  obtain ⟨p, rfl⟩ := Quot.exists_rep z
  have := (isOpenSubspace_and_isRepresentable_schematicLocus_of_isAlgebraicSpace B S hS hF).2
  let i : G.toFunctor ⟶ yoneda.obj (schematicScheme B S hS hF) :=
    Subfunctor.homOfLe (le_schematicLocus B S hS F G hG hGrep) ≫
      (schematicLocus B S hS F).toFunctor.reprW.inv
  have hi : i ≫ schematicChart B S hS hF = G.ι := by
    simp [i, schematicChart, schematicScheme]
  refine ⟨p.map B S hS _ i, ?_⟩
  rw [← pointsMap_class, ← pointsMap_comp_apply, hi]

/-- A generic point as a field-valued point of the schematic locus. -/
noncomputable def schematicRepresentative
    {F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    (hF : IsAlgebraicSpace B S hS F)
    (hdense : HasDenseRepresentableOpenSubspace B S hS F)
    (hfinite : (letI := pointTopology B S hS F
      (irreducibleComponents (points B S hS F)).Finite))
    (x : points B S hS F)
    (hx : letI := pointTopology B S hS F
      x ∈ genericPoints (points B S hS F)) :
    FieldValuedPoint B S hS
      (yoneda.obj (schematicScheme B S hS hF)) :=
  (exists_schematicRepresentative B S hS hF hdense hfinite x hx).choose

/-- The local ring of an algebraic space at a generic point, defined on the schematic locus. -/
noncomputable def genericLocalRing
    {F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    (hF : IsAlgebraicSpace B S hS F)
    (hdense : HasDenseRepresentableOpenSubspace B S hS F)
    (hfinite : (letI := pointTopology B S hS F
      (irreducibleComponents (points B S hS F)).Finite))
    (x : points B S hS F)
    (hx : letI := pointTopology B S hS F
      x ∈ genericPoints (points B S hS F)) : CommRingCat.{u} :=
  ((BigFppfOver.toScheme B S hS).obj
    (schematicScheme B S hS hF)).presheaf.stalk
      (schemePoint B S hS (schematicScheme B S hS hF)
        (schematicRepresentative B S hS hF hdense hfinite x hx))

/-- The local ring at a generic point is local. -/
noncomputable instance genericLocalRing.isLocalRing
    {F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    (hF : IsAlgebraicSpace B S hS F)
    (hdense : HasDenseRepresentableOpenSubspace B S hS F)
    (hfinite : (letI := pointTopology B S hS F
      (irreducibleComponents (points B S hS F)).Finite))
    (x : points B S hS F)
    (hx : letI := pointTopology B S hS F
      x ∈ genericPoints (points B S hS F)) :
    IsLocalRing (genericLocalRing B S hS hF hdense hfinite x hx) := by
  exact inferInstanceAs (IsLocalRing (((BigFppfOver.toScheme B S hS).obj _).presheaf.stalk _))

/-- An open subscheme of an algebraic space with a field-valued point that represents `x`. -/
structure GenericChart
    {F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    (x : points B S hS F) where
  /-- The scheme over `S` serving as the chart. -/
  U : BigFppfOver B S hS
  /-- The morphism from the representable functor of `U` to `F`. -/
  immersion : yoneda.obj U ⟶ F
  /-- The morphism `immersion` is an open immersion. -/
  isOpen : IsOpenImmersion B S hS immersion
  /-- A field-valued point of `U`. -/
  point : FieldValuedPoint B S hS (yoneda.obj U)
  /-- The point `point` maps to `x` under `immersion`. -/
  mapsTo : pointsMap B S hS _ immersion
    (point.class B S hS _) = x

/-- The schematic locus as an open subscheme that contains a given generic point. -/
noncomputable def schematicGenericChart
    {F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    (hF : IsAlgebraicSpace B S hS F)
    (hdense : HasDenseRepresentableOpenSubspace B S hS F)
    (hfinite : (letI := pointTopology B S hS F
      (irreducibleComponents (points B S hS F)).Finite))
    (x : points B S hS F)
    (hx : letI := pointTopology B S hS F
      x ∈ genericPoints (points B S hS F)) :
    GenericChart B S hS x where
  U := schematicScheme B S hS hF
  immersion := schematicChart B S hS hF
  isOpen := isOpenImmersion_schematicChart B S hS hF
  point := schematicRepresentative B S hS hF hdense hfinite x hx
  mapsTo := (exists_schematicRepresentative B S hS hF hdense hfinite x hx).choose_spec

/-- The local ring of an open subscheme at its given point. -/
noncomputable abbrev GenericChart.localRing
    {F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    {x : points B S hS F}
    (c : GenericChart B S hS x) : CommRingCat.{u} :=
  ((BigFppfOver.toScheme B S hS).obj c.U).presheaf.stalk
    (schemePoint B S hS c.U c.point)

end AlgebraicGeometry.Space

end
