/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/MoreMorphisms/GenericFibre/ReductionToDomainBase.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import SchemeTheory.MoreOnMorphisms.GenericFibre.FibreBaseChange
public import SchemeTheory.MoreOnMorphisms.GenericFibre.GenericResidueField
public import SchemeTheory.MoreOnMorphisms.GenericFibre.GeometricallyReducedGenericFibre
public import SchemeTheory.MoreOnMorphisms.GenericFibre.UniversalHomeomorphismTransport

/-!
# Geometrically irreducible fibres near the generic point

A morphism of finite type onto an irreducible scheme `Y` whose fibre over the generic point is
geometrically irreducible has geometrically irreducible fibres over a nonempty open subscheme. The
case of an integral source over the spectrum of a domain with geometrically reduced generic fibre
is `AlgebraicGeometry.exists_open_geometricallyIrreducible_restrict_of_isDomain`; the general case
follows by a finite universal homeomorphism over which the generic fibre is geometrically reduced,
`AlgebraicGeometry.exists_finiteUniversalHomeomorphism_geometricallyReduced_genericFiber`
(Tag 0550).

## Main results

* `AlgebraicGeometry.exists_open_geometricallyIrreducible_restrict`: if the generic fibre is
  geometrically irreducible, so are the fibres over a nonempty open subscheme ([Stacks, Tag 0559]).

## References

* [Stacks Project, Lemma 37.27.5 (Tag 0559)](https://stacks.math.columbia.edu/tag/0559)
* [Stacks Project, Lemma 37.24.7 (Tag 0550)](https://stacks.math.columbia.edu/tag/0550)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits TopologicalSpace

universe u

namespace AlgebraicGeometry

/-- Geometric irreducibility of the fibre of `r ≫ pullback.fst a f` at a point `y'` is that of the
fibre of `f` at `a y'`, for a universal homeomorphism `r`. -/
private theorem geometricallyIrreducible_fiber_comp_fst_iff {X Y Y' X' : Scheme.{u}} (f : X ⟶ Y)
    (a : Y' ⟶ Y) (r : X' ⟶ pullback a f) [UniversalHomeomorphism r] (y' : Y') {y : Y}
    (hy : a y' = y) :
    GeometricallyIrreducible ((r ≫ pullback.fst a f).fiberToSpecResidueField y') ↔
      GeometricallyIrreducible (f.fiberToSpecResidueField y) :=
  (geometricallyIrreducible_fiber_comp_iff_of_universalHomeomorphism r (pullback.fst a f) y').trans
    (geometricallyIrreducible_fiber_pullbackFst_iff f a y' hy)

/-- An integral scheme of finite type over an integral affine scheme `Y` whose generic fibre is
geometrically irreducible and geometrically reduced has geometrically irreducible fibres over a
nonempty open subset of `Y`. -/
private theorem exists_open_geometricallyIrreducible_fiber_of_isAffine {X Y : Scheme.{u}}
    (f : X ⟶ Y) [IsIntegral X] [IsIntegral Y] [IsAffine Y] [LocallyOfFiniteType f] [QuasiCompact f]
    (hgi : GeometricallyIrreducible (f.fiberToSpecResidueField (genericPoint Y)))
    (hgr : GeometricallyReduced (f.fiberToSpecResidueField (genericPoint Y))) :
    ∃ V : Y.Opens, Nonempty V ∧
      ∀ y ∈ V, GeometricallyIrreducible (f.fiberToSpecResidueField y) := by
  have : MorphismProperty.RespectsIso @GeometricallyIrreducible.{u} :=
    MorphismProperty.IsStableUnderBaseChange.respectsIso
  have : MorphismProperty.RespectsIso @GeometricallyReduced.{u} :=
    MorphismProperty.IsStableUnderBaseChange.respectsIso
  let e : Y ≅ Spec Γ(Y, ⊤) := Y.isoSpec
  have he : e.hom (genericPoint Y) = genericPoint (Spec Γ(Y, ⊤)) := apply_genericPoint_of_isIso e
  obtain ⟨V, ⟨v⟩, hV⟩ :=
    exists_open_geometricallyIrreducible_restrict_of_isDomain Γ(Y, ⊤) (f ≫ e.hom)
      (he ▸
        (prop_fiberToSpecResidueField_comp_iso_iff (P := @GeometricallyIrreducible) f e _).2 hgi)
      (he ▸ (prop_fiberToSpecResidueField_comp_iso_iff (P := @GeometricallyReduced) f e _).2 hgr)
  obtain ⟨y, hy⟩ := e.hom.homeomorph.surjective v.1
  exact ⟨e.hom ⁻¹ᵁ V, ⟨⟨y, (hy ▸ v.2 : e.hom y ∈ V)⟩⟩, fun y hy ↦
    (prop_fiberToSpecResidueField_comp_iso_iff (P := @GeometricallyIrreducible) f e y).1
      ((geometricallyIrreducible_morphismRestrict_iff_forall _ V).1 hV ⟨e.hom y, hy⟩)⟩

/-- Let `f : X ⟶ Y` be a morphism to a base with generic point `η` and
with geometrically irreducible fibre over `η`. Let `a : Y' ⟶ Y` be an open map with dense range
whose source is integral and affine, let `r : X' ⟶ Y' ×_Y X` be a universal homeomorphism with
reduced source, and assume `r ≫ pullback.fst a f` is flat, of finite presentation, and has
geometrically reduced fibres over the generic points of `Y'`. Then `f` has geometrically irreducible
fibres over a nonempty open subscheme of `Y`. -/
private theorem exists_open_geometricallyIrreducible_of_universalHomeomorphismCover
    {X Y Y' X' : Scheme.{u}} (f : X ⟶ Y)
    {η : Y} (hη : IsGenericPoint η Set.univ)
    (hgen : GeometricallyIrreducible (f.fiberToSpecResidueField η))
    (a : Y' ⟶ Y) [IsIntegral Y'] [IsAffine Y'] (hao : IsOpenMap a)
    (had : Dense (Set.range a))
    (r : X' ⟶ pullback a f) [UniversalHomeomorphism r] [IsReduced X']
    (hflat : Flat (r ≫ pullback.fst a f))
    (hfp : FinitePresentation (r ≫ pullback.fst a f))
    (hredgen : ∀ η' : Y', IsGenericPoint η' Set.univ →
      GeometricallyReduced ((r ≫ pullback.fst a f).fiberToSpecResidueField η')) :
    ∃ W : Y.Opens, Nonempty W ∧ GeometricallyIrreducible (f ∣_ W) := by
  have : LocallyOfFinitePresentation (r ≫ pullback.fst a f) := hfp.1
  have : QuasiCompact (r ≫ pullback.fst a f) := hfp.2.1
  have hη' : IsGenericPoint (genericPoint Y') (Set.univ : Set Y') := by
    simpa using genericPoint_spec Y'
  have hgi := (geometricallyIrreducible_fiber_comp_fst_iff f a r (genericPoint Y')
    ((isGenericPoint_apply_of_denseRange a had hη').eq hη)).2 hgen
  have : IrreducibleSpace ((r ≫ pullback.fst a f).fiber (genericPoint Y')) :=
    GeometricallyIrreducible.irreducibleSpace_of_subsingleton
      (f := (r ≫ pullback.fst a f).fiberToSpecResidueField (genericPoint Y'))
  have : IrreducibleSpace X' := irreducibleSpace_of_isOpenMap_of_irreducibleSpace_fiber _
    (r ≫ pullback.fst a f).isOpenMap (genericPoint Y') hη'
  have : IsIntegral X' := isIntegral_of_irreducibleSpace_of_isReduced X'
  obtain ⟨V, ⟨v⟩, hV⟩ := exists_open_geometricallyIrreducible_fiber_of_isAffine
    (r ≫ pullback.fst a f) hgi (hredgen _ hη')
  refine ⟨⟨a '' V, hao _ V.isOpen⟩, ⟨⟨a v.1, v.1, v.2, rfl⟩⟩,
    (geometricallyIrreducible_morphismRestrict_iff_forall f _).2 ?_⟩
  rintro ⟨_, y, hy, rfl⟩
  exact (geometricallyIrreducible_fiber_comp_fst_iff f a r y rfl).1 (hV y hy)

/-- **Tag 0559**: a morphism of finite type onto an irreducible scheme whose fibre over the generic
point is geometrically irreducible has geometrically irreducible fibres over a nonempty open
subscheme. -/
@[stacks 0559]
theorem exists_open_geometricallyIrreducible_restrict {X Y : Scheme.{u}} (f : X ⟶ Y)
    [IrreducibleSpace Y] [LocallyOfFiniteType f] [QuasiCompact f] (η : Y)
    (hη : IsGenericPoint η Set.univ)
    [hgen : GeometricallyIrreducible (f.fiberToSpecResidueField η)] :
    ∃ V : Y.Opens, Nonempty V ∧ GeometricallyIrreducible (f ∣_ V) := by
  obtain ⟨V, hVne, Y', g, hgfin, hghom, hY'int, hY'aff, hrest⟩ :=
    exists_finiteUniversalHomeomorphism_geometricallyReduced_genericFiber f
  obtain ⟨hg'fin, hg'hom, hflat, hfp, hred⟩ := hrest
  have hgh : IsHomeomorph g := universalHomeomorphism_isHomeomorph g
  have hrange : Set.range (g ≫ V.ι) = (V : Set Y) := by
    rw [Scheme.Hom.comp_base, TopCat.coe_comp, Set.range_comp, hgh.surjective.range_eq,
      Set.image_univ, Scheme.Opens.range_ι]
  have : IsReduced (pullback (g ≫ V.ι) f).nilradical.subscheme :=
    isReduced_nilradical_subscheme _
  refine exists_open_geometricallyIrreducible_of_universalHomeomorphismCover f hη hgen
    (g ≫ V.ι) (V.ι.isOpenEmbedding.isOpenMap.comp hgh.isOpenMap)
    (hrange ▸ V.isOpen.dense hVne)
    (pullback (g ≫ V.ι) f).nilradical.subschemeι hflat hfp hred

end AlgebraicGeometry
