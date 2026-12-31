/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Morphisms/Fibres/IrreducibleComponents.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to what this library needs;
names of modules, docstrings and proofs.
-/
module

public import SchemeTheory.Varieties.Geometrically.IrreducibleBaseChange
public import SchemeTheory.Varieties.Geometrically.IrreducibleSeparablyClosed

/-!
# Irreducible components of the fibres of a morphism of schemes

The number of irreducible components of a geometric fibre does not depend on the separably closed
extension of the residue field.  This number and the locus of geometrically irreducible fibres are
compatible with base change.

## Main definitions

* `AlgebraicGeometry.geometricFiber`: the base change of a fibre to an extension of the residue
  field.
* `AlgebraicGeometry.geometricIrreducibleComponentCount`: the number of irreducible components of
  the geometric fibres.

## Main results

* `AlgebraicGeometry.geometricallyIrreducibleFiberLocus_baseChange`: the locus of geometrically
  irreducible fibres is compatible with base change.
* `AlgebraicGeometry.encard_irreducibleComponents_geometricFiber`: each separably closed extension
  gives the same number.
* `AlgebraicGeometry.geometricIrreducibleComponentCount_pullback`: the number is compatible with
  base change.

## References

* [Stacks Project, Tag 0555](0555)
* [Stacks Project, Tag 0556](0556)
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry

private lemma encard_irreducibleComponents_eq_of_iso {X Y : Scheme.{u}} (e : X ≅ Y) :
    (irreducibleComponents X).encard = (irreducibleComponents Y).encard := by
  let h := Scheme.homeoOfIso e
  exact Set.encard_congr (Equiv.symm
    (irreducibleComponentsEquivOfIsPreirreducibleFiber h h.continuous h.isOpenMap
      (fun y ↦ (Set.subsingleton_singleton.preimage h.injective).isPreirreducible)
      h.surjective).toEquiv)

/-- The geometric fibre of `f` at `y` over an extension `K` of `κ(y)`: the fibre of `f` at `y`, base
changed to `K`. -/
def geometricFiber {X Y : Scheme.{u}} (f : X ⟶ Y) (y : Y) (K : Type u)
    [Field K] [Algebra (Y.residueField y) K] : Scheme.{u} :=
  pullback (f.fiberToSpecResidueField y)
    (Spec.map (CommRingCat.ofHom (algebraMap (Y.residueField y) K)))

/-- For a tower `M / L / κ(y)`, the base change to `M` of the geometric fibre over `L` is the
geometric fibre over `M`. -/
def geometricFiberIso {X Y : Scheme.{u}} (f : X ⟶ Y) (y : Y) (L M : Type u) [Field L] [Field M]
    [Algebra (Y.residueField y) L] [Algebra (Y.residueField y) M] [Algebra L M]
    [IsScalarTower (Y.residueField y) L M] :
    pullback (pullback.snd (f.fiberToSpecResidueField y)
        (Spec.map (CommRingCat.ofHom (algebraMap (Y.residueField y) L))))
      (Spec.map (CommRingCat.ofHom (algebraMap L M))) ≅ geometricFiber f y M :=
  pullbackLeftPullbackSndIso _ _ _ ≪≫ pullback.congrHom rfl (by
    refine (Spec.map_comp _ _).symm.trans (congrArg Spec.map (CommRingCat.hom_ext ?_))
    exact (IsScalarTower.algebraMap_eq (Y.residueField y) L M).symm)

/-- In a cartesian square with base change `g : Y' ⟶ Y`, the geometric fibre of `f'` at `y'` over
`K` is that of `f` at `g y'`. -/
def geometricFiberIsoOfIsPullback {X Y X' Y' : Scheme.{u}} {f : X ⟶ Y} {f' : X' ⟶ Y'} {i : X' ⟶ X}
    {g : Y' ⟶ Y} (h : IsPullback i f' f g) (y' : Y') (K : Type u) [Field K]
    [Algebra (Y'.residueField y') K] [Algebra (Y.residueField (g y')) K]
    (hK : algebraMap (Y.residueField (g y')) K =
      (algebraMap (Y'.residueField y') K).comp (g.residueFieldMap y').hom) :
    geometricFiber f' y' K ≅ geometricFiber f (g y') K :=
  ((IsPullback.of_hasPullback _ _).paste_horiz
    (isPullback_fiberToSpecResidueField_of_isPullback h y')).isoPullback ≪≫
      pullback.congrHom rfl (by
        exact (Spec.map_comp _ _).symm.trans (congrArg Spec.map (CommRingCat.hom_ext hK.symm)))

/-- The number of irreducible components of the geometric fibre of `f` at each point.
See also [EGA IV, 4.5.2], [EGA IV, 4.7.4]. -/
@[stacks 0556 "the function"]
def geometricIrreducibleComponentCount {X Y : Scheme.{u}} (f : X ⟶ Y) : Y → ℕ∞ := fun y ↦
  (irreducibleComponents
    (geometricFiber f y (SeparableClosure (Y.residueField y)))).encard

/-- The number of irreducible components of the geometric fibre over a separably closed extension
`K` of `κ(y)` does not depend on `K`.  See also [EGA IV, 4.5.1]. -/
@[stacks 0556 "well-definedness"]
theorem encard_irreducibleComponents_geometricFiber {X Y : Scheme.{u}} (f : X ⟶ Y)
    (y : Y) (K : Type u) [Field K] [Algebra (Y.residueField y) K] [IsSepClosed K] :
    (irreducibleComponents (geometricFiber f y K)).encard =
      geometricIrreducibleComponentCount f y := by
  let L := SeparableClosure (Y.residueField y)
  let φ : L →ₐ[Y.residueField y] K := IsSepClosed.lift
  let : Algebra L K := φ.toRingHom.toAlgebra
  have : IsScalarTower (Y.residueField y) L K := .of_algebraMap_eq fun x ↦ (φ.commutes x).symm
  rw [← encard_irreducibleComponents_eq_of_iso (geometricFiberIso f y L K)]
  exact Set.encard_congr (bijOn_irreducibleComponents_baseChange_of_isSepClosed L K _
    (pullback.snd (f.fiberToSpecResidueField y)
      (Spec.map (CommRingCat.ofHom (algebraMap (Y.residueField y) L))))).equiv

/-- The number of irreducible components of the geometric fibres is compatible with base change. -/
@[stacks 0556 "base change"]
theorem geometricIrreducibleComponentCount_pullback {X Y Y' : Scheme.{u}}
    (f : X ⟶ Y) (g : Y' ⟶ Y) :
    geometricIrreducibleComponentCount (pullback.snd f g) =
      geometricIrreducibleComponentCount f ∘ g := by
  funext y'
  let K := SeparableClosure (Y'.residueField y')
  let : Algebra (Y.residueField (g y')) K :=
    ((algebraMap (Y'.residueField y') K).comp (g.residueFieldMap y').hom).toAlgebra
  exact (encard_irreducibleComponents_eq_of_iso
    (geometricFiberIsoOfIsPullback (.of_hasPullback f g) y' K rfl)).trans
      (encard_irreducibleComponents_geometricFiber f (g y') K)

/-- In a cartesian square, the fibre of `f'` at `y'` is geometrically irreducible if and only if
that of `f` at the image of `y'` is. -/
private theorem geometricallyIrreducible_fiberToSpecResidueField_iff_of_isPullback
    {X Y X' Y' : Scheme.{u}} {f : X ⟶ Y} {f' : X' ⟶ Y'} {i : X' ⟶ X} {g : Y' ⟶ Y}
    (h : IsPullback i f' f g) (y' : Y') :
    GeometricallyIrreducible (f'.fiberToSpecResidueField y') ↔
      GeometricallyIrreducible (f.fiberToSpecResidueField (g y')) := by
  let : Algebra (Y.residueField (g y')) (Y'.residueField y') :=
    (g.residueFieldMap y').hom.toAlgebra
  have hp := isPullback_fiberToSpecResidueField_of_isPullback h y'
  have he : IsPullback hp.isoPullback.inv
      (pullback.snd (f.fiberToSpecResidueField (g y')) (Spec.map (g.residueFieldMap y')))
      (f'.fiberToSpecResidueField y') (𝟙 _) :=
    IsPullback.of_horiz_isIso ⟨hp.isoPullback_inv_snd.trans (Category.comp_id _).symm⟩
  exact ⟨fun hf ↦ (geometricallyIrreducible_iff_baseChange_fieldExtension
    (Y.residueField (g y')) (Y'.residueField y')
    (f.fiberToSpecResidueField (g y'))).mpr (MorphismProperty.of_isPullback he hf),
    fun hf ↦ MorphismProperty.of_isPullback hp hf⟩

/-- The locus of the points with geometrically irreducible fibre is compatible with base change. -/
@[stacks 0555 "the locus pulls back under the chosen fibre product"]
theorem geometricallyIrreducibleFiberLocus_baseChange
    {X Y Y' : Scheme.{u}} (f : X ⟶ Y) (g : Y' ⟶ Y) :
    {y' : Y' | GeometricallyIrreducible
      ((pullback.snd f g).fiberToSpecResidueField y')} =
      g ⁻¹' {y : Y | GeometricallyIrreducible (f.fiberToSpecResidueField y)} := by
  ext y'
  exact geometricallyIrreducible_fiberToSpecResidueField_iff_of_isPullback
    (IsPullback.of_hasPullback f g) y'

end AlgebraicGeometry

end

end
