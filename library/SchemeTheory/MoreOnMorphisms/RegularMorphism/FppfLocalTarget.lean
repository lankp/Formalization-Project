/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/MoreMorphisms/RegularMorphism/FppfLocalTarget.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to what this library needs;
names of modules, docstrings and proofs.
-/
module

public import SchemeTheory.MoreOnMorphisms.Basic
public import SchemeTheory.MoreOnMorphisms.RegularMorphism
public import SchemeTheory.Varieties.Geometrically.RegularBaseChange

/-!
# Regular morphisms and geometrically regular fibres

## Main results

* `AlgebraicGeometry.Scheme.Hom.isRegular_iff_flat_and_geometricallyRegularFibers`: a morphism is
  regular if and only if it is flat and its fibres are geometrically regular.
* `AlgebraicGeometry.isGeometricallyRegularAt_iff_of_isOpenImmersion`,
  `AlgebraicGeometry.isGeometricallyRegular_iff_of_arrowIso`: geometric regularity over a field is
  invariant under open immersions, and under isomorphisms, also of the field.
* `AlgebraicGeometry.isGeometricallyRegular_fiber_iff_of_isPullback`: a locally Noetherian fibre is
  geometrically regular if and only if that of a base change locally of finite type is.

## References

* [Stacks Project, Tag 07R8](https://stacks.math.columbia.edu/tag/07R8)
* [Stacks Project, Tag 07RA](https://stacks.math.columbia.edu/tag/07RA)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits CommRingCat

universe u

namespace AlgebraicGeometry

/-- A morphism is regular if and only if it is flat and its fibres are geometrically regular
([Stacks, Tag 07R8], (1) and (2)).  See also [EGA IV, 6.8.4], [EGA IV, 17.5.2]. -/
public theorem Scheme.Hom.isRegular_iff_flat_and_geometricallyRegularFibers {X Y : Scheme.{u}}
    (f : X ⟶ Y) :
    f.IsRegular ↔ Flat f ∧ ∀ y : Y, IsGeometricallyRegular (f.fiberToSpecResidueField y) := by
  refine ⟨fun hf ↦ ⟨(Flat.iff_flat_stalkMap f).2 fun x ↦ (hf x).1, fun y z ↦ ?_⟩,
    fun ⟨hflat, hgeom⟩ x ↦ ⟨(Flat.iff_flat_stalkMap f).mp hflat x, hgeom (f x) (f.asFiber x)⟩⟩
  have key : ∀ (x : X) (h : f x = y), f.fiberι y z = x →
      IsGeometricallyRegularAt (f.fiberToSpecResidueField y) z := by
    rintro x rfl hz
    obtain rfl : z = f.asFiber x :=
      (f.fiberι (f x)).isEmbedding.injective (hz.trans (f.fiberι_asFiber x).symm)
    exact (hf x).2
  exact key _ (f.apply_fiberι y z) rfl

/-- Let `α : k → k'` be an isomorphism of fields, `K` a field over `k'`, and `m : Z ⟶ X` an open
immersion of a scheme over `k'` into a scheme over `k`, compatible with `α`.  Then `Z ×[k'] K` is
the inverse image of `Z` in `X ×[k] K`. -/
private lemma exists_isOpenImmersion_pullback {k k' : Type u} [Field k] [Field k']
    {X Z : Scheme.{u}} (f : X ⟶ Spec (.of k)) (g : Z ⟶ Spec (.of k')) (m : Z ⟶ X)
    [IsOpenImmersion m] (α : CommRingCat.of k ⟶ CommRingCat.of k') [IsIso α]
    (h : m ≫ f = g ≫ Spec.map α) (K : Type u) [Field K] [Algebra k K] [Algebra k' K]
    (hK : ofHom (algebraMap k K) = α ≫ ofHom (algebraMap k' K)) :
    ∃ q : pullback g (Spec.map (ofHom (algebraMap k' K))) ⟶
        pullback f (Spec.map (ofHom (algebraMap k K))), IsOpenImmersion q ∧
      (∀ z, pullback.fst f _ (q z) = m (pullback.fst g _ z)) ∧
        ∀ w, pullback.fst f _ w ∈ Set.range m → w ∈ Set.range q := by
  have h' : Spec.map (ofHom (algebraMap k' K)) ≫ Spec.map α =
      𝟙 _ ≫ Spec.map (ofHom (algebraMap k K)) := by
    rw [Category.id_comp, ← Spec.map_comp, hK]
  refine ⟨pullback.map g _ f _ m (𝟙 _) (Spec.map α) h.symm h',
    Scheme.pullback_map_isOpenImmersion _ _ _ _ _ _ _ _ _, fun z ↦ ?_, fun w hw ↦ ?_⟩
  · rw [← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, pullback.map, pullback.lift_fst]
  · rw [Scheme.Pullback.range_map]
    exact ⟨hw, pullback.snd f (Spec.map (ofHom (algebraMap k K))) w, rfl⟩

/-- Let `α : k → k'` be an isomorphism of fields, and `m : Z ⟶ X` an open immersion of a scheme over
`k'` into a scheme over `k`, compatible with `α`.  Then `Z` is geometrically regular at `z` if and
only if `X` is geometrically regular at `m z`. -/
public theorem isGeometricallyRegularAt_iff_of_isOpenImmersion {k k' : Type u} [Field k] [Field k']
    {X Z : Scheme.{u}} (f : X ⟶ Spec (.of k)) (g : Z ⟶ Spec (.of k')) (m : Z ⟶ X)
    [IsOpenImmersion m] (α : CommRingCat.of k ⟶ CommRingCat.of k') [IsIso α]
    (h : m ≫ f = g ≫ Spec.map α) (z : Z) :
    IsGeometricallyRegularAt g z ↔ IsGeometricallyRegularAt f (m z) := by
  let _ : Algebra k k' := α.hom.toAlgebra
  have hα := ConcreteCategory.bijective_of_isIso α
  have : Algebra.FiniteType k k' :=
    RingHom.finiteType_algebraMap.mp (RingHom.FiniteType.of_surjective _ hα.2)
  refine ⟨fun hg K _ _ _ w hw ↦ ?_, fun hf K _ _ _ z' hz' ↦ ?_⟩
  · let _ : Algebra k' K := ((algebraMap k K).comp (inv α).hom).toAlgebra
    have hK : ofHom (algebraMap k K) = α ≫ ofHom (algebraMap k' K) :=
      (IsIso.hom_inv_id_assoc α (ofHom (algebraMap k K))).symm
    have : IsScalarTower k k' K :=
      IsScalarTower.of_algebraMap_eq' (congrArg CommRingCat.Hom.hom hK)
    have : Algebra.EssFiniteType k' K := Algebra.EssFiniteType.of_comp k k' K
    obtain ⟨q, _, hq, hrange⟩ := exists_isOpenImmersion_pullback f g m α h K hK
    obtain ⟨z', rfl⟩ := hrange w ⟨z, hw.symm⟩
    have := hg K z' (m.isEmbedding.injective ((hq z').symm.trans hw))
    exact IsRegularLocalRing.of_ringEquiv (asIso (q.stalkMap z')).commRingCatIsoToRingEquiv.symm
  · let _ : Algebra k K := ((algebraMap k' K).comp α.hom).toAlgebra
    have : IsScalarTower k k' K := IsScalarTower.of_algebraMap_eq' rfl
    have : Algebra.EssFiniteType k K := Algebra.EssFiniteType.comp k k' K
    obtain ⟨q, _, hq, -⟩ := exists_isOpenImmersion_pullback f g m α h K rfl
    have := hf K (q z') ((hq z').trans (congrArg m hz'))
    exact IsRegularLocalRing.of_ringEquiv (asIso (q.stalkMap z')).commRingCatIsoToRingEquiv

/-- Geometric regularity of a scheme over a field is invariant under isomorphisms of the scheme and
of the field. -/
public theorem isGeometricallyRegular_iff_of_arrowIso {k k' : Type u} [Field k] [Field k']
    {X Z : Scheme.{u}} (f : X ⟶ Spec (.of k)) (g : Z ⟶ Spec (.of k'))
    (e : Arrow.mk g ≅ Arrow.mk f) : IsGeometricallyRegular g ↔ IsGeometricallyRegular f := by
  let m : Z ⟶ X := e.hom.left
  let α : CommRingCat.of k ⟶ CommRingCat.of k' := Spec.preimage e.hom.right
  have hα : Spec.map α = e.hom.right := Spec.map_preimage _
  have : IsIso (Spec.map α) := hα ▸ inferInstanceAs (IsIso e.hom.right)
  have : IsIso α := (ConcreteCategory.isIso_iff_bijective α).mpr (isIso_SpecMap_iff.mp this)
  have : IsIso m := inferInstanceAs (IsIso e.hom.left)
  have key := isGeometricallyRegularAt_iff_of_isOpenImmersion f g m α (hα ▸ e.hom.w)
  exact ⟨fun h x ↦ by obtain ⟨z, rfl⟩ := m.surjective x; exact (key z).mp (h z),
    fun h z ↦ (key z).mpr (h (m z))⟩

/-- Geometric regularity over a field is invariant under isomorphisms over the field. -/
public theorem isGeometricallyRegular_iff_of_isoOver {k : Type u} [Field k] {X Z : Scheme.{u}}
    (i : X ≅ Z) (f : X ⟶ Spec (.of k)) (f' : Z ⟶ Spec (.of k)) (hi : f = i.hom ≫ f') :
    IsGeometricallyRegular f ↔ IsGeometricallyRegular f' :=
  isGeometricallyRegular_iff_of_arrowIso f' f (Arrow.isoMk i (Iso.refl _) (by simp [hi]))

/-- Let `g : U ⟶ Y` be locally of finite type, and let the fibre of `f : X ⟶ Y` over `g x` be
locally Noetherian.  It is geometrically regular if and only if the fibre over `x` of the base
change of `f` is. -/
public theorem isGeometricallyRegular_fiber_iff_of_isPullback {X Y U V : Scheme.{u}}
    {f : X ⟶ Y} {g : U ⟶ Y} {fst : V ⟶ X} {snd : V ⟶ U} (h : IsPullback fst snd f g)
    [LocallyOfFiniteType g] (x : U) (hnoeth : IsLocallyNoetherian (f.fiber (g x))) :
    IsGeometricallyRegular (snd.fiberToSpecResidueField x) ↔
      IsGeometricallyRegular (f.fiberToSpecResidueField (g x)) := by
  let _ : Algebra (Y.residueField (g x)) (U.residueField x) :=
    (g.residueFieldMap x).hom.toAlgebra
  have _ : Algebra.EssFiniteType (Y.residueField (g x)) (U.residueField x) := by
    change ((IsLocalRing.ResidueField.map (g.stalkMap x).hom)).EssFiniteType
    exact RingHom.EssFiniteType.residueFieldMap (LocallyOfFiniteType.stalkMap g x)
  have _ : IsLocallyNoetherian (f.fiber (g x)) := hnoeth
  have hpb := isPullback_fiberToSpecResidueField_of_isPullback h x
  refine (isGeometricallyRegular_iff_of_isoOver hpb.isoPullback _ _
    hpb.isoPullback_hom_snd.symm).trans ?_
  exact (geometricallyRegular_baseChange_iff (Y.residueField (g x)) (U.residueField x)
    (f.fiber (g x)) (f.fiberToSpecResidueField (g x))).symm

end AlgebraicGeometry
