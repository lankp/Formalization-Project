/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Scheme/Valuative/Specialization.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import Mathlib.AlgebraicGeometry.FunctionField
public import Mathlib.AlgebraicGeometry.Morphisms.QuasiCompact
public import Mathlib.AlgebraicGeometry.ResidueField
public import Mathlib.RingTheory.Valuation.LocalSubring
public import Mathlib.RingTheory.Valuation.ValuationRing
public import Mathlib.Topology.Inseparable
public import Preliminaries.Tags.StacksAttribute

/-!
# Specializations are given by valuation rings

## Main results

* `AlgebraicGeometry.exists_valuation_ring_of_specializes`: for a specialization `s' ⤳ s` there are
  a valuation ring `A` and a morphism `Spec A ⟶ S` that sends the generic point to `s'` and the
  closed point to `s`. The extension of `κ(s')` at the generic point can be prescribed.

## References

* [Stacks Project, Tag 01J8](https://stacks.math.columbia.edu/tag/01J8)
-/

@[expose] public section

open CategoryTheory TopologicalSpace IsLocalRing

namespace AlgebraicGeometry

universe u

/-- For a valuation ring `A` of a field `K`, the residue field of the generic point of `Spec A` is
`K`, compatibly with the morphisms to `Spec A`. -/
private lemma exists_residueField_genericPoint_iso {K : Type u} [Field K] (A : ValuationSubring K) :
    ∃ e : (Spec (.of A)).residueField (genericPoint (Spec (.of A))) ≅ CommRingCat.of K,
      Spec.map (CommRingCat.ofHom A.subtype) =
        Spec.map e.hom ≫ (Spec (.of A)).fromSpecResidueField (genericPoint (Spec (.of A))) := by
  let : (genericPoint (Spec (.of A))).asIdeal.IsPrime := (genericPoint (Spec (.of A))).isPrime
  let baseEquiv : A ⧸ (genericPoint (Spec (.of A))).asIdeal ≃+* A :=
    (Ideal.quotientEquiv _ ⊥ (RingEquiv.refl A)
      (by simp [genericPoint_eq_bot_of_affine])).trans (RingEquiv.quotientBot A)
  let eFrac : (genericPoint (Spec (.of A))).asIdeal.ResidueField ≃+* K :=
    IsFractionRing.ringEquivOfRingEquiv baseEquiv
  refine ⟨Scheme.Spec.residueFieldIso (.of A) (genericPoint (Spec (.of A))) ≪≫
    eFrac.toCommRingCatIso, ?_⟩
  rw [← Scheme.Spec.map_residueFieldIso_inv_eq_fromSpecResidueField]
  simp only [← Spec.map_comp]
  rw [Spec.map_inj]
  ext x
  simp only [Iso.trans_hom, ConcreteCategory.comp_apply, Iso.inv_hom_id_apply]
  change A.subtype x = eFrac (algebraMap A _ x)
  rw [← Ideal.algebraMap_quotient_residueField_mk, IsFractionRing.ringEquivOfRingEquiv_algebraMap]
  simp [baseEquiv]

/-- Let `f : Z ⟶ S` send `Spec K ⟶ Spec κ(z) ⟶ Z` to `Spec K ⟶ Spec κ(s) ⟶ S`.  Then `f z = s`,
and the maps `κ(s) ⟶ K` agree. -/
private lemma residueFieldMap_eq_of_comp_eq {Z S : Scheme.{u}} (f : Z ⟶ S) {K : Type u} [Field K]
    {z : Z} (j : Z.residueField z ⟶ CommRingCat.of K) {s : S}
    (i : S.residueField s ⟶ CommRingCat.of K)
    (h : (Spec.map j ≫ Z.fromSpecResidueField z) ≫ f = Spec.map i ≫ S.fromSpecResidueField s) :
    ∃ hz : f z = s, (S.residueFieldCongr hz).inv ≫ f.residueFieldMap z ≫ j = i := by
  rw [Category.assoc, ← Scheme.Hom.SpecMap_residueFieldMap_fromSpecResidueField,
    ← Spec.map_comp_assoc] at h
  obtain ⟨hz, he⟩ := (Scheme.SpecToEquivOfField_eq_iff
    (f₁ := ⟨f z, f.residueFieldMap z ≫ j⟩) (f₂ := ⟨s, i⟩)).mp
      ((Scheme.SpecToEquivOfField K S).symm.injective h)
  exact ⟨hz, (Iso.inv_comp_eq _).mpr he⟩

/-- For a specialization `s' ⤳ s` of points of a scheme and an extension `i` of `κ(s')` there are a
valuation ring `A` and a morphism `Spec A ⟶ S` that sends the generic point to `s'`, with the
extension `i` of residue fields, and the closed point to `s`. -/
@[stacks 01J8]
lemma exists_valuation_ring_of_specializes (S : Scheme.{u}) {s' s : S} (h : s' ⤳ s) (K : Type u)
    [Field K] (i : S.residueField s' ⟶ CommRingCat.of K) :
    ∃ (A : Type u) (_ : CommRing A) (_ : IsDomain A) (_ : ValuationRing A)
      (f : Spec (.of A) ⟶ S)
      (e : (Spec (.of A)).residueField (genericPoint (Spec (.of A))) ≅ CommRingCat.of K)
      (hη : f (genericPoint (Spec (.of A))) = s'),
      f (closedPoint A) = s ∧
        (S.residueFieldCongr hη).inv ≫ f.residueFieldMap (genericPoint (Spec (.of A))) ≫ e.hom =
          i := by
  let φ : S.presheaf.stalk s ⟶ CommRingCat.of K :=
    S.presheaf.stalkSpecializes h ≫ S.residue s' ≫ i
  obtain ⟨A, hA, hA_local⟩ := IsLocalRing.exists_factor_valuationRing φ.hom
  let a : S.presheaf.stalk s ⟶ CommRingCat.of A :=
    CommRingCat.ofHom (φ.hom.codRestrict A.toSubring hA)
  have : IsLocalHom a.hom := hA_local
  obtain ⟨e, he⟩ := exists_residueField_genericPoint_iso A
  have hf : Spec.map (CommRingCat.ofHom A.subtype) ≫ Spec.map a ≫ S.fromSpecStalk s =
      Spec.map i ≫ S.fromSpecResidueField s' := by
    rw [← Category.assoc, ← Spec.map_comp, Scheme.fromSpecResidueField]
    change Spec.map (S.presheaf.stalkSpecializes h ≫ S.residue s' ≫ i) ≫ S.fromSpecStalk s = _
    rw [Spec.map_comp, Category.assoc, Scheme.SpecMap_stalkSpecializes_fromSpecStalk,
      Spec.map_comp, Category.assoc]
  obtain ⟨hη, hres⟩ := residueFieldMap_eq_of_comp_eq (Spec.map a ≫ S.fromSpecStalk s) e.hom i
    (by rw [← he, hf])
  refine ⟨A, inferInstance, inferInstance, inferInstance, _, e, hη, ?_, hres⟩
  change S.fromSpecStalk s (PrimeSpectrum.comap a.hom (closedPoint A)) = s
  rw [IsLocalRing.comap_closedPoint a.hom, Scheme.fromSpecStalk_closedPoint]

end AlgebraicGeometry
