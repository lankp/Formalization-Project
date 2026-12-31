/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/MoreMorphisms/CohenMacaulaySlice/QuasiFiniteSlice.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import SchemeTheory.Divisors.AlgebraicGeometry.MoreMorphisms.RegularImmersion.Composition
public import SchemeTheory.MoreOnMorphisms.CohenMacaulaySlice.FibreRegularSequence
public import SchemeTheory.MoreOnMorphisms.CohenMacaulaySlice.KrullDimension
public import SchemeTheory.MoreOnMorphisms.CohenMacaulaySlice.OpenImmersionRegular
public import SchemeTheory.MoreOnMorphisms.CohenMacaulaySlice.RegularSequenceSlice
public import SchemeTheory.MoreOnMorphisms.Defs
public import SchemeTheory.MorphismsOfSchemes.FibreDimension.QuasiFinite
public import SchemeTheory.MorphismsOfSchemes.FibreDimension.ResidueFieldDegree
public import SchemeTheory.MorphismsOfSchemes.QuasiFinite.Locus
import SchemeTheory.Schemes.FibreResidueField

/-!
# Quasi-finite slices through Cohen–Macaulay points

## Main results

* `DCAG.AlgebraicGeometry.exists_regularImmersion_locallyQuasiFinite_of_isCohenMacaulayAt`:
  let `f : X ⟶ S` be locally of finite presentation and Cohen–Macaulay at a point `x` closed in its
  fibre. Then `x` lies on a regularly immersed `Z ⟶ X` that is flat, locally of finite presentation
  and locally quasi-finite over `S`, and whose fibre over `f x` is the point `x`.

## References

* [Stacks Project, Lemma 37.23.4 (Tag 0570)](https://stacks.math.columbia.edu/tag/0570)
* [EGA IV, Proposition 17.16.1]
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u

open DCAG.AlgebraicGeometry.RegularIdealSheaf

namespace DCAG.AlgebraicGeometry

/-- A point that is isolated in its fibre has an open neighbourhood that contains no other point of
the fibre. -/
private theorem exists_open_nhds_unique_in_fibre {U X : Scheme.{u}} (g : U ⟶ X) (u : U)
    (hiso : IsOpen ({g.asFiber u} : Set (g.fiber (g u)))) :
    ∃ W : U.Opens, u ∈ W ∧ ∀ z ∈ W, g z = g u → z = u := by
  obtain ⟨W, hW, hWu⟩ := (g.fiberι (g u)).isEmbedding.isInducing.isOpen_iff.mp hiso
  have hmem (y : g.fiber (g u)) : g.fiberι (g u) y ∈ W ↔ y = g.asFiber u :=
    Set.ext_iff.mp hWu y
  refine ⟨⟨W, hW⟩, g.fiberι_asFiber u ▸ (hmem _).mpr rfl, fun z hz hzu ↦ ?_⟩
  obtain ⟨y, rfl⟩ : z ∈ Set.range (g.fiberι (g u)) := (g.range_fiberι (g u)).symm ▸ hzu
  rw [(hmem y).mp hz, g.fiberι_asFiber]

/-- Let `i : Z ⟶ X` be a regular immersion that is flat and locally of finite presentation over `S`
and quasi-finite over `S` at `z`. Then on an open neighbourhood of `z` it is locally quasi-finite
over `S`, and `z` is the only point of its fibre. -/
private theorem exists_open_restriction_singleton_fiber {X S Z : Scheme.{u}} (f : X ⟶ S)
    (i : Z ⟶ X) [IsImmersion i] (z : Z) (hregular : IsRegularImmersion i)
    [Flat (i ≫ f)] [LocallyOfFinitePresentation (i ≫ f)] (hqf : quasiFiniteAt (i ≫ f) z) :
    ∃ (W : Z.Opens) (hz : z ∈ W), IsRegularImmersion (W.ι ≫ i) ∧ Flat ((W.ι ≫ i) ≫ f) ∧
      LocallyOfFinitePresentation ((W.ι ≫ i) ≫ f) ∧ LocallyQuasiFinite ((W.ι ≫ i) ≫ f) ∧
      {w : W.toScheme | ((W.ι ≫ i) ≫ f) w = f (i z)} = {⟨z, hz⟩} := by
  obtain ⟨V, hzV, hV⟩ := exists_open_nhds_unique_in_fibre (i ≫ f) z
    (Scheme.Hom.quasiFiniteAt_iff_isOpen_singleton_asFiber.mp hqf.2)
  let W := quasiFiniteLocus (i ≫ f) ⊓ V
  have hzW : z ∈ W := ⟨(mem_quasiFiniteLocus_iff (i ≫ f) z).mpr hqf, hzV⟩
  have : LocallyQuasiFinite ((quasiFiniteLocus (i ≫ f)).ι ≫ i ≫ f) :=
    locallyQuasiFinite_quasiFiniteLocus (i ≫ f)
  have hfactor : (W.ι ≫ i) ≫ f =
      Z.homOfLE (inf_le_left : W ≤ quasiFiniteLocus (i ≫ f)) ≫
        (quasiFiniteLocus (i ≫ f)).ι ≫ i ≫ f := by
    rw [Z.homOfLE_ι_assoc, Category.assoc]
  refine ⟨W, hzW, isRegularImmersion_comp W.ι i (isRegularImmersion_ι W) hregular, ?_, ?_, ?_, ?_⟩
  · rw [Category.assoc]
    infer_instance
  · rw [Category.assoc]
    infer_instance
  · rw [hfactor]
    infer_instance
  · refine Set.ext fun w ↦ ⟨fun hw ↦ Subtype.ext (hV w.1 w.2.2 hw), ?_⟩
    rintro rfl
    rfl

/-- Let `i : Z ⟶ X` be an immersion with `i z = x`. If elements of `𝒪_{X, x}`, as many as the
dimension of the local ring of the fibre of `f : X ⟶ S` through `x`, form a regular sequence in that
ring and vanish in `𝒪_{Z, z}`, then the local ring of the fibre of `i ≫ f` through `z` has dimension
zero. -/
private theorem ringKrullDim_stalk_fiber_comp_eq_zero {X S Z : Scheme.{u}} (i : Z ⟶ X)
    [IsImmersion i] (f : X ⟶ S) [LocallyOfFiniteType f] (z : Z) {x : X} (hz : i z = x) {r : ℕ}
    (h : Fin r → X.presheaf.stalk x)
    (hdim : (r : WithBot ℕ∞) = ringKrullDim ((f.fiber (f x)).presheaf.stalk (f.asFiber x)))
    (hreg : RingTheory.Sequence.IsRegular ((f.fiber (f x)).presheaf.stalk (f.asFiber x))
      (List.ofFn fun k ↦ ((f.fiberι (f x)).stalkMap (f.asFiber x)).hom
        ((f.fiberι_asFiber x).symm ▸ h k)))
    (hzero : ∀ k, (i.stalkMap z).hom (hz.symm ▸ h k) = 0) :
    ringKrullDim (((i ≫ f).fiber ((i ≫ f) z)).presheaf.stalk ((i ≫ f).asFiber z)) = 0 := by
  subst hz
  have := isLocallyNoetherian_fiber f (f (i z))
  let I := Ideal.map (f.stalkMap (i z)).hom (IsLocalRing.maximalIdeal (S.presheaf.stalk (f (i z))))
  let J := Ideal.map ((i ≫ f).stalkMap z).hom
    (IsLocalRing.maximalIdeal (S.presheaf.stalk ((i ≫ f) z)))
  have hIJ : I ≤ J.comap (i.stalkMap z).hom := by
    rw [← Ideal.map_le_iff_le_comap, Ideal.map_map, ← CommRingCat.hom_comp]
    exact (congr(Ideal.map ($(Scheme.Hom.stalkMap_comp i f z)).hom
      (IsLocalRing.maximalIdeal (S.presheaf.stalk (f (i z)))))).ge
  let e := quotientStalkEquivFiberStalk f (i z)
  let φ := ((quotientStalkEquivFiberStalk (i ≫ f) z).toRingHom.comp
    (Ideal.quotientMap J (i.stalkMap z).hom hIJ)).comp e.symm.toRingHom
  have hφ : Function.Surjective φ := ((quotientStalkEquivFiberStalk (i ≫ f) z).surjective.comp
    (Ideal.quotientMap_surjective (i.stalkMap_surjective z))).comp e.symm.surjective
  refine ringKrullDim_eq_zero_of_surjective_of_forall_eq_zero φ hφ _ hreg (by simpa using hdim) ?_
  intro b hb
  obtain ⟨k, rfl⟩ := List.mem_ofFn.mp hb
  have hk : (i.stalkMap z).hom (h k) = 0 := hzero k
  have hφe : φ (e (Ideal.Quotient.mk I (h k))) =
      quotientStalkEquivFiberStalk (i ≫ f) z (Ideal.Quotient.mk J ((i.stalkMap z).hom (h k))) :=
    congrArg (fun b ↦ quotientStalkEquivFiberStalk (i ≫ f) z
      (Ideal.quotientMap J (i.stalkMap z).hom hIJ b)) (e.symm_apply_apply _)
  rw [← quotientStalkEquivFiberStalk_mk_eq_cast]
  exact hφe.trans (by rw [hk, map_zero, map_zero])

/-- Let `i : Z ⟶ X` be an immersion with `i z = x`, where `x` is closed in its fibre over `S`. If
the local ring of the fibre of `i ≫ f` through `z` has dimension zero, then `i ≫ f` is quasi-finite
at `z`. -/
private theorem quasiFiniteAt_comp_of_isClosed_of_ringKrullDim_eq_zero {X S Z : Scheme.{u}}
    (i : Z ⟶ X) [IsImmersion i] (f : X ⟶ S) [LocallyOfFiniteType f]
    [LocallyOfFiniteType (i ≫ f)] (z : Z) {x : X} (hz : i z = x)
    (hclosed : IsClosed ({f.asFiber x} : Set (f.fiber (f x))))
    (hdim : ringKrullDim
      (((i ≫ f).fiber ((i ≫ f) z)).presheaf.stalk ((i ≫ f).asFiber z)) = 0) :
    quasiFiniteAt (i ≫ f) z := by
  subst hz
  have hf : (f.residueFieldMap (i z)).hom.Finite :=
    (isClosed_asFiber_iff_finite_residueField f (i z)).mp hclosed
  let := ((i ≫ f).residueFieldMap z).hom.toAlgebra
  have : Module.Finite (S.residueField ((i ≫ f) z)) (Z.residueField z) := by
    have h := (RingHom.Finite.of_surjective _
      (surjective_residueFieldMap_of_surjectiveOnStalks i z)).comp hf
    rwa [← CommRingCat.hom_comp, ← Scheme.residueFieldMap_comp] at h
  rw [quasiFiniteAt_iff_fiberDimensionAt_eq_zero,
    topologicalKrullDimAt_fiber_eq_ringKrullDim_stalk_add_trdeg, hdim, trdeg_eq_zero]
  simp

/-- Let `f : X ⟶ S` be locally of finite presentation, let `x : X` be a point at which `f` is
Cohen–Macaulay, and assume `x` is closed in its fibre `X_{f x}`. Then there is a regular immersion
`i : Z ⟶ X` through `x` such that `Z` is flat, locally of finite presentation and locally
quasi-finite over `S`, and such that the fibre of `Z` over `f x` is set-theoretically the single
point of `Z` above `x`. -/
@[stacks 0570, ega "IV 19.2.9" "x closed in fibre", ega "IV 17.16.1"]
theorem exists_regularImmersion_locallyQuasiFinite_of_isCohenMacaulayAt
    {X S : Scheme.{u}} (f : X ⟶ S) [LocallyOfFinitePresentation f] (x : X)
    (hCM : ∃ hf : ∀ y : S, IsLocallyNoetherian (f.fiber y),
      Scheme.Hom.IsCohenMacaulayAt f hf x)
    (hclosed : IsClosed ({f.asFiber x} : Set (f.fiber (f x)))) :
    ∃ (Z : Scheme.{u}) (i : Z ⟶ X) (z : Z) (hi : IsImmersion i),
      letI := hi
      i z = x ∧ IsRegularImmersion i ∧
        Flat (i ≫ f) ∧ LocallyOfFinitePresentation (i ≫ f) ∧
        LocallyQuasiFinite (i ≫ f) ∧
        {z' : Z | (i ≫ f) z' = f x} = {z} := by
  obtain ⟨hf, hflat, hCM⟩ := hCM
  obtain ⟨r, h, hdim, hreg⟩ :=
    exists_lift_fibre_isRegular_of_isCohenMacaulayLocalRing f x hf hCM
  obtain ⟨U, hxU, a, hgerm, hx, hregU, hflatU, hfpU, -⟩ :=
    exists_affineOpen_regularImmersion_flat_of_isRegular_fiber f x h hflat hreg
  have : IsAffine U.1.toScheme := U.2
  set I := Scheme.IdealSheafData.ofIdealTop (Ideal.ofList (List.ofFn a))
  obtain ⟨z, hz⟩ : (⟨x, hxU⟩ : U.1.toScheme) ∈ Set.range I.subschemeι := by
    rwa [Scheme.IdealSheafData.range_subschemeι]
  have hzx : (I.subschemeι ≫ U.1.ι) z = x := congrArg U.1.ι hz
  have hzero (k : Fin r) :
      ((I.subschemeι ≫ U.1.ι).stalkMap z).hom (hzx.symm ▸ h k) = 0 := by
    refine
      (germ_comp_of_lift_of_eq U.1.ι I.subschemeι _ rfl z hz rfl (h k) (a k) (hgerm k)).trans ?_
    have hk : a k ∈ RingHom.ker I.subschemeι.appTop.hom := by
      rw [ker_appTop_subschemeι_ofIdealTop]
      exact Ideal.subset_span (List.mem_ofFn.mpr ⟨k, rfl⟩)
    exact (congrArg _ hk).trans (map_zero _)
  rw [← Category.assoc] at hflatU hfpU
  obtain ⟨W, hzW, hW⟩ := exists_open_restriction_singleton_fiber f (I.subschemeι ≫ U.1.ι) z
    (isRegularImmersion_comp I.subschemeι U.1.ι hregU (isRegularImmersion_ι U.1))
    (quasiFiniteAt_comp_of_isClosed_of_ringKrullDim_eq_zero _ f z hzx hclosed
      (ringKrullDim_stalk_fiber_comp_eq_zero _ f z hzx h hdim hreg hzero))
  rw [hzx] at hW
  exact ⟨W, W.ι ≫ I.subschemeι ≫ U.1.ι, ⟨z, hzW⟩, inferInstance, hzx, hW⟩

end DCAG.AlgebraicGeometry
