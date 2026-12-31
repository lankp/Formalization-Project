/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Variety/Geometric/IrreducibleComponentsBaseChange.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules; proofs,
docstrings.
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Mathlib.AlgebraicGeometry.Morphisms.Integral
public import Mathlib.AlgebraicGeometry.Morphisms.UniversallyOpen
public import Mathlib.AlgebraicGeometry.Pullbacks
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Preliminaries.Tags.StacksAttribute
public import Preliminaries.Topology.Sober.Generization
public import SchemeTheory.Varieties.Geometric.BaseChangeTower
public import SchemeTheory.Varieties.Geometrically.IrreducibleSeparablyClosed
public import SchemeTheory.Varieties.NormalizationBaseChange.Basic

/-!
# Irreducible components after extending the base field

Let `K/k` be an extension of fields and let `X` be a scheme over `k`.  The inverse image in `X_K` of
an irreducible component of `X` is a union of irreducible components of `X_K`.  The image in `X` of
an irreducible component of `X_K` is an irreducible component, and every irreducible component of
`X` is such an image.

## Main results

* `AlgebraicGeometry.preimage_irreducibleComponent_eq_sUnion`
* `AlgebraicGeometry.mapsTo_irreducibleComponents_baseChange`
* `AlgebraicGeometry.surjOn_irreducibleComponents_baseChange`

## References

* [Stacks Project, Tag 04KW](https://stacks.math.columbia.edu/tag/04KW)
* [Stacks Project, Tag 04KX](https://stacks.math.columbia.edu/tag/04KX)
-/

@[expose] public section

open CategoryTheory Limits TopologicalSpace

universe u

namespace AlgebraicGeometry

/-- **Stacks Project, Tag 04KW.** After extension of the base field, the inverse image
of an irreducible component is a union of irreducible components. -/
@[stacks 04KW]
theorem preimage_irreducibleComponent_eq_sUnion
    (k K : Type u) [Field k] [Field K] [Algebra k K]
    (X : Scheme.{u}) (f : X ⟶ Spec (.of k))
    (T : Set X) (hT : T ∈ irreducibleComponents X) :
    let p : Scheme.{u} :=
      pullback (C := Scheme) f (Spec.map (CommRingCat.ofHom (algebraMap k K)))
    let π : p ⟶ X :=
      pullback.fst f (Spec.map (CommRingCat.ofHom (algebraMap k K)))
    π.base ⁻¹' T =
      ⋃₀ {Z : Set p | Z ∈ irreducibleComponents p ∧ Z ⊆ π.base ⁻¹' T} := by
  intro p π
  have : Flat (Spec.map (CommRingCat.ofHom (algebraMap k K))) :=
    Flat.SpecMap_iff.mpr (RingHom.flat_algebraMap_iff.mpr inferInstance)
  let η : genericPoints X := genericPoints.ofComponent ⟨T, hT⟩
  have hη : IsGenericPoint (η : X) T := genericPoints.isGenericPoint_ofComponent ⟨T, hT⟩
  ext x
  refine ⟨fun hx ↦ ?_, fun ⟨Z, hZ, hxZ⟩ ↦ hZ.2 hxZ⟩
  obtain ⟨x', hx'x, hπx'⟩ := Flat.generalizingMap π (hη.specializes hx)
  let C : irreducibleComponents p :=
    ⟨irreducibleComponent x', irreducibleComponent_mem_irreducibleComponents x'⟩
  let ξ : p := genericPoints.ofComponent C
  have hξC : IsGenericPoint ξ (C : Set p) := genericPoints.isGenericPoint_ofComponent C
  have hxC : x ∈ (C : Set p) :=
    hx'x.mem_closed (isClosed_of_mem_irreducibleComponents _ C.2) mem_irreducibleComponent
  have hπξη : π ξ ⤳ (η : X) := by
    simpa [hπx'] using
      (hξC.specializes (mem_irreducibleComponent : x' ∈ (C : Set p))).map π.continuous
  have hπξeq : π ξ = (η : X) := forall_specializes_eq_of_mem_genericPoints η.2 _ hπξη
  refine Set.mem_sUnion.mpr ⟨C, ⟨C.2, fun z hz ↦ hη.specializes_iff_mem.mp ?_⟩, hxC⟩
  simpa [hπξeq] using (hξC.specializes hz).map π.continuous

/-- A continuous closed map of sober spaces along which generalizations lift carries irreducible
components to irreducible components. -/
private theorem image_irreducibleComponent_of_closed_generalizing
    {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    [T0Space X] [QuasiSober X] [T0Space Y] [QuasiSober Y]
    (f : X → Y) (hf : Continuous f) (hclosed : IsClosedMap f)
    (hgen : GeneralizingMap f) (Z : Set X) (hZ : Z ∈ irreducibleComponents X) :
    f '' Z ∈ irreducibleComponents Y := by
  let η : genericPoints X := genericPoints.ofComponent ⟨Z, hZ⟩
  have hη : closure {f η} = f '' Z :=
    ((genericPoints.isGenericPoint_ofComponent ⟨Z, hZ⟩).image hf).def.trans
      (hclosed Z (isClosed_of_mem_irreducibleComponents Z hZ)).closure_eq
  exact hη ▸ mem_genericPoints_of_generalizingMap hgen η.2

/-- For an algebraic extension `K/k`, the projection `X_K ⟶ X` carries irreducible components to
irreducible components. -/
@[ega "IV 2.3.5" "(ii), special case"]
private theorem mapsTo_irreducibleComponents_baseChange_of_isAlgebraic
    (k K : Type u) [Field k] [Field K] [Algebra k K] [Algebra.IsAlgebraic k K]
    (X : Scheme.{u}) (f : X ⟶ Spec (.of k)) :
    Set.MapsTo
      (fun Z ↦ (pullback.fst f (Spec.map (CommRingCat.ofHom (algebraMap k K)))).base '' Z)
      (irreducibleComponents
        (pullback (C := Scheme) f (Spec.map (CommRingCat.ofHom (algebraMap k K)))))
      (irreducibleComponents X) := by
  let p := pullback.fst f (Spec.map (CommRingCat.ofHom (algebraMap k K)))
  have : IsIntegralHom (Spec.map (CommRingCat.ofHom (algebraMap k K))) :=
    IsIntegralHom.SpecMap_iff.mpr (algebraMap_isIntegral_iff.mpr Algebra.IsAlgebraic.isIntegral)
  exact fun Z hZ ↦ image_irreducibleComponent_of_closed_generalizing p.base p.continuous
    p.isClosedMap (Flat.generalizingMap p) Z hZ

/-- For a commutative square `h₁ ≫ g₁ = h₂ ≫ g₂` of morphisms to `S`, the base changes of `X ⟶ S`
along `g₁` and then `h₁`, and along `g₂` and then `h₂`, are isomorphic over `X`. -/
private theorem exists_iso_pullback_pullback_snd_comp_fst {X S A A' B : Scheme.{u}}
    (f : X ⟶ S) (g₁ : A ⟶ S) (h₁ : B ⟶ A) (g₂ : A' ⟶ S) (h₂ : B ⟶ A')
    (h : h₁ ≫ g₁ = h₂ ≫ g₂) :
    ∃ e : pullback (pullback.snd f g₁) h₁ ≅ pullback (pullback.snd f g₂) h₂,
      pullback.fst (pullback.snd f g₁) h₁ ≫ pullback.fst f g₁ =
        e.hom ≫ pullback.fst (pullback.snd f g₂) h₂ ≫ pullback.fst f g₂ := by
  refine ⟨baseChangeTowerIsoTo f g₁ h₁ _ rfl ≪≫ (baseChangeTowerIsoTo f g₂ h₂ _ h).symm, ?_⟩
  rw [← baseChangeTowerIsoTo_hom_fst f g₁ h₁ _ rfl, ← baseChangeTowerIsoTo_hom_fst f g₂ h₂ _ h]
  simp

/-- If `r ≫ p₁ = e.hom ≫ q ≫ p₂` for an isomorphism `e`, and `q` and `p₂` carry irreducible
components to irreducible components, then so does `r ≫ p₁`. -/
private theorem image_image_mem_irreducibleComponents_of_comp_eq
    {Y Y' X₁ X₂ X : Scheme.{u}} (r : Y ⟶ X₁) (p₁ : X₁ ⟶ X) (e : Y ≅ Y') (q : Y' ⟶ X₂)
    (p₂ : X₂ ⟶ X) (hcomm : r ≫ p₁ = e.hom ≫ q ≫ p₂)
    (hq : Set.MapsTo (fun Z ↦ q.base '' Z) (irreducibleComponents Y') (irreducibleComponents X₂))
    (hp : Set.MapsTo (fun Z ↦ p₂.base '' Z) (irreducibleComponents X₂) (irreducibleComponents X))
    {W : Set Y} (hW : W ∈ irreducibleComponents Y) :
    p₁.base '' (r.base '' W) ∈ irreducibleComponents X := by
  have hfun : p₁.base ∘ r.base = p₂.base ∘ q.base ∘ e.hom.base := by
    funext y
    simpa [Scheme.Hom.comp_base] using congrArg (fun g : Y ⟶ X ↦ g.base y) hcomm
  have himage : p₁.base '' (r.base '' W) = p₂.base '' (q.base '' (e.hom.base '' W)) := by
    simpa only [Set.image_image, Function.comp_def] using congrArg (· '' W) hfun
  rw [himage]
  exact hp (hq (image_mem_irreducibleComponents_of_iso e hW))

/-- If the projection `X_K ⟶ X` carries irreducible components to irreducible components, then every
irreducible component of `X` is the image of an irreducible component of `X_K`. -/
private theorem surjOn_irreducibleComponents_baseChange_of_mapsTo
    (k K : Type u) [Field k] [Field K] [Algebra k K]
    (X : Scheme.{u}) (f : X ⟶ Spec (.of k))
    (hmaps : Set.MapsTo
      (fun Z ↦ (pullback.fst f (Spec.map (CommRingCat.ofHom (algebraMap k K)))).base '' Z)
      (irreducibleComponents
        (pullback (C := Scheme) f (Spec.map (CommRingCat.ofHom (algebraMap k K)))))
      (irreducibleComponents X)) :
    Set.SurjOn
      (fun Z ↦ (pullback.fst f (Spec.map (CommRingCat.ofHom (algebraMap k K)))).base '' Z)
      (irreducibleComponents
        (pullback (C := Scheme) f (Spec.map (CommRingCat.ofHom (algebraMap k K)))))
      (irreducibleComponents X) := by
  intro T hT
  let g := Spec.map (CommRingCat.ofHom (algebraMap k K))
  have : Surjective g := ⟨Function.surjective_to_subsingleton g⟩
  obtain ⟨t, ht⟩ := hT.1.nonempty
  obtain ⟨z, rfl⟩ := (pullback.fst f g).surjective t
  have hz : z ∈ (pullback.fst f g).base ⁻¹' T := ht
  rw [preimage_irreducibleComponent_eq_sUnion k K X f T hT] at hz
  obtain ⟨Z, hZ, -⟩ := Set.mem_sUnion.mp hz
  have hsub : (pullback.fst f g).base '' Z ⊆ T := Set.image_subset_iff.mpr hZ.2
  exact ⟨Z, hZ.1, hsub.antisymm ((hmaps hZ.1).2 hT.1 hsub)⟩

/-- Let `k ⊆ K ⊆ L` and `k ⊆ M ⊆ L` be fields with `M` separably closed and `M/k` and `L/K`
algebraic.  Then the projection `X_K ⟶ X` carries irreducible components to irreducible
components. -/
private theorem mapsTo_irreducibleComponents_baseChange_of_tower
    (k K M L : Type u) [Field k] [Field K] [Field M] [Field L] [Algebra k K] [Algebra k M]
    [Algebra K L] [Algebra M L] [Algebra.IsAlgebraic k M] [Algebra.IsAlgebraic K L]
    [IsSepClosed M]
    (h : (algebraMap K L).comp (algebraMap k K) = (algebraMap M L).comp (algebraMap k M))
    (X : Scheme.{u}) (f : X ⟶ Spec (.of k)) :
    Set.MapsTo
      (fun Z ↦ (pullback.fst f (Spec.map (CommRingCat.ofHom (algebraMap k K)))).base '' Z)
      (irreducibleComponents
        (pullback (C := Scheme) f (Spec.map (CommRingCat.ofHom (algebraMap k K)))))
      (irreducibleComponents X) := by
  intro T hT
  let gK := Spec.map (CommRingCat.ofHom (algebraMap k K))
  let gM := Spec.map (CommRingCat.ofHom (algebraMap k M))
  let gKL := Spec.map (CommRingCat.ofHom (algebraMap K L))
  let gML := Spec.map (CommRingCat.ofHom (algebraMap M L))
  have hcomp : gKL ≫ gK = gML ≫ gM := by
    simp only [gKL, gK, gML, gM, ← Spec.map_comp, ← CommRingCat.ofHom_comp, h]
  obtain ⟨e, he⟩ := exists_iso_pullback_pullback_snd_comp_fst f gK gKL gM gML hcomp
  obtain ⟨W, hW, rfl⟩ := surjOn_irreducibleComponents_baseChange_of_mapsTo K L _
    (pullback.snd f gK) (mapsTo_irreducibleComponents_baseChange_of_isAlgebraic K L _ _) hT
  exact image_image_mem_irreducibleComponents_of_comp_eq _ _ e _ _ he
    (bijOn_irreducibleComponents_baseChange_of_isSepClosed M L _ (pullback.snd f gM)).1
    (mapsTo_irreducibleComponents_baseChange_of_isAlgebraic k M X f) hW

/-- **Stacks Project, Tag 04KX.** Let `K/k` be an extension of fields and let `X` be a scheme
over `k`. The image of every irreducible component of `X ×_{Spec k} Spec K` under the projection
to `X` is an irreducible component of `X`. -/
@[stacks 04KX, sga "3 VIA 2.6.0"]
theorem mapsTo_irreducibleComponents_baseChange
    (k K : Type u) [Field k] [Field K] [Algebra k K]
    (X : Scheme.{u}) (f : X ⟶ Spec (.of k)) :
    Set.MapsTo
      (fun Z ↦ (pullback.fst f (Spec.map (CommRingCat.ofHom (algebraMap k K)))).base '' Z)
      (irreducibleComponents
        (pullback (C := Scheme) f (Spec.map (CommRingCat.ofHom (algebraMap k K)))))
      (irreducibleComponents X) := by
  let _ : Algebra k (AlgebraicClosure K) :=
    Algebra.compHom (AlgebraicClosure K) (algebraMap k K)
  let ι : AlgebraicClosure k →ₐ[k] AlgebraicClosure K := IsAlgClosed.lift
  let _ : Algebra (AlgebraicClosure k) (AlgebraicClosure K) := ι.toRingHom.toAlgebra
  exact mapsTo_irreducibleComponents_baseChange_of_tower k K (AlgebraicClosure k)
    (AlgebraicClosure K) ι.comp_algebraMap.symm X f

/-- **Stacks Project, Tag 04KX.** Let `K/k` be an extension of fields and let `X` be a scheme
over `k`. Every irreducible component of `X` is the image of an irreducible component of
`X ×_{Spec k} Spec K` under the projection to `X`. -/
@[stacks 04KX]
theorem surjOn_irreducibleComponents_baseChange
    (k K : Type u) [Field k] [Field K] [Algebra k K]
    (X : Scheme.{u}) (f : X ⟶ Spec (.of k)) :
    Set.SurjOn
      (fun Z ↦ (pullback.fst f (Spec.map (CommRingCat.ofHom (algebraMap k K)))).base '' Z)
      (irreducibleComponents
        (pullback (C := Scheme) f (Spec.map (CommRingCat.ofHom (algebraMap k K)))))
      (irreducibleComponents X) :=
  surjOn_irreducibleComponents_baseChange_of_mapsTo k K X f
    (mapsTo_irreducibleComponents_baseChange k K X f)

end AlgebraicGeometry
