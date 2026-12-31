/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/SegreProdIso/AwayGeom.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs, and revised to its conventions.
-/
module

public import SchemeTheory.ConstructionsOfSchemes.SegreChartProduct.Ring

/-!
# Isomorphisms of spectra from ring isomorphisms, and equal homogeneous elements

The isomorphism of spectra given by a ring isomorphism, and the standard charts of `Proj` at two
equal homogeneous elements.

## Main definitions

* `DCAG.AlgebraicGeometry.SegreProdIso.specIsoOfRingEquiv`: The isomorphism of spectra given by a
  ring isomorphism.

## Main results

* `DCAG.AlgebraicGeometry.SegreProdIso.basicOpenToSpec_awayCongr`: Let `f = g`. The map `D₊(g) ⟶
  Spec A_{(g)}` followed by the morphism of spectra of `A_{(f)} ≃+* A_{(g)}` is `D₊(g) ≅ D₊(f)`
  followed by `D₊(f) ⟶ Spec A_{(f)}`.

## References

* [Stacks Project, Tag 01WD](https://stacks.math.columbia.edu/tag/01WD)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace DCAG.AlgebraicGeometry.SegreProdIso

universe u w

/-! ### `Spec` of a ring isomorphism -/

/-- The isomorphism of spectra given by a ring isomorphism. -/
def specIsoOfRingEquiv {S T : Type u} [CommRing S] [CommRing T] (e : S ≃+* T) :
    Spec (CommRingCat.of T) ≅ Spec (CommRingCat.of S) where
  hom := Spec.map (CommRingCat.ofHom e.toRingHom)
  inv := Spec.map (CommRingCat.ofHom e.symm.toRingHom)
  hom_inv_id := by
    have h : CommRingCat.ofHom e.symm.toRingHom ≫ CommRingCat.ofHom e.toRingHom =
        CommRingCat.ofHom (RingHom.id T) := by
      rw [← CommRingCat.ofHom_comp]
      congr 1
      ext x
      simp
    rw [← Spec.map_comp, h, CommRingCat.ofHom_id, Spec.map_id]
  inv_hom_id := by
    have h : CommRingCat.ofHom e.toRingHom ≫ CommRingCat.ofHom e.symm.toRingHom =
        CommRingCat.ofHom (RingHom.id S) := by
      rw [← CommRingCat.ofHom_comp]
      congr 1
      ext x
      simp
    rw [← Spec.map_comp, h, CommRingCat.ofHom_id, Spec.map_id]

/-- The `hom` of `specIsoOfRingEquiv e` is `Spec.map` of `e`. -/
@[simp] theorem specIsoOfRingEquiv_hom {S T : Type u} [CommRing S] [CommRing T]
    (e : S ≃+* T) :
    (specIsoOfRingEquiv e).hom = Spec.map (CommRingCat.ofHom e.toRingHom) := rfl

/-- The `inv` of `specIsoOfRingEquiv e` is `Spec.map` of `e.symm`. -/
@[simp] theorem specIsoOfRingEquiv_inv {S T : Type u} [CommRing S] [CommRing T]
    (e : S ≃+* T) :
    (specIsoOfRingEquiv e).inv = Spec.map (CommRingCat.ofHom e.symm.toRingHom) := rfl

/-! ### The geometric form of `awayCongr` -/

section AwayCongr

variable {A : Type u} [CommRing A] {σ : Type w} [SetLike σ A] [AddSubgroupClass σ A]
  (𝒜 : ℕ → σ) [GradedRing 𝒜]

/-- Let `f = g`. The map `D₊(g) ⟶ Spec A_{(g)}` followed by the morphism of spectra of `A_{(f)} ≃+*
A_{(g)}` is `D₊(g) ≅ D₊(f)` followed by `D₊(f) ⟶ Spec A_{(f)}`. -/
@[reassoc]
theorem basicOpenToSpec_awayCongr {f g : A} (h : f = g) :
    AlgebraicGeometry.Proj.basicOpenToSpec 𝒜 g ≫
        Spec.map (CommRingCat.ofHom
          (SegreChartProduct.awayCongr 𝒜 h).toRingHom) =
      ((AlgebraicGeometry.Proj 𝒜).isoOfEq
          (congrArg (AlgebraicGeometry.Proj.basicOpen 𝒜) h.symm)).hom ≫
        AlgebraicGeometry.Proj.basicOpenToSpec 𝒜 f := by
  subst h
  rw [Scheme.isoOfEq_rfl, Iso.refl_hom, Category.id_comp]
  have hid : CommRingCat.ofHom
      (SegreChartProduct.awayCongr 𝒜 (rfl : f = f)).toRingHom =
      CommRingCat.ofHom (RingHom.id (HomogeneousLocalization.Away 𝒜 f)) := rfl
  rw [hid, CommRingCat.ofHom_id, Spec.map_id, Category.comp_id]

end AwayCongr

end DCAG.AlgebraicGeometry.SegreProdIso
