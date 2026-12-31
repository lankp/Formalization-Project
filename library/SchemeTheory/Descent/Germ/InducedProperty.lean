/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Descent/Germ/InducedProperty.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import SchemeTheory.Descent.Germ.PointInvariant
public import SchemeTheory.Descent.LocalOnSource.LargestOpenEtaleSquare

/-!
# The property of morphisms of germs given by a property of morphisms of schemes

A morphism of germs has the property given by `P` if one of its representatives has `P`.

## Main definitions

* `AlgebraicGeometry.MorphismOfGerms.HasRepresentativeWithProperty`: this property.

## Main results

* `AlgebraicGeometry.MorphismOfGerms.hasRepresentativeWithProperty_isEtaleLocalOnSourceAndTarget`:
  if `P` is étale local on the source and the target, then so is this property.

## References

* [Stacks Project, Tag 04R6](https://stacks.math.columbia.edu/tag/04R6)
-/

@[expose] public section

namespace AlgebraicGeometry

open CategoryTheory

universe u

namespace MorphismOfGerms

/-- A morphism of germs has a representative with the property `P`. -/
abbrev HasRepresentativeWithProperty (P : MorphismProperty Scheme.{u})
    {X Y : GermOfScheme.{u}} (f : MorphismOfGerms X Y) : Prop :=
  ∃ g : Representative X Y, mk g = f ∧ P g.hom

/-- The morphism of germs of `f` has a representative with `P` if and only if the point of `X` lies
in the largest open subset on which `f` has `P`. -/
private theorem hasRepresentativeWithProperty_iff_mem_largestOpen
    (P : MorphismProperty Scheme.{u})
    (hP : AlgebraicGeometry.IsEtaleLocalOnSourceAndTarget P)
    {X Y : GermOfScheme.{u}} (f : Representative X Y) :
    HasRepresentativeWithProperty P (mk f) ↔
      (⟨X.point, f.mem_source⟩ : f.source.toScheme) ∈ largestOpen P f.hom := by
  have : P.IsLocalAtSource Scheme.etalePrecoverage :=
    AlgebraicGeometry.IsEtaleLocalOnSourceAndTarget.isLocalAtSource_etalePrecoverage P hP
  have G := largestOpen_isGreatest_etale P f.hom
  constructor
  · rintro ⟨g, hgf, hPg⟩
    obtain ⟨U, hxU, hUg, hUf, heq⟩ := mk_eq_mk_iff.mp hgf
    have hj : (f.source.ι ∣_ U) ≫ X.scheme.homOfLE hUf = (f.source.ι ⁻¹ᵁ U).ι := by
      rw [← cancel_mono f.source.ι, Category.assoc, Scheme.homOfLE_ι, morphismRestrict_ι]
    refine G.2 (?_ : P ((f.source.ι ⁻¹ᵁ U).ι ≫ f.hom)) hxU
    rw [← hj, Category.assoc, ← heq, ← Category.assoc]
    exact hP.precomp.precomp _ inferInstance _ hPg
  · intro hx
    let L : f.source.toScheme.Opens := largestOpen P f.hom
    let I : X.scheme.Opens := f.source.ι ''ᵁ L
    have hIle : I ≤ f.source := f.source.ι_image_le L
    have hxI : X.point ∈ I := ⟨⟨X.point, f.mem_source⟩, hx, rfl⟩
    let e := Scheme.Hom.isoImage f.source.ι L
    have hPI : P (X.scheme.homOfLE hIle ≫ f.hom) := by
      have heqmap : e.inv ≫ L.ι = X.scheme.homOfLE hIle := by
        apply (cancel_mono f.source.ι).1
        simp [e, I, Scheme.homOfLE_ι]
      rw [← heqmap]
      exact hP.precomp.precomp e.inv (by infer_instance) _ G.1
    refine ⟨restrictRepresentative f I hxI hIle, mk_eq_mk_iff.mpr ⟨I, hxI, le_rfl, hIle, ?_⟩,
      hPI⟩
    simp [restrictRepresentative]

private theorem hasRepresentativeWithProperty_comp_left_iff {P : MorphismProperty Scheme.{u}}
    (hP : AlgebraicGeometry.IsEtaleLocalOnSourceAndTarget P) {X Y Z : GermOfScheme.{u}}
    (a : Representative X Y) (ha : Etale a.hom) (g : Representative Y Z) :
    HasRepresentativeWithProperty P (mk (compRepresentative a g)) ↔
      HasRepresentativeWithProperty P (mk g) := by
  let q := (a.source.ι.isoImage (a.hom ⁻¹ᵁ g.source)).inv ≫ a.hom ∣_ g.source
  have hq : Etale q := by dsimp [q]; infer_instance
  have hsq : q ≫ g.hom = (compRepresentative a g).hom ≫ 𝟙 _ := by simp [q, compRepresentative]
  rw [hasRepresentativeWithProperty_iff_mem_largestOpen P hP,
    hasRepresentativeWithProperty_iff_mem_largestOpen P hP,
    ← isoImage_inv_morphismRestrict_apply a g]
  exact (mem_largestOpen_iff_of_etaleAt P hP g.hom _ _ q hsq _
    ((etale_iff_forall_etaleAt q).mp hq _)
    ((etale_iff_forall_etaleAt (𝟙 _)).mp inferInstance _)).symm

private theorem hasRepresentativeWithProperty_comp_right_iff {P : MorphismProperty Scheme.{u}}
    (hP : AlgebraicGeometry.IsEtaleLocalOnSourceAndTarget P) {X Y Z : GermOfScheme.{u}}
    (g : Representative X Y) (b : Representative Y Z) (hb : Etale b.hom) :
    HasRepresentativeWithProperty P (mk (compRepresentative g b)) ↔
      HasRepresentativeWithProperty P (mk g) := by
  let r := (g.source.ι.isoImage (g.hom ⁻¹ᵁ b.source)).inv ≫ g.hom ∣_ b.source
  let s := (g.source.ι.isoImage (g.hom ⁻¹ᵁ b.source)).inv ≫ (g.hom ⁻¹ᵁ b.source).ι
  have hs : Etale s := by dsimp [s]; infer_instance
  have hsq : s ≫ g.hom = r ≫ b.source.ι := by simp [s, r, morphismRestrict_ι]
  have hsq' : 𝟙 _ ≫ (compRepresentative g b).hom = r ≫ b.hom := by simp [r, compRepresentative]
  rw [hasRepresentativeWithProperty_iff_mem_largestOpen P hP,
    hasRepresentativeWithProperty_iff_mem_largestOpen P hP, ← isoImage_inv_ι_apply g b]
  exact (mem_largestOpen_iff_of_etaleAt P hP _ r b.hom (𝟙 _) hsq' _
    ((etale_iff_forall_etaleAt (𝟙 _)).mp inferInstance _)
    ((etale_iff_forall_etaleAt b.hom).mp hb _)).trans
    (mem_largestOpen_iff_of_etaleAt P hP g.hom r b.source.ι s hsq _
      ((etale_iff_forall_etaleAt s).mp hs _)
      ((etale_iff_forall_etaleAt b.source.ι).mp inferInstance _)).symm

/-- If `P` is étale local on the source and the target, then so is the property of morphisms of
germs to have a representative with `P`. -/
@[stacks 04R6]
theorem hasRepresentativeWithProperty_isEtaleLocalOnSourceAndTarget
    (P : MorphismProperty Scheme.{u})
    (hP : AlgebraicGeometry.IsEtaleLocalOnSourceAndTarget P) :
    IsEtaleLocalOnSourceAndTarget (HasRepresentativeWithProperty P) :=
  ⟨by
    rintro U' U V' V a b h' h ⟨A, rfl, hA⟩ ⟨B, rfl, hB⟩ hsq
    obtain ⟨H', rfl⟩ := exists_rep h'
    obtain ⟨H, rfl⟩ := exists_rep h
    rw [comp_mk, comp_mk] at hsq
    rw [← hasRepresentativeWithProperty_comp_left_iff hP A hA H,
      ← hasRepresentativeWithProperty_comp_right_iff hP H' B hB, hsq]⟩

end MorphismOfGerms

end AlgebraicGeometry
