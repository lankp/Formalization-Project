/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Picard/HilbertFunctorOpenCoverRepresentable.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules, texts, proofs.
-/
module

public import SchemeTheory.PicardSchemesOfCurves.HilbertFunctor.ZariskiSheaf
public import SchemeTheory.Schemes.PicardScheme.Jacobian.OpenSubfunctor
public import SchemeTheory.Schemes.RepresentableOverBase

/-!
# Representability of the Hilbert functor from open subfunctors

Let $X$ be a scheme over $S$ and $d$ a natural number.

## Main results

* `DCAG.Hilbert.exists_representsHilbertFunctorOfRank_of_isOpenSubfunctor`: the Hilbert functor is
  representable if representable open subfunctors contain all Hilbert families over fields.

## References

* [Stacks Project, Tag 01JJ](https://stacks.math.columbia.edu/tag/01JJ)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory Opposite

universe u

namespace DCAG.Hilbert

/-- A scheme that represents the presheaf `hilbertFunctorOfRank` represents the Hilbert functor. -/
def RepresentsHilbertFunctorOfRank.ofRepresentableBy {S : Scheme.{u}} {X H : Over S} {d : ℕ}
    (r : (hilbertFunctorOfRank X d).RepresentableBy H) : RepresentsHilbertFunctorOfRank X H d where
  family := r.homEquiv
  naturality g f := congrArg HilbertFamily.ideal (r.homEquiv_comp g f)

/-- **Representability of the Hilbert functor from open subfunctors** [Stacks, Tag 01JJ]: if
representable open subfunctors `F i` contain all Hilbert families over fields, then the Hilbert
functor is representable. -/
theorem exists_representsHilbertFunctorOfRank_of_isOpenSubfunctor
    {S : Scheme.{u}} (X : Over S) (d : ℕ) {ι : Type u}
    (F : ι → Subfunctor (hilbertFunctorOfRank X d)) (hopen : ∀ i, IsOpenSubfunctor (F i))
    (hrep : ∀ i, ∃ H : Over S, Nonempty ((F i).toFunctor.RepresentableBy H))
    (hcov : ∀ (k : Type u) [Field k] (g : Spec (CommRingCat.of k) ⟶ S)
      (Z : HilbertFamily X (Over.mk g) d), ∃ i, Z ∈ (F i).obj (op (Over.mk g))) :
    Nonempty (Σ H : Over S, RepresentsHilbertFunctorOfRank X H d) := by
  choose H hH using hrep
  let e (i : ι) : yoneda.obj (H i) ≅ (F i).toFunctor := Functor.representableByEquiv (hH i).some
  have hφ (i : ι) : (IsOpenImmersion.over (X := S)).presheaf ((e i).hom ≫ (F i).ι) :=
    (MorphismProperty.cancel_left_of_respectsIso _ _ _).2 (hopen i).isOpenImmersion_presheaf_ι
  have : (hilbertFunctorOfRank X d).IsRepresentable := by
    refine Scheme.isRepresentable_of_isOpenImmersion_presheaf (isSheaf_hilbertFunctorOfRank X d) _
      hφ fun T Z t ↦ ?_
    obtain ⟨i, hi⟩ := hcov (T.left.residueField t) (T.left.fromSpecResidueField t ≫ T.hom)
      (baseChange X (residueFieldOverHom T t) Z)
    refine ⟨i, residueFieldOver T t, residueFieldOverHom T t, (e i).inv.app _ ⟨_, hi⟩,
      (Set.ext_iff.mp (T.left.range_fromSpecResidueField t) t).2 rfl, ?_⟩
    exact congrArg Subtype.val
      (ConcreteCategory.congr_hom ((e i).inv_hom_id_app (op (residueFieldOver T t))) ⟨_, hi⟩)
  obtain ⟨H, ⟨r⟩⟩ := this.has_representation
  exact ⟨⟨H, .ofRepresentableBy r⟩⟩

end DCAG.Hilbert

end
