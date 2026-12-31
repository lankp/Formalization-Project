/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Descent/LocalOnSource/LargestOpenEtaleSquare.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import SchemeTheory.Descent.EtaleLocal.Basic
public import SchemeTheory.Descent.LocalOnSource.LargestOpen
public import SchemeTheory.MorphismsOfSchemes.Etale.Defs

/-!
# The largest open of a property in a square with étale sides

Let `P` be a property of morphisms of schemes that is étale local on the source and the target. In a
commutative square with two parallel sides étale at corresponding points, one of these points is in
the largest open for `P` if and only if the other is.

## Main results

* `AlgebraicGeometry.mem_largestOpen_iff_of_etaleAt`: the statement above.

## References

* [Stacks Project, Tag 0CEZ](https://stacks.math.columbia.edu/tag/0CEZ)
-/

@[expose] public section

open CategoryTheory

universe u

namespace AlgebraicGeometry

/-- A morphism that is étale at a point is étale on an open neighbourhood of it. -/
private lemma exists_etale_open_neighborhood {X S : Scheme.{u}} (f : X ⟶ S)
    (x : X) (h : EtaleAt f x) :
    ∃ U : X.Opens, x ∈ U ∧ Etale (U.ι ≫ f) := by
  obtain ⟨U, hU, hxU, V, hV, e, happ⟩ := h
  have hres : Etale (f.resLE V U e) :=
    etale_resLE_of_appLE_etale f U hU V hV e happ
  refine ⟨U, hxU, ?_⟩
  rw [← Scheme.Hom.resLE_comp_ι f e]
  infer_instance

/-- The largest open for `f ≫ g` with `g` étale is the largest open for `f`. -/
private lemma largestOpen_postcomp_etale {P : MorphismProperty Scheme.{u}}
    (hP : IsEtaleLocalOnSourceAndTarget P)
    {X Y Z : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) (hg : Etale g) :
    largestOpen P (f ≫ g) = largestOpen P f := by
  unfold largestOpen
  congr 1
  ext U
  simp only [Set.mem_ofPred_eq]
  exact ⟨fun h ↦ IsEtaleLocalOnSourceAndTarget.of_comp_etale hP (U.ι ≫ f) g hg
      (by simpa only [Category.assoc] using h),
    fun h ↦ IsEtaleLocalOnSourceAndTarget.postcomp_of_etale P hP (U.ι ≫ f) h g hg⟩

/-- `mem_largestOpen_iff_of_etaleAt` for a square with étale sides `a` and `b`. -/
private lemma mem_largestOpen_iff_of_etale_square
    {P : MorphismProperty Scheme.{u}} (hP : IsEtaleLocalOnSourceAndTarget P)
    {X Y A B : Scheme.{u}} (f : X ⟶ Y) (h : A ⟶ B)
    (a : A ⟶ X) (b : B ⟶ Y) (ha : Etale a) (hb : Etale b)
    (hcomm : a ≫ f = h ≫ b) (z : A) :
    a.base z ∈ largestOpen P f ↔ z ∈ largestOpen P h := by
  let : P.IsLocalAtSource Scheme.etalePrecoverage :=
    IsEtaleLocalOnSourceAndTarget.isLocalAtSource_etalePrecoverage P hP
  change z ∈ a ⁻¹ᵁ largestOpen P f ↔ _
  rw [preimage_largestOpen_etale P a f, hcomm, largestOpen_postcomp_etale hP h b hb]

/-- Let `g' ≫ f = f' ≫ g`, with `g'` étale at `x'` and `g` étale at `f' x'`. For a property `P` that
is étale local on the source and the target, `g' x'` is in the largest open on which `f` has `P` if
and only if `x'` is in that for `f'`. -/
@[stacks 0CEZ]
theorem mem_largestOpen_iff_of_etaleAt
    (P : MorphismProperty Scheme.{u})
    (hP : IsEtaleLocalOnSourceAndTarget P)
    {X' X Y' Y : Scheme.{u}}
    (f : X ⟶ Y) (f' : X' ⟶ Y') (g : Y' ⟶ Y) (g' : X' ⟶ X)
    (hcomm : g' ≫ f = f' ≫ g) (x' : X')
    (hg' : EtaleAt g' x')
    (hg : EtaleAt g (f'.base x')) :
    g'.base x' ∈ largestOpen P f ↔ x' ∈ largestOpen P f' := by
  obtain ⟨U, hxU, hU⟩ := exists_etale_open_neighborhood g' x' hg'
  obtain ⟨V, hxV, hV⟩ := exists_etale_open_neighborhood g (f'.base x') hg
  let A : X'.Opens := U ⊓ f' ⁻¹ᵁ V
  have hxA : x' ∈ A := ⟨hxU, hxV⟩
  let i : A.toScheme ⟶ X' := A.ι
  let a : A.toScheme ⟶ X := A.ι ≫ g'
  let b : V.toScheme ⟶ Y := V.ι ≫ g
  have hAV : A ≤ f' ⁻¹ᵁ V := inf_le_right
  let h : A.toScheme ⟶ V.toScheme := f'.resLE V A hAV
  have ha : Etale a := by
    change Etale (A.ι ≫ g')
    rw [← Scheme.homOfLE_ι X' (inf_le_left : A ≤ U), Category.assoc]
    let : Etale (U.ι ≫ g') := hU
    infer_instance
  have hb : Etale b := hV
  have hSquare : a ≫ f = h ≫ b := by
    calc
      a ≫ f = A.ι ≫ (g' ≫ f) := by simp [a, Category.assoc]
      _ = A.ι ≫ (f' ≫ g) := by rw [hcomm]
      _ = h ≫ b := by simp [h, b]
  let z : A.toScheme := ⟨x', hxA⟩
  have hrestr : i ≫ f' = h ≫ V.ι := (Scheme.Hom.resLE_comp_ι f' hAV).symm
  change a.base z ∈ largestOpen P f ↔ i.base z ∈ largestOpen P f'
  exact (mem_largestOpen_iff_of_etale_square hP f h a b ha hb hSquare z).trans
    (mem_largestOpen_iff_of_etale_square hP f' h i V.ι inferInstance inferInstance
      hrestr z).symm

end AlgebraicGeometry
