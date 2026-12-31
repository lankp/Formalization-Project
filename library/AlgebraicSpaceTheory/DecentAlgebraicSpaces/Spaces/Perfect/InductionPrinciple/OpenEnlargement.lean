/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Perfect/InductionPrinciple/OpenEnlargement.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules, docstrings and
proofs.
-/
module

public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.Spaces.Perfect.InductionPrinciple.QcqsInduction
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.Spaces.Perfect.InductionPrinciple.QuasiSeparated
public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.DescendingMorphisms
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Fibres.Dimension
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.QuasiCompactZariskiLocalTarget
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.CompactRange
import SchemeTheory.MorphismsOfSchemes.FibreDimension.Comparison

/-!
# Elementary distinguished squares in a larger space

Let `Y` be an open subspace of an algebraic space `D`.  An elementary distinguished square on `Y`
gives one on `D` whose open member is any open subspace of `D` that contains the open member of
the given square and the complement of `Y`. This is the step of the induction principle over a
fixed open subspace (Stacks 09IT).

## Main results

* `AlgebraicGeometry.Space.IsElementaryDistinguishedSquare.comp_of_isOpenImmersion`: the square on
  the larger space.
* `AlgebraicGeometry.Space.exists_transported_square` and
  `AlgebraicGeometry.Space.enlargement_step`: the step of the induction.

## References

* [Stacks Project, Tag 09IT](https://stacks.math.columbia.edu/tag/09IT)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Space

attribute [local instance] pointTopology

/-- Let `(A, f : V ⟶ Y)` be an elementary distinguished square, `j : Y ⟶ D` an open immersion of
algebraic spaces and `L` an open subspace of `D` that contains `j(A)` and the complement of
`j(Y)`.  Then `L` and `f ≫ j` form an elementary distinguished square. -/
theorem IsElementaryDistinguishedSquare.comp_of_isOpenImmersion {B : BigFppfSite.{u}}
    {S : Scheme.{u}} {hS : B.Contains S} {D Y V : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    {hY : IsAlgebraicSpace B S hS Y} {A : Subfunctor Y} {f : V ⟶ Y}
    (hsq : IsElementaryDistinguishedSquare B S hS hY A f) (hD : IsAlgebraicSpace B S hS D)
    (j : Y ⟶ D) [Mono j] (hj : IsOpenImmersion B S hS j) {L : Subfunctor D}
    (hL : IsOpenSubspace B S hS L)
    (hcover : (Set.range (pointsMap B S hS _ L.ι))ᶜ ⊆ Set.range (pointsMap B S hS _ j))
    (hA : ∀ a, pointsMap B S hS _ j (pointsMap B S hS _ A.ι a) ∈
      Set.range (pointsMap B S hS _ L.ι)) :
    IsElementaryDistinguishedSquare B S hS hD L (f ≫ j) := by
  have hc := (isOpen_range_pointsMap_of_isOpenImmersion B S hS L.ι hL.2).isClosed_compl
  refine ⟨hsq.isAlgebraicSpace, hL, isEtale_comp B S hS hsq.isEtale
    (isEtale_of_isOpenImmersion B S hS hj), hc,
    (Subfunctor.isIso_fromPreimage_iff _ _).2 fun c b hb ↦ ?_⟩
  let T := reducedClosedSubspace B S hS D hD _ hc
  have hT := isAlgebraicSpace_reducedClosedSubspace B S hS D hD _ hc
  have hr := range_pointsMap_ι_reducedClosedSubspace B S hS D hD _ hc
  obtain ⟨g₀, hg₀⟩ := (factorsThrough_openSubspace_iff_points B S hS hD hT (Subfunctor.range j)
    (isOpenSubspace_subfunctorRange B S hS hY hj) T.ι).2
      (by rw [range_pointsMap_ι_subfunctorRange, hr]; exact hcover)
  have hg : (g₀ ≫ inv (Subfunctor.toRange j)) ≫ j = T.ι := by
    rw [Category.assoc, ← hg₀, (IsIso.inv_comp_eq _).2 (Subfunctor.toRange_ι j).symm]
  obtain ⟨g, hg'⟩ := (exists_lift_reducedClosedSubspace_iff_pointsMap_range_subset B S hS Y hY _
    hsq.isClosedComplement hT
    (hasEtaleLocalProperty_isReduced_reducedClosedSubspace B S hS D hD _ hc)
    (g₀ ≫ inv (Subfunctor.toRange j))).2 (by
      rintro _ ⟨t, rfl⟩ ⟨a, ha⟩
      exact hr.subset ⟨t, rfl⟩ (by rw [← hg, pointsMap_comp_apply, ← ha]; exact hA a))
  have hy : j.app c (g.app c ⟨b, hb⟩).1 = b :=
    congrArg (fun φ : T.toFunctor ⟶ D ↦ φ.app c ⟨b, hb⟩) ((congrArg (· ≫ j) hg').trans hg)
  obtain ⟨v, hv, huniq⟩ := (Subfunctor.isIso_fromPreimage_iff f _).1 hsq.isIsoOverComplement c _
    (g.app c ⟨b, hb⟩).2
  exact ⟨v, (congrArg (j.app c) hv).trans hy, fun v' h ↦ huniq v'
    ((mono_iff_injective (j.app c)).1 inferInstance (Eq.trans h hy.symm))⟩

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- Let `(U, f : V ⟶ Wp)` be an elementary distinguished square with affine `V`, `gW : Wp ⟶ X` an
isomorphism to an open subspace `Y` of `X`, and `W` an open subspace of `X`.  Then there is an
elementary distinguished square on `Y` with affine étale member and open member `gW(U) ∪ (W ∩ Y)`.
-/
theorem exists_transported_square {X Wp V : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    (hWpalg : IsAlgebraicSpace B S hS Wp)
    (W : Subfunctor X) (hWopen : IsOpenSubspace B S hS W)
    (Y : Subfunctor X) (hYopen : IsOpenSubspace B S hS Y)
    (gW : Wp ⟶ X) (eY : Wp ≅ Y.toFunctor) (hEY : eY.hom ≫ Y.ι = gW)
    (U : Subfunctor Wp) (f : V ⟶ Wp)
    (hsqf : IsElementaryDistinguishedSquare B S hS hWpalg U f)
    (hVaff : IsAffineSpace B S hS V) :
    ∃ (A : Subfunctor Y.toFunctor) (V₄ : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u)
      (f₄ : V₄ ⟶ Y.toFunctor),
      IsElementaryDistinguishedSquare B S hS hYopen.1 A f₄ ∧
      IsAffineSpace B S hS V₄ ∧
      Set.range (pointsMap B S hS A.toFunctor (A.ι ≫ Y.ι)) =
        Set.range (pointsMap B S hS U.toFunctor (U.ι ≫ gW)) ∪
          (Set.range (pointsMap B S hS W.toFunctor W.ι) ∩
            Set.range (pointsMap B S hS Wp gW)) := by
  have hUe : IsEtale B S hS (U.ι ≫ eY.hom) := isEtale_comp B S hS
    (isEtale_ι_of_isOpenSubspace hsqf.isOpenSubspace) (isEtale_of_iso B S hS eY)
  obtain ⟨A, hA, hAr⟩ := exists_isOpenSubspace_range_pointsMap_eq B S hS hYopen.1 _
    ((isOpen_range_pointsMap_of_isEtale B S hS _ hsqf.isOpenSubspace.1 hYopen.1 hUe).union
      ((isOpen_range_pointsMap_of_isOpenImmersion B S hS W.ι hWopen.2).preimage
        (continuous_pointsMap B S hS Y.ι)))
  have hs := pointsMap_surjective_of_iso B S hS eY
  have : Mono eY.hom := IsIso.mono_of_iso _
  refine ⟨A, V, f ≫ eY.hom, hsqf.comp_of_isOpenImmersion hYopen.1 eY.hom
    (isOpenImmersion_of_isIso B S hS eY.hom) hA (fun y _ ↦ hs y) fun a ↦ hAr ▸ Or.inl
      ⟨a, pointsMap_comp_apply B S hS _ _ _⟩, hVaff, ?_⟩
  rw [pointsMap_comp, Set.range_comp, hAr, Set.image_union, ← Set.range_comp, ← pointsMap_comp,
    Category.assoc, hEY, Set.image_preimage_eq_inter_range, ← hEY, pointsMap_comp (β := Y.ι),
    hs.range_comp]

/-- **Stacks 09IT**, the inductive step.  Let `P` be a property of the open subspaces of `X` that
passes along elementary distinguished squares of quasi-compact open subspaces containing `W`, `(A,
f₄)` such a square on an open subspace `Y` and `U ⟶ Y` a quasi-compact open subspace with `A = U ∪
(W ∩ Y)`.  If `P` holds for `W ∪ U`, then it holds for `W ∪ Y`. -/
theorem enlargement_step
    {X Wp : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (hX : IsAlgebraicSpace B S hS X)
    (W : Subfunctor X) (hWopen : IsOpenSubspace B S hS W)
    (hWqc : IsQuasiCompactSpace B S hS W.toFunctor)
    (P : Subfunctor X → Prop)
    (hstep : ∀ (W₁ W₂ : Subfunctor X) (_hW₁ : IsOpenSubspace B S hS W₁)
      (hW₂ : IsOpenSubspace B S hS W₂),
      IsQuasiCompactSpace B S hS W₁.toFunctor →
      IsQuasiCompactSpace B S hS W₂.toFunctor →
      ∀ hle : W₁ ≤ W₂, W ≤ W₁ →
      ∀ {V : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (f : V ⟶ W₂.toFunctor),
        IsAffineSpace B S hS V →
        IsElementaryDistinguishedSquare B S hS hW₂.1
          (Subfunctor.range (Subfunctor.homOfLe hle)) f →
        P W₁ → P W₂)
    (Y : Subfunctor X) (hYopen : IsOpenSubspace B S hS Y)
    (gW : Wp ⟶ X)
    (hYpts : Set.range (pointsMap B S hS Y.toFunctor Y.ι) =
      Set.range (pointsMap B S hS Wp gW))
    (U : Subfunctor Wp) (hUopen : IsOpenSubspace B S hS U)
    (hUqc : IsQuasiCompactSpace B S hS U.toFunctor)
    (hQU : ∀ D : Subfunctor X, IsOpenSubspace B S hS D →
      IsQuasiCompactSpace B S hS D.toFunctor → W ≤ D →
      Set.range (pointsMap B S hS D.toFunctor D.ι) =
        Set.range (pointsMap B S hS W.toFunctor W.ι) ∪
          Set.range (pointsMap B S hS U.toFunctor (U.ι ≫ gW)) → P D)
    (A : Subfunctor Y.toFunctor) {V₄ : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    (f₄ : V₄ ⟶ Y.toFunctor)
    (hsq₄ : IsElementaryDistinguishedSquare B S hS hYopen.1 A f₄)
    (hV₄aff : IsAffineSpace B S hS V₄)
    (hApts : Set.range (pointsMap B S hS A.toFunctor (A.ι ≫ Y.ι)) =
      Set.range (pointsMap B S hS U.toFunctor (U.ι ≫ gW)) ∪
        (Set.range (pointsMap B S hS W.toFunctor W.ι) ∩
          Set.range (pointsMap B S hS Wp gW)))
    (D : Subfunctor X) (hDopen : IsOpenSubspace B S hS D)
    (hDqc : IsQuasiCompactSpace B S hS D.toFunctor)
    (hDrange : Set.range (pointsMap B S hS D.toFunctor D.ι) =
      Set.range (pointsMap B S hS W.toFunctor W.ι) ∪
        Set.range (pointsMap B S hS Wp gW)) :
    P D := by
  have hAe : IsEtale B S hS (A.ι ≫ Y.ι) := isEtale_comp B S hS
    (isEtale_ι_of_isOpenSubspace hsq₄.isOpenSubspace) (isEtale_ι_of_isOpenSubspace hYopen)
  obtain ⟨L, hL, hLr⟩ := exists_isOpenSubspace_range_pointsMap_eq B S hS hX _
    ((isOpen_range_pointsMap_of_isOpenImmersion B S hS W.ι hWopen.2).union
      (isOpen_range_pointsMap_of_isEtale B S hS _ hsq₄.isOpenSubspace.1 hX hAe))
  have hLr' : Set.range (pointsMap B S hS _ L.ι) = Set.range (pointsMap B S hS _ W.ι) ∪
      Set.range (pointsMap B S hS _ (U.ι ≫ gW)) := by
    rw [hLr, hApts, Set.union_left_comm, Set.union_eq_left.2 Set.inter_subset_left, Set.union_comm]
  have hWL : W ≤ L := le_of_range_pointsMap_ι_subset B S hS hL (hLr ▸ Set.subset_union_left)
  have hLqc := isQuasiCompactSpace_of_isCompact_range B S hS hX hL (hLr' ▸
    (pointsRange_isCompact B S hS hWopen.1 W.ι hWqc).union
      (pointsRange_isCompact B S hS hUopen.1 (U.ι ≫ gW) hUqc))
  have hLD : L ≤ D := le_of_range_pointsMap_ι_subset B S hS hDopen (by
    rw [hLr', hDrange, pointsMap_comp, Set.range_comp]
    exact Set.union_subset_union_right _ (Set.image_subset_range _ _))
  have hYD : Y ≤ D := le_of_range_pointsMap_ι_subset B S hS hDopen
    (by rw [hYpts, hDrange]; exact Set.subset_union_right)
  have hYD' : IsOpenImmersion B S hS (Subfunctor.homOfLe hYD) := by
    simpa using isOpenImmersion_comp B S hS _ _
      (isOpenImmersion_of_isIso B S hS (Subfunctor.toRange (Subfunctor.homOfLe hYD)))
      (isOpenSubspace_of_le B S hS Y D hYopen hYD).2
  refine hstep L D hL hDopen hLqc hDqc hLD hWL (f₄ ≫ Subfunctor.homOfLe hYD) hV₄aff
    (hsq₄.comp_of_isOpenImmersion hDopen.1 _ hYD'
      (isOpenSubspace_of_le B S hS L D hL hLD) (fun x hx ↦ ?_) fun a ↦ ?_) (hQU L hL hLqc hWL hLr')
  · rw [Set.mem_compl_iff, mem_range_pointsMap_range_homOfLe_iff, hLr] at hx
    rw [← range_pointsMap_ι_subfunctorRange, mem_range_pointsMap_range_homOfLe_iff, hYpts]
    exact (hDrange.subset ⟨x, rfl⟩).resolve_left fun h ↦ hx (Or.inl h)
  · rw [mem_range_pointsMap_range_homOfLe_iff, hLr, ← pointsMap_comp_apply, ← pointsMap_comp_apply,
      Subfunctor.homOfLe_ι]
    exact Or.inr ⟨a, rfl⟩

end AlgebraicGeometry.Space

end
