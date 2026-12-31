/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/Cohomology/StrictlyPerfect/
HomComplexOfAStrictlyPerfectComplex.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names, docstrings and proofs.
-/
module

public import Preliminaries.CohomologyOnSites.InternalHom.HomComplexTerms
import Preliminaries.Tags.StacksAttribute

/-!
# The terms of the internal Hom complex of a bounded complex

Let `(C, O)` be a ringed site and `E`, `F` complexes of `O`-modules with `E` bounded. The terms of
the internal Hom complex are the finite direct sums

`SheafHom(E, F)ⁿ = ⨁_q SheafHom(E^{-q}, F^{n-q})`.

## Main definitions

* `AlgebraicGeometry.RingedSite.strictlyPerfectHomDegreeIso`: this isomorphism.
* `AlgebraicGeometry.RingedSite.productCoproductIsoOfFiniteSupport`: the product and the coproduct
  of a family with finitely many nonzero members are isomorphic.

## References

* [Stacks Project, Tag 08JH](https://stacks.math.columbia.edu/tag/08JH)
-/

public noncomputable section

open CategoryTheory Limits DCAG.SheafOfModules.Tensor

universe u

namespace AlgebraicGeometry.RingedSite

/-- The product and the coproduct of a family with finitely many nonzero members are isomorphic. -/
def productCoproductIsoOfFiniteSupport
    {C : Type*} [Category C] [Preadditive C] {ι : Type*}
    (A : ι → C) [HasProduct A] [HasCoproduct A]
    (s : Finset ι) (hs : ∀ i, i ∉ s → IsZero (A i)) : ∏ᶜ A ≅ ∐ A := by
  classical
  let f : ∏ᶜ A ⟶ ∐ A := ∑ i ∈ s, Pi.π A i ≫ Sigma.ι A i
  let g : ∐ A ⟶ ∏ᶜ A := Sigma.desc (fun i ↦ Pi.lift
    (fun j ↦ if h : i = j then eqToHom (congrArg A h) else 0))
  have hg (i j : ι) : Sigma.ι A i ≫ g ≫ Pi.π A j =
      if h : i = j then eqToHom (congrArg A h) else 0 := by simp [g]
  refine ⟨f, g, ?_, ?_⟩
  · apply Pi.hom_ext
    intro j
    by_cases hj : j ∈ s
    · simp only [f, Preadditive.sum_comp, Category.assoc, hg, Category.id_comp]
      rw [Finset.sum_eq_single j]
      · simp
      · intro i hi hij
        simp [hij]
      · simp [hj]
    · exact (hs j hj).eq_of_tgt _ _
  · apply Sigma.hom_ext
    intro i
    by_cases hi : i ∈ s
    · simp only [f, g, Preadditive.comp_sum, Sigma.ι_comp_desc_assoc,
        Pi.lift_comp_π_assoc, Category.comp_id]
      rw [Finset.sum_eq_single i]
      · simp
      · intro j hj hji
        simp [Ne.symm hji]
      · simp [hi]
    · exact (hs i hi).eq_of_src _ _

/-- For `E` bounded, `SheafHom(E, F)ⁿ` is the direct sum of the modules `SheafHom(E^{-q}, F^{n-q})`.
The differential is that of the Hom complex by `SheafHomComplex.sectionsIso`. The source assumes
`E` strictly perfect. -/
@[stacks 08JH "finite direct-sum terms and Hom differential"]
def strictlyPerfectHomDegreeIso (X : RingedSite.{u, u, u})
    (E F : CochainComplex (SheafOfModules.{u} (ringSheaf X.O)) ℤ)
    (hE : {i : ℤ | ¬ IsZero (E.X i)}.Finite) (n : ℤ) :
    ((sheafHomComplex X E F).obj.X n) ≅
      ∐ (fun q : ℤ ↦ internalHomSheaf X (E.X (-q)) (F.X (n - q))) :=
  ((homDegreeIsLimit X E F n).conePointUniqueUpToIso (limit.isLimit (Discrete.functor
      fun q : ℤ ↦ internalHomSheaf X (E.X (-q)) (F.X (n - q))))).trans
    (productCoproductIsoOfFiniteSupport _ (hE.image (fun i : ℤ ↦ -i)).toFinset fun q hq ↦
      internalHomSheaf_isZero_of_isZero X
        (of_not_not fun h ↦ hq ((Set.Finite.mem_toFinset _).2 ⟨-q, h, neg_neg q⟩)))

end AlgebraicGeometry.RingedSite

end
