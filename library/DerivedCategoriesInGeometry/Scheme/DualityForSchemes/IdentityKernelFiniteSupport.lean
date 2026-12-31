/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Duality/IdentityKernelFiniteSupport.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfVarieties.ExternalTensor.SingleComparison
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfVarieties.FourierMukai.ProjectionDisplay
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.IdentityKernelNaturalPullback
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfVarieties.FibreTensorStalkInstance
public import Preliminaries.MoreOnAlgebra.Tor.DerivedTensorProductIsLE
public import SchemeTheory.MorphismsOfSchemes.Support.PullbackSkyscraper
public import SchemeTheory.PropertiesOfSchemes.InvertiblePushforwardSection
import Preliminaries.Tags.StacksAttribute
public import Preliminaries.MoreOnAlgebra.Homology.MapSingleShift

/-!
# The points of a self-product that lie over one closed point twice

Let `X` be a scheme locally of finite type over a field `k` and `y` a closed point of `X`. The set
`pr_1^{-1}{y} ∩ pr_2^{-1}{y}` in `X ×_k X` is finite ([Stacks, Tag 0G0E], in the proof).

## Main results

* `AlgebraicGeometry.finite_preimage_singleton_inter_of_isClosed` — the statement.

## Implementation notes

The residue field `κ(y)` is finite over `k`: `Spec κ(y) ⟶ X` is a closed immersion
(`AlgebraicGeometry.isClosed_singleton_iff_isClosedImmersion`), so `Spec κ(y) ⟶ Spec k` is locally
of finite type, hence finite
(`AlgebraicGeometry.isFinite_iff_locallyOfFiniteType_of_jacobsonSpace`). The fibre of `pr_1` over
`y` is `Spec κ(y) ×_k X`, and the set is the image of a fibre of its projection to `X`, which is
finite by base change.

For a point `y` that is not closed the set can be infinite: over the generic point of `𝔸^1` it is
the spectrum of `κ(y) ⊗_k κ(y)`, which is one-dimensional.

## References

* [Stacks Project, Tag 0G0E](https://stacks.math.columbia.edu/tag/0G0E)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace

universe u

namespace AlgebraicGeometry

/-- **The residue field at a closed point of a scheme locally of finite type over a field is
finite over that field.**  `Spec κ(y) ⟶ X` is a closed immersion, hence locally of finite type,
so the composite to `Spec k` is locally of finite type; on a one-point reduced source over a
Jacobson base, locally of finite type is finite. -/
@[ega "IV 10.4.11.1" "(i), special case"]
theorem isFinite_fromSpecResidueField_comp {k : Type u} [Field k] {X : Scheme.{u}}
    (f : X ⟶ Spec (.of k)) [LocallyOfFiniteType f] {y : ↥X} (hy : IsClosed ({y} : Set ↥X)) :
    IsFinite (X.fromSpecResidueField y ≫ f) := by
  have : IsClosedImmersion (X.fromSpecResidueField y) :=
    isClosed_singleton_iff_isClosedImmersion.1 hy
  exact isFinite_iff_locallyOfFiniteType_of_jacobsonSpace.2 inferInstance

/-- **`pr_1^{-1}{y} ∩ pr_2^{-1}{y}` is finite for a closed point `y`.**  The fibre of `pr_1` over
`y` is `Spec κ(y) ×_k X`, on which `pr_2` is the base change of the finite morphism
`Spec κ(y) ⟶ Spec k`; the set in question is contained in the image of one of its fibres. -/
theorem finite_preimage_singleton_inter_of_isClosed {k : Type u} [Field k] {X : Scheme.{u}}
    (f : X ⟶ Spec (.of k)) [LocallyOfFiniteType f] {y : ↥X} (hy : IsClosed ({y} : Set ↥X)) :
    ((Limits.pullback.fst f f).base ⁻¹' ({y} : Set ↥X) ∩
      (Limits.pullback.snd f f).base ⁻¹' ({y} : Set ↥X)).Finite := by
  have hfin := isFinite_fromSpecResidueField_comp f hy
  set g := X.fromSpecResidueField y with hg
  set ι := Limits.pullback.fst (Limits.pullback.fst f f) g with hι
  set π := Limits.pullback.snd (g ≫ f) f with hπ
  set e : Limits.pullback (Limits.pullback.fst f f) g ≅ Limits.pullback (g ≫ f) f :=
    pullbackSymmetry _ _ ≪≫ pullbackRightPullbackFstIso f f g with he
  have hfac : e.hom ≫ π = ι ≫ Limits.pullback.snd f f := by rw [he, hι, hπ]; simp
  have hinje : Function.Injective (fun v => e.hom.base v) := by
    simpa using (Scheme.homeoOfIso e).injective
  have hS := Scheme.Hom.finite_preimage_singleton π y
  have hfinpre : ((fun v => e.hom.base v) ⁻¹' (π.base ⁻¹' ({y} : Set ↥X))).Finite :=
    hS.preimage hinje.injOn
  refine Set.Finite.subset (hfinpre.image (fun v => ι.base v)) ?_
  rintro w ⟨hw₁, hw₂⟩
  obtain ⟨v, hv⟩ : w ∈ Set.range (fun v => ι.base v) := by
    have hr : Set.range ⇑(Scheme.Hom.fiberι (Limits.pullback.fst f f) y) =
        Set.range (fun v => ι.base v) := rfl
    rw [← hr, Scheme.Hom.range_fiberι]
    exact hw₁
  refine ⟨v, ?_, hv⟩
  have hpt : π.base (e.hom.base v) = (Limits.pullback.snd f f).base (ι.base v) := by
    have := congrArg (fun φ : Limits.pullback (Limits.pullback.fst f f) g ⟶ X => φ.base v) hfac
    simpa using this
  simp only [Set.mem_preimage, Set.mem_singleton_iff, hpt, hv]
  simpa using hw₂

end AlgebraicGeometry

end
