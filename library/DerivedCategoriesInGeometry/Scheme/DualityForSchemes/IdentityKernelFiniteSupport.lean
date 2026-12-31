/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Duality/IdentityKernelFiniteSupport.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.AlgebraicGeometry.ZariskisMainTheorem
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfVarieties.ExternalTensor.SingleComparison
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfVarieties.FourierMukai.LeftTensorNotation
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfVarieties.FourierMukai.ProjectionDisplay
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.IdentityKernelNaturalPullback
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfVarieties.FibreTensorStalkInstance
public import Preliminaries.DerivedCategories.Resolution.NatIntBridge
public import Preliminaries.MoreOnAlgebra.TorAmplitude.CanonicalCertificate
public import Preliminaries.MoreOnAlgebra.Tor.DerivedTensorProductIsLE
public import Preliminaries.MoreOnAlgebra.Tor.ExtremalDegrees
public import SchemeTheory.MorphismsOfSchemes.Support.PullbackSkyscraper
public import SchemeTheory.Divisors.AlmostExactness
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.LinearAlgebra.TensorProduct.RightExactness
public import Mathlib.RingTheory.LocalRing.Module
public import Mathlib.RingTheory.TensorProduct.Basic
public import SchemeTheory.PropertiesOfSchemes.InvertiblePushforwardSection
import Preliminaries.Tags.StacksAttribute

/-!
# The scheme-theoretic support of the kernel is finite over `X`

Let `k` be a field, let `X` be a smooth proper `k`-scheme and let `K` be a perfect object of
`D(𝒪_{X ×_k X})` whose Fourier-Mukai functor induces the identity on `D_perf(𝒪_X)`.  Steps 1 and
2 of the proof of [Stacks, Tag 0G0E] present `K` as a single coherent module `𝒦` in degree zero,
and this file proves the remaining geometric input of the source's third step:

`(annihilatorIdeal 𝒦).subschemeι ≫ pr₂` is a finite morphism,

which is the instance hypothesis of [Stacks, Tag 0FZP].

## Main results

* `AlgebraicGeometry.finite_preimage_singleton_inter_of_isClosed` — for a closed point `y` of a
  scheme `X` locally of finite type over a field, `pr_1^{-1}{y} ∩ pr_2^{-1}{y}` is a finite
  subset of `X ×_k X`.

## Implementation notes

*The fibre over a closed point.*  For a closed point `y` the residue field `κ(y)` is finite over
`k`: `Spec κ(y) ⟶ X` is a closed immersion
(`AlgebraicGeometry.isClosed_singleton_iff_isClosedImmersion`), so `Spec κ(y) ⟶ Spec k` is
locally of finite type, and on a one-point reduced source over a Jacobson base that is the same
as being finite (`AlgebraicGeometry.isFinite_iff_locallyOfFiniteType_of_jacobsonSpace`).  Its
base change along `f` is then finite, and `pr_1^{-1}{y} ∩ pr_2^{-1}{y}` is the image under
`pr_1`'s fibre inclusion of a fibre of that base change: the fibre of `pr_1` over `y` is
`Spec κ(y) ×_k X` with `pr_2` corresponding to the projection, which is
`CategoryTheory.Limits.pullbackRightPullbackFstIso` after a symmetry.

*From the closed points to all of `X`.*  The fibres over the points that are **not** closed are
not finite in general — over the generic point of `𝔸^1` the set `pr_1^{-1}{y} ∩ pr_2^{-1}{y}` is
the spectrum of `κ(y) ⊗_k κ(y)`, which is one-dimensional — so `LocallyQuasiFinite` cannot be
obtained from `AlgebraicGeometry.LocallyQuasiFinite.of_finite_preimage_singleton`, which asks for
every fibre.  What is used instead is [Stacks, Tag 02UP],
`AlgebraicGeometry.exists_isFinite_morphismRestrict_of_finite_preimage_singleton`: a finite fibre
over `y` makes the morphism finite over a neighbourhood of `y`.  Those neighbourhoods, taken over
the closed points only, cover `X`, because their union's complement is a closed set containing no
closed point and `X` is a Jacobson space; and `AlgebraicGeometry.IsFinite` is Zariski-local at
the target.

## References

* [Stacks Project, Tag 0G0E](https://stacks.math.columbia.edu/tag/0G0E)
* [Stacks Project, Tag 0FZP](https://stacks.math.columbia.edu/tag/0FZP)
* [Stacks Project, Tag 02UP](https://stacks.math.columbia.edu/tag/02UP)
* [Stacks Project, Tag 01TB](https://stacks.math.columbia.edu/tag/01TB)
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
