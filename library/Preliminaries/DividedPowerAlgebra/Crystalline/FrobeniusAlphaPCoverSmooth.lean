/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Crystalline/FrobeniusAlphaPCoverSmooth.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.AlgebraicGeometry.AffineSpace
public import Mathlib.RingTheory.MvPolynomial.Expand
public import Preliminaries.Tags.StacksAttribute
public import Mathlib.AlgebraicGeometry.Morphisms.FlatMono
public import Mathlib.AlgebraicGeometry.Morphisms.WeaklyEtale
public import SchemeTheory.MorphismsOfSchemes.UniversalHomeomorphism.Defs.Integral
public import SchemeTheory.Varieties.Defs.Basic
public import Mathlib.Algebra.Field.ULift
public import Mathlib.AlgebraicGeometry.Sites.Etale
public import Mathlib.AlgebraicGeometry.Sites.Fpqc
public import Preliminaries.DividedPowerAlgebra.Crystalline.BigSite.TrivialDividedPowers
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Submodule
public import Mathlib.CategoryTheory.Limits.Shapes.WideEqualizers
public import Mathlib.CategoryTheory.EffectiveEpi.Comp
public import Mathlib.CategoryTheory.ExtremalEpi
public import SchemeTheory.PropertiesOfSchemes.QuasicoherentBaseChange
public import SchemeTheory.MoreOnMorphisms.Thickenings
public import Mathlib.RingTheory.Ideal.NatInt
public import Preliminaries.CommutativeAlgebra.AdicCompletion.EvalFactorPow
public import Preliminaries.SitesAndSheaves.CoverLifting
public import Preliminaries.SitesAndSheaves.Topos.MorphismOfTopoi
public import Mathlib.Algebra.Category.ModuleCat.Differentials.Basic
public import Preliminaries.DividedPowerAlgebra.Crystalline.Differentials.Connection
public import Mathlib.Algebra.Homology.HomologicalComplex
public import Mathlib.Algebra.Polynomial.Module.TensorProduct
public import Mathlib.RingTheory.Derivation.MapCoeffs
public import Preliminaries.DividedPowerAlgebra.Polynomial.Basic
public import Preliminaries.ModulesOnSites.Topologies.ModuleTypesOnSite

/-!
# The relative Frobenius of a smooth morphism of locally constant relative dimension

Let `S₀` be a scheme in characteristic `p` and let `X ⟶ S₀` be smooth, with no fixed relative
dimension.  The relative dimension is then only locally constant on `X`.  This module proves that
the relative Frobenius `F_{X/S₀} : X ⟶ X^{(1)}` is an iterated `α_p`-cover, and that around every
point of `X^{(1)}` it has constant degree `p ^ n` for the local relative dimension `n`; when `X` is
quasi-compact the exponents `n` are bounded.

The argument reduces to `AlgebraicGeometry.exists_affine_relativeFrobenius_restriction`, the local
statement for a morphism smooth of a fixed relative dimension.  Smoothness makes every point of
`X` lie in an open `V` with `V ⟶ S₀` smooth of some relative dimension `n`, and the relative
Frobenius commutes with restriction to `V`: the square

```
V          ⟶  V^{(1)}
↓              ↓
X          ⟶  X^{(1)}
```

is a fibre square whose right arrow is an open immersion, because Frobenius twisting is a base
change and the relative Frobenius of an open immersion is an isomorphism.  So the restriction of
`F_{X/S₀}` over an open of `V^{(1)}` is identified with the restriction of `F_{V/S₀}` there.

## Main results

* `AlgebraicGeometry.Smooth.exists_smoothOfRelativeDimension_nbhd` — a smooth morphism is smooth
  of some relative dimension on a neighbourhood of every point of the source.
* `relativeFrobeniusToTwist_isIteratedAlphaPCover_localDegree`, in the namespace
  `Crystalline.GlobalCrystallineSituation` — in the global crystalline situation with `p ∈ I`
  and `X ⟶ S₀` smooth with `X` quasi-compact, `F_{X/S₀}` is an iterated `α_p`-cover, and
  locally on `X^{(1)}` it has constant degree `p ^ n` with `n ≤ D` for one `D`.

## References

* [Stacks Project, Lemma 60.26.5, Tag 07QB](https://stacks.math.columbia.edu/tag/07QB)
* [Stacks Project, Proposition 60.27.1, Tag 07N5](https://stacks.math.columbia.edu/tag/07N5)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite
universe u

namespace AlgebraicGeometry

/-! ### Locally constant relative dimension -/

/-- **A smooth morphism is smooth of some relative dimension near every point of the source**:
every point has an open neighbourhood `V` such that `V ⟶ Y` is smooth of relative dimension `n`
for some `n`. -/
theorem Smooth.exists_smoothOfRelativeDimension_nbhd {X Y : Scheme.{u}} (f : X ⟶ Y) [Smooth f]
    (x : X) : ∃ V : X.Opens, x ∈ V ∧ ∃ n : ℕ, SmoothOfRelativeDimension n (V.ι ≫ f) := by
  obtain ⟨U, hU, V, hV, hx, e, hf⟩ := Smooth.exists_isStandardSmooth f x
  obtain ⟨n, hn⟩ : ∃ n, (f.appLE U V e).hom.IsStandardSmoothOfRelativeDimension n := by
    let := (f.appLE U V e).hom.toAlgebra
    obtain ⟨ι, σ, _, _, ⟨P⟩⟩ := hf.toAlgebra.out
    exact ⟨P.dimension, P.isStandardSmoothOfRelativeDimension rfl⟩
  have : IsAffine U.toScheme := hU
  have : IsAffine V.toScheme := hV
  have : (RingHom.toMorphismProperty
      (RingHom.Locally (RingHom.IsStandardSmoothOfRelativeDimension n))).RespectsIso :=
    RingHom.toMorphismProperty_respectsIso_iff.mp
      (HasRingHomProperty.isLocal_ringHomProperty (@SmoothOfRelativeDimension n)).respectsIso
  have h : SmoothOfRelativeDimension n (f.resLE U V e) := by
    rw [HasRingHomProperty.iff_of_isAffine (P := @SmoothOfRelativeDimension n)]
    exact (MorphismProperty.arrow_mk_iso_iff (RingHom.toMorphismProperty
      (RingHom.Locally (RingHom.IsStandardSmoothOfRelativeDimension n)))
      (arrowResLEAppIso f U V e)).mpr
      (RingHom.locally_of RingHom.isStandardSmoothOfRelativeDimension_respectsIso _ hn)
  refine ⟨V, hx, n, ?_⟩
  rw [← Scheme.Hom.resLE_comp_ι f e]
  exact inferInstanceAs (SmoothOfRelativeDimension (n + 0) _)

end AlgebraicGeometry

end
