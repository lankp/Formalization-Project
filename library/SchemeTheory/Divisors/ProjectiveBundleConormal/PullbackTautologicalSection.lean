/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/ProjectiveBundleConormal/PullbackTautologicalSection.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.SheavesOfModules.ProjectiveBundleConormal.CanonicalMap
public import SchemeTheory.Schemes.PullbackSections.Affine
public import SchemeTheory.ChowHomologyAndChernClasses.GenuineChern.UnitSection

/-!
# The section of `σ^*𝒪(1)` that the classifying hypothesis computes

Clause 3 of [Stacks, Tag 0B3V] is handed a section `σ` of `π : 𝐏(ℰ) ⟶ X` *classifying* the
invertible quotient `q : ℰ ⟶ 𝓛`, and that hypothesis is the equation

  `(collapse) ≫ σ^*u ≫ e = q`

named `hqe` throughout this development, where `collapse : ℰ ≅ σ^*π^*ℰ` is the composite of the
three structural comparisons `AlgebraicGeometry.Scheme.Modules.pullbackId`,
`AlgebraicGeometry.Scheme.Modules.pullbackCongr` and
`AlgebraicGeometry.Scheme.Modules.pullbackComp` supplied by `σ ≫ π = 𝟙 X`
(`DCAG.ProjectiveBundleConormal.pullbackSectionNatIso`). **This file reads that equation on
sections.** Over an open `W` of the base and at a section `s` of `ℰ` there, the left-hand side
becomes the pullback along `σ` of the degree-one section `u(s)` of `𝒪(1)` over `π⁻¹W`, so `hqe`
says

  `e(σ^*(u(s))) = q(s)`.

This is what the factorization criterion
`DCAG.ProjectiveBundleConormal.preimage_basicOpen_eq_top_pullbackSection` needs: the
pulled-back degree-one section attached to `s` is, up to the isomorphism `e`, the image of `s`
under `q`, so on an open where `q(s)` generates `𝓛` it vanishes nowhere and `σ` factors through
the standard open cut out by `s`.

## Implementation notes

**Why `AlgebraicGeometry.Scheme.Modules.pullbackSection` and not the bare adjunction unit.** The
unit at `W` lands in the sections over `σ ⁻¹ᵁ (π ⁻¹ᵁ W)`, which is `W` by
`DCAG.ProjectiveBundleConormal.preimage_toBase_preimage` but is not that open on the nose, so
an equation between it and a section over `W` does not even typecheck without a transport.
`AlgebraicGeometry.Scheme.Modules.pullbackSection`, which carries the target open as an argument
bounded by the preimage, has exactly the slack needed, and its structural lemmas
`pullbackSection_comp`, `pullbackSection_congr` and `pullbackSection_naturality` are stated in
the same slack form. So the whole computation is carried out over `W` and no cast appears.

**The two preimage reductions are `rfl`.** `AlgebraicGeometry.Scheme.Hom.id_preimage` and
`AlgebraicGeometry.Scheme.Hom.comp_preimage` are both proved by `rfl` in Mathlib, so `(𝟙 X) ⁻¹ᵁ W`
is `W` and `(σ ≫ π) ⁻¹ᵁ W` is `σ ⁻¹ᵁ (π ⁻¹ᵁ W)` definitionally; the inequalities the structural
lemmas ask for are therefore `le_rfl` and the single inequality
`DCAG.ProjectiveBundleConormal.preimage_toBase_preimage` supplies.

**Each comparison is cancelled forwards.** The structural lemmas are stated with the `hom` of the
comparison applied to the pulled-back section, whereas `hqe` composes the `inv`s. Rather than
invert them by injectivity, each is turned around by
`DCAG.AlgebraicGeometry.PullbackUnit.natIso_inv_hom_app` below, so every step is an `Eq.trans`
of `congrArg`s and no `rw` occurs on these legs — the motive abstraction of `rw` is what times
out here.

## References

* [Stacks Project, Tag 0B3V](https://stacks.math.columbia.edu/tag/0B3V)
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite
open DCAG.AlgebraicGeometry.RelativeProj
open DCAG.AlgebraicGeometry.RelativeProjDegreeOne (unitSection)
open DCAG.ProjectiveBundleSplitting
open DCAG.SymGraded

universe u

namespace DCAG.ProjectiveBundleConormal

/-- **Pulling a section back to the whole preimage of the open it lives on is the adjunction
unit.** The restriction that `AlgebraicGeometry.Scheme.Modules.pullbackSection` interposes is
along the identity of `f ⁻¹ᵁ U`. This is
`AlgebraicGeometry.Scheme.Modules.pullbackSection_top` with `⊤` replaced by an arbitrary open,
and has the same proof. -/
theorem pullbackSection_preimage_self {X Y : Scheme.{u}} (f : Y ⟶ X) (M : X.Modules)
    (U : X.Opens) (h : f ⁻¹ᵁ U ≤ f ⁻¹ᵁ U) (a : M.val.obj (op U)) :
    Scheme.Modules.pullbackSection f M U (f ⁻¹ᵁ U) h a = unitSection f M U a := by
  unfold Scheme.Modules.pullbackSection unitSection
  rw [show (homOfLE h).op = 𝟙 (op (f ⁻¹ᵁ U)) from Subsingleton.elim _ _]
  simp
  rfl

end DCAG.ProjectiveBundleConormal

end
