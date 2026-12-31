/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/NonvanishingPullback/Basic.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import SchemeTheory.MorphismsOfSchemes.RelativeVeryAmple.Basic
public import SchemeTheory.PropertiesOfSchemes.NonvanishingAffineIntersection.Basic
public import SchemeTheory.PropertiesOfSchemes.NonvanishingPullback.Nonvanishing

/-!
# Pullback of ample modules and of nonvanishing loci

Let `i : X' ⟶ X` be a morphism of schemes and `L` an invertible module on `X`.

## Main definitions

* `DCAG.NonvanishingPullback.pullbackPowSection`: the pullback of a section of `L ^⊗ n`, as a
  section of `(i^* L) ^⊗ n`.

## Main results

* `DCAG.NonvanishingPullback.sectionPullbackCompatible`: `X'_{i^* s} = i⁻¹(X_s)`.
* `DCAG.NonvanishingPullback.isAffineOfLeAffine`: a nonvanishing locus inside an affine open is
  affine.
* `DCAG.NonvanishingPullback.isAmple_modulePullback'`: if `L` is ample and the opens `X_s` are a
  basis of the topology, then `i^* L` is ample for `i` an immersion or a homeomorphism onto its
  image, where `i` or `X'` is quasi-compact.

## References

* [Stacks Project, Tag 01VN](https://stacks.math.columbia.edu/tag/01VN)
* [Stacks Project, Tag 0B3E](https://stacks.math.columbia.edu/tag/0B3E)
* [Stacks Project, Tag 0H78](https://stacks.math.columbia.edu/tag/0H78)
* [Stacks Project, Tag 01PV](https://stacks.math.columbia.edu/tag/01PV)
* [Stacks Project, Tag 01PX](https://stacks.math.columbia.edu/tag/01PX)
* [Stacks Project, Tag 01Q3](https://stacks.math.columbia.edu/tag/01Q3)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite
open RingedSpaceModuleAdjunction
open DCAG.Ample DCAG.AmpleTheory
open scoped DCAG.ModuleStalk

universe u

namespace DCAG.NonvanishingPullback

variable {X' X : Scheme.{u}} (i : X' ⟶ X) (L : X.Modules) [IsInvertibleModule X L]

/-- The pullback of a global section of `L ^⊗ n`, as a global section of `(i^* L) ^⊗ n`. -/
def pullbackPowSection (n : ℕ) (s : Γ(tensorPowModule X L (n : ℤ), ⊤)) :
    Γ(tensorPowModule X' (DCAG.AmpleLocallyClosed.pullbackModule i L) (n : ℤ), ⊤) :=
  ConcreteCategory.hom (Scheme.Modules.Hom.app
      (DCAG.RelativeVeryAmple.pullbackTensorPowModuleIso i L n).hom ⊤)
    (pullbackGlobalSection i (tensorPowModule X L (n : ℤ)) s)

/-- The nonvanishing locus of the pullback of a section of a power of `L` is the inverse image of
its nonvanishing locus. -/
@[ega "II 4.6.13.1" "more general"]
theorem sectionPullbackCompatible :
    DCAG.AmpleLocallyClosed.SectionPullbackCompatible i L (pullbackPowSection i L) := by
  intro n s
  refine Eq.trans ?_ (congrArg (fun T : Set X ↦ i.base ⁻¹' T)
    (coe_powNonvanishingOpen X L n s).symm)
  refine Eq.trans (coe_powNonvanishingOpen X' _ n (pullbackPowSection i L n s)) ?_
  refine Eq.trans (DCAG.Ample.nonvanishingLocus_congr
    (DCAG.RelativeVeryAmple.pullbackTensorPowModuleIso i L n)
    (pullbackGlobalSection i (tensorPowModule X L (n : ℤ)) s)) ?_
  exact (preimage_nonvanishingLocus i (tensorPowModule X L (n : ℤ)) s).symm

/-- Let `L` be ample, let the opens `X_s` be a basis of the topology of `X`, and let the opens
`X'_t` that lie in an affine open be affine. Then `i^* L` is ample for `i` an immersion or a
homeomorphism onto its image, where `i` or `X'` is quasi-compact. -/
theorem isAmple_modulePullback (hL : IsAmple X L)
    (hi : (QuasiCompact i ∧ IsImmersion i) ∨ (CompactSpace X' ∧ IsImmersion i) ∨
      (QuasiCompact i ∧ Topology.IsEmbedding i) ∨
      (CompactSpace X' ∧ Topology.IsEmbedding i))
    (hbasis : IsBasisNonvanishing X L)
    (haff : IsAffineOfLeAffine X' (DCAG.AmpleLocallyClosed.pullbackModule i L)) :
    IsAmple X' (DCAG.AmpleLocallyClosed.pullbackModule i L) :=
  DCAG.AmpleLocallyClosed.isAmple_modulePullback i L hL hi hbasis
    (sectionPullbackCompatible i L) haff

/-- The nonvanishing locus of a section of a positive power of an invertible module is affine if it
lies in an affine open. -/
theorem isAffineOfLeAffine (Z : Scheme.{u}) (N : Z.Modules) [IsInvertibleModule Z N] :
    IsAffineOfLeAffine Z N := by
  intro n _ s U hU hle
  have h := DCAG.NonvanishingAffineIntersection.isAffineOpen_inf_nonvanishingOpen
    (tensorPowModule Z N (n : ℤ)) s hU
  have he : U ⊓ DCAG.NonvanishingOpen.nonvanishingOpen Z (tensorPowModule Z N (n : ℤ)) s =
      powNonvanishingOpen Z N n s := inf_eq_right.mpr hle
  exact he ▸ h

/-- Let `L` be ample and let the opens `X_s` be a basis of the topology of `X`. Then `i^* L` is
ample for `i` an immersion or a homeomorphism onto its image, where `i` or `X'` is quasi-compact. -/
theorem isAmple_modulePullback' (hL : IsAmple X L)
    (hi : (QuasiCompact i ∧ IsImmersion i) ∨ (CompactSpace X' ∧ IsImmersion i) ∨
      (QuasiCompact i ∧ Topology.IsEmbedding i) ∨
      (CompactSpace X' ∧ Topology.IsEmbedding i))
    (hbasis : IsBasisNonvanishing X L) :
    IsAmple X' (DCAG.AmpleLocallyClosed.pullbackModule i L) :=
  isAmple_modulePullback i L hL hi hbasis
    (isAffineOfLeAffine X' (DCAG.AmpleLocallyClosed.pullbackModule i L))



end DCAG.NonvanishingPullback
