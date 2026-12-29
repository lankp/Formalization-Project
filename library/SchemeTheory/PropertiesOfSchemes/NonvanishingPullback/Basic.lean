/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/NonvanishingPullback/Basic.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import SchemeTheory.PropertiesOfSchemes.NonvanishingPullback.Nonvanishing
public import SchemeTheory.MorphismsOfSchemes.RelativeVeryAmple.Basic
public import SchemeTheory.PropertiesOfSchemes.NonvanishingAffineIntersection.Basic
import Preliminaries.Tags.EgaSgaAttribute

/-!
# Stacks Tag 01VN: two of the three premises its proof was left standing on, discharged

`library/SchemeTheory/MorphismsOfSchemes/RelativeVeryAmple/Basic.lean` proves the content of Stacks
Tag
01VN — relative ampleness is inherited by an immersion over the base — modulo one hypothesis,
`DCAG.RelativeVeryAmple.AmplePullbackGap`, which is Stacks Tag 0B3E; and
`DCAG.RelativeVeryAmple.amplePullbackGap_of_premises` reduces that hypothesis to exactly three
premises of `DCAG.AmpleLocallyClosed.isAmple_modulePullback`.

**This file discharges two of the three, leaving one.**

* `hsect`, **Stacks Tag 0H78**: the compatibility of nonvanishing loci with pullback, which the
  sibling result `DCAG.NonvanishingPullback.preimage_nonvanishingLocus` (`Nonvanishing.lean` of
  this directory) now proves for an
  arbitrary module and an arbitrary morphism of schemes. Specialising it to the tensor powers of
  an invertible module and reading it through
  `DCAG.RelativeVeryAmple.pullbackTensorPowModuleIso` produces the section maps
  `DCAG.AmpleLocallyClosed.SectionPullbackCompatible` asks for, so they are no longer a
  parameter.
* `haff`, the **Stacks Tag 01PV** consequence Stacks Tag 01PX consumes: this needed no new
  mathematics at all. Tag 01PV is proved and tagged, as
  `DCAG.NonvanishingAffineIntersection.isAffineOpen_inf_nonvanishingOpen`, and
  `DCAG.NonvanishingPullback.isAffineOfLeAffine` is the three-line derivation of the consequence
  from it.

## Main definitions

* `DCAG.NonvanishingPullback.pullbackPowSection`: the pullback of a global section of `L ^⊗ n`,
  read as a global section of `(i^* L) ^⊗ n`. This is the `φ` that
  `DCAG.AmpleLocallyClosed.isAmple_modulePullback` takes as a parameter, now constructed.

## Main results

* `DCAG.NonvanishingPullback.sectionPullbackCompatible`: **Stacks Tag 0H78 in the form Stacks Tag
  0B3E consumes it.** `X'_{i^* s} = i^{-1}(X_s)` for every positive tensor power.
* `DCAG.NonvanishingPullback.isAffineOfLeAffine`: **the Stacks Tag 01PV consequence**, from the
  statement of Tag 01PV.
* `DCAG.NonvanishingPullback.isAmple_modulePullback` and `isAmple_modulePullback'`: **Stacks Tag
  0B3E** on two premises and then on one.
* `DCAG.NonvanishingPullback.amplePullbackGap_of_isBasisNonvanishing`:
  `DCAG.RelativeVeryAmple.AmplePullbackGap` on that one premise.

## What is still missing, named

One premise remains, and it is not discharged here: `hbasis`, **Stacks Tag 01Q3, (1) ⟹ (3)**, i.e.
`DCAG.AmpleTheory.IsBasisNonvanishing X L` for every ample invertible `L`. It is not a gap in
the repository any more — `DCAG.SectionExtension.isBasisNonvanishing_of_isAmple`
(`../SectionExtension/AmpleConsumers.lean`) proves it from ampleness alone, by way of the
surjectivity half of Stacks Tag 01PW — but no declaration below applies it, so the theorems here
still carry it as a hypothesis. `library/SchemeTheory/PropertiesOfSchemes/AmpleTheory/Basic.lean`
has only
the weaker forms: the structure sheaf
(`DCAG.AmpleTheory.isBasisNonvanishing_unitModule`) and a module with a nowhere-vanishing
global basis in every tensor degree. The route the source takes is a different one — the open
immersion into `Proj Γ_*(X, L)`, which needs Stacks Tags 01Q1 and 01Q2 and a graded ring
structure on the section ring — and it remains unavailable: of those three only Tag 01Q2 has an
attachment (`DCAG.AlgebraicGeometry.ProjAmpleTwist.exists_isAmple_pullback_twistingSheaf`), and
it runs the other way — from an open immersion into `Proj` to ampleness of a twist — so it gives
the source's argument nothing; Tag 01Q1 and the graded structure are absent.

And Stacks Tag 01VN itself does not close here, nor would it close if `hbasis` were discharged:
its statement quantifies over the projective bundle of a module — Stacks Tag 01OB — which has no
library form; see
"What is not done" in `library/SchemeTheory/MorphismsOfSchemes/RelativeVeryAmple/Basic.lean`.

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

/-- **The pullback of a global section of a tensor power**, read as a global section of the tensor
power of the pullback: the section is pulled back by
`DCAG.NonvanishingPullback.pullbackGlobalSection` and then transported along
`DCAG.RelativeVeryAmple.pullbackTensorPowModuleIso`, `i^* (L ^⊗ n) ≅ (i^* L) ^⊗ n`. -/
def pullbackPowSection (n : ℕ) (s : Γ(tensorPowModule X L (n : ℤ), ⊤)) :
    Γ(tensorPowModule X' (DCAG.AmpleLocallyClosed.pullbackModule i L) (n : ℤ), ⊤) :=
  ConcreteCategory.hom (Scheme.Modules.Hom.app
      (DCAG.RelativeVeryAmple.pullbackTensorPowModuleIso i L n).hom ⊤)
    (pullbackGlobalSection i (tensorPowModule X L (n : ℤ)) s)

/-- **Stacks Tag 0H78 in the form Stacks Tag 0B3E consumes it.** The nonvanishing locus of the
pulled-back section of a tensor power is the inverse image of the nonvanishing locus upstairs.

`DCAG.AmpleLocallyClosed.SectionPullbackCompatible` was a premise precisely because no such
family of maps was available; `DCAG.NonvanishingPullback.pullbackPowSection` is one. -/
@[ega "II 4.6.13.1" "more general"]
theorem sectionPullbackCompatible :
    DCAG.AmpleLocallyClosed.SectionPullbackCompatible i L (pullbackPowSection i L) := by
  intro n s
  refine Eq.trans ?_ (congrArg (fun T : Set X => i.base ⁻¹' T)
    (coe_powNonvanishingOpen X L n s).symm)
  refine Eq.trans (coe_powNonvanishingOpen X' _ n (pullbackPowSection i L n s)) ?_
  refine Eq.trans (DCAG.Ample.nonvanishingLocus_congr
    (DCAG.RelativeVeryAmple.pullbackTensorPowModuleIso i L n)
    (pullbackGlobalSection i (tensorPowModule X L (n : ℤ)) s)) ?_
  exact (preimage_nonvanishingLocus i (tensorPowModule X L (n : ℤ)) s).symm

/-- **Stacks Tag 0B3E on two premises.** Ampleness pulls back along an immersion, or along any
morphism inducing a homeomorphism onto its image, with the source or the morphism quasi-compact —
given clause (1) ⟹ (3) of Stacks Tag 01Q3 and the Stacks Tag 01PV consequence Stacks Tag 01PX
consumes. The third premise of `DCAG.AmpleLocallyClosed.isAmple_modulePullback`, Stacks Tag 0H78,
is `DCAG.NonvanishingPullback.sectionPullbackCompatible`. -/
theorem isAmple_modulePullback (hL : IsAmple X L)
    (hi : (QuasiCompact i ∧ IsImmersion i) ∨ (CompactSpace X' ∧ IsImmersion i) ∨
      (QuasiCompact i ∧ Topology.IsEmbedding i) ∨
      (CompactSpace X' ∧ Topology.IsEmbedding i))
    (hbasis : IsBasisNonvanishing X L)
    (haff : IsAffineOfLeAffine X' (DCAG.AmpleLocallyClosed.pullbackModule i L)) :
    IsAmple X' (DCAG.AmpleLocallyClosed.pullbackModule i L) :=
  DCAG.AmpleLocallyClosed.isAmple_modulePullback i L hL hi hbasis
    (sectionPullbackCompatible i L) haff

/-- **The Stacks Tag 01PV consequence that Stacks Tag 01PX consumes, discharged.** A nonvanishing
locus of a global section of a positive tensor power that is contained in an affine open is itself
affine.

`DCAG.AmpleTheory.IsAffineOfLeAffine` was isolated as a hypothesis in
`library/SchemeTheory/PropertiesOfSchemes/AmpleTheory/Basic.lean` on the ground that Tag 01PV was
"not
available", and `library/SchemeTheory/PropertiesOfSchemes/AmpleLocallyClosed/Basic.lean` once called
Tag
01PV "the keystone the ample theory in this repository is missing". **Both claims have been
withdrawn in those files:** Tag 01PV is proved and tagged, as
`DCAG.NonvanishingAffineIntersection.isAffineOpen_inf_nonvanishingOpen`, and it gives the full
statement `X_s ⊓ U` affine for every affine `U`. The containment hypothesis then turns `X_s ⊓ U`
into `X_s`. -/
theorem isAffineOfLeAffine (Z : Scheme.{u}) (N : Z.Modules) [IsInvertibleModule Z N] :
    IsAffineOfLeAffine Z N := by
  intro n _ s U hU hle
  have h := DCAG.NonvanishingAffineIntersection.isAffineOpen_inf_nonvanishingOpen
    (tensorPowModule Z N (n : ℤ)) s hU
  have he : U ⊓ DCAG.NonvanishingOpen.nonvanishingOpen Z (tensorPowModule Z N (n : ℤ)) s =
      powNonvanishingOpen Z N n s := inf_eq_right.mpr hle
  exact he ▸ h

/-- **Stacks Tag 0B3E on one premise.** Two of the three premises of
`DCAG.AmpleLocallyClosed.isAmple_modulePullback` are now theorems — Stacks Tag 0H78 is
`DCAG.NonvanishingPullback.sectionPullbackCompatible` and the Stacks Tag 01PV consequence is
`DCAG.NonvanishingPullback.isAffineOfLeAffine` — so only clause (1) ⟹ (3) of Stacks Tag 01Q3 is
left. -/
theorem isAmple_modulePullback' (hL : IsAmple X L)
    (hi : (QuasiCompact i ∧ IsImmersion i) ∨ (CompactSpace X' ∧ IsImmersion i) ∨
      (QuasiCompact i ∧ Topology.IsEmbedding i) ∨
      (CompactSpace X' ∧ Topology.IsEmbedding i))
    (hbasis : IsBasisNonvanishing X L) :
    IsAmple X' (DCAG.AmpleLocallyClosed.pullbackModule i L) :=
  isAmple_modulePullback i L hL hi hbasis
    (isAffineOfLeAffine X' (DCAG.AmpleLocallyClosed.pullbackModule i L))

/-- **`DCAG.RelativeVeryAmple.AmplePullbackGap` on one premise instead of three.** Of the three
premises `DCAG.RelativeVeryAmple.amplePullbackGap_of_premises` names, `hsect` (Stacks Tag 0H78)
and `haff` (the Stacks Tag 01PV consequence) are discharged; only `hbasis`, clause (1) ⟹ (3) of
Stacks Tag 01Q3, remains. -/
theorem amplePullbackGap_of_isBasisNonvanishing
    (hbasis : ∀ (B : Scheme.{u}) (N : B.Modules) [IsInvertibleModule B N],
      IsAmple B N → IsBasisNonvanishing B N) :
    DCAG.RelativeVeryAmple.AmplePullbackGap.{u} := by
  intro A B j N _ hj hA hN
  exact isAmple_modulePullback' j N hN (Or.inr (Or.inl ⟨hA, hj⟩)) (hbasis B N hN)

end DCAG.NonvanishingPullback

end
