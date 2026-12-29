/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/ChartBasis/Basic.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import SchemeTheory.MorphismsOfSchemes.BasisRoute.Basic
public import SchemeTheory.ConstructionsOfSchemes.SymGenDegreeOne.Consumers
public import SchemeTheory.ConstructionsOfSchemes.TwistMapsInvertible.Absolute
public import SchemeTheory.ConstructionsOfSchemes.RelativeProjTwistQcoh.Basic
public import SchemeTheory.ConstructionsOfSchemes.ProjGradedModuleQcoh.Quasicoherent

/-!
# Stacks Tag 01VN, reduced to one statement about an absolute `Proj`

`library/SchemeTheory/MorphismsOfSchemes/BasisRoute/Basic.lean` proves the content of Stacks Tag
01VN on a hypothesis — `DCAG.RelativeAmpleBasisRoute.HasRelativeBasisImmersion` — that asks for
an ambient scheme `P` over `S`, an invertible `𝒪_P`-module `M` whose nonvanishing opens form a
basis for the topology of `p⁻¹(V)` for every affine open `V` of `S`, and an immersion `i : X ⟶ P`
over `S` with `L ≅ i^* M`. Its own documentation records the remaining input as *a value of*
`DCAG.AlgebraicGeometry.RelativeProjTwists.TwistData`, which the glueing assertion of Stacks
Tag 01NR would produce and which nothing in the library constructs, for any graded algebra.

**The construction is not needed.** Stacks Tag 01VM
asks for an immersion into `𝐏(E)` whose `𝒪(1)` is *the* twist of the projective bundle, and
the statement of Tag 01OB gives that twist as the degree-`n` piece of
the relative `Proj` twists of the statement of Tag 01NR — which are a `sorry` **definition**
there, so that twist is unconstructed data and a hypothesis stated with it would make the
statement depend on that unproved definition. A statement quantified over an *arbitrary* twist datum
is therefore the
faithful reading, and it is the one the Tag 01NR and Tag 01O4 material in this repository is
already written at; it is also *weaker* as a hypothesis, so the theorem proved here is stronger
than the one stated with that twist. Nothing has to be built.

What was genuinely missing is the passage from the affine chart of the relative `Proj` to the
preimage of its affine open. The twist datum identifies the restriction of its degree-`n` piece
along the chart with the absolute twist `𝒪(n)` on `Proj(A(V))` (`ChartData.chartIso`), but that
restriction is `AlgebraicGeometry.Scheme.Modules.restrict`, a *pushforward* along the inverse of
`Scheme.Hom.appIso`, while the ampleness development speaks of
`RingedSpaceModuleAdjunction.modulePullback`; and clause (3) of Stacks Tag 01Q3 had no transport
along an isomorphism of modules or of schemes. So the sentence "given `D : TwistData A` plus the
local basis clause on each affine open of `S`, Stacks Tag 01VN follows with no further input" is
optimistic by three bridges, all three of which are below.

## Main definitions

* `DCAG.ProjectiveChartBasis.ProjOneBasisClause`: **the one absolute input that remains.**

## Main results

* `DCAG.ProjectiveChartBasis.isBasisNonvanishing_of_iso` and `isBasisNonvanishing_pullback_iso`:
  clause (3) of Stacks Tag 01Q3 transports along an isomorphism of invertible modules, and along
  an isomorphism of schemes.

## What is not done

**`ProjOneBasisClause` is not proved, and no `stacks` attribute is attached.** It says that for a
graded ring `𝒜` generated in degree one over `𝒜 0`, the opens `(Proj 𝒜)_s`, for `s` a global
section of a positive tensor power of `𝒪(1)`, form a basis for the topology. Two halves, both
with their inputs identified and neither assembled here:

1. the opens `D₊(a)`, for `a` homogeneous of positive degree, form a basis — Mathlib's
  `ProjectiveSpectrum.isTopologicalBasis_basic_opens` together with
  `ProjectiveSpectrum.basicOpen_eq_union_of_projection` and, to force positive degree,
  `DCAG.AlgebraicGeometry.ProjDegreeOneTriv.exists_mem_basicOpen_degreeOne`;
2. `(Proj 𝒜)_{degreeSection 𝒜 d a} = D₊(a)` for `a : 𝒜 d`, together with
  `tensorPowModule (Proj 𝒜) (𝒪(1)) d ≅ 𝒪(d)`. The second of these is the hypothesis `htw` of
  `DCAG.AlgebraicGeometry.ProjTwistQuotient.exists_epi_coproduct_twistingSheaf_of_isCoherent`,
  so it is needed by two statements at once; its ingredients are
  `DCAG.AlgebraicGeometry.ProjRepresentsF1.isIso_twistMultiplicationMap_of_adjoin` and the
  addition law `DCAG.Ample.tensorPowModuleAddIso`, and what is missing is the induction over
  degrees. For the first, the degree-one case of the nonvanishing identification is available:
  `DCAG.AlgebraicGeometry.ProjDegreeOneTriv.bijective_smul_degreeOneSection` exhibits
  `degreeSection 𝒮 1 f` as a free generator of `𝒪(1)` on every open of `D₊(f)`.

Tag 01VN's covering set is its own theorem, and the theorem below carries `ProjOneBasisClause` as
a hypothesis the statement of Tag 01VN does not have, so the tag is not attached. Tags 01VM and 01OB
are not asserted either: `HasRelativeVeryAmpleTwist` is a hypothesis
here, not a definition offered as Tag 01VM's, and nothing about the projective bundle's
functoriality in `E` is proved.

## References

* [Stacks Project, Tag 01VN](https://stacks.math.columbia.edu/tag/01VN)
* [Stacks Project, Tag 01VM](https://stacks.math.columbia.edu/tag/01VM)
* [Stacks Project, Tag 01VJ](https://stacks.math.columbia.edu/tag/01VJ)
* [Stacks Project, Tag 01NR](https://stacks.math.columbia.edu/tag/01NR)
* [Stacks Project, Tag 01Q3](https://stacks.math.columbia.edu/tag/01Q3)
* [Stacks Project, Tag 01OB](https://stacks.math.columbia.edu/tag/01OB)
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite
open RingedSpaceModuleAdjunction
open DCAG.Ample
open AlgebraicGeometry.ProjectiveSpectrum.Proj
open DCAG.AlgebraicGeometry.RelativeProjBridge
open DCAG.AlgebraicGeometry.RelativeProj
open DCAG.AlgebraicGeometry.RelativeProjTwists
open DCAG.AlgebraicGeometry

universe u w

namespace DCAG.ProjectiveChartBasis

/-! ### Clause (3) of Stacks Tag 01Q3 is invariant under isomorphism of modules -/

/-- **Clause (3) of Stacks Tag 01Q3 transports along an isomorphism of invertible
`𝒪_X`-modules.** -/
theorem isBasisNonvanishing_of_iso {X : Scheme.{u}} {M N : X.Modules}
    [IsInvertibleModule X M] [IsInvertibleModule X N] (e : M ≅ N)
    (h : DCAG.AmpleTheory.IsBasisNonvanishing X M) :
    DCAG.AmpleTheory.IsBasisNonvanishing X N := by
  intro x U hx
  obtain ⟨n, hn, s, hxs, hsU⟩ := h x U hx
  set g := DCAG.RelativeVeryAmple.tensorPowModuleIsoOfIso X M N e n with hg
  have hEq : DCAG.AmpleTheory.powNonvanishingOpen X N n ((g.hom.app ⊤) s) =
      DCAG.AmpleTheory.powNonvanishingOpen X M n s := by
    apply TopologicalSpace.Opens.ext
    rw [DCAG.AmpleTheory.coe_powNonvanishingOpen, DCAG.AmpleTheory.coe_powNonvanishingOpen,
      nonvanishingLocus_congr g s]
  exact ⟨n, hn, (g.hom.app ⊤) s, hEq ▸ hxs, hEq ▸ hsU⟩

/-- **Clause (3) transports along an isomorphism of schemes.** -/
theorem isBasisNonvanishing_pullback_iso {X Y : Scheme.{u}} (e : X ≅ Y) (L : Y.Modules)
    [IsInvertibleModule Y L] (h : DCAG.AmpleTheory.IsBasisNonvanishing Y L) :
    DCAG.AmpleTheory.IsBasisNonvanishing X
      ((modulePullback e.hom.toLRSHom.toShHom).obj L) :=
  DCAG.AmpleLocallyClosed.isBasisNonvanishing_pullback e.hom L
    (Scheme.homeoOfIso e).isEmbedding h
    (DCAG.NonvanishingPullback.sectionPullbackCompatible e.hom L)

/-! ### The chart of a relative `Proj` carries clause (3) to the preimage of an affine open -/

variable {S : Scheme.{u}} {A : SheafGradedAlgebra S}

/-! ### Stacks Tag 01VN -/

/-- **The one absolute input left**: clause (3) of Stacks Tag 01Q3 for `𝒪(1)` on the `Proj` of a
graded ring generated in degree one over its degree-zero part. -/
def ProjOneBasisClause : Prop :=
  ∀ {R : Type u} {σ : Type w} [CommRing R] [SetLike σ R] [AddSubgroupClass σ R]
    (𝒜 : ℕ → σ) [GradedRing 𝒜] (hgen : Algebra.adjoin (𝒜 0) ((𝒜 1 : Set R)) = ⊤),
    letI := TwistMapsInvertible.isInvertibleModule_twistingSheaf_of_adjoin 𝒜 hgen 1
    DCAG.AmpleTheory.IsBasisNonvanishing (AlgebraicGeometry.Proj 𝒜) (twistingSheaf 𝒜 1)

/-! ### Faithfulness against the statement of Tag 01VN, and the hypothesis that survives

The statement of Tag 01VN takes a morphism of schemes `f : X ⟶ S`, a module `L : X.Modules`,
quasi-compactness `hf : QuasiCompact f` and relative very ampleness `hL` of `L` over `S` in the
sense of Tag 01VM, whose first component is invertibility of `L` in the sense of Tag 01CS, and
concludes that `L` is relatively ample in the sense of Tag 01VH. The example below is the theorem
above written in that statement's binder order. Every binder
of that statement is present and in position: `f`, `L`, invertibility of `L` (which the statement
extracts
from the first component of its hypothesis and this file carries as an instance argument, the
same trade `DCAG.RelativeAmple.IsRelativelyAmple` makes), `hf`, and the relative-very-ampleness
hypothesis. The conclusion is `DCAG.RelativeAmple.IsRelativelyAmple`, which carries the
Tag 01VH attribute and is the tagged definition verbatim with `DCAG.Ample.IsAmple` in place of
the ampleness predicate of the statement of Tag 01PS.

**`hclause` is a hypothesis the statement of Tag 01VN does not have**, so the tag is not
attached. It is the only one: the example takes nothing else beyond that statement's binders. -/
end DCAG.ProjectiveChartBasis

end
