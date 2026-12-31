/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/ChartBasis/Basic.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.QuasicoherentClosure
public import SchemeTheory.ConstructionsOfSchemes.ProjGradedModuleQcoh.Quasicoherent
public import SchemeTheory.ConstructionsOfSchemes.ProjTwistEpi.Basic
public import SchemeTheory.ConstructionsOfSchemes.RelativeProjTwistQcoh.Basic
public import SchemeTheory.ConstructionsOfSchemes.SymGenDegreeOne.InvertibleTwists
public import SchemeTheory.ConstructionsOfSchemes.TwistMapsInvertible.Absolute
public import SchemeTheory.LimitsOfSchemes.ObjectDescent.Basic
public import SchemeTheory.MorphismsOfSchemes.BasisRoute.Basic

/-!
# Opens where a section generates, under isomorphisms

Let `ℒ` be an invertible module on a scheme `X`. For a global section `s` of a positive tensor power
of `ℒ`, let `X_s` be the open where `s` generates.

## Main results

* `DCAG.ProjectiveChartBasis.isBasisNonvanishing_of_iso`,
  `DCAG.ProjectiveChartBasis.isBasisNonvanishing_pullback_iso`: the property that the opens `X_s`
  form a basis of the topology is stable under isomorphisms of modules and of schemes.

## References

* [Stacks Project, Tag 01Q3](https://stacks.math.columbia.edu/tag/01Q3)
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

/-- Let `ℳ ≅ 𝒩` be invertible modules. If the opens `X_s` of `ℳ` form a basis of the topology, then
so do those of `𝒩`. -/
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

/-- Let `e : X ≅ Y` be an isomorphism of schemes. If the opens `Y_s` of `ℒ` form a basis of the
topology, then so do those of `e^* ℒ`. -/
theorem isBasisNonvanishing_pullback_iso {X Y : Scheme.{u}} (e : X ≅ Y) (L : Y.Modules)
    [IsInvertibleModule Y L] (h : DCAG.AmpleTheory.IsBasisNonvanishing Y L) :
    DCAG.AmpleTheory.IsBasisNonvanishing X
      ((modulePullback e.hom.toLRSHom.toShHom).obj L) :=
  DCAG.AmpleLocallyClosed.isBasisNonvanishing_pullback e.hom L
    (Scheme.homeoOfIso e).isEmbedding h
    (DCAG.NonvanishingPullback.sectionPullbackCompatible e.hom L)

end DCAG.ProjectiveChartBasis
