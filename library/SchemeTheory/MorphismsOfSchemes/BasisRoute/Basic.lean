/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/BasisRoute/Basic.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import SchemeTheory.PropertiesOfSchemes.AmpleEventualGeneration.Basic
public import SchemeTheory.Descent.SectionUniverseLiftColimits
public import Preliminaries.CohomologyOnSites.DerivedTensor.BifunctorReductionMachinery.RightFactorTriangulated
public import Preliminaries.CohomologyOnSites.DerivedTensor.BifunctorReductionMachinery.LeftFactorTriangulated
public import Preliminaries.Categories.Functor.Bifunctor
public import SchemeTheory.PropertiesOfSchemes.NonvanishingPullback.Basic
public import SchemeTheory.PropertiesOfSchemes.SectionExtension.AmpleConsumers
import Preliminaries.Tags.EgaSgaAttribute

/-!
# Relatively ample modules from an immersion

Let `ℒ` be an invertible module on a scheme `X`. For a global section `s` of a positive tensor power
of `ℒ`, let `X_s` be the open where `s` generates.

## Main results

* `DCAG.RelativeAmpleBasisRoute.isAmple_pullbackModule_of_isBasisNonvanishing`: if the `X_s` form a
  basis of the topology of `X`, then `ℒ` is ample on every quasi-compact scheme embedded in `X`.
* `DCAG.RelativeAmpleBasisRoute.isRelativelyAmple_of_isImmersion`: the relative form, for an
  immersion over `S`.

## References

* [Stacks Project, Tag 01Q3](https://stacks.math.columbia.edu/tag/01Q3)
* [Stacks Project, Tag 01VN](https://stacks.math.columbia.edu/tag/01VN)
* [Stacks Project, Tag 0B3E](https://stacks.math.columbia.edu/tag/0B3E)
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry TopologicalSpace
open RingedSpaceModuleAdjunction
open DCAG.Ample

universe u

namespace DCAG.RelativeAmpleBasisRoute

/-- Let `j : X' ⟶ X` be a topological embedding with `X'` quasi-compact, and `ℒ` an invertible
`𝒪_X`-module whose opens `X_s` form a basis of the topology of `X`. Then `j^* ℒ` is ample. -/
@[ega "II 4.5.2" "partial", ega "II 4.6.13" "special case"]
theorem isAmple_pullbackModule_of_isBasisNonvanishing {X' X : Scheme.{u}} (j : X' ⟶ X)
    (L : X.Modules) [IsInvertibleModule X L] (hemb : Topology.IsEmbedding j)
    (hc : CompactSpace X') (hbasis : DCAG.AmpleTheory.IsBasisNonvanishing X L) :
    IsAmple X' (DCAG.AmpleLocallyClosed.pullbackModule j L) :=
  DCAG.AmpleTheory.isAmple_of_isBasisAffineNonvanishing X' _ hc
    (DCAG.NonvanishingAffineIntersection.isBasisAffineNonvanishing_of_isBasisNonvanishing X' _
      (DCAG.AmpleLocallyClosed.isBasisNonvanishing_pullback j L hemb hbasis
        (DCAG.NonvanishingPullback.sectionPullbackCompatible j L)))

/-- Let `i : X ⟶ P` be an immersion, `W` an open of `P` with `i⁻¹W` quasi-compact, and `ℳ` an
invertible `𝒪_P`-module whose opens `W_s` form a basis of the topology of `W`. If `ℒ ≅ i^* ℳ`, then
`ℒ` is ample on `i⁻¹W`. -/
theorem isAmple_restrict_of_immersion_of_isBasisNonvanishing {X P : Scheme.{u}}
    (i : X ⟶ P) [IsImmersion i] (W : P.Opens) (M : P.Modules) [IsInvertibleModule P M]
    (L : X.Modules) [IsInvertibleModule X L]
    (e : L ≅ (modulePullback i.toLRSHom.toShHom).obj M)
    (hW : DCAG.AmpleTheory.IsBasisNonvanishing W.toScheme
      ((modulePullback W.ι.toLRSHom.toShHom).obj M))
    (hc : CompactSpace (i ⁻¹ᵁ W).toScheme) :
    IsAmple (i ⁻¹ᵁ W).toScheme
      ((modulePullback (i ⁻¹ᵁ W).ι.toLRSHom.toShHom).obj L) := by
  refine (DCAG.RelativeVeryAmple.isAmple_congr _ _
    (hN' := DCAG.InvertiblePullback.isInvertibleModule_pullback (i ∣_ W) _)
    ((modulePullback (i ⁻¹ᵁ W).ι.toLRSHom.toShHom).mapIso e ≪≫
      DCAG.RelativeVeryAmple.restrictPullbackIso i W M)).mpr ?_
  exact isAmple_pullbackModule_of_isBasisNonvanishing (i ∣_ W) _
    (IsPreimmersion.isEmbedding (i ∣_ W)) hc hW

/-- Let `f : X ⟶ S` be quasi-compact, `i : X ⟶ P` an immersion over `S`, and `ℳ` an invertible
`𝒪_P`-module whose opens `P_s` form a basis of the topology over every affine open of `S`. If
`ℒ ≅ i^* ℳ`, then `ℒ` is ample relative to `f`. -/
theorem isRelativelyAmple_of_isImmersion {X P S : Scheme.{u}} (f : X ⟶ S) (L : X.Modules)
    [IsInvertibleModule X L] (hf : QuasiCompact f) (p : P ⟶ S) (M : P.Modules)
    [IsInvertibleModule P M] (i : X ⟶ P) [IsImmersion i] (hover : i ≫ p = f)
    (hbasis : ∀ V : S.Opens, IsAffineOpen V →
      DCAG.AmpleTheory.IsBasisNonvanishing (p ⁻¹ᵁ V).toScheme
        ((modulePullback (p ⁻¹ᵁ V).ι.toLRSHom.toShHom).obj M))
    (e : L ≅ (modulePullback i.toLRSHom.toShHom).obj M) :
    DCAG.RelativeAmple.IsRelativelyAmple f L := by
  subst hover
  refine ⟨hf, fun V hV ↦ ?_⟩
  exact isAmple_restrict_of_immersion_of_isBasisNonvanishing i (p ⁻¹ᵁ V) M L e (hbasis V hV)
    (isCompact_iff_compactSpace.mp (quasiCompact_iff_forall_isAffineOpen.mp hf V hV))

end DCAG.RelativeAmpleBasisRoute
