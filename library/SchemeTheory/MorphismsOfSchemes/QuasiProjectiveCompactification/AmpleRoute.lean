/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/QuasiProjectiveCompactification/AmpleRoute.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import SchemeTheory.MorphismsOfSchemes.PowerFamilyBridge.Ample
public import SchemeTheory.ConstructionsOfSchemes.ProjTwistMono.Assembly
public import Preliminaries.ModulesOnSites.Sheaf.GlobalPresentationOfPresentation
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.QuasicoherentClosure
public import SchemeTheory.MorphismsOfSchemes.QuasiProjectiveCompactification.HProjective
public import SchemeTheory.MorphismsOfSchemes.StalkwiseGeneration.Ample

/-!
# Quasi-projectivity of schemes with an ample module

* `DCAG.QuasiProjectiveCompactification.isHQuasiProjective_of_isAmple`: a quasi-compact morphism `X
  ⟶ S` locally of finite type is H-quasi-projective if there is an ample invertible module on `X`.

## References

* [Stacks Project, Tag 01VS](https://stacks.math.columbia.edu/tag/01VS)
* [Stacks Project, Tag 01VW](https://stacks.math.columbia.edu/tag/01VW)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry

universe u

namespace DCAG.QuasiProjectiveCompactification

/-- Let `f : X ⟶ S` be quasi-compact and locally of finite type. If there is an ample invertible
module on `X`, then `f` is H-quasi-projective. -/
theorem isHQuasiProjective_of_isAmple {X S : Scheme.{u}} (f : X ⟶ S) (L : X.Modules)
    [DCAG.Ample.IsInvertibleModule X L] (hL : DCAG.Ample.IsAmple X L)
    [LocallyOfFiniteType f] (hqc : QuasiCompact f) :
    IsHQuasiProjective f := by
  obtain ⟨d₀, -, hd⟩ :=
    DCAG.StalkwiseGeneration.exists_immersion_projectiveSpaceOver_of_isAmple f L hL
  obtain ⟨n, i, hi, hif, -⟩ := hd d₀ le_rfl
  rw [← DCAG.HProjective.over_projectiveSpaceOver] at hif
  have hic : QuasiCompact (i ≫ (projectiveSpaceOver n S ↘ S)) := by rw [hif]; exact hqc
  exact ⟨n, i, hi,
    quasiCompact_of_comp_isSeparated i (projectiveSpaceOver n S ↘ S) inferInstance hic, hif⟩

end DCAG.QuasiProjectiveCompactification

end
