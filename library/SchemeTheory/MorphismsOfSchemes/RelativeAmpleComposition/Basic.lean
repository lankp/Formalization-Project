/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/RelativeAmpleComposition/Basic.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import SchemeTheory.MorphismsOfSchemes.AmplePullback.Restriction
public import SchemeTheory.MorphismsOfSchemes.RelativeAmpleAffineBase.Basic
public import SchemeTheory.PropertiesOfSchemes.AmplePullback.TensorLargePowersReduction
public import SchemeTheory.PropertiesOfSchemes.SectionExtension.AmpleConsumers

/-!
# Ample modules on smaller opens

## Main results

* `DCAG.RelativeAmpleComposition.isAmple_restrict_of_le`: an invertible module that is ample on an
  open `Z` is ample on every quasi-compact open `W ≤ Z`.
* `DCAG.RelativeAmpleComposition.isAmple_preimage_of_le_preimage`: for morphisms `f : X ⟶ Y` and `g
  : Y ⟶ S`, a module on `X` that is ample over an open `U` of `S` is ample over every quasi-compact
  open `V ≤ g⁻¹U` of `Y`.

## References

* [Stacks Project, Tag 0B3E](https://stacks.math.columbia.edu/tag/0B3E)
* [Stacks Project, Tag 0C4L](https://stacks.math.columbia.edu/tag/0C4L)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory TopologicalSpace
open RingedSpaceModuleAdjunction
open DCAG.Ample

universe u

namespace DCAG.RelativeAmpleComposition

section Restrict

variable {X : Scheme.{u}}

/-- For opens `W ≤ Z` the restriction of `ℒ` to `W` is the restriction to `W` of its restriction to
`Z`. -/
def restrictLeIso {W Z : X.Opens} (e : W ≤ Z) (L : X.Modules) :
    DCAG.AmpleLocallyClosed.pullbackModule W.ι L ≅
      DCAG.AmpleLocallyClosed.pullbackModule (X.homOfLE e)
        (DCAG.AmpleLocallyClosed.pullbackModule Z.ι L) :=
  eqToIso (congrArg (fun m : W.toScheme ⟶ X ↦
      DCAG.AmpleLocallyClosed.pullbackModule m L) (X.homOfLE_ι e).symm) ≪≫
    (DCAG.PullbackPseudofunctor.modulePullbackCompIso Z.ι.toLRSHom.toShHom
      (X.homOfLE e).toLRSHom.toShHom).app L

/-- An invertible module that is ample on an open `Z` is ample on every quasi-compact open `W ≤ Z`.
-/
theorem isAmple_restrict_of_le {W Z : X.Opens} (e : W ≤ Z) (L : X.Modules)
    [IsInvertibleModule X L] (hZ : IsAmple Z.toScheme (DCAG.AmpleLocallyClosed.pullbackModule
      Z.ι L)) (hW : CompactSpace W.toScheme) :
    IsAmple W.toScheme (DCAG.AmpleLocallyClosed.pullbackModule W.ι L) :=
  (DCAG.RelativeVeryAmple.isAmple_congr _ _ (restrictLeIso e L)).mpr
    (DCAG.SectionExtension.isAmple_pullbackModule (X.homOfLE e) _ hZ
      (Or.inr (Or.inl ⟨hW, inferInstance⟩)))

end Restrict

/-- The preimage of a quasi-compact open under a quasi-compact morphism is a quasi-compact scheme.
-/
theorem compactSpace_preimage_of_isCompact {X S : Scheme.{u}} (f : X ⟶ S) [QuasiCompact f]
    (V : S.Opens) (hV : IsCompact (V : Set S)) : CompactSpace (f ⁻¹ᵁ V).toScheme := by
  have h := f.isCompact_preimage hV
  rwa [isCompact_iff_compactSpace] at h

section Permanence

variable {X Y S : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ S) (L : X.Modules) [IsInvertibleModule X L]

/-- Let `f : X ⟶ Y` be quasi-compact, `g : Y ⟶ S` a morphism, `U` an open of `S` and `V ≤ g⁻¹U` a
quasi-compact open of `Y`. If `ℒ` is ample on the preimage of `U` in `X`, then it is ample on
`f⁻¹V`. -/
theorem isAmple_preimage_of_le_preimage [QuasiCompact f] {V : Y.Opens} {U : S.Opens}
    (hVU : V ≤ g ⁻¹ᵁ U) (hV : IsCompact (V : Set Y))
    (hU : IsAmple ((f ≫ g) ⁻¹ᵁ U).toScheme
      (DCAG.AmpleLocallyClosed.pullbackModule ((f ≫ g) ⁻¹ᵁ U).ι L)) :
    IsAmple (f ⁻¹ᵁ V).toScheme (DCAG.AmpleLocallyClosed.pullbackModule (f ⁻¹ᵁ V).ι L) :=
  isAmple_restrict_of_le (Z := (f ≫ g) ⁻¹ᵁ U)
    (fun _ hx ↦ hVU hx) L hU (compactSpace_preimage_of_isCompact f V hV)

end Permanence

end DCAG.RelativeAmpleComposition
