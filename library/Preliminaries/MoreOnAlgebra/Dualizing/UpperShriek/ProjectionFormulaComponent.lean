/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/Dualizing/UpperShriek/ProjectionFormulaComponent.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.MoreOnAlgebra.Dualizing.UpperShriek.ProjectionFormula
import Preliminaries.MoreOnAlgebra.TensorBifunctorIso

/-!
# The component formula for the projection formula

`Dualizing.ProjectionFormula.derivedProjNatIso` is descended from a family of comparisons
indexed by the K-flat complexes of `A`-modules, through
`ModuleSystemRlimTensor.natIsoOfResolutions`, whose components are conjugated from the component
at a chosen resolution. This file evaluates the projection formula at the class of a K-flat
complex, and from there at the chain level, through the five pasted comparisons of
`Dualizing.ProjectionFormula.derivedProjKFlatChain`.

## Main results

* `ModuleSystemRlimTensor.natIsoOfResolutions_hom_app_of_prop` — the component formula for
  `ModuleSystemRlimTensor.natIsoOfResolutions` at a complex of the resolving class.  This is the
  isomorphism-valued form of `Dualizing.natTransOfResolutions_app_of_prop`.

## The coherences of [Stacks, Tag 0E2H]

[Stacks, Tag 0E2H] still needs two coherences of the projection formula. The first is that the
counit `ε` of extension ⊣ restriction (Stacks 0GMT) is compatible with it and with the lax
monoidal structure map `Dualizing.derivedTensorBaseChange` of derived base change:

`μ_{i_*F, N} ≫ Ext(derivedProjNatIso_N.inv.app F) ≫ ε_{F ⊗ᴸ_B Ext N} = ε_F ⊗ᴸ_B 𝟙_{Ext N}`

as morphisms `Ext(i_*F) ⊗ᴸ_B Ext N ⟶ F ⊗ᴸ_B Ext N`. The other two factors are known at
representatives: the counit by
`CochainComplex.DerivedExtensionScalars.derivedExtensionScalarsAdjunction_counit_app_eq`, and
`Dualizing.derivedTensorBaseChange` by its mate characterisation
`Dualizing.derivedTensorBaseChange_mate`; `derivedProjNatIso_hom_app_Q` is the value of the
projection formula there. The equation is `Dualizing.ProjectionFormula.ProjCounitCompat` in
`StacksFrontier.RingTheory.Dualizing.UpperShriek.ProjectionFormulaCounit`, where
`projCounitCompat_iff` transposes the structure map away and `projCounitCompat_of_kFlat` reduces
it to the class of a K-flat complex and the class of an arbitrary complex.

The second is `Dualizing.ProjectionFormula.ProjTensorBaseChangeCompat` of
`StacksFrontier.RingTheory.Dualizing.UpperShriek.DiagonalComparisonBridge`, which
`Dualizing.ProjectionFormula.projTensorBaseChangeCompat_iff_canonical` of
`StacksFrontier.RingTheory.Dualizing.UpperShriek.ProjectionFormulaCanonical` reduces, granted the
first, to a coherence of the lax monoidal structure map in which the projection formula does not
occur.

## Implementation notes

`ModuleSystemRlimTensor.natIsoOfResolutions` is `CategoryTheory.asIso` of
`ModuleSystemRlimTensor.natTransOfResolutions`, so its forward direction *is* the descended
transformation and the component formula `Dualizing.natTransOfResolutions_app_of_prop` (a
descended transformation is the given family at a complex of the resolving class) applies to it
unchanged.

No `@[stacks]` attribute is placed here: these are component formulas for the isomorphism of
[Stacks, Tag 0E9L] constructed in
`Preliminaries.MoreOnAlgebra.Dualizing.UpperShriek.ProjectionFormula`, which is where the tag sits.

## References

* [Stacks Project, Tag 06Y6](https://stacks.math.columbia.edu/tag/06Y6)
* [Stacks Project, Tag 0A70](https://stacks.math.columbia.edu/tag/0A70)
-/

@[expose] public section

open CategoryTheory

universe u v

namespace ModuleSystemRlimTensor

/-- **The component formula for `ModuleSystemRlimTensor.natIsoOfResolutions`** at a complex of
the resolving class: there the descended isomorphism is the given family, with no conjugation by
a resolution. -/
theorem natIsoOfResolutions_hom_app_of_prop {B D : Type*} [Category* B] [Abelian B]
    [HasDerivedCategory B] [Category* D]
    (P : CochainComplex B ℤ → Prop)
    (hP : ∀ K, ∃ (L : CochainComplex B ℤ) (s : L ⟶ K), P L ∧ QuasiIso s)
    (F G : DerivedCategory B ⥤ D)
    (e : ∀ K, P K → (F.obj (DerivedCategory.Q.obj K) ≅ G.obj (DerivedCategory.Q.obj K)))
    (he : ∀ K L (hK : P K) (hL : P L) (f : K ⟶ L),
      F.map (DerivedCategory.Q.map f) ≫ (e L hL).hom =
        (e K hK).hom ≫ G.map (DerivedCategory.Q.map f))
    (K : CochainComplex B ℤ) (hK : P K) :
    (natIsoOfResolutions P hP F G e he).hom.app (DerivedCategory.Q.obj K) = (e K hK).hom :=
  Dualizing.natTransOfResolutions_app_of_prop P hP F G (fun K hK => (e K hK).hom) he K hK

end ModuleSystemRlimTensor

end
