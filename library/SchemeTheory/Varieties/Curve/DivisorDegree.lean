/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Variety/Curve/DivisorDegree.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Preliminaries.HomologicalAlgebra.DoubleComplex.Pages
public import Preliminaries.ModulesOnSites.Sheaf.ToposModuleAdjunction
public import Preliminaries.SheavesOfModules.Divisors.TensorPower
public import Preliminaries.Tags.StacksAttribute
public import SchemeTheory.CohomologyOfSchemes.ClosedSupportFiniteness.Basic
public import SchemeTheory.Divisors.DivisorInvertibleSheaf
public import SchemeTheory.Divisors.EffectiveCartier.DimensionDrop
public import SchemeTheory.MorphismsOfSchemes.FiniteLocallyFreeRank.Field
public import SchemeTheory.Varieties.Defs.Dimension.Zero

/-!
# The degree of an effective Cartier divisor on a proper curve

Let `k` be a field, let `X` be a proper scheme of dimension at most one over `k` and let `D` be an
effective Cartier divisor on `X`. Then `D` has dimension at most zero, and it is finite and finite
locally free over `k`. Its degree is the dimension of its ring of global sections.

## Main results

The elided prefix is `AlgebraicGeometry`.

* `topologicalKrullDim_divisorSubscheme_le_zero`: the divisor has dimension at most zero.
* `finite_globalSections`: the ring of global sections of a scheme finite over a field is finite
  dimensional.
* `isFinite_divisorSubscheme`: the divisor is finite over the base field.
* `isFiniteLocallyFreeOfRank_divisorSubscheme`: it is finite locally free of rank
  `dim_k Γ(D, 𝒪_D)`.

## References

* [Stacks Project, Tag 0AYY](https://stacks.math.columbia.edu/tag/0AYY)
-/

@[expose] public section

open CategoryTheory

universe u

namespace AlgebraicGeometry

/-- The closed subscheme underlying an effective Cartier divisor on a scheme of dimension at
most one has dimension at most zero. -/
theorem topologicalKrullDim_divisorSubscheme_le_zero {X : Scheme.{u}}
    (hdim : topologicalKrullDim X ≤ 1) (D : X.IdealSheafData)
    [DCAG.Divisors.IsEffectiveCartierDivisor D] :
    topologicalKrullDim D.subscheme ≤ 0 := by
  rw [TopologicalSpace.topologicalKrullDim_eq_iSup_topologicalKrullDimAt]
  refine iSup_le fun x ↦ ?_
  have hX : topologicalKrullDimAt X (D.subschemeι x) ≤ 1 :=
    (topologicalKrullDimAt_le_topologicalKrullDim _).trans hdim
  have hfin : topologicalKrullDimAt X (D.subschemeι x) < ⊤ :=
    lt_of_le_of_lt hX (WithBot.coe_lt_coe.mpr (WithTop.coe_lt_top 1))
  exact ENat.WithBot.lt_add_one_iff.mp
    (by simpa using (topologicalKrullDimAt_subscheme_lt D inferInstance x hfin).trans_le hX)

/-- The ring of global sections of a scheme finite over a field is a finite-dimensional vector
space over that field. -/
lemma finite_globalSections {k : Type u} [Field k] {Y : Scheme.{u}}
    (g : Y ⟶ Spec (.of k)) [IsFinite g] :
    letI : Algebra k Γ(Y, ⊤) := ((Scheme.ΓSpecIso (.of k)).inv ≫ g.appTop).hom.toAlgebra
    Module.Finite k Γ(Y, ⊤) := by
  have hΓ : ((Scheme.ΓSpecIso (.of k)).inv).hom.Finite :=
    RingHom.Finite.of_surjective _ ((ConcreteCategory.isIso_iff_bijective _).mp inferInstance).2
  exact RingHom.Finite.comp (Scheme.Hom.finite_appTop g) hΓ

/-- An effective Cartier divisor on a proper scheme of dimension at most one over a field is finite
over that field. This is the first assertion of [Stacks, Tag 0AYY]. -/
theorem isFinite_divisorSubscheme (k : Type u) [Field k] {X : Scheme.{u}}
    (f : X ⟶ Spec (.of k)) [IsProper f] (hdim : topologicalKrullDim X ≤ 1)
    (D : X.IdealSheafData) [DCAG.Divisors.IsEffectiveCartierDivisor D] :
    IsFinite (D.subschemeι ≫ f) :=
  isFinite_of_isProper_of_topologicalKrullDim_le_zero _
    (topologicalKrullDim_divisorSubscheme_le_zero hdim D)

/-- Let `D` be an effective Cartier divisor on a proper scheme of dimension at most one over a field
`k`. Then `D` is finite locally free over `k` of rank `dim_k Γ(D, 𝒪_D)`. This is a part of [Stacks,
Tag 0AYY]. -/
theorem isFiniteLocallyFreeOfRank_divisorSubscheme
    (k : Type u) [Field k] {X : Scheme.{u}} (f : X ⟶ Spec (.of k)) [IsProper f]
    (hdim : topologicalKrullDim X ≤ 1) (D : X.IdealSheafData)
    [DCAG.Divisors.IsEffectiveCartierDivisor D] :
    letI : Algebra k Γ(D.subscheme, ⊤) :=
      ((Scheme.ΓSpecIso (.of k)).inv ≫ (D.subschemeι ≫ f).appTop).hom.toAlgebra
    DCAG.Morphisms.IsFiniteLocallyFreeOfRank (D.subschemeι ≫ f)
      (Module.finrank k Γ(D.subscheme, ⊤)) := by
  let : Algebra k Γ(D.subscheme, ⊤) :=
    ((Scheme.ΓSpecIso (.of k)).inv ≫ (D.subschemeι ≫ f).appTop).hom.toAlgebra
  let : IsFinite (D.subschemeι ≫ f) := isFinite_divisorSubscheme k f hdim D
  exact (DCAG.Morphisms.isFiniteLocallyFreeOfRank_iff_finrank_sections_eq (D.subschemeι ≫ f)
    (Module.finrank k Γ(D.subscheme, ⊤))).mpr
      ⟨inferInstance, finite_globalSections (D.subschemeι ≫ f), rfl⟩

end AlgebraicGeometry
