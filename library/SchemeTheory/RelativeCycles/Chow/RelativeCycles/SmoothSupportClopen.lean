/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Chow/RelativeCycles/SmoothSupportClopen.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.Topology.LocallyConstant.Basic
public import SchemeTheory.ChowHomologyAndChernClasses.GysinConstruction.IntegralComponent
public import SchemeTheory.PropertiesOfSchemes.AlgebraicGeometry.Properties.Noetherian
public import SchemeTheory.PropertiesOfSchemes.NormalCoproduct
public import SchemeTheory.PropertiesOfSchemes.Regular
public import SchemeTheory.Varieties.Smooth.Regular
public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Topology.LocallyFinsupp
public import Mathlib.AlgebraicGeometry.AlgebraicCycle.Basic
public import Mathlib.AlgebraicGeometry.FunctionField
public import Mathlib.AlgebraicGeometry.IdealSheaf.Subscheme
public import Mathlib.Topology.LocallyFinite
public import Preliminaries.Tags.StacksAttribute
public import Preliminaries.Topology.Dimension.Codimension
public import Preliminaries.Topology.Dimension.SpecializingSurjection
public import SchemeTheory.ChowHomologyAndChernClasses.Vocabulary
public import SchemeTheory.Divisors.Chow.GysinConstruction.ZeroScheme
public import Mathlib.FieldTheory.FinTrdeg
public import SchemeTheory.ChowHomologyAndChernClasses.RationalEquivalenceDefs
public import SchemeTheory.ChowHomologyAndChernClasses.ZeroSchemePullback.Basic
public import SchemeTheory.Descent.EffectiveEpi.QuasicoherentSections
public import SchemeTheory.MorphismsOfSchemes.FibreDimension.RelativeDimension
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Mathlib.AlgebraicGeometry.Fiber
public import SchemeTheory.ChowHomologyAndChernClasses.FieldSituation.Base
public import SchemeTheory.ChowHomologyAndChernClasses.Setup.Field
public import SchemeTheory.Varieties.Defs.Dimension.Catenary
public import SchemeTheory.MoreOnMorphisms.BaseChangeFiberMap
public import SchemeTheory.MorphismsOfSchemes.Chow.RelativeDimension
public import Preliminaries.Topology.Dimension.DimensionFunctionCatenary
public import Preliminaries.Topology.Noetherian.LocallyConnected
public import Mathlib.Topology.Inseparable
public import Mathlib.Topology.Sober

/-!
# Clopen supports of cycles invariant along specializations

Four ingredients towards the statement that the support of a relative `r`-cycle on a smooth
morphism of relative dimension `r` over a locally Noetherian base is open and closed in the
total space.

First, a subset of a quasi-sober locally Noetherian topological space which is stable under
specialization and under generalization is open and closed. Indeed each point has a Noetherian
open neighbourhood, which is quasi-sober and has finitely many irreducible components, and on
such a space a doubly stable subset is open; applying this to the subset and to its complement
gives both halves.

Second, the weight with which a point enters a flat pullback is one as soon as the
scheme-theoretic inverse image of the reduced closure of its image is reduced. This is the
computation that makes the fibrewise coefficient of a family of cycles invariant under base
change along a residue field extension when the fibre through the point is smooth: smoothness
makes the base-changed component reduced, and a reduced closed subscheme has multiplicity one
at every generic point of a component.

Third, on an integral scheme whose generic point is the only point of relative dimension `k`,
every `k`-cycle is an integer multiple of the fundamental cycle, so its support is either empty
or the whole space, according to whether its coefficient at the generic point vanishes. This is
the shape that the member `α_s = n[X_s]` of a relative cycle takes on an irreducible smooth
fibre.

Fourth, on a scheme smooth over a field the irreducible component through a point coincides
with its connected component and is open and closed. So that component is an open subscheme,
smooth over the field, and a point of a smooth fibre lies on exactly one component.

## Main results

* `DCAG.Chow.isIntegral_of_connectedSpace_of_smooth` — a connected scheme smooth over a field
  is integral, so a connected fibre of a smooth morphism carries a unique generic point.

## Implementation notes

The construction of the generic point of the irreducible component through a point, and its
specialization to that point, is inlined in the proof of
`DCAG.Chow.support_subset_genericPoints_of_relativeDimension_eq`; it duplicates the private
helper `exists_mem_genericPoints_specializes` of
`StacksFrontier.AlgebraicGeometry.Chow.RelativeCycles.GenericFibres`, which is not importable here.

## References

* [Stacks Project, Lemma 0H5B](https://stacks.math.columbia.edu/tag/0H5B)
* [Stacks Project, Tag 02QU](https://stacks.math.columbia.edu/tag/02QU)
* [Stacks Project, Section 0H4E](https://stacks.math.columbia.edu/tag/0H4E)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory TopologicalSpace

universe u

namespace DCAG.Chow

/-! ### Connected smooth schemes over a field -/

/-- **Stacks Project, Tags 056S and 033N.** A connected scheme smooth over a field is integral.
Smoothness over a field makes the scheme regular, hence normal, and a locally Noetherian normal
scheme is a coproduct of integral schemes; connectedness forces the index set of that coproduct
to be a singleton. -/
@[ega "IV 19.7.5" "special case"]
theorem isIntegral_of_connectedSpace_of_smooth {k : Type u} [Field k] {Y : Scheme.{u}}
    (p : Y ⟶ Spec (.of k)) [Smooth p] [ConnectedSpace Y] : IsIntegral Y := by
  classical
  let _ : LocallyOfFiniteType p := inferInstance
  let _ : IsLocallyNoetherian Y := LocallyOfFiniteType.isLocallyNoetherian p
  obtain ⟨ι, Z, -, hZint, ⟨e⟩⟩ :=
    (isNormal_iff_exists_iso_coproduct_integral_normal Y).mp
      (isNormal_of_isRegular Y (isRegular_of_smooth_over_field p))
  let h : Y ≃ₜ (Σ i, Z i) := e.hom.homeomorph.trans (sigmaMk Z).symm
  have hclopen (i : ι) : IsClopen (h ⁻¹' Set.range (Sigma.mk i) : Set Y) :=
    isClopen_range_sigmaMk.preimage h.continuous
  have huniv (i : ι) (x : Z i) : (h ⁻¹' Set.range (Sigma.mk i) : Set Y) = Set.univ :=
    ((isClopen_iff.mp (hclopen i)).resolve_left
      (Set.nonempty_iff_ne_empty.mp ⟨h.symm ⟨i, x⟩, by simp⟩))
  obtain ⟨y⟩ := (inferInstance : Nonempty Y)
  have hfst (i : ι) (x : Z i) : (h y).1 = i := by
    obtain ⟨a, ha⟩ := Set.eq_univ_iff_forall.mp (huniv i x) y
    exact (congrArg Sigma.fst ha).symm
  let _ : Nonempty ι := ⟨(h y).1⟩
  let _ : Subsingleton ι := ⟨fun i j ↦ by
    let _ := hZint i
    let _ := hZint j
    obtain ⟨xi⟩ := (inferInstance : Nonempty (Z i))
    obtain ⟨xj⟩ := (inferInstance : Nonempty (Z j))
    rw [← hfst i xi, hfst j xj]⟩
  let _ : Unique ι := uniqueOfSubsingleton (Classical.arbitrary ι)
  let _ := hZint default
  exact IsIntegral.of_isIso (e ≪≫ Limits.coproductUniqueIso Z).inv

end DCAG.Chow

end
