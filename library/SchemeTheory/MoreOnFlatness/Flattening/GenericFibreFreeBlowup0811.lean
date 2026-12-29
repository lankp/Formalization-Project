/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Flatness/Flattening/GenericFibreFreeBlowup0811.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib
public import SchemeTheory.Descent.PullbackSectionsSheaf.UnitComparison
public import SchemeTheory.MoreOnFlatness.Etale.ElementaryNeighborhood.ProjectiveSections05ID
public import SchemeTheory.MoreOnFlatness.Etale.ElementaryNeighborhood.ProjectiveSectionsFlatAtPoint
public import SchemeTheory.MoreOnFlatness.Morphisms.Flat.PointwiseOpenLocus
public import SchemeTheory.Divisors.StrictTransformModule
public import SchemeTheory.MoreOnFlatness.Flattening.EtaleLocalFlatteningDescent
public import SchemeTheory.MorphismsOfSchemes.Flat.QuasicoherentCriteria
public import SchemeTheory.PropertiesOfSchemes.Scheme.QuasicoherentSubobjectGluing.FiniteTypeCover
public import SchemeTheory.Divisors.StrictTransformComparison
public import SchemeTheory.MoreOnFlatness.Flattening.StrictTransformSchemeFlattening
public import SchemeTheory.MorphismsOfSchemes.Flat.IsoTransport
public import SchemeTheory.MorphismsOfSchemes.FlatMorphisms.BaseChange
public import SchemeTheory.MorphismsOfSchemes.FlatMorphisms.PullbackFlatness
public import SchemeTheory.MoreOnFlatness.Flattening.RaynaudGrusonInduction
public import SchemeTheory.MoreOnFlatness.Flattening.BlowupIntegralFibres0811

/-!
# The input of the Raynaud–Gruson induction, from Stacks 0811

`AlgebraicGeometry.FinitePresentationHasGenericFibreFreeBlowup` is the conclusion of
[Stacks, Tag 0811] in the form the induction of [Stacks, Tag 0815] consumes it. This file proves
it with nothing granted, from
`AlgebraicGeometry.exists_isAdmissibleBlowup_opens_finitelyLocallyFree_surjective`, which is
[Stacks, Tag 0811] under exactly the source's hypotheses. The flatness assertion of
[Stacks, Tag 0815] for a module, its reading on the affine charts of the base, and the morphism
form of that tag therefore become unconditional too.

## Main results

* `AlgebraicGeometry.finitePresentationHasGenericFibreFreeBlowup`: **the input of the
  Raynaud–Gruson induction**, unconditionally.

## Implementation notes

Three things separate the two statements, and all three run in the direction that costs nothing.

**The hypotheses differ by the two readings of "restricted to the preimage of `W`".** The
induction's interface spells the restriction of the module as
`Scheme.Modules.pullback (f ⁻¹ᵁ W).ι`, [Stacks, Tag 0811] as
`AlgebraicGeometry.Scheme.Modules.restrict (f ⁻¹ᵁ W).ι`. These are different functors — the
first is a sheafified left adjoint, the second a pushforward along the open map, kept because it
has better definitional behaviour — related by
`AlgebraicGeometry.Scheme.Modules.restrictFunctorIsoPullback`, along which finite presentation
transports.

**The flatness hypotheses differ by a localisation, and the interface's is the stronger.** The
interface asks for flatness over all of `W`, [Stacks, Tag 0811] only for flatness at the generic
point of each fibre over a point of `W`; `AlgebraicGeometry.isFlatOverAt_of_open_restriction`
makes the passage, and the genericity hypothesis is simply not used.

**The conclusions differ by the two readings of "free on an open of the base change", which are
not interchangeable.** [Stacks, Tag 0811] trivialises `G.restrict W.ι`, an object of
`SheafOfModules (W : Scheme).ringCatSheaf`; the interface trivialises `G.over W`, an object of
`SheafOfModules (R.over W)` for `R` the sheaf of rings of the ambient scheme. Those are
different categories, so neither statement is the other read differently, and
`DCAG.AlgebraicGeometry.IrreducibleDevissage.overIsoOfRestrictIso` — which descends the
trivialisation through the equivalence `AlgebraicGeometry.Scheme.Modules.overEquiv` between them
— is what carries the one to the other.

The `DCAG.Blowup.IsAdmissibleBlowup` conjunct that [Stacks, Tag 0811] concludes is discarded:
the interface does not ask for it.

## References

* [Stacks Project, Tag 0811](https://stacks.math.columbia.edu/tag/0811)
* [Stacks Project, Tag 0815](https://stacks.math.columbia.edu/tag/0815)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace

universe u

namespace AlgebraicGeometry

/-- **The input of the Raynaud–Gruson induction of [Stacks, Tag 0815], with nothing granted.**
This is `AlgebraicGeometry.exists_isAdmissibleBlowup_opens_finitelyLocallyFree_surjective` — the
whole of [Stacks, Tag 0811] — restated in the shape the induction applies it in; see the
implementation notes for the three passages involved. -/
theorem finitePresentationHasGenericFibreFreeBlowup :
    FinitePresentationHasGenericFibreFreeBlowup.{u} := by
  intro S X _ _ f _ _ _ hf F _ _ W hWc hfp hflat
  -- The finite presentation hypothesis, transported to the `restrict` spelling.
  have hFW : (F.restrict (f ⁻¹ᵁ W).ι).IsFinitePresentation :=
    (SheafOfModules.isFinitePresentation.{u, u, u} _).prop_of_iso
      ((Scheme.Modules.restrictFunctorIsoPullback (f ⁻¹ᵁ W).ι).app F).symm hfp
  -- Flatness over `W` localises to flatness at each point above `W`, in particular at the
  -- generic point of a fibre.
  have hpt : ∀ x : X, f.base x ∈ W → f.base ⁻¹' {f.base x} ⊆ closure {x} →
      IsFlatOverAt f.toLRSHom.toShHom F x := fun x hx _ ↦
    isFlatOverAt_of_open_restriction f F W x hx hflat
  obtain ⟨I, hIfp, hIdisj, -, V, hVfree, hVsurj⟩ :=
    exists_isAdmissibleBlowup_opens_finitelyLocallyFree_surjective f hf F W hWc hFW hpt
  refine ⟨I, hIfp, hIdisj, V, fun z hz ↦ ?_, hVsurj⟩
  obtain ⟨O, n, hzO, hOV, ⟨e⟩⟩ := hVfree z hz
  exact ⟨O, n, hzO, hOV,
    ⟨DCAG.AlgebraicGeometry.IrreducibleDevissage.overIsoOfRestrictIso O
      (ULift.{u} (Fin n)) _ e⟩⟩

end AlgebraicGeometry

end
