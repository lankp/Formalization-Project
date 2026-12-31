/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/MoreMorphisms/GenericFibre/ModelAssembly.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import SchemeTheory.MoreOnMorphisms.GenericFibre.ModelComparison
public import SchemeTheory.MoreOnMorphisms.GenericFibre.ShrinkingAssembly

/-!
# Fibres over a domain from a model of the function field

Let `R` be a domain, let `X` be an integral scheme of finite type over `Spec R` with geometrically
irreducible generic fibre, and let `S` be a domain of finite type over `R`, with geometrically
irreducible fibres near the generic point of `Spec R`, whose field of fractions is the function
field of `X`. Then `X` has geometrically irreducible fibres over a nonempty open subscheme of
`Spec R`: nonempty open subschemes of `X` and `Spec S` are isomorphic over `Spec R`, and they are
dense in the generic fibres.

## Main results

* `AlgebraicGeometry.exists_open_geometricallyIrreducible_of_specModel`

## References

* [Stacks Project, Lemma 37.27.5 (Tag 0559)](https://stacks.math.columbia.edu/tag/0559)
* [Stacks Project, Lemma 29.51.7 (Tag 0552)](https://stacks.math.columbia.edu/tag/0552)
-/

@[expose] public section

open CategoryTheory TopologicalSpace

universe u

namespace AlgebraicGeometry

/-- A nonempty open subscheme of an integral scheme contains the generic point, so its trace on an
irreducible fibre through the generic point is dense in that fibre. -/
private theorem dense_fiber_preimage_of_nonempty {Y : Scheme.{u}} {Z : Scheme.{u}}
    (h : Z ⟶ Y) [IrreducibleSpace Z] (y : Y)
    [GeometricallyIrreducible (h.fiberToSpecResidueField y)] (W : Z.Opens)
    (hW : (W : Set Z).Nonempty) (hy : h (genericPoint Z) = y) :
    Dense ((h.fiberι y ⁻¹ᵁ W : (h.fiber y).Opens) : Set ↥(h.fiber y)) := by
  have := GeometricallyIrreducible.irreducibleSpace_of_subsingleton
    (f := h.fiberToSpecResidueField y)
  have hgen : IsGenericPoint (genericPoint Z) (Set.univ : Set Z) := by
    simpa using genericPoint_spec Z
  obtain ⟨z, hz⟩ : ∃ z : h.fiber y, h.fiberι y z = genericPoint Z := by
    rw [← Set.mem_range, h.range_fiberι y]
    exact hy
  refine (preirreducibleSpace_iff_open_dense ↥(h.fiber y)).mp inferInstance
    ((h.fiberι y ⁻¹ᵁ W).isOpen) ⟨z, ?_⟩
  change h.fiberι y z ∈ W
  rw [hz]
  exact hgen.mem_of_isOpen_of_nonempty W.isOpen hW

/-- Let `R` and `S` be domains with an injective ring homomorphism `φ : R ⟶ S` of finite type, and
let `X` be an integral scheme of finite type over `Spec R` whose generic point lies over the generic
point of `Spec R` and whose fibre there is geometrically irreducible. If the fibres of `Spec S` over
a nonempty open `W` of `Spec R` are geometrically irreducible and the residue field of `X` at its
generic point is a field of fractions of `S`, compatibly with the structure morphism of `X`, then
`X` has geometrically irreducible fibres over a nonempty open subscheme of `Spec R`. -/
theorem exists_open_geometricallyIrreducible_of_specModel {R S : CommRingCat.{u}} [IsDomain R]
    [IsDomain S] (φ : R ⟶ S) (hφ : Function.Injective φ.hom) {X : Scheme.{u}} [IsIntegral X]
    (f : X ⟶ Spec R) [LocallyOfFiniteType f] [QuasiCompact f] [LocallyOfFiniteType (Spec.map φ)]
    (hgen : f (genericPoint X) = genericPoint (Spec R))
    [Algebra S (X.residueField (genericPoint X))]
    (hfrac : IsFractionRing S (X.residueField (genericPoint X)))
    (hcompat : φ ≫ CommRingCat.ofHom (algebraMap S (X.residueField (genericPoint X))) =
      (Scheme.ΓSpecIso R).inv ≫ f.appTop ≫ X.Γevaluation (genericPoint X))
    (hfib : GeometricallyIrreducible (f.fiberToSpecResidueField (genericPoint (Spec R))))
    {W : (Spec R).Opens} (hηW : genericPoint (Spec R) ∈ W)
    (hW : ∀ y ∈ W, GeometricallyIrreducible ((Spec.map φ).fiberToSpecResidueField y)) :
    ∃ V : (Spec R).Opens, Nonempty V ∧ GeometricallyIrreducible (f ∣_ V) := by
  obtain ⟨U, V, hUne, hVne, e, he⟩ :=
    exists_nonempty_open_iso_spec_of_isFractionRing φ hφ f hgen hfrac hcompat
  have := hW _ hηW
  exact exists_open_geometricallyIrreducible_of_denseOpenIso f (Spec.map φ) U V e he
    (η := genericPoint (Spec R)) (by simpa using genericPoint_spec (Spec R)) hηW hW
    (dense_fiber_preimage_of_nonempty f _ U hUne hgen)
    (dense_fiber_preimage_of_nonempty (Spec.map φ) _ V hVne (map_genericPoint_Spec_map φ hφ))

end AlgebraicGeometry
