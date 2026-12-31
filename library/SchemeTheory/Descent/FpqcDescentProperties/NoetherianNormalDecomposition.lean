/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Descent/FpqcDescentProperties/NoetherianNormalDecomposition.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import SchemeTheory.PropertiesOfSchemes.NormalCoproduct

/-!
# Connected Noetherian normal schemes are irreducible

## Main results

* `AlgebraicGeometry.irreducibleSpace_of_isNormal_of_connectedSpace`: the statement above.

## References

* [Stacks Project, Tag 033M](https://stacks.math.columbia.edu/tag/033M)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits TopologicalSpace

universe u

namespace AlgebraicGeometry

/-- A connected coproduct of integral schemes is irreducible. -/
theorem irreducibleSpace_coproduct_of_connectedSpace {ι : Type u} (Y : ι → Scheme.{u})
    [∀ i, IsIntegral (Y i)] [ConnectedSpace (∐ Y : Scheme.{u})] :
    IrreducibleSpace (∐ Y : Scheme.{u}) := by
  let : ConnectedSpace (Σ i, Y i) := (sigmaMk Y).connectedSpace_iff.mpr inferInstance
  obtain ⟨i, t, -, heq⟩ := Sigma.isConnected_iff.mp
    (isConnected_univ : IsConnected (Set.univ : Set (Σ i, Y i)))
  have hi : ∀ j : ι, j = i := fun j ↦ by
    obtain ⟨y, -, hxy⟩ : (⟨j, Nonempty.some inferInstance⟩ : Σ i, Y i) ∈ Sigma.mk i '' t :=
      heq ▸ Set.mem_univ _
    exact congrArg Sigma.fst hxy.symm
  have hrange : Set.range (fun x : Y i ↦ (⟨i, x⟩ : Σ j, Y j)) = Set.univ := by
    ext ⟨j, x⟩
    simp only [Set.mem_range, Set.mem_univ, iff_true]
    cases hi j
    exact ⟨x, rfl⟩
  have hsig : IrreducibleSpace (Σ i, Y i) :=
    (irreducibleSpace_def _).mpr (by
      simpa [hrange] using (IrreducibleSpace.isIrreducible_univ (Y i)).image
        (fun x : Y i ↦ (⟨i, x⟩ : Σ j, Y j)) (continuous_sigmaMk (i := i)).continuousOn)
  exact (sigmaMk Y).irreducibleSpace_iff.mp hsig

/-- A connected Noetherian normal scheme is irreducible. -/
theorem irreducibleSpace_of_isNormal_of_connectedSpace (X : Scheme.{u}) [IsNoetherian X]
    [ConnectedSpace X] (hX : IsNormal X) : IrreducibleSpace X := by
  obtain ⟨ι, -, Y, -, hintegralY, ⟨e⟩⟩ :=
    (isNormal_iff_exists_iso_finite_coproduct_integral_normal X).mp hX
  let : ∀ i, IsIntegral (Y i) := hintegralY
  let : ConnectedSpace (∐ Y : Scheme.{u}) := e.hom.homeomorph.connectedSpace_iff.mp inferInstance
  let : IrreducibleSpace (∐ Y : Scheme.{u}) := irreducibleSpace_coproduct_of_connectedSpace Y
  exact e.hom.homeomorph.irreducibleSpace_iff.mpr inferInstance

end AlgebraicGeometry
