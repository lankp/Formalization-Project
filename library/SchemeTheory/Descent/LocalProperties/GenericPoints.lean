/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Descent/LocalProperties/GenericPoints.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import SchemeTheory.Varieties.NormalizationBaseChange.Basic

/-!
# Generic points of irreducible components under maps

## Main results

* `genericPoints_image_of_generalizingMap`: a generalizing map sends generic points to generic
  points.
* `mem_genericPoints_of_mem_genericPoints_image`: a point is generic if its image under an injective
  continuous map is.
* `Set.Finite.irreducibleComponents_of_isOpenEmbedding`: an open subspace of a space with finitely
  many irreducible components has finitely many.
* `Set.Finite.irreducibleComponents_of_finite_cover`: so has a space covered by finitely many
  injective images of such spaces.
-/

@[expose] public section

open Topology

/-- A generalizing map sends generic points of irreducible components to generic points of
irreducible components. -/
theorem genericPoints_image_of_generalizingMap {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] [T0Space X] [T0Space Y] [QuasiSober X] [QuasiSober Y]
    (f : X → Y) (hf : GeneralizingMap f) {x : X} (hx : x ∈ genericPoints X) :
    f x ∈ genericPoints Y :=
  AlgebraicGeometry.mem_genericPoints_of_generalizingMap hf hx

/-- A point whose image under an injective continuous map is a generic point of an irreducible
component is itself a generic point of an irreducible component. -/
theorem mem_genericPoints_of_mem_genericPoints_image {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] [T0Space X] [QuasiSober X] [T0Space Y] [QuasiSober Y]
    (f : X → Y) (hf : Continuous f) (hinj : Function.Injective f) {x : X}
    (hx : f x ∈ genericPoints Y) : x ∈ genericPoints X :=
  (TopologicalSpace.mem_genericPoints_iff_forall_specializes_eq x).2 fun _ hy ↦
    hinj ((TopologicalSpace.mem_genericPoints_iff_forall_specializes_eq (f x)).1 hx _ (hy.map hf))

/-- A space that embeds openly into a space with finitely many irreducible components has
finitely many irreducible components. -/
theorem Set.Finite.irreducibleComponents_of_isOpenEmbedding {X Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] [T0Space X] [T0Space Y] [QuasiSober X]
    [QuasiSober Y] (f : X → Y) (hf : IsOpenEmbedding f)
    (hY : (irreducibleComponents Y).Finite) : (irreducibleComponents X).Finite := by
  have : Finite (genericPoints Y) := genericPoints.finite hY
  have : Finite (genericPoints X) :=
    Finite.of_injective (fun x : genericPoints X ↦
      (⟨f x.1, genericPoints_image_of_generalizingMap f hf.generalizingMap x.2⟩ : genericPoints Y))
      fun _ _ h ↦ Subtype.ext (hf.injective (congrArg Subtype.val h))
  exact Finite.of_equiv (genericPoints X) (genericPoints.equiv (α := X))

/-- A space has finitely many irreducible components if it is covered by the images of finitely many
injective continuous maps from spaces with finitely many irreducible components. -/
theorem Set.Finite.irreducibleComponents_of_finite_cover {X ι : Type*} [Finite ι] {Y : ι → Type*}
    [TopologicalSpace X] [T0Space X] [QuasiSober X] [∀ i, TopologicalSpace (Y i)]
    [∀ i, T0Space (Y i)] [∀ i, QuasiSober (Y i)] (g : ∀ i, Y i → X)
    (hc : ∀ i, Continuous (g i)) (hi : ∀ i, Function.Injective (g i))
    (hs : ∀ x, ∃ i y, g i y = x) (h : ∀ i, (irreducibleComponents (Y i)).Finite) :
    (irreducibleComponents X).Finite := by
  have (i : ι) : Finite (genericPoints (Y i)) := genericPoints.finite (h i)
  choose j y hy using hs
  have : Finite (genericPoints X) := by
    refine Finite.of_injective (fun η ↦ (⟨j η.1, y η.1,
      mem_genericPoints_of_mem_genericPoints_image (g (j η.1)) (hc _) (hi _)
        ((hy η.1).symm ▸ η.2)⟩ : Σ i, genericPoints (Y i))) fun η θ heq ↦ Subtype.ext ?_
    exact (hy η.1).symm.trans ((congrArg (fun z : Σ i, genericPoints (Y i) ↦ g z.1 z.2.1) heq).trans
      (hy θ.1))
  exact Finite.of_equiv (genericPoints X) (genericPoints.equiv (α := X))

end
