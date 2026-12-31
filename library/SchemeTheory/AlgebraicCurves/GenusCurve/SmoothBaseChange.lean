/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Picard/AbelMapFibreEuler.lean
StacksFrontier/AlgebraicGeometry/PicardScheme/CurvePicard/SectionDivisor.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; part of a file; names, texts,
proofs.
-/
module

public import Mathlib.AlgebraicGeometry.Geometrically.Integral
public import Mathlib.AlgebraicGeometry.Geometrically.Irreducible
public import SchemeTheory.Varieties.Curve.Defs
import SchemeTheory.AlgebraicCurves.GenusCurve.BaseChange
import SchemeTheory.Varieties.Geometrically.ProperGlobalSections
import SchemeTheory.Varieties.Smooth.GeometricallyReducedFibres

/-!
# Base changes of a smooth curve

Let $X$ be a geometrically irreducible smooth curve over a field $k$. For a field extension $K$ of
$k$ the base change $X_K$ is again a curve. In particular the fibres of the projection
$X \times_k T \to T$ are curves for every scheme $T$ over $k$.

## Main definitions

* `AlgebraicGeometry.residueFieldAlgebra`: the residue fields of a scheme over $k$ as
  $k$-algebras.

## Main results

* `AlgebraicGeometry.geometricallyIntegral_of_smooth`: a geometrically irreducible smooth scheme
  over $k$ is geometrically integral.
* `AlgebraicGeometry.isCurve_of_isPullback`: $X_K$ is a curve over $K$.
* `AlgebraicGeometry.isIso_globalSections_of_isPullback`: if $X$ is proper over $k$, the global
  functions on $X_K$ are the constants.
* `AlgebraicGeometry.isPullback_fiber`: the fibres of $X \times_k T \to T$ are the base changes of
  $X$ to the residue fields of $T$.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry

variable {k : Type u} [Field k] {X : Scheme.{u}} (f : X ⟶ Spec (.of k))

/-- **A geometrically irreducible smooth scheme over a field is geometrically integral.** -/
theorem geometricallyIntegral_of_smooth [GeometricallyIrreducible f] [Smooth f] :
    GeometricallyIntegral f :=
  have : GeometricallyReduced f := geometricallyReduced_of_smooth f
  GeometricallyIntegral.of_geometricallyReduced_of_geometricallyIrreducible f

section FieldExtension

variable [GeometricallyIrreducible f] [Smooth f] {K : Type u} [Field K] [Algebra k K]
  {Z : Scheme.{u}} (gZ : Z ⟶ X) (fZ : Z ⟶ Spec (.of K))
  (hZ : IsPullback gZ fZ f (Spec.map (CommRingCat.ofHom (algebraMap k K))))

include hZ

/-- **The base change of a geometrically irreducible smooth curve to a field extension is a
curve.** -/
theorem isCurve_of_isPullback [IsCurve k f] : IsCurve K fZ := by
  have : GeometricallyIntegral f := geometricallyIntegral_of_smooth f
  have : GeometricallyIntegral fZ := MorphismProperty.of_isPullback hZ inferInstance
  have : IsIntegral Z := GeometricallyIntegral.isIntegral_of_subsingleton fZ
  have : IsSeparated fZ := MorphismProperty.of_isPullback hZ inferInstance
  have : LocallyOfFiniteType fZ := MorphismProperty.of_isPullback hZ inferInstance
  have : QuasiCompact fZ := MorphismProperty.of_isPullback hZ inferInstance
  exact { topologicalKrullDim_eq_one := (topologicalKrullDim_baseChange k K gZ fZ f hZ).trans
            (IsCurve.topologicalKrullDim_eq_one f) }

/-- **The global functions on the base change of a proper, smooth and geometrically irreducible
scheme to a field extension `K` are the elements of `K`.** -/
theorem isIso_globalSections_of_isPullback [IsProper f] :
    IsIso ((Scheme.ΓSpecIso (.of K)).inv ≫ fZ.appTop) :=
  have : GeometricallyIntegral f := geometricallyIntegral_of_smooth f
  have : GeometricallyIntegral fZ := MorphismProperty.of_isPullback hZ inferInstance
  have : IsProper fZ := MorphismProperty.of_isPullback hZ inferInstance
  isIso_globalSections_of_geometricallyIntegral K fZ

end FieldExtension

/-! ### The fibres of the base change to a scheme -/

/-- The residue field of a point of a scheme over `k`, as a `k`-algebra. -/
noncomputable abbrev residueFieldAlgebra {T : Scheme.{u}} (a : T ⟶ Spec (.of k)) (t : T) :
    Algebra k (T.residueField t) :=
  (Spec.preimage (T.fromSpecResidueField t ≫ a)).hom.toAlgebra

/-- The morphism of spectra of the `k`-algebra `κ(t)` is `Spec κ(t) ⟶ T ⟶ Spec k`. -/
theorem specMap_algebraMap_residueFieldAlgebra {T : Scheme.{u}} (a : T ⟶ Spec (.of k)) (t : T) :
    letI := residueFieldAlgebra a t
    Spec.map (CommRingCat.ofHom (algebraMap k (T.residueField t))) =
      T.fromSpecResidueField t ≫ a :=
  Spec.map_preimage _

/-- **The fibre of `X ×_k T ⟶ T` over a point `t` is the base change of `X` to `κ(t)`.** -/
theorem isPullback_fiber {T XT : Scheme.{u}} {a : T ⟶ Spec (.of k)} {gT : XT ⟶ X} {fT : XT ⟶ T}
    (hT : IsPullback gT fT f a) (t : T) :
    letI := residueFieldAlgebra a t
    IsPullback (fT.fiberι t ≫ gT) (fT.fiberToSpecResidueField t) f
      (Spec.map (CommRingCat.ofHom (algebraMap k (T.residueField t)))) := by
  exact (specMap_algebraMap_residueFieldAlgebra a t).symm ▸
    (IsPullback.of_hasPullback fT (T.fromSpecResidueField t)).paste_horiz hT

end AlgebraicGeometry
