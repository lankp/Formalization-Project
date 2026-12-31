/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Limits/FiniteTypeApproximation/Basic.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.Affine
public import Mathlib.AlgebraicGeometry.Morphisms.FiniteType

/-!
# Finite-type approximation of a scheme relative to a quasi-compact open

Let `S` be a quasi-compact and quasi-separated scheme and let `U ⊆ S` be a quasi-compact open
subscheme. Suppose `U` is the inverse limit of a directed system `D` of schemes of finite type over
`Spec ℤ` with affine transition morphisms. Noetherian approximation asserts that this system extends
to such a system approximating `S`, compatibly with `D` on `U`.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Scheme

/-- An extension of a directed inverse system of schemes of finite type with affine transition
morphisms, on a quasi-compact open subscheme `U ⊆ S`, to such a system on `S`. -/
structure FiniteTypeApproximation
    {I : Type u} [Preorder I]
    (D : Iᵒᵈ ⥤ Scheme.{u}) (S : Scheme.{u}) (U : S.Opens)
    (p : (Functor.const Iᵒᵈ).obj (U : Scheme.{u}) ⟶ D) where
  /-- The directed preorder indexing the extended inverse system. -/
  indexType : Type u
  /-- The preorder on the new index type. -/
  [indexPreorder : Preorder indexType]
  /-- The new index type is nonempty. -/
  [indexNonempty : Nonempty indexType]
  /-- The new index type is directed. -/
  [indexDirected : IsDirected indexType (· ≤ ·)]
  /-- The order-preserving map from the new index preorder to the original one. -/
  index : indexType →o I
  /-- The inverse system approximating the ambient scheme. -/
  ambient : indexTypeᵒᵈ ⥤ Scheme.{u}
  /-- The compatible inverse system of open subschemes. -/
  openPart : indexTypeᵒᵈ ⥤ Scheme.{u}
  /-- The open immersion of the open subsystem into the ambient subsystem. -/
  inclusion : openPart ⟶ ambient
  /-- The stagewise identifications with the reindexed original inverse system. -/
  comparison : openPart ≅ index.monotone.dual.functor ⋙ D
  /-- The limiting cone from the ambient scheme. -/
  ambientCone : (Functor.const indexTypeᵒᵈ).obj S ⟶ ambient
  /-- The limiting cone from the given open subscheme. -/
  openCone : (Functor.const indexTypeᵒᵈ).obj (U : Scheme.{u}) ⟶ openPart
  /-- The transition morphisms of the ambient system are affine. -/
  transition_affine : ∀ {j j' : indexTypeᵒᵈ} (f : j ⟶ j'), IsAffineHom (ambient.map f)
  /-- Each stage of the ambient system is locally of finite type over the terminal scheme. -/
  locallyOfFiniteType : ∀ j, LocallyOfFiniteType (terminal.from (ambient.obj j))
  /-- Each stage of the ambient system is quasi-compact over the terminal scheme. -/
  quasiCompact : ∀ j, QuasiCompact (terminal.from (ambient.obj j))
  /-- The components of the inclusion are open immersions. -/
  inclusion_isOpenImmersion : ∀ j, IsOpenImmersion (inclusion.app j)
  /-- The open subschemes are the inverse images of one another. -/
  transition_isPullback : ∀ {j j' : indexTypeᵒᵈ} (f : j ⟶ j'),
    IsPullback (openPart.map f) (inclusion.app j) (inclusion.app j') (ambient.map f)
  /-- The ambient scheme is the inverse limit of the ambient system. -/
  ambientCone_isLimit : IsLimit (Cone.mk S ambientCone)
  /-- The open subscheme is the inverse limit of the open subsystem. -/
  openCone_isLimit : IsLimit (Cone.mk (U : Scheme.{u}) openCone)
  /-- The open immersions are compatible with the two limiting cones. -/
  inclusion_compatibility : ∀ j, U.ι ≫ ambientCone.app j = openCone.app j ≫ inclusion.app j
  /-- The identifications are compatible with the given cone on the original system. -/
  comparison_compatibility : ∀ j,
    openCone.app j ≫ comparison.hom.app j = p.app (index.monotone.dual.functor.obj j)

/-- An approximation is cofinal when every index of the original inverse system is dominated by the
image of some index of the approximating system. -/
def FiniteTypeApproximation.IsCofinal {I : Type u} [Preorder I] {D : Iᵒᵈ ⥤ Scheme.{u}}
    {S : Scheme.{u}} {U : S.Opens} {p : (Functor.const Iᵒᵈ).obj (U : Scheme.{u}) ⟶ D}
    (Q : FiniteTypeApproximation D S U p) : Prop :=
  ∀ i : I, ∃ j : Q.indexType, i ≤ Q.index j

/-- The inverse system with a single index whose value is the empty open subscheme of `S`. It is
reducible so that the cone `𝟙 _` on it is seen by instance search. -/
@[reducible] def botDiagram (S : Scheme.{u}) : PUnit.{u + 1}ᵒᵈ ⥤ Scheme.{u} :=
  (Functor.const _).obj ((⊥ : S.Opens) : Scheme.{u})

/-- The identity cone on a constant inverse system indexed by a single element is a limit cone. -/
noncomputable def isLimitConstConePUnit (Z : Scheme.{u}) :
    IsLimit (Cone.mk Z (𝟙 ((Functor.const PUnit.{u + 1}ᵒᵈ).obj Z))) where
  lift s := s.π.app (OrderDual.toDual PUnit.unit)
  fac s j := by
    obtain rfl : j = OrderDual.toDual PUnit.unit := rfl
    simp
  uniq s m h := by simpa using h (OrderDual.toDual PUnit.unit)

end AlgebraicGeometry.Scheme
