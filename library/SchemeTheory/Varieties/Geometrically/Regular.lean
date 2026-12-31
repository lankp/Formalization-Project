/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Variety/Geometrically/Regular.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules; proofs,
docstrings.
-/
module

public import Mathlib.AlgebraicGeometry.Noetherian
public import Mathlib.Data.List.TFAE
public import Mathlib.FieldTheory.PurelyInseparable.Basic
public import Mathlib.RingTheory.RegularLocalRing.Defs
public import Preliminaries.CommutativeAlgebra.GeometricallyRegular.Defs
public import Preliminaries.CommutativeAlgebra.GeometricallyRegular.FieldExtension
public import Preliminaries.CommutativeAlgebra.RegularRing.Defs
public import Preliminaries.MoreOnAlgebra.GeometricallyRegular.PurelyInseparableCriterion
public import Preliminaries.Tags.StacksAttribute
public import SchemeTheory.Schemes.Perfect.BaseChangeStalk
public import SchemeTheory.Varieties.Geometrically.PullbackStalk

/-!
# Geometrically regular schemes over a field

A scheme over a field is geometrically regular at a point if, after every finitely generated field
extension, the local rings at the points above it are regular. For a locally Noetherian scheme it
is enough to consider finite purely inseparable extensions, and geometric regularity is a property
of the local ring at the point.

## Main definitions

* `AlgebraicGeometry.IsGeometricallyRegularAt`: geometric regularity at a point.
* `AlgebraicGeometry.IsGeometricallyRegular`: geometric regularity at every point.

## Main results

* `AlgebraicGeometry.geometricallyRegularAt_tfae`: three equivalent conditions for geometric
  regularity at a point.

## References

* [Stacks Project, Tag 038T](https://stacks.math.columbia.edu/tag/038T)
* [Stacks Project, Tag 038U](https://stacks.math.columbia.edu/tag/038U)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

namespace AlgebraicGeometry

open scoped TensorProduct

universe u

/-- A scheme `X` over a field `k` is geometrically regular at `x` if, for every finitely generated
field extension `K/k`, the local rings of `X ×ₖ Spec K` at the points above `x` are regular. -/
@[stacks 038T "part (1)", ega "IV 6.7.6" "geom. regular at x", ega "IV 6.7.8"]
abbrev IsGeometricallyRegularAt {k : Type u} [Field k] {X : Scheme.{u}}
    (f : X ⟶ Spec (.of k)) (x : X) : Prop :=
  ∀ (K : Type u) [Field K] [Algebra k K] [Algebra.EssFiniteType k K],
    let g : Spec (.of K) ⟶ Spec (.of k) :=
      Spec.map (CommRingCat.ofHom (algebraMap k K))
    ∀ (x' : (pullback f g : Scheme.{u})), pullback.fst f g x' = x →
      IsRegularLocalRing ((pullback f g : Scheme.{u}).presheaf.stalk x')

/-- A scheme over a field is geometrically regular if it is so at every point. -/
@[stacks 038T "part (2)", ega "IV 6.7.6" "geometrically regular"]
abbrev IsGeometricallyRegular {k : Type u} [Field k] {X : Scheme.{u}}
    (f : X ⟶ Spec (.of k)) : Prop :=
  ∀ x : X, IsGeometricallyRegularAt f x

/-- Let `K/k` be finite and purely inseparable. If the local rings above `x` after base change to
`K` are regular, then the tensor product of `K` with the local ring at `x` is a regular ring. -/
private lemma isRegularRing_tensorProduct_of_regularPullbackStalks
    {k K : Type u} [Field k] [Field K] [Algebra k K] [Module.Finite k K]
    [IsPurelyInseparable k K] {X : Scheme.{u}} (f : X ⟶ Spec (.of k)) (x : X)
    (hreg : ∀ t : (pullback f
        (Spec.map (CommRingCat.ofHom (algebraMap k K))) : Scheme.{u}),
      pullback.fst f (Spec.map (CommRingCat.ofHom (algebraMap k K))) t = x →
      IsRegularLocalRing
        ((pullback f
          (Spec.map (CommRingCat.ofHom (algebraMap k K))) : Scheme.{u}).presheaf.stalk t)) :
    let : Algebra k (X.presheaf.stalk x) :=
      let : Algebra k ((Spec (.of k)).presheaf.stalk (f.base x)) :=
        StructureSheaf.stalkAlgebra k (f.base x)
      ((f.stalkMap x).hom.comp
        (algebraMap k ((Spec (.of k)).presheaf.stalk (f.base x)))).toAlgebra
    IsRegularRing (K ⊗[k] X.presheaf.stalk x) := by
  obtain ⟨t, rfl⟩ :=
    (pullback.fst f (Spec.map (CommRingCat.ofHom (algebraMap k K)))).surjective x
  intro _
  obtain ⟨e⟩ := nonempty_ringEquiv_stalk_baseChange f t
  have h := hreg t rfl
  have : IsRegularRing ((pullback f (Spec.map (CommRingCat.ofHom (algebraMap k K)))).presheaf.stalk
      t) := ((IsLocalRing.isRegularRing_tfae (R := (pullback f _).presheaf.stalk t)).out 1 3).mp h
  exact IsRegularRing.of_ringEquiv
    ((Algebra.TensorProduct.comm k K (X.presheaf.stalk _)).toRingEquiv.trans e).symm

/-- Let `K/k` be a finitely generated field extension. If the local ring at `x` is geometrically
regular over `k`, then the local rings above `x` after base change to `K` are regular. -/
private lemma isRegularLocalRing_pullbackStalk_of_isGeometricallyRegular
    {k K : Type u} [Field k] [Field K] [Algebra k K] [Algebra.EssFiniteType k K]
    {X : Scheme.{u}} (f : X ⟶ Spec (.of k)) (x : X)
    (t : (pullback f (Spec.map (CommRingCat.ofHom (algebraMap k K))) : Scheme.{u}))
    (hxt : pullback.fst f (Spec.map (CommRingCat.ofHom (algebraMap k K))) t = x)
    (hgeo : let : Algebra k (X.presheaf.stalk x) :=
      let : Algebra k ((Spec (.of k)).presheaf.stalk (f.base x)) :=
        StructureSheaf.stalkAlgebra k (f.base x)
      ((f.stalkMap x).hom.comp
        (algebraMap k ((Spec (.of k)).presheaf.stalk (f.base x)))).toAlgebra
      Algebra.IsGeometricallyRegular k (X.presheaf.stalk x)) :
    IsRegularLocalRing
      ((pullback f
        (Spec.map (CommRingCat.ofHom (algebraMap k K))) : Scheme.{u}).presheaf.stalk t) := by
  let g := Spec.map (CommRingCat.ofHom (algebraMap k K))
  subst hxt
  let : Algebra k (X.presheaf.stalk (pullback.fst f g t)) :=
    let : Algebra k ((Spec (.of k)).presheaf.stalk (f.base (pullback.fst f g t))) :=
      StructureSheaf.stalkAlgebra k (f.base (pullback.fst f g t))
    ((f.stalkMap (pullback.fst f g t)).hom.comp (algebraMap k _)).toAlgebra
  obtain ⟨φ, M, -, hM⟩ := exists_isLocalization_stalk_baseChange f t
  have : IsRegularRing (K ⊗[k] X.presheaf.stalk (pullback.fst f g t)) :=
    hgeo.isRegularRing_tensorProduct K
  have : IsRegularRing (X.presheaf.stalk (pullback.fst f g t) ⊗[k] K) :=
    IsRegularRing.of_ringEquiv (Algebra.TensorProduct.comm k K _).toRingEquiv
  let := φ.toAlgebra
  have : IsLocalization M ((pullback f g : Scheme.{u}).presheaf.stalk t) := hM
  have : IsRegularRing ((pullback f g : Scheme.{u}).presheaf.stalk t) :=
    isRegularRing_of_isLocalization M
  exact IsRegularLocalRing.of_isRegularRing_of_isLocalRing _

/-- A locally Noetherian scheme over a field is geometrically regular at a point if and only if the
local rings above it are regular after every finite purely inseparable field extension, if and only
if its local ring there is geometrically regular. -/
@[stacks 038U]
lemma geometricallyRegularAt_tfae
    (k : Type u) [Field k] (X : Scheme.{u}) (f : X ⟶ Spec (.of k))
    [IsLocallyNoetherian X] (x : X) :
    List.TFAE [
      IsGeometricallyRegularAt f x,
      ∀ (K : Type u) [Field K] [Algebra k K] [Module.Finite k K]
        [IsPurelyInseparable k K],
        ∀ (x' : (pullback f
            (Spec.map (CommRingCat.ofHom (algebraMap k K))) : Scheme.{u})),
          pullback.fst f (Spec.map (CommRingCat.ofHom (algebraMap k K))) x' = x →
            IsRegularLocalRing
              ((pullback f
                (Spec.map
                  (CommRingCat.ofHom (algebraMap k K))) : Scheme.{u}).presheaf.stalk x'),
      let : Algebra k (X.presheaf.stalk x) :=
        let : Algebra k ((Spec (.of k)).presheaf.stalk (f.base x)) :=
          StructureSheaf.stalkAlgebra k (f.base x)
        ((f.stalkMap x).hom.comp
          (algebraMap k ((Spec (.of k)).presheaf.stalk (f.base x)))).toAlgebra
      Algebra.IsGeometricallyRegular k (X.presheaf.stalk x)] := by
  let R := (Spec (.of k)).presheaf.stalk (f.base x)
  let A := X.presheaf.stalk x
  let : Algebra k R := StructureSheaf.stalkAlgebra k (f.base x)
  let : Algebra R A := (f.stalkMap x).hom.toAlgebra
  let : Algebra k A := ((f.stalkMap x).hom.comp (algebraMap k R)).toAlgebra
  tfae_have 1 → 2 := fun h K _ _ _ _ x' hx ↦ h K x' hx
  tfae_have 2 → 3 := by
    intro h
    change Algebra.IsGeometricallyRegular k A
    exact ⟨(Algebra.forall_isRegularRing_tensorProduct_essFiniteType_iff_finite_isPurelyInseparable
      k A).mpr fun K _ _ _ _ ↦ isRegularRing_tensorProduct_of_regularPullbackStalks f x (h K)⟩
  tfae_have 3 → 1 := by
    intro h K _ _ _ _ x' hx
    exact isRegularLocalRing_pullbackStalk_of_isGeometricallyRegular f x x' hx h
  tfae_finish

end AlgebraicGeometry
