/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Variety/Defs/Dimension/NoetherianFibre.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules; proofs,
docstrings.
-/
module

public import Mathlib.AlgebraicGeometry.Fiber
public import Mathlib.AlgebraicGeometry.Morphisms.AffineAnd
public import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
public import Mathlib.AlgebraicGeometry.Noetherian
import Preliminaries.Tags.EgaSgaAttribute

/-!
# Locally Noetherian fibres after base change

Let `f : X ⟶ Y` be a morphism of schemes with locally Noetherian fibres and `g : Y' ⟶ Y` a morphism
locally of finite type. The fibres of the base change of `f` along `g` are locally Noetherian.

## Main definitions

* `AlgebraicGeometry.fiberPullbackIso`: a fibre of the base change of `f` is the base change of a
  fibre of `f` along an extension of residue fields.

## Main results

* `AlgebraicGeometry.residueField_essFiniteType_of_locallyOfFiniteType`: a morphism locally of
  finite type induces finitely generated extensions of residue fields.
* `AlgebraicGeometry.isLocallyNoetherian_fiber_pullback`: the fibres of the base change of `f` along
  `g` are locally Noetherian.

## References

* [Stacks Project, Tag 0A21](https://stacks.math.columbia.edu/tag/0A21)
-/

@[expose] public noncomputable section

open CategoryTheory Limits CommRingCat
open scoped TensorProduct

universe u

namespace AlgebraicGeometry

/-- The fibre at `y'` of the base change of `f` along `g` is the base change of the fibre of `f` at
`g y'` along the extension of residue fields given by `g`. -/
def fiberPullbackIso {X Y Y' : Scheme.{u}} (f : X ⟶ Y) (g : Y' ⟶ Y) (y' : Y') :
    (pullback.snd f g).fiber y' ≅
      pullback (f.fiberToSpecResidueField (g y'))
        (Spec.map (g.residueFieldMap y')) :=
  (isPullback_fiberToSpecResidueField_of_isPullback
    (IsPullback.of_hasPullback f g) y').isoPullback

/-- A morphism locally of finite type induces a finitely generated extension of residue fields at
each point. -/
theorem residueField_essFiniteType_of_locallyOfFiniteType
    {Y Y' : Scheme.{u}} (g : Y' ⟶ Y) [LocallyOfFiniteType g] (y' : Y') :
    let : Algebra (Y.residueField (g y')) (Y'.residueField y') :=
      (g.residueFieldMap y').hom.toAlgebra
    Algebra.EssFiniteType (Y.residueField (g y')) (Y'.residueField y') := by
  let : Algebra (Y.residueField (g y')) (Y'.residueField y') :=
    (g.residueFieldMap y').hom.toAlgebra
  exact RingHom.essFiniteType_algebraMap.mp
    (RingHom.EssFiniteType.residueFieldMap (LocallyOfFiniteType.stalkMap g y'))

/-- The base change of a locally Noetherian scheme along an essentially finite type extension of the
base ring is locally Noetherian. -/
@[ega "IV 4.7.3" "(i)", ega "IV 6.7.1" "partial"]
private lemma isLocallyNoetherian_pullback_of_essFiniteType {K L : CommRingCat.{u}} (ψ : K ⟶ L)
    (hψ : ψ.hom.EssFiniteType) {X : Scheme.{u}} (f : X ⟶ Spec K) [IsLocallyNoetherian X] :
    IsLocallyNoetherian (pullback f (Spec.map ψ)) := by
  rw [isLocallyNoetherian_iff_openCover
    (X.affineOpenCover.openCover.pullbackCoverOfLeft f (Spec.map ψ))]
  intro i
  let A : CommRingCat.{u} := X.affineOpenCover.X i
  let j : Spec A ⟶ X := X.affineOpenCover.f i
  have : IsOpenImmersion j := X.affineOpenCover.map_prop i
  obtain ⟨φ, hφ⟩ := Spec.map_surjective (j ≫ f)
  change IsLocallyNoetherian (pullback (j ≫ f) (Spec.map ψ))
  rw [← hφ]
  algebraize [φ.hom, ψ.hom]
  have : IsLocallyNoetherian (Spec A) := isLocallyNoetherian_of_isOpenImmersion j
  have : IsNoetherianRing A := isLocallyNoetherian_Spec.mp ‹_›
  have : IsNoetherianRing (A ⊗[K] L) := Algebra.EssFiniteType.isNoetherianRing A _
  exact isLocallyNoetherian_of_isOpenImmersion (pullbackSpecIso K A L).hom

/-- If every fibre of `f` is locally Noetherian and `g` is locally of finite type, then every
fibre of the base-changed morphism is locally Noetherian. -/
theorem isLocallyNoetherian_fiber_pullback {X Y Y' : Scheme.{u}}
    (f : X ⟶ Y) (g : Y' ⟶ Y) [LocallyOfFiniteType g]
    (hf : ∀ y : Y, IsLocallyNoetherian (f.fiber y)) (y' : Y') :
    IsLocallyNoetherian ((pullback.snd f g).fiber y') := by
  have := hf (g y')
  have := isLocallyNoetherian_pullback_of_essFiniteType (g.residueFieldMap y')
    (RingHom.EssFiniteType.residueFieldMap (LocallyOfFiniteType.stalkMap g y'))
    (f.fiberToSpecResidueField (g y'))
  exact isLocallyNoetherian_of_isOpenImmersion (fiberPullbackIso f g y').hom

end AlgebraicGeometry

end
