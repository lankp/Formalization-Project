/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/EtaleCohomology/HenselianRings/EtaleLocalRingBaseChange.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import SchemeTheory.EtaleCohomology.LocalAcyclicity.VanishingCyclesFibre
public import Preliminaries.CommutativeAlgebra.Category.CommAlgCat.FilteredColimits
public import Preliminaries.CommutativeAlgebra.Henselian.Henselization.Basic
public import Preliminaries.CommutativeAlgebra.Henselian.HenselizationUniversalProperty
public import Preliminaries.CommutativeAlgebra.Henselian.StrictHenselization.QuasiFinite
public import Preliminaries.CommutativeAlgebra.Henselian.StrictHenselization.BaseChange
public import Mathlib.Algebra.Lie.OfAssociative
public import Mathlib.Algebra.Order.Floor.Extended
public import Mathlib.Algebra.Order.Interval.Basic
public import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
public import Mathlib.Analysis.SpecialFunctions.Bernstein
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Combinatorics.Enumerative.DyckWord
public import Mathlib.Combinatorics.SimpleGraph.Triangle.Removal
public import Mathlib.Data.NNRat.Floor
public import Mathlib.Data.Nat.Choose.Multinomial
public import Mathlib.Geometry.Euclidean.Altitude
public import Mathlib.NumberTheory.Chebyshev
public import Mathlib.NumberTheory.Height.NumberField
public import Mathlib.NumberTheory.Height.Projectivization
public import Mathlib.NumberTheory.LucasLehmer
public import Mathlib.NumberTheory.SelbergSieve
public import Mathlib.Order.CompletePartialOrder
public import Mathlib.RingTheory.Henselian
public import Mathlib.RingTheory.LocalRing.ResidueField.Fiber
public import Mathlib.RingTheory.PicardGroup
public import Mathlib.RingTheory.Radical.NatInt
public import Mathlib.RingTheory.RegularLocalRing.Defs
public import Mathlib.RingTheory.RingHom.QuasiFinite
public import Mathlib.RingTheory.SimpleRing.Principal
public import Mathlib.RingTheory.TotallySplit
public import Mathlib.RingTheory.Unramified.LocalRing
public import Mathlib.RingTheory.WittVector.IsPoly
public import Mathlib.RingTheory.ZariskisMainTheorem
public import Mathlib.Tactic.Echelon.Zsqrtd
public import Mathlib.Tactic.NormNum.Irrational
public import Mathlib.Tactic.NormNum.IsCoprime
public import Mathlib.Tactic.NormNum.IsSquare
public import Mathlib.Tactic.NormNum.LegendreSymbol
public import Mathlib.Tactic.NormNum.ModEq
public import Mathlib.Tactic.NormNum.NatFib
public import Mathlib.Tactic.NormNum.NatLog
public import Mathlib.Tactic.NormNum.NatSqrt
public import Mathlib.Tactic.NormNum.Ordinal
public import Mathlib.Tactic.NormNum.Parity
public import Mathlib.Tactic.NormNum.Prime
public import Mathlib.Tactic.NormNum.RealSqrt
public import Mathlib.Tactic.ReduceModChar
public import Mathlib.Topology.Sheaves.Init
public import Preliminaries.Topology.Dimension.Krull
public import Preliminaries.CommutativeAlgebra.TensorProduct.LocalAlgebra
public import Preliminaries.CommutativeAlgebra.Henselian.QuasiFinite

/-!
# Étale local rings and base change

Let `f : X ⟶ S` be a morphism of schemes, let `g : S' ⟶ S` be a second one and let
`X' = X ×_S S'` be the fibre product, with projections `g' : X' ⟶ X` and `f' : X' ⟶ S'`. A
geometric point `x'` of `X'` has images `x = g'(x')`, `s' = f'(x')` and `s = f(x) = g(s')`, and
the four étale local rings at these points sit in a commutative square

`𝒪^sh_{S,s} ⟶ 𝒪^sh_{X,x}`, `𝒪^sh_{S,s} ⟶ 𝒪^sh_{S',s'}`, both followed by maps to
`𝒪^sh_{X',x'}`.

This file constructs that square. It identifies each étale local ring with a strict
henselization of the ordinary local ring at the image of the corresponding point, and proves the
functoriality and locality of the induced homomorphisms. It also constructs an affine chart of
the cartesian square at a point of the fibre product: affine opens `U` of `S`, `V` of `X` and
`W` of `S'` with `V` and `W` over `U`, such that `g'⁻¹V ∩ f'⁻¹W` is an affine open of `X'`
containing the point whose sections are the tensor product of the sections over `V` and over `W`
above the sections over `U`.

## Main results

* `AlgebraicGeometry.GeometricPoint.map_eq_of_isPullback` identifies the two images in `S` of a
  geometric point of a fibre product.
* `AlgebraicGeometry.isHenselization_etaleLocalRing` and
  `AlgebraicGeometry.isSepClosure_residueField_etaleLocalRing` say that the étale local ring at
  a geometric point is a henselization of the ordinary local ring at the image of that point,
  with residue field a separable closure of the residue field there, and
  `AlgebraicGeometry.henselianLocalRing_etaleLocalRing` that it is henselian.
* `AlgebraicGeometry.baseChangeEtaleLocalRingHom` is the canonical homomorphism
  `𝒪^sh_{S,s} ⟶ 𝒪^sh_{S',s'}` with the image of the point taken through `X`, and
  `AlgebraicGeometry.etaleLocalRingHom_comp_baseChangeEtaleLocalRingHom` says that the square of
  étale local rings attached to a cartesian square commutes.
* `AlgebraicGeometry.isAffineOpen_of_isPullback` and
  `AlgebraicGeometry.isPushout_appLE_of_isPullback_inter` give the affine chart and its pushout
  square of sections, `AlgebraicGeometry.exists_isPushout_appLE_chart_of_isPullback` their
  combination at a prescribed point, and `AlgebraicGeometry.comap_primeIdealOf_appLE_comp_appLE`
  the contraction of the prime of the chart at that point to the base.

## Implementation notes

The étale local ring at a geometric point carries that point in its type, so the two ways of
reading off the image of a geometric point of `X'` in `S` — through `X` and through `S'` — give
two étale local rings which are equal, but only after rewriting along the commutativity of the
cartesian square. The image through `X` is taken as the base throughout, and the one
identification that this makes unavoidable is isolated in
`AlgebraicGeometry.baseChangeEtaleLocalRingHom`. Composition of a geometric point with two
morphisms, on the other hand, needs no transport: it agrees with composition with the composite
morphism definitionally, which is what makes `AlgebraicGeometry.etaleLocalRingHom_comp` a plain
equation between homomorphisms.

The residue field of the étale local ring is used as the prescribed residue extension, rather
than the separable closure which the chosen henselization tower uses: the identification of the
two is recorded as an isomorphism of extensions, so that the separable closure property transfers
to the residue field itself.

## References

* [Stacks Project, Tag 0GIP](https://stacks.math.columbia.edu/tag/0GIP)
* [Stacks Project, Tag 03PS](https://stacks.math.columbia.edu/tag/03PS)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits IsLocalRing

universe u

namespace AlgebraicGeometry

section Henselization

variable (B : BigEtaleSite.{u}) (S : Scheme.{u}) (hS : B.Contains S) (s : GeometricPoint S)

/-- The identification of the residue field of the étale local ring with a separable closure
carries the residue of a germ to the residue of its image. -/
public theorem etaleResidueFieldSeparableClosureEquiv_residue
    (r : ↥(S.presheaf.stalk (s.hom (closedPoint s.residueField)))) :
    etaleResidueFieldSeparableClosureEquiv B S hS s
        (algebraMap (ResidueField ↥(S.presheaf.stalk (s.hom (closedPoint s.residueField))))
          ↥(separableClosure
            (ResidueField ↥(S.presheaf.stalk (s.hom (closedPoint s.residueField))))
            s.residueField) (residue _ r)) =
      residue ↥(etaleLocalRing B S hS s) (algebraMap _ ↥(etaleLocalRing B S hS s) r) := by
  have hloc : IsLocalHom (etaleLocalRingEquivStrictHenselization B S hS s).toRingHom :=
    IsLocalHom.of_surjective _ (etaleLocalRingEquivStrictHenselization B S hS s).surjective
  have h1 := (geometricHenselizationTower S s).strictHenselizationResidueEquiv_residue r
  have h2 := ResidueField.map_residue
    (etaleLocalRingEquivStrictHenselization B S hS s).toRingHom
    (algebraMap _ (geometricHenselizationTower S s).strictHenselization r)
  have h3 := (etaleLocalRing_strictHenselization_canonical B S hS s
    (geometricHenselizationTower S s)).property.1 r
  change ResidueField.mapEquiv (etaleLocalRingEquivStrictHenselization B S hS s)
    ((geometricHenselizationTower S s).strictHenselizationResidueEquiv _) = _
  rw [h1]
  exact h2.trans (congrArg _ h3)

/-- The étale local ring at a geometric point is a henselian local ring: it is the strict
henselization of the ordinary local ring at the image of that point. -/
public instance henselianLocalRing_etaleLocalRing :
    HenselianLocalRing ↥(etaleLocalRing B S hS s) :=
  HenselianLocalRing.of_ringEquiv (etaleLocalRingEquivStrictHenselization B S hS s)

/-- The étale local ring at a geometric point is a henselization of the ordinary local ring at
the image of that point, with its own residue field as the prescribed residue extension. -/
public instance isHenselization_etaleLocalRing :
    IsHenselization ↥(S.presheaf.stalk (s.hom (closedPoint s.residueField)))
      (ResidueField ↥(etaleLocalRing B S hS s)) ↥(etaleLocalRing B S hS s) :=
  IsHenselization.of_ind_etale inferInstance
    (DCAG.indEtale_iff.mp (indEtale_etaleLocalRing B S hS s))
    ⟨RingEquiv.refl _, fun x => ResidueField.map_residue _ x⟩

/-- The identification of the residue field of the étale local ring with a separable closure of
the residue field of the ordinary local ring is an isomorphism of extensions of the latter. -/
public def etaleResidueFieldSeparableClosureAlgEquiv :
    ↥(separableClosure
        (ResidueField ↥(S.presheaf.stalk (s.hom (closedPoint s.residueField))))
        s.residueField) ≃ₐ[
      ResidueField ↥(S.presheaf.stalk (s.hom (closedPoint s.residueField)))]
      ResidueField ↥(etaleLocalRing B S hS s) :=
  { etaleResidueFieldSeparableClosureEquiv B S hS s with
    commutes' := fun c => by
      obtain ⟨r, rfl⟩ := residue_surjective
        (R := ↥(S.presheaf.stalk (s.hom (closedPoint s.residueField)))) c
      exact (etaleResidueFieldSeparableClosureEquiv_residue B S hS s r).trans
        (ResidueField.map_residue (algebraMap _ ↥(etaleLocalRing B S hS s)) r).symm }

/-- The residue field of the étale local ring at a geometric point is a separable closure of the
residue field of the ordinary local ring at the image of that point. -/
public instance isSepClosure_residueField_etaleLocalRing :
    IsSepClosure (ResidueField ↥(S.presheaf.stalk (s.hom (closedPoint s.residueField))))
      (ResidueField ↥(etaleLocalRing B S hS s)) :=
  have := IsSepClosure.sep_closed
    (ResidueField ↥(S.presheaf.stalk (s.hom (closedPoint s.residueField))))
    (K := ↥(separableClosure
      (ResidueField ↥(S.presheaf.stalk (s.hom (closedPoint s.residueField))))
      s.residueField))
  ⟨IsSepClosed.of_ringEquiv
      (etaleResidueFieldSeparableClosureAlgEquiv B S hS s).symm.toRingEquiv,
    AlgEquiv.Algebra.isSeparable (etaleResidueFieldSeparableClosureAlgEquiv B S hS s)⟩

end Henselization

section Chart

variable {X S S' X' : Scheme.{u}} {f : X ⟶ S} {g : S' ⟶ S} {g' : X' ⟶ X} {f' : X' ⟶ S'}

/-- In a cartesian square, an open of the fibre product which is the intersection of the
preimages of affine opens `V` of the first factor and `W` of the second factor, both lying over
an affine open `U` of the base, is affine: it is the fibre product of `V` and `W` over `U`. -/
public theorem isAffineOpen_of_isPullback (sq : IsPullback g' f' f g)
    {U : S.Opens} (hU : IsAffineOpen U) {V : X.Opens} (hV : IsAffineOpen V)
    {W : S'.Opens} (hW : IsAffineOpen W) (hVU : V ≤ f ⁻¹ᵁ U) (hWU : W ≤ g ⁻¹ᵁ U)
    {U' : X'.Opens} (hU'def : U' = g' ⁻¹ᵁ V ⊓ f' ⁻¹ᵁ W) : IsAffineOpen U' :=
  have : IsAffine V.toScheme := hV
  have : IsAffine W.toScheme := hW
  have : IsAffine U.toScheme := hU
  IsAffine.of_isPullback (Scheme.Hom.isPullback_resLE sq hWU hVU hU'def)

/-- **The sections over an affine chart of a cartesian square form a pushout square of rings.**
For affine opens `U` of the base, `V` of the first factor and `W` of the second factor with `V`
and `W` over `U`, the sections over the open `g'⁻¹V ∩ f'⁻¹W` of the fibre product are the tensor
product of the sections over `V` and over `W` above the sections over `U`. -/
public theorem isPushout_appLE_of_isPullback_inter (sq : IsPullback g' f' f g)
    {U : S.Opens} (hU : IsAffineOpen U) {V : X.Opens} (hV : IsAffineOpen V)
    {W : S'.Opens} (hW : IsAffineOpen W) (hVU : V ≤ f ⁻¹ᵁ U) (hWU : W ≤ g ⁻¹ᵁ U)
    {U' : X'.Opens} (hU'def : U' = g' ⁻¹ᵁ V ⊓ f' ⁻¹ᵁ W) (hU'V : U' ≤ g' ⁻¹ᵁ V)
    (hU'W : U' ≤ f' ⁻¹ᵁ W) :
    IsPushout (f.appLE U V hVU) (g.appLE U W hWU) (g'.appLE V U' hU'V)
      (f'.appLE W U' hU'W) := by
  let _ : IsAffine V.toScheme := hV
  let _ : IsAffine W.toScheme := hW
  let _ : IsAffine U.toScheme := hU
  have hPB := Scheme.Hom.isPullback_resLE sq hWU hVU hU'def
  let _ : IsAffine U'.toScheme := IsAffine.of_isPullback hPB
  have hpush0 := isPushout_appTop_of_isPullback hPB
  refine IsPushout.of_iso hpush0
    U.topIso V.topIso W.topIso U'.topIso ?_ ?_ ?_ ?_
  · exact (arrowResLEAppIso f U V hVU).hom.w.symm
  · exact (arrowResLEAppIso g U W hWU).hom.w.symm
  · exact (arrowResLEAppIso g' V U' hU'V).hom.w.symm
  · exact (arrowResLEAppIso f' W U' hU'W).hom.w.symm

end Chart

end AlgebraicGeometry

end
